module

public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Uniqueness.LorentzSobolev
public import CriticalNS.Uniqueness.WeakRegularity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint Lorentz-Sobolev Product Estimate via Dyadic Level Decomposition

Monograph chapter `CriticalNS.Uniqueness.WeakProduct` consolidating 1 topological layer section.
-/

public section
noncomputable section

open scoped CriticalNS

namespace CriticalNS.Distribution

/-!
## Weak Product

Endpoint Lorentz–Sobolev product estimate `L^{3,∞}(𝕋³) · H¹(𝕋³) → L²(𝕋³)` and trilinear
convective flux pairing bound. Smooth vector families are decomposed into dyadic level shells
whose spatial gradients have pairwise disjoint supports, then extended to general `H¹` families
via uniform low-pass approximation and Fatou's lemma.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real RealInnerProductSpace

/-- Local `L²` energy bound `∫_A ‖f‖² ≤ 3 ‖f‖_{3,∞}² |A|^{1/3}` for a weak-`L³` slice on `A ⊆ 𝕋³`. -/
private theorem setIntegral_norm_sq_le {f : Slice} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C) (A : Set Torus) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) A dx ∧
      (∫ x in A, ‖f x‖ ^ 2 ∂dx) ≤ 3 * C ^ (2 / 3 : ℝ) * (dx.real A) ^ (1 / 3 : ℝ) := by
  let μ : Measure Torus := dx.restrict A
  have hC : 0 ≤ C := cube_nonneg (torus_cubic.mpr hc)
  have ha : ∀ r : ℝ, 0 < r → r ^ (0 : ℝ) * μ.real {x | r < ‖f x‖} ≤ dx.real A := fun r _ => by
    rw [Real.rpow_zero, one_mul]
    exact ENNReal.toReal_mono (measure_ne_top dx A)
      ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ A))
  have hb : ∀ r : ℝ, 0 < r → r ^ (3 : ℝ) * μ.real {x | r < ‖f x‖} ≤ C := fun r hr => by
    have hle : μ.real {x | r < ‖f x‖} ≤ superlevel f r :=
      ENNReal.toReal_mono (measure_ne_top dx _) (Measure.restrict_apply_le A _)
    rw [Real.rpow_ofNat]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (hc r hr)
  obtain ⟨hm, hbound⟩ := weak_power (fun _ _ => measure_ne_top _ _) hf.restrict
    zero_lt_two zero_lt_two (by norm_num) measureReal_nonneg hC ha hb
  have hm2 : MemLp f 2 μ := by simpa using hm
  refine ⟨(memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2, ?_⟩
  rw [show (eLpNorm f (ENNReal.ofReal 2) μ).toReal ^ (2 : ℝ) = ∫ x in A, ‖f x‖ ^ 2 ∂dx by
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] using eLpNorm_two_toReal_sq_eq_integral hm2]
    at hbound
  exact hbound.trans_eq (by norm_num; ring)

private def unitVec0 : Vec := PiLp.single 2 (0 : Axis) (1 : ℝ)

private def liftScalar (w : Torus → ℝ) : Slice := fun x => w x • unitVec0

private theorem eLpNorm_liftScalar {w : Torus → ℝ} (hw : AEStronglyMeasurable w dx) (p : ℝ≥0∞) :
    eLpNorm (liftScalar w) p dx = eLpNorm w p dx := by
  have hnorm (x : Torus) : ‖liftScalar w x‖ = ‖w x‖ := by
    rw [liftScalar, norm_smul, show ‖unitVec0‖ = 1 by simp [unitVec0], mul_one]
  exact le_antisymm
    (eLpNorm_mono (hw.smul_const unitVec0) fun x => (hnorm x).le)
    (eLpNorm_mono hw fun x => (hnorm x).ge)

private theorem smoothSlice_liftScalar {w : Torus → ℝ} (hw : SmoothScalar w) :
    Fourier.SmoothSlice (liftScalar w) := fun i =>
  show SmoothScalar (fun x => w x * unitVec0 i) from hw.mul contDiff_const

private theorem partialSlice_liftScalar {w : Torus → ℝ} (hw : SmoothScalar w) (l : Axis) :
    Fourier.partialSlice l (liftScalar w) = liftScalar (∂[l] w) := by
  ext x i
  rw [Fourier.partialSlice_apply]
  simp only [liftScalar, PiLp.smul_apply, smul_eq_mul, mul_comm _ (unitVec0 i)]
  exact congrFun (Fourier.partialX_const_mul hw (unitVec0 i) l) x

/-- Distributional partial derivative along axis `j` for scalar fields on `𝕋³`. -/
abbrev ScalarWeakPartial (j : Axis) (w dw : Torus → ℝ) : Prop :=
  ∀ ψ : Torus → ℝ, SmoothScalar ψ →
    (∫𝕋 x, dw x * ψ x) = -(∫𝕋 x, w x * ∂[j] ψ x)

private theorem scalar_two_to_six_sq {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    ‖ψ‖_{L[6]} ^ 2 ≤ 13 * (‖ψ‖_{L[2]} ^ 2 + ∑ l : Axis, ‖∂[l] ψ‖_{L[2]} ^ 2) := by
  have hsob := Sobolev.two_to_six ((smoothSlice_liftScalar hψ).memLp 2)
    (fun l => by rw [partialSlice_liftScalar hψ]; exact (smoothSlice_liftScalar (hψ.partialX l)).memLp 2)
    (Fourier.weakPartial_partialSlice (smoothSlice_liftScalar hψ))
  simp_rw [partialSlice_liftScalar hψ, eLpNorm_liftScalar hψ.continuous.aestronglyMeasurable,
    eLpNorm_liftScalar ((hψ.partialX _).continuous.aestronglyMeasurable)] at hsob
  have hreal : ‖ψ‖_{L[6]} ≤ ‖ψ‖_{L[2]} + 2 * ∑ l : Axis, ‖∂[l] ψ‖_{L[2]} :=
    (eLpNorm_toReal_le_iff (hψ.memLp 6) (by positivity)).mpr <| hsob.trans_eq <| by
      rw [ENNReal.ofReal_add eLpNorm_toReal_nonneg (by positivity),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => eLpNorm_toReal_nonneg,
        ENNReal.ofReal_toReal (hψ.memLp 2).eLpNorm_ne_top]
      exact congrArg (eLpNorm ψ 2 dx + 2 * ·) (Finset.sum_congr rfl fun l _ =>
        (ENNReal.ofReal_toReal ((hψ.partialX l).memLp 2).eLpNorm_ne_top).symm)
  calc
    ‖ψ‖_{L[6]} ^ 2 ≤ (‖ψ‖_{L[2]} + 2 * ∑ l : Axis, ‖∂[l] ψ‖_{L[2]}) ^ 2 := by gcongr
    _ ≤ 13 * (‖ψ‖_{L[2]} ^ 2 + ∑ l : Axis, ‖∂[l] ψ‖_{L[2]} ^ 2) := by
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (2 * ‖ψ‖_{L[2]} - ‖∂[0] ψ‖_{L[2]}),
          sq_nonneg (2 * ‖ψ‖_{L[2]} - ‖∂[1] ψ‖_{L[2]}),
          sq_nonneg (2 * ‖ψ‖_{L[2]} - ‖∂[2] ψ‖_{L[2]}),
          sq_nonneg (‖∂[0] ψ‖_{L[2]} - ‖∂[1] ψ‖_{L[2]}),
          sq_nonneg (‖∂[0] ψ‖_{L[2]} - ‖∂[2] ψ‖_{L[2]}),
          sq_nonneg (‖∂[1] ψ‖_{L[2]} - ‖∂[2] ψ‖_{L[2]})]

/-- Global upper bound on the derivative of `Real.smoothTransition`. -/
@[expose] def transitionSlope : ℝ :=
  max (sSup ((fun t : ℝ => |deriv Real.smoothTransition t|) '' Icc 0 1)) 1

private theorem one_le_transitionSlope : 1 ≤ transitionSlope := le_max_right _ _

private theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := (1 : ℕ))).continuous_deriv le_rfl

private theorem deriv_smoothTransition_zero_outside {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hcl : IsClosed {s | deriv Real.smoothTransition s = 0} :=
    isClosed_eq continuous_deriv_smoothTransition continuous_const
  rcases ht with ht | ht
  · exact closure_minimal (s := Iio (0 : ℝ)) (fun s (hs : s < 0) => by
      have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        (isOpen_Iio.eventually_mem hs).mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le
      exact hev.deriv_eq.trans (deriv_const _ _)) hcl (by rwa [closure_Iio])
  · exact closure_minimal (s := Ioi (1 : ℝ)) (fun s (hs : 1 < s) => by
      have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        (isOpen_Ioi.eventually_mem hs).mono fun _ h => Real.smoothTransition.one_of_one_le h.le
      exact hev.deriv_eq.trans (deriv_const _ _)) hcl (by rwa [closure_Ioi])

private theorem abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ transitionSlope := by
  by_cases hout : t ≤ 0 ∨ 1 ≤ t
  · rw [deriv_smoothTransition_zero_outside hout, abs_zero]
    exact zero_le_one.trans one_le_transitionSlope
  push Not at hout
  have hbdd : BddAbove ((fun s : ℝ => |deriv Real.smoothTransition s|) '' Icc 0 1) :=
    (isCompact_Icc.image continuous_deriv_smoothTransition.abs).bddAbove
  exact (le_csSup hbdd ⟨t, ⟨hout.1.le, hout.2.le⟩, rfl⟩).trans (le_max_left _ _)

/-- Universal constant in the endpoint `L^{3,∞} · H¹ → L²` product inequality. -/
@[expose] def productConst : ℝ := 40 * transitionSlope

theorem productConst_pos : 0 < productConst := by
  have := one_le_transitionSlope
  unfold productConst
  positivity

section DyadicFamily

variable {ι : Type*} [Fintype ι]

private def familySq (G : ι → Slice) (x : Torus) : ℝ := ∑ a : ι, ‖G a x‖ ^ 2

private theorem familySq_nonneg (G : ι → Slice) (x : Torus) : 0 ≤ familySq G x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem familySq_coords (G : ι → Slice) (x : Torus) :
    familySq G x = ∑ a : ι, ∑ i : Axis, G a x i * G a x i :=
  Finset.sum_congr rfl fun a _ => by rw [← real_inner_self_eq_norm_sq, Regularity.inner_coords]

private theorem smooth_familySq {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a)) :
    SmoothScalar (familySq G) := by
  unfold SmoothScalar
  simp_rw [familySq_coords]
  exact ContDiff.sum fun a _ => ContDiff.sum fun i _ => (hG a i).mul (hG a i)

private theorem partialX_familySq {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a))
    (l : Axis) (x : Torus) :
    ∂[l] (familySq G) x = 2 * ∑ a : ι, ⟪G a x, Fourier.partialSlice l (G a) x⟫ := by
  rw [show familySq G = fun y => ∑ a : ι, ∑ i : Axis, G a y i * G a y i from
    funext (familySq_coords G)]
  rw [congrFun (Fourier.partialX_sum Finset.univ
    (g := fun a y => ∑ i : Axis, G a y i * G a y i)
    (fun a _ => ContDiff.sum fun i _ => (hG a i).mul (hG a i)) l) x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [congrFun (Fourier.partialX_sum Finset.univ (g := fun i y => G a y i * G a y i)
    (fun i _ => (hG a i).mul (hG a i)) l) x, Regularity.inner_coords, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Fourier.partialX_mul (hG a i) (hG a i) l x, Fourier.partialSlice_apply]; ring

private theorem sq_partialX_familySq_le {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a))
    (l : Axis) (x : Torus) :
    (∂[l] (familySq G) x) ^ 2 ≤
      4 * familySq G x * familySq (fun a => Fourier.partialSlice l (G a)) x := by
  rw [partialX_familySq hG l x, mul_pow]
  have hsum : |∑ a : ι, ⟪G a x, Fourier.partialSlice l (G a) x⟫| ≤
      ∑ a : ι, ‖G a x‖ * ‖Fourier.partialSlice l (G a) x‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_real_inner_le_norm _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun a => ‖G a x‖) (fun a => ‖Fourier.partialSlice l (G a) x‖)
  calc
    (2 : ℝ) ^ 2 * (∑ a : ι, ⟪G a x, Fourier.partialSlice l (G a) x⟫) ^ 2
      = 4 * |∑ a : ι, ⟪G a x, Fourier.partialSlice l (G a) x⟫| ^ 2 := by rw [sq_abs]; ring
    _ ≤ 4 * (∑ a : ι, ‖G a x‖ * ‖Fourier.partialSlice l (G a) x‖) ^ 2 := by gcongr
    _ ≤ 4 * (familySq G x * familySq (fun a => Fourier.partialSlice l (G a)) x) := by
        unfold familySq; gcongr
    _ = 4 * familySq G x * familySq (fun a => Fourier.partialSlice l (G a)) x := by ring

private def dyadicArg (s : ℝ) (k : ℤ) : ℝ :=
  (s - (4 : ℝ) ^ (k - 1)) / (3 * (4 : ℝ) ^ (k - 1))

private def dyadicLevel (G : ι → Slice) (k : ℤ) (x : Torus) : ℝ :=
  (2 : ℝ) ^ (k - 1) * Real.smoothTransition (dyadicArg (familySq G x) k)

private theorem two_zpow_sq (m : ℤ) : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
  rw [sq, ← mul_zpow]; norm_num

private theorem four_zpow_pred_mul (k : ℤ) : 4 * (4 : ℝ) ^ (k - 1) = (4 : ℝ) ^ k := by
  rw [mul_comm, ← zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0), sub_add_cancel]

private theorem smooth_dyadicLevel {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a)) (k : ℤ) :
    SmoothScalar (dyadicLevel G k) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((smooth_familySq hG).sub contDiff_const).div_const _))

private theorem dyadicArg_nonpos_of_le {s : ℝ} {k : ℤ} (h : s ≤ (4 : ℝ) ^ (k - 1)) :
    dyadicArg s k ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)

private theorem one_le_dyadicArg_of_ge {s : ℝ} {k : ℤ} (h : (4 : ℝ) ^ k ≤ s) :
    1 ≤ dyadicArg s k := by
  unfold dyadicArg; rw [le_div_iff₀ (by positivity)]; linarith [four_zpow_pred_mul k]

private theorem dyadic_measure_le_lp_six {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a))
    (k : ℤ) :
    (4 : ℝ) ^ k * (dx.real {x | (4 : ℝ) ^ k < familySq G x}) ^ (1 / 3 : ℝ) ≤
      4 * ‖dyadicLevel G k‖_{L[6]} ^ 2 := by
  let A : Set Torus := {x | (4 : ℝ) ^ k < familySq G x}
  let ψ := dyadicLevel G k
  have hmem6 : MemLp ψ (ENNReal.ofReal 6) dx := (smooth_dyadicLevel hG k).memLp _
  have hsub : ((2 : ℝ) ^ (k - 1)) ^ 6 * dx.real A ≤ ‖ψ‖_{L[6]} ^ 6 := by
    rw [show ‖ψ‖_{L[6]} ^ 6 = ∫𝕋 x, ‖ψ x‖ ^ (6 : ℝ) by
      simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] using lp_rpow_eq_integral (by norm_num) hmem6]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (by positivity)).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (integral_norm_power (by norm_num) hmem6) (((2 : ℝ) ^ (k - 1)) ^ 6))
    change ((2 : ℝ) ^ (k - 1)) ^ 6 ≤ ‖ψ x‖ ^ (6 : ℝ)
    rw [show ψ x = (2 : ℝ) ^ (k - 1) by
      simp [ψ, dyadicLevel, Real.smoothTransition.one_of_one_le (one_le_dyadicArg_of_ge hx.le)],
      Real.norm_of_nonneg (by positivity), Real.rpow_ofNat]
  have hXY : (4 : ℝ) ^ (k - 1) * (dx.real A) ^ (1 / 3 : ℝ) ≤ ‖ψ‖_{L[6]} ^ 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (sq_nonneg _) (by norm_num : 3 ≠ 0)).mp ?_
    rw [mul_pow, ← two_zpow_sq (k - 1), ← pow_mul, ← Real.rpow_natCast ((dx.real A) ^ _),
      ← Real.rpow_mul measureReal_nonneg]
    norm_num; linarith
  change (4 : ℝ) ^ k * (dx.real A) ^ (1 / 3 : ℝ) ≤ 4 * ‖ψ‖_{L[6]} ^ 2
  rw [← four_zpow_pred_mul k, mul_assoc]
  exact mul_le_mul_of_nonneg_left hXY (by norm_num)

private theorem sum_Icc_four_zpow_le {a b : ℤ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, (4 : ℝ) ^ (k - 1)) ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ (b - 1) := by
  have ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  subst hn
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
    have : (0 : ℝ) < (4 : ℝ) ^ (a - 1) := by positivity
    linarith
  | succ m ih =>
    have hsplit : Finset.Icc a (a + ((m + 1 : ℕ) : ℤ)) =
        insert (a + (m : ℤ) + 1) (Finset.Icc a (a + (m : ℤ))) := by ext k; simp; omega
    rw [hsplit, Finset.sum_insert (by simp), add_sub_cancel_right,
      show a + ((m + 1 : ℕ) : ℤ) - 1 = a + (m : ℤ) by push_cast; ring]
    have h4 := four_zpow_pred_mul (a + (m : ℤ))
    linarith [ih (by omega)]

private theorem sum_sq_dyadicLevel_le (G : ι → Slice) (N : ℕ) (x : Torus) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (dyadicLevel G k x) ^ 2) ≤
      (4 / 3 : ℝ) * familySq G x := by
  let F := Finset.Icc (-(N : ℤ)) N
  let S := F.filter fun k => (4 : ℝ) ^ (k - 1) < familySq G x
  rw [show (∑ k ∈ F, (dyadicLevel G k x) ^ 2) = ∑ k ∈ S, (dyadicLevel G k x) ^ 2 from
    (Finset.sum_filter_of_ne fun k _ hk => by_contra fun h => hk <| by
      rw [dyadicLevel, Real.smoothTransition.zero_of_nonpos (dyadicArg_nonpos_of_le (not_lt.mp h)),
        mul_zero, zero_pow two_ne_zero]).symm]
  by_cases hne : S.Nonempty
  · let K := S.max' hne
    have hKmem := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have hsub : S ⊆ Finset.Icc (-(N : ℤ)) K := fun k hk =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, Finset.le_max' S k hk⟩
    calc
      ∑ k ∈ S, (dyadicLevel G k x) ^ 2
        ≤ ∑ k ∈ S, (4 : ℝ) ^ (k - 1) := Finset.sum_le_sum fun k _ => by
            rw [← two_zpow_sq (k - 1)]
            exact pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))
              (mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)) 2
      _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) K, (4 : ℝ) ^ (k - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ (K - 1) := sum_Icc_four_zpow_le (Finset.mem_Icc.mp hKmem.1).1
      _ ≤ (4 / 3 : ℝ) * familySq G x := by gcongr; exact hKmem.2.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (familySq_nonneg G x)

private theorem partialX_dyadicLevel {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a))
    (k : ℤ) (l : Axis) (x : Torus) :
    ∂[l] (dyadicLevel G k) x =
      (2 : ℝ) ^ (k - 1) * deriv Real.smoothTransition (dyadicArg (familySq G x) k) *
        (∂[l] (familySq G) x / (3 * (4 : ℝ) ^ (k - 1))) := by
  have hzero : project 0 = 0 := by ext i; rfl
  have hshift := Fourier.hasDerivAt_shift (smooth_familySq hG) l x 0
  simp only [Pi.single_zero, hzero, add_zero] at hshift
  have harg : HasDerivAt (fun h : ℝ => dyadicArg (familySq G (x + project (Pi.single l h))) k)
      (∂[l] (familySq G) x / (3 * (4 : ℝ) ^ (k - 1))) 0 :=
    (hshift.sub_const _).div_const _
  have htrans := ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero
    (dyadicArg (familySq G (x + project (Pi.single l 0))) k)).hasDerivAt
  have hcomp := (htrans.comp (0 : ℝ) harg).const_mul ((2 : ℝ) ^ (k - 1))
  simpa only [partialX, dyadicLevel, Function.comp_def, Pi.single_zero, hzero, add_zero,
    mul_assoc] using hcomp.deriv

private theorem partialX_dyadicLevel_zero_outside {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) {k : ℤ} {l : Axis} {x : Torus}
    (hx : ¬ ((4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k)) :
    ∂[l] (dyadicLevel G k) x = 0 := by
  rw [partialX_dyadicLevel hG k l x, deriv_smoothTransition_zero_outside]
  · ring
  · by_cases hlo : familySq G x ≤ (4 : ℝ) ^ (k - 1)
    · exact .inl (dyadicArg_nonpos_of_le hlo)
    · exact .inr (one_le_dyadicArg_of_ge (not_lt.mp fun hlt => hx ⟨not_le.mp hlo, hlt⟩))

private theorem sq_partialX_dyadicLevel_le {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a))
    {k : ℤ} (l : Axis) {x : Torus}
    (hx : (4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k) :
    (∂[l] (dyadicLevel G k) x) ^ 2 ≤
      ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
        familySq (fun a => Fourier.partialSlice l (G a)) x := by
  rw [partialX_dyadicLevel hG k l x]
  have h4pos : 0 < (4 : ℝ) ^ (k - 1) := by positivity
  have hS : 0 ≤ familySq (fun a => Fourier.partialSlice l (G a)) x := familySq_nonneg _ _
  have hderiv : (deriv Real.smoothTransition (dyadicArg (familySq G x) k)) ^ 2 ≤ transitionSlope ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_smoothTransition_le _) 2
  have hgrad : (∂[l] (familySq G) x) ^ 2 ≤
      4 * (4 : ℝ) ^ k * familySq (fun a => Fourier.partialSlice l (G a)) x :=
    (sq_partialX_familySq_le hG l x).trans (by gcongr; exact hx.2.le)
  calc
    ((2 : ℝ) ^ (k - 1) * deriv Real.smoothTransition (dyadicArg (familySq G x) k) *
        (∂[l] (familySq G) x / (3 * (4 : ℝ) ^ (k - 1)))) ^ 2
      = (4 : ℝ) ^ (k - 1) * ((deriv Real.smoothTransition (dyadicArg (familySq G x) k)) ^ 2 *
          (∂[l] (familySq G) x) ^ 2) / (9 * ((4 : ℝ) ^ (k - 1)) ^ 2) := by
          rw [← two_zpow_sq (k - 1)]; ring
    _ ≤ (4 : ℝ) ^ (k - 1) * (transitionSlope ^ 2 *
          (4 * (4 : ℝ) ^ k * familySq (fun a => Fourier.partialSlice l (G a)) x)) /
          (9 * ((4 : ℝ) ^ (k - 1)) ^ 2) := by gcongr
    _ = ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
          familySq (fun a => Fourier.partialSlice l (G a)) x := by
          rw [← four_zpow_pred_mul k]; have := h4pos.ne'; field_simp; ring

private theorem sum_sq_partialX_dyadicLevel_le {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) (F : Finset ℤ) (l : Axis) (x : Torus) :
    (∑ k ∈ F, (∂[l] (dyadicLevel G k) x) ^ 2) ≤
      ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
        familySq (fun a => Fourier.partialSlice l (G a)) x := by
  by_cases hex : ∃ k ∈ F, (4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k
  · obtain ⟨k₀, hk₀F, hk₀⟩ := hex
    rw [Finset.sum_eq_single k₀ (fun k _ hne => ?_) (fun h => absurd hk₀F h)]
    · exact sq_partialX_dyadicLevel_le hG l hk₀
    · have hnot : ¬ ((4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k) := fun ⟨h1, h2⟩ => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hk₀.1, zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show k ≤ k₀ - 1 by omega)]
        · linarith [hk₀.2, zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show k₀ ≤ k - 1 by omega)]
      rw [partialX_dyadicLevel_zero_outside hG hnot, zero_pow two_ne_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk => by
      rw [partialX_dyadicLevel_zero_outside hG fun h => not_lt_of_ge (hex k hk h.1) h.2,
        zero_pow two_ne_zero]]
    exact mul_nonneg (sq_nonneg _) (familySq_nonneg _ _)

private theorem exists_dyadic_shell {s : ℝ} (hs : 0 < s) :
    ∃ k : ℤ, (4 : ℝ) ^ k < s ∧ s ≤ (4 : ℝ) ^ (k + 1) := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let k : ℤ := ⌈Real.log s / Real.log 4⌉ - 1
  have hpow (m : ℤ) : (4 : ℝ) ^ m = Real.exp (Real.log 4 * m) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
  refine ⟨k, ?_, ?_⟩ <;> rw [hpow, ← Real.exp_log hs]
  · rw [Real.exp_lt_exp, mul_comm, ← lt_div_iff₀ hlog4]
    have := Int.ceil_lt_add_one (Real.log s / Real.log 4)
    dsimp only [k]; push_cast; linarith
  · rw [Real.exp_le_exp, mul_comm, ← div_le_iff₀ hlog4]
    have := Int.le_ceil (Real.log s / Real.log 4)
    dsimp only [k]; push_cast; linarith

private theorem integral_familySq_eq {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a)) :
    (∫𝕋 x, familySq G x) = ∑ a : ι, ‖G a‖_{L[2]} ^ 2 := by
  unfold familySq
  rw [integral_finsetSum _ fun a _ => Fourier.integrable_norm_sq_slice (hG a)]
  exact Finset.sum_congr rfl fun a _ => (eLpNorm_two_toReal_sq_eq_integral ((hG a).memLp 2)).symm

/-- Dyadic level shell `{x ∈ 𝕋³ : 4^k < ∑_a ‖G_a(x)‖² ≤ 4^{k+1}}`. -/
private def dyadicShell (G : ι → Slice) (k : ℤ) : Set Torus :=
  {x | (4 : ℝ) ^ k < familySq G x ∧ familySq G x ≤ (4 : ℝ) ^ (k + 1)}

private theorem measurableSet_dyadicShell {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a))
    (k : ℤ) : MeasurableSet (dyadicShell G k) :=
  (isOpen_lt continuous_const (smooth_familySq hG).continuous).measurableSet.inter
    (isClosed_le (smooth_familySq hG).continuous continuous_const).measurableSet

private theorem pairwise_disjoint_dyadicShell (G : ι → Slice) :
    Pairwise fun j k => Disjoint (dyadicShell G j) (dyadicShell G k) := fun j k hjk =>
  Set.disjoint_left.mpr fun _ hxj hxk => by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · linarith [hxj.2, hxk.1, zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show j + 1 ≤ k by omega)]
    · linarith [hxk.2, hxj.1, zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show k + 1 ≤ j by omega)]

/-- Single-shell Lorentz–Sobolev bound for `∫_{B_k} ‖f‖² ∑_a ‖G_a‖²`. -/
private theorem dyadicShell_integral_le {f : Slice} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C)
    {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a))
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) dx)
    (hprod_int : Integrable (fun x => ‖f x‖ ^ 2 * familySq G x) dx) (k : ℤ) :
    (∫ x in dyadicShell G k, ‖f x‖ ^ 2 * familySq G x ∂dx) ≤
      624 * C ^ (2 / 3 : ℝ) *
        (‖dyadicLevel G k‖_{L[2]} ^ 2 + ∑ l : Axis, ‖∂[l] (dyadicLevel G k)‖_{L[2]} ^ 2) := by
  let ψ := dyadicLevel G k
  let A : Set Torus := {y | (4 : ℝ) ^ k < familySq G y}
  have hC : 0 ≤ C := cube_nonneg (torus_cubic.mpr hc)
  have h1 : (∫ x in dyadicShell G k, ‖f x‖ ^ 2 * familySq G x ∂dx) ≤
      4 * (4 : ℝ) ^ k * ∫ x in dyadicShell G k, ‖f x‖ ^ 2 ∂dx := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hprod_int.integrableOn (hf2.integrableOn.const_mul _)
      (measurableSet_dyadicShell hG k) fun x hx => ?_
    rw [show 4 * (4 : ℝ) ^ k = (4 : ℝ) ^ (k + 1) by simpa using four_zpow_pred_mul (k + 1),
      mul_comm (‖f x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have h2 : (∫ x in dyadicShell G k, ‖f x‖ ^ 2 ∂dx) ≤ ∫ x in A, ‖f x‖ ^ 2 ∂dx :=
    setIntegral_mono_set hf2.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hx.1)
  calc
    ∫ x in dyadicShell G k, ‖f x‖ ^ 2 * familySq G x ∂dx
      ≤ 4 * (4 : ℝ) ^ k * ∫ x in dyadicShell G k, ‖f x‖ ^ 2 ∂dx := h1
    _ ≤ 4 * (4 : ℝ) ^ k * (3 * C ^ (2 / 3 : ℝ) * (dx.real A) ^ (1 / 3 : ℝ)) := by
        gcongr; exact h2.trans (setIntegral_norm_sq_le hf hc A).2
    _ = 12 * C ^ (2 / 3 : ℝ) * ((4 : ℝ) ^ k * (dx.real A) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ 12 * C ^ (2 / 3 : ℝ) * (4 * ‖ψ‖_{L[6]} ^ 2) :=
        mul_le_mul_of_nonneg_left (dyadic_measure_le_lp_six hG k) (by positivity)
    _ ≤ 12 * C ^ (2 / 3 : ℝ) * (4 * (13 * (‖ψ‖_{L[2]} ^ 2 + ∑ l : Axis, ‖∂[l] ψ‖_{L[2]} ^ 2))) := by
        gcongr; exact scalar_two_to_six_sq (smooth_dyadicLevel hG k)
    _ = 624 * C ^ (2 / 3 : ℝ) * (‖ψ‖_{L[2]} ^ 2 + ∑ l : Axis, ‖∂[l] ψ‖_{L[2]} ^ 2) := by ring

/-- Transfers a pointwise quadratic sum bound `∑_{k ∈ F} ψ_k² ≤ c · ∑_a ‖H_a‖²` to spatial `L²` norms. -/
private theorem sum_smooth_L2_sq_le {F : Finset ℤ}
    {ψ : ℤ → Torus → ℝ} (hψ : ∀ k, SmoothScalar (ψ k))
    {H : ι → Slice} (hH : ∀ a, Fourier.SmoothSlice (H a)) {c : ℝ}
    (hb : ∀ x, (∑ k ∈ F, (ψ k x) ^ 2) ≤ c * familySq H x) :
    (∑ k ∈ F, ‖ψ k‖_{L[2]} ^ 2) ≤ c * ∑ a : ι, ‖H a‖_{L[2]} ^ 2 := by
  have heq (k : ℤ) : ‖ψ k‖_{L[2]} ^ 2 = ∫𝕋 x, (ψ k x) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using eLpNorm_two_toReal_sq_eq_integral ((hψ k).memLp 2)
  have hint (k : ℤ) : Integrable (fun x => (ψ k x) ^ 2) dx := by
    simpa only [sq] using ((show SmoothScalar (fun x => ψ k x * ψ k x) from
      (hψ k).mul (hψ k)).memLp 1).integrable le_rfl
  simp_rw [heq]
  rw [← integral_finsetSum F fun k _ => hint k, ← integral_familySq_eq hH, ← integral_const_mul]
  exact integral_mono (integrable_finsetSum F fun k _ => hint k)
    ((((smooth_familySq hH).memLp 1).integrable le_rfl).const_mul c) hb

/-- Endpoint `L²` product bound for smooth vector families via dyadic shell exhaustion. -/
private theorem weak_product_smooth_sq {f : Slice} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C)
    {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a)) :
    (∫𝕋 x, ‖f x‖ ^ 2 * familySq G x) ≤
      productConst ^ 2 * C ^ (2 / 3 : ℝ) *
        ((∑ a : ι, ‖G a‖_{L[2]} ^ 2) +
          ∑ l : Axis, ∑ a : ι, ‖Fourier.partialSlice l (G a)‖_{L[2]} ^ 2) := by
  let S₀ : ℝ := ∑ a : ι, ‖G a‖_{L[2]} ^ 2
  let S₁ : ℝ := ∑ l : Axis, ∑ a : ι, ‖Fourier.partialSlice l (G a)‖_{L[2]} ^ 2
  have hC : 0 ≤ C := cube_nonneg (torus_cubic.mpr hc)
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) dx := by
    simpa only [IntegrableOn, Measure.restrict_univ] using (setIntegral_norm_sq_le hf hc univ).1
  have hprod_int : Integrable (fun x => ‖f x‖ ^ 2 * familySq G x) dx := by
    simp_rw [mul_comm (‖f _‖ ^ 2)]
    exact hf2.smul_of_top_right ((smooth_familySq hG).memLp ∞)
  have hfg0 (x : Torus) : 0 ≤ ‖f x‖ ^ 2 * familySq G x := mul_nonneg (sq_nonneg _) (familySq_nonneg G x)
  let U (N : ℕ) : Set Torus := ⋃ k ∈ Finset.Icc (-(N : ℤ)) N, dyadicShell G k
  have hU_meas (N : ℕ) : MeasurableSet (U N) :=
    Finset.measurableSet_biUnion _ fun k _ => measurableSet_dyadicShell hG k
  have hlim_int : Tendsto
      (fun N : ℕ => ∫𝕋 x, (U N).indicator (fun y => ‖f y‖ ^ 2 * familySq G y) x)
      atTop (𝓝 (∫𝕋 x, ‖f x‖ ^ 2 * familySq G x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2 * familySq G x)
      (fun N => hprod_int.aestronglyMeasurable.indicator (hU_meas N)) hprod_int
      (fun N => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun y _ => hfg0 y) x)]
        exact indicator_le_self' (fun y _ => hfg0 y) x)
      (ae_of_all _ fun x => ?_)
    rcases (familySq_nonneg G x).eq_or_lt with h0 | hpos
    · exact tendsto_const_nhds.congr' (.of_forall fun N => by by_cases hx : x ∈ U N <;> simp [hx, ← h0])
    · obtain ⟨k, hk⟩ := exists_dyadic_shell hpos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k.natAbs] with N hN
      rw [indicator_of_mem (show x ∈ U N from
        mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (show x ∈ dyadicShell G k from hk))]
  refine le_of_tendsto hlim_int (.of_forall fun N => ?_)
  let F := Finset.Icc (-(N : ℤ)) N
  rw [integral_indicator (hU_meas N), integral_biUnion_finset F
    (fun k _ => measurableSet_dyadicShell hG k)
    (fun _ _ _ _ hjk => pairwise_disjoint_dyadicShell G hjk) (fun _ _ => hprod_int.integrableOn)]
  have hL2 : (∑ k ∈ F, ‖dyadicLevel G k‖_{L[2]} ^ 2) ≤ (4 / 3 : ℝ) * S₀ :=
    sum_smooth_L2_sq_le (smooth_dyadicLevel hG) hG (sum_sq_dyadicLevel_le G N)
  have hgrad : (∑ k ∈ F, ∑ l : Axis, ‖∂[l] (dyadicLevel G k)‖_{L[2]} ^ 2) ≤
      ((4 / 3 : ℝ) * transitionSlope) ^ 2 * S₁ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => sum_smooth_L2_sq_le
      (fun k => (smooth_dyadicLevel hG k).partialX l)
      (fun a => Fourier.smooth_partialSlice (hG a) l)
      (sum_sq_partialX_dyadicLevel_le hG F l)
  have hquad : 624 * ((4 / 3 : ℝ) * S₀ + ((4 / 3 : ℝ) * transitionSlope) ^ 2 * S₁) ≤
      productConst ^ 2 * (S₀ + S₁) := by
    have hS0 : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS1 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold productConst
    nlinarith [one_le_transitionSlope, sq_nonneg (transitionSlope - 1)]
  calc
    ∑ k ∈ F, ∫ x in dyadicShell G k, ‖f x‖ ^ 2 * familySq G x ∂dx
      ≤ ∑ k ∈ F, 624 * C ^ (2 / 3 : ℝ) *
          (‖dyadicLevel G k‖_{L[2]} ^ 2 + ∑ l : Axis, ‖∂[l] (dyadicLevel G k)‖_{L[2]} ^ 2) :=
        Finset.sum_le_sum fun k _ => dyadicShell_integral_le hf hc hG hf2 hprod_int k
    _ = C ^ (2 / 3 : ℝ) * (624 * ((∑ k ∈ F, ‖dyadicLevel G k‖_{L[2]} ^ 2) +
          ∑ k ∈ F, ∑ l : Axis, ‖∂[l] (dyadicLevel G k)‖_{L[2]} ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ C ^ (2 / 3 : ℝ) * (624 * ((4 / 3 : ℝ) * S₀ + ((4 / 3 : ℝ) * transitionSlope) ^ 2 * S₁)) := by gcongr
    _ ≤ C ^ (2 / 3 : ℝ) * (productConst ^ 2 * (S₀ + S₁)) := by gcongr
    _ = productConst ^ 2 * C ^ (2 / 3 : ℝ) * (S₀ + S₁) := by ring

end DyadicFamily

/-- Low-pass smooth approximation sequence `P_{1/(n+1)} g_a` for a finite `H¹` family. -/
private def lowPassFamily {ι : Type*} (g : ι → Slice) (n : ℕ) (a : ι) : Slice :=
  Fourier.vectorMultiplier (Fourier.lowSymbol (1 / ((n : ℝ) + 1))) (g a)

private theorem lowPassFamily_smooth {ι : Type*} (g : ι → Slice) (n : ℕ) (a : ι) :
    Fourier.SmoothSlice (lowPassFamily g n a) :=
  (Fourier.finite_lowSymbol (by positivity)).smooth_vector (g a)

private theorem lowPassFamily_strongLimit {ι : Type*} {g : ι → Slice}
    (hg : ∀ a : ι, MemLp (g a) 2 dx) (a : ι) :
    StrongLimit dx 2 (fun n => lowPassFamily g n a) (g a) :=
  Fourier.strongLimit_low_lp (by norm_num) (by norm_num) (hg a) (fun _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_sub_toReal {f : ℕ → Slice} {u : Slice}
    (h : StrongLimit dx 2 f u) : Tendsto (fun n => ‖f n - u‖_{L[2]}) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.2.2

private theorem tendsto_norm_of_strongLimit {f : ℕ → Slice} {u : Slice}
    (h : StrongLimit dx 2 f u) : Tendsto (fun n => ‖f n‖_{L[2]}) atTop (𝓝 ‖u‖_{L[2]}) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(tendsto_sub_toReal h).eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (abs_eLpNorm_toReal_sub_le (h.1 n) h.2.1 (by norm_num)).trans_lt hn

private theorem memLp_one_norm_sq {u : Slice} (hu : MemLp u 2 dx) :
    MemLp (fun x => ‖u x‖ ^ 2) 1 dx :=
  memLp_one_iff_integrable.mpr ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)

/-- `L¹` continuity of the squared norm map `u ↦ ‖u‖²` on `L²(𝕋³)`. -/
private theorem eLpNorm_sq_sub_le {u v : Slice} (hu : MemLp u 2 dx) (hv : MemLp v 2 dx) :
    ‖fun x => ‖u x‖ ^ 2 - ‖v x‖ ^ 2‖_{L[1]} ≤ ‖u - v‖_{L[2]} * (‖u‖_{L[2]} + ‖v‖_{L[2]}) := by
  have hint : Integrable (fun x => ‖u x‖ ^ 2 - ‖v x‖ ^ 2) dx :=
    ((memLp_one_norm_sq hu).sub (memLp_one_norm_sq hv)).integrable le_rfl
  have hsum : MemLp (fun x => ‖u x‖ + ‖v x‖) 2 dx := hu.norm.add hv.norm
  have hsum_le : ‖fun x => ‖u x‖ + ‖v x‖‖_{L[2]} ≤ ‖u‖_{L[2]} + ‖v‖_{L[2]} := by
    have h := eLpNorm_toReal_add_le hu.norm hv.norm (by norm_num)
    rw [eLpNorm_norm _ hu.aestronglyMeasurable, eLpNorm_norm _ hv.aestronglyMeasurable] at h
    exact h
  calc
    ‖fun x => ‖u x‖ ^ 2 - ‖v x‖ ^ 2‖_{L[1]}
      = ∫𝕋 x, ‖‖u x‖ ^ 2 - ‖v x‖ ^ 2‖ := eLpNorm_one_toReal_eq_integral hint
    _ ≤ ∫𝕋 x, ‖(u - v) x‖ * ‖‖u x‖ + ‖v x‖‖ :=
        integral_mono hint.norm ((hu.sub hv).norm.integrable_mul hsum.norm) fun x => by
          rw [Real.norm_eq_abs, show ‖u x‖ ^ 2 - ‖v x‖ ^ 2 = (‖u x‖ - ‖v x‖) * (‖u x‖ + ‖v x‖) by ring,
            abs_mul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (u x) (v x)) (by positivity)
    _ ≤ ‖u - v‖_{L[2]} * ‖fun x => ‖u x‖ + ‖v x‖‖_{L[2]} :=
        integral_norm_mul_le_eLpNorm_two (hu.sub hv) hsum
    _ ≤ ‖u - v‖_{L[2]} * (‖u‖_{L[2]} + ‖v‖_{L[2]}) := by gcongr

section LowPassFatou
variable {ι : Type*} [Fintype ι]

/-- Extracts an almost-everywhere convergent subsequence of squared family norms via `L¹` convergence. -/
private theorem exists_lowPassFamily_tendsto_ae {g : ι → Slice} (hg : ∀ a : ι, MemLp (g a) 2 dx) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂dx, Tendsto (fun k => familySq (lowPassFamily g (ns k)) x) atTop (𝓝 (familySq g x)) := by
  have hlim := lowPassFamily_strongLimit hg
  have hmem_sq {H : ι → Slice} (hH : ∀ a, MemLp (H a) 2 dx) : MemLp (familySq H) 1 dx :=
    memLp_finsetSum Finset.univ fun a _ => memLp_one_norm_sq (hH a)
  have hreal : Tendsto (fun n => ‖familySq (lowPassFamily g n) - familySq g‖_{L[1]}) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => ∑ a : ι, ‖lowPassFamily g n a - g a‖_{L[2]} *
        (‖lowPassFamily g n a‖_{L[2]} + ‖g a‖_{L[2]})) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun a _ =>
        (tendsto_sub_toReal (hlim a)).mul ((tendsto_norm_of_strongLimit (hlim a)).add tendsto_const_nhds)
    refine squeeze_zero (fun _ => eLpNorm_toReal_nonneg) (fun n => ?_) hupper
    rw [show familySq (lowPassFamily g n) - familySq g =
        ∑ a : ι, fun x => ‖lowPassFamily g n a x‖ ^ 2 - ‖g a x‖ ^ 2 by
      funext x; simp [familySq, Finset.sum_sub_distrib]]
    exact (eLpNorm_toReal_sum_le Finset.univ le_rfl fun a _ =>
      (memLp_one_norm_sq ((hlim a).1 n)).sub (memLp_one_norm_sq (hg a))).trans
      (Finset.sum_le_sum fun a _ => eLpNorm_sq_sub_le ((hlim a).1 n) (hg a))
  have hL1 : Tendsto (fun n => eLpNorm (familySq (lowPassFamily g n) - familySq g) 1 dx) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_toReal
      ((hmem_sq fun a => (hlim a).1 _).sub (hmem_sq hg)).eLpNorm_ne_top] using
      ENNReal.tendsto_ofReal hreal
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae

/-- Endpoint `L²` product bound between a weak-`L³` field and a finite family of `H¹` slices,
proved by Fatou passage along smooth low-pass approximations. -/
private theorem weak_product_family {f : Slice} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C)
    {g : ι → Slice} (hg : ∀ a : ι, MemLp (g a) 2 dx)
    {dg : Axis → ι → Slice} (hdg : ∀ l : Axis, ∀ a : ι, MemLp (dg l a) 2 dx)
    (hw : ∀ l : Axis, ∀ a : ι, WeakPartial l (g a) (dg l a)) :
    MemLp (fun x => ‖f x‖ * Real.sqrt (∑ a : ι, ‖g a x‖ ^ 2)) 2 dx ∧
      ‖fun x => ‖f x‖ * Real.sqrt (∑ a : ι, ‖g a x‖ ^ 2)‖_{L[2]} ≤
        productConst * C ^ (1 / 3 : ℝ) *
          Real.sqrt ((∑ a : ι, ‖g a‖_{L[2]} ^ 2) +
            ∑ l : Axis, ∑ a : ι, ‖dg l a‖_{L[2]} ^ 2) := by
  have hC : 0 ≤ C := cube_nonneg (torus_cubic.mpr hc)
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) dx := by
    simpa only [IntegrableOn, Measure.restrict_univ] using (setIntegral_norm_sq_le hf hc univ).1
  let H1_sq : ℝ := (∑ a : ι, ‖g a‖_{L[2]} ^ 2) + ∑ l : Axis, ∑ a : ι, ‖dg l a‖_{L[2]} ^ 2
  have hH1 : 0 ≤ H1_sq := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlintegral : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 * familySq g x) ∂dx) ≤
      ENNReal.ofReal (productConst ^ 2 * C ^ (2 / 3 : ℝ) * H1_sq) := by
    obtain ⟨ns, hns, hae_subseq⟩ := exists_lowPassFamily_tendsto_ae hg
    let F_k (k : ℕ) (x : Torus) : ℝ≥0∞ :=
      ENNReal.ofReal (‖f x‖ ^ 2 * familySq (lowPassFamily g (ns k)) x)
    let RHS_fn (n : ℕ) : ℝ := productConst ^ 2 * C ^ (2 / 3 : ℝ) *
      ((∑ a : ι, ‖lowPassFamily g n a‖_{L[2]} ^ 2) +
        ∑ l : Axis, ∑ a : ι, ‖Fourier.partialSlice l (lowPassFamily g n a)‖_{L[2]} ^ 2)
    have hFk_meas (k : ℕ) : AEMeasurable (F_k k) dx :=
      ((hf.norm.pow 2).mul (smooth_familySq (lowPassFamily_smooth g (ns k))).continuous.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hae_eq : (fun x => ENNReal.ofReal (‖f x‖ ^ 2 * familySq g x)) =ᵐ[dx]
        fun x => liminf (fun k => F_k k x) atTop :=
      hae_subseq.mono fun x hx => (ENNReal.tendsto_ofReal (hx.const_mul (‖f x‖ ^ 2))).liminf_eq.symm
    have hstep (k : ℕ) : (∫⁻ x, F_k k x ∂dx) ≤ ENNReal.ofReal (RHS_fn (ns k)) := by
      have hint : Integrable (fun x => ‖f x‖ ^ 2 * familySq (lowPassFamily g (ns k)) x) dx := by
        simp_rw [mul_comm (‖f _‖ ^ 2)]
        exact hf2.smul_of_top_right ((smooth_familySq (lowPassFamily_smooth g (ns k))).memLp ∞)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (familySq_nonneg _ x))]
      exact ENNReal.ofReal_le_ofReal (weak_product_smooth_sq hf hc (lowPassFamily_smooth g (ns k)))
    have hpart_lim (l : Axis) (a : ι) :
        StrongLimit dx 2 (fun n => Fourier.partialSlice l (lowPassFamily g n a)) (dg l a) := by
      simp_rw [show ∀ n : ℕ, Fourier.partialSlice l (lowPassFamily g n a) = lowPassFamily (dg l) n a from
        fun _ => (Fourier.finite_lowSymbol (by positivity)).vector_weakPartial
          ((hg a).integrable (by norm_num)) ((hdg l a).integrable (by norm_num)) (hw l a)]
      exact lowPassFamily_strongLimit (hdg l) a
    have hH1_tendsto : Tendsto RHS_fn atTop (𝓝 (productConst ^ 2 * C ^ (2 / 3 : ℝ) * H1_sq)) :=
      ((tendsto_finsetSum _ fun a _ => (tendsto_norm_of_strongLimit (lowPassFamily_strongLimit hg a)).pow 2).add
        (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun a _ =>
          (tendsto_norm_of_strongLimit (hpart_lim l a)).pow 2)).const_mul _
    exact ((lintegral_congr_ae hae_eq).trans_le (lintegral_liminf_le' hFk_meas)).trans
      ((liminf_le_liminf (.of_forall hstep)).trans_eq
        (ENNReal.tendsto_ofReal (hH1_tendsto.comp hns.tendsto_atTop)).liminf_eq)
  let ϕ (x : Torus) : ℝ := ‖f x‖ * Real.sqrt (familySq g x)
  have hϕ_meas : AEStronglyMeasurable ϕ dx :=
    hf.norm.mul (Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
        (hg a).aestronglyMeasurable.norm.pow 2))
  have heLp : eLpNorm ϕ (ENNReal.ofReal 2) dx ^ (2 : ℝ) ≤
      ENNReal.ofReal (productConst ^ 2 * C ^ (2 / 3 : ℝ) * H1_sq) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top hϕ_meas,
      ENNReal.toReal_ofReal zero_le_two, one_div, ENNReal.rpow_inv_rpow two_ne_zero]
    refine (lintegral_congr fun x => ?_).trans_le hlintegral
    have hϕ0 : 0 ≤ ϕ x := by dsimp only [ϕ]; positivity
    rw [Real.eNorm_eq_ofReal hϕ0, ENNReal.ofReal_rpow_of_nonneg hϕ0 zero_le_two, Real.rpow_ofNat]
    dsimp only [ϕ]; rw [mul_pow, Real.sq_sqrt (familySq_nonneg g x)]
  obtain ⟨hmem, hsq_le⟩ := norm_of_power_le zero_lt_two (by positivity) heLp
  simp only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] at hmem hsq_le
  have := productConst_pos
  refine ⟨hmem, (pow_le_pow_iff_left₀ eLpNorm_toReal_nonneg (by positivity) two_ne_zero).mp ?_⟩
  refine hsq_le.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hH1, ← Real.rpow_natCast (C ^ (1 / 3 : ℝ)), ← Real.rpow_mul hC]
  norm_num

end LowPassFatou

/-- Pointwise domination of each directional convective flux pairing term. -/
private theorem abs_flux_inner_le (u : Slice) (g : Axis → Slice) (j : Axis) (x : Torus) :
    |⟪Regularity.flux u j x, g j x⟫| ≤
      ‖u x‖ * (‖u x‖ * Real.sqrt (∑ k : Axis, ‖g k x‖ ^ 2)) := by
  have h1 : |⟪u x j • u x, g j x⟫| ≤ |u x j| * ‖u x‖ * ‖g j x‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using abs_real_inner_le_norm (u x j • u x) (g j x)
  have h2 : |u x j| ≤ ‖u x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u x) j
  have h3 : ‖g j x‖ ≤ Real.sqrt (∑ k : Axis, ‖g k x‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun k => ‖g k x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)))
  calc
    |⟪Regularity.flux u j x, g j x⟫| ≤ |u x j| * ‖u x‖ * ‖g j x‖ := h1
    _ ≤ ‖u x‖ * ‖u x‖ * Real.sqrt (∑ k : Axis, ‖g k x‖ ^ 2) := by gcongr
    _ = ‖u x‖ * (‖u x‖ * Real.sqrt (∑ k : Axis, ‖g k x‖ ^ 2)) := by ring

/-- Pointwise Cauchy–Schwarz bound for the summed trilinear convective pairing integrand. -/
private theorem abs_sum_flux_inner_le (u : Slice) (g : Axis → Slice) (x : Torus) :
    |∑ j : Axis, ⟪Regularity.flux u j x, g j x⟫| ≤
      ‖u x‖ * (‖u x‖ * Real.sqrt (∑ j : Axis, ‖g j x‖ ^ 2)) := by
  have h1 : |∑ j : Axis, ⟪Regularity.flux u j x, g j x⟫| ≤ ‖u x‖ * ∑ j : Axis, |u x j| * ‖g j x‖ := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    change |⟪u x j • u x, g j x⟫| ≤ ‖u x‖ * (|u x j| * ‖g j x‖)
    rw [real_inner_smul_left, abs_mul]
    nlinarith [abs_real_inner_le_norm (u x) (g j x), abs_nonneg (u x j)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Axis)
    (fun j => |u x j|) (fun j => ‖g j x‖)
  rw [show (∑ j : Axis, |u x j| ^ 2) = ‖u x‖ ^ 2 by
    rw [← real_inner_self_eq_norm_sq, Regularity.inner_coords]
    exact Finset.sum_congr rfl fun _ _ => by rw [sq_abs, sq]] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact h1.trans (by gcongr)

/-- Spatial trilinear pairing bound between the convective flux `u_j u` and an `H¹` column family `g_j`. -/
theorem flux_pairing_le {u : Slice} {C : ℝ}
    (hu : MemLp u 2 dx) (hc : WeakThreeBound u C)
    {g : Axis → Slice} (hg : ∀ j : Axis, MemLp (g j) 2 dx)
    {dg : Axis → Axis → Slice} (hdg : ∀ l j : Axis, MemLp (dg l j) 2 dx)
    (hw : ∀ l j : Axis, WeakPartial l (g j) (dg l j)) :
    (∀ j : Axis, Integrable (fun x => ⟪Regularity.flux u j x, g j x⟫) dx) ∧
      |∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux u j x, g j x⟫| ≤
        productConst * C ^ (1 / 3 : ℝ) * ‖u‖_{L[2]} *
          Real.sqrt ((∑ j : Axis, ‖g j‖_{L[2]} ^ 2) +
            ∑ l : Axis, ∑ j : Axis, ‖dg l j‖_{L[2]} ^ 2) := by
  obtain ⟨hV_mem, hV_le⟩ := weak_product_family hu.aestronglyMeasurable hc hg hdg hw
  let V (x : Torus) : ℝ := ‖u x‖ * Real.sqrt (∑ j : Axis, ‖g j x‖ ^ 2)
  let H1 : ℝ := Real.sqrt ((∑ j : Axis, ‖g j‖_{L[2]} ^ 2) + ∑ l : Axis, ∑ j : Axis, ‖dg l j‖_{L[2]} ^ 2)
  have hUV_int : Integrable (fun x => ‖u x‖ * V x) dx := hu.norm.integrable_mul hV_mem
  have hint_each (j : Axis) : Integrable (fun x => ⟪Regularity.flux u j x, g j x⟫) dx :=
    hUV_int.mono' (((memLp_component hu j).aestronglyMeasurable.smul hu.aestronglyMeasurable).inner
      (hg j).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using abs_flux_inner_le u g j x)
  refine ⟨hint_each, ?_⟩
  rw [← integral_finsetSum Finset.univ fun j _ => hint_each j]
  calc
    |∫𝕋 x, ∑ j : Axis, ⟪Regularity.flux u j x, g j x⟫|
      ≤ ∫𝕋 x, ‖u x‖ * ‖V x‖ := abs_integral_le_integral_abs.trans
          (integral_mono (integrable_finsetSum Finset.univ fun j _ => hint_each j).abs
            (hu.norm.integrable_mul hV_mem.norm) fun x => by
              rw [Real.norm_of_nonneg (by dsimp only [V]; positivity)]
              exact abs_sum_flux_inner_le u g x)
    _ ≤ ‖u‖_{L[2]} * ‖V‖_{L[2]} := integral_norm_mul_le_eLpNorm_two hu hV_mem
    _ ≤ ‖u‖_{L[2]} * (productConst * C ^ (1 / 3 : ℝ) * H1) := by gcongr
    _ = productConst * C ^ (1 / 3 : ℝ) * ‖u‖_{L[2]} * H1 := by ring

end CriticalNS.Distribution
