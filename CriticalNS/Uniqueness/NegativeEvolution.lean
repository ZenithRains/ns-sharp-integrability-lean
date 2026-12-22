module

public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Uniqueness.LorentzSobolev
public import CriticalNS.Uniqueness.WeakRegularity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse Negative-Laplacian Multiplier Theory and Closed-Interval Weak Evolution

Monograph chapter `CriticalNS.Uniqueness.NegativeEvolution` consolidating 2 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Filter Set UnitAddTorus
open scoped Real ENNReal Topology RealInnerProductSpace ComplexConjugate

open scoped CriticalNS

namespace CriticalNS

/-!
## Negative Operator

Spatial `L²` theory of the inverse negative-Laplacian `𝒢 = (-Δ)⁻¹` on the three-dimensional
unit torus `𝕋³`: the `Ḣ⁻¹` homogeneous negative-Sobolev seminorm, `H¹` and `L⁶` convergence
bounds for frequency-cube truncations of `∇𝒢`, and uniform `L²` projection convergence
over compact time images.
-/

section

/-! ### 1. Truncated Inverse-Laplacian Multiplier and `Ḣ⁻¹` Seminorm -/

/-- Any conjugate-symmetric symbol restricted to `frequencyCube n` defines a `FiniteSymbol`. -/
private theorem finiteSymbol_cube_ite {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) (n : ℕ) :
    Fourier.FiniteSymbol (fun k => if k ∈ Fourier.frequencyCube n then M k else 0) :=
  ⟨(Fourier.frequencyCube n).finite_toSet.subset fun _ hk => by_contra fun h => hk (ite_eq_right h),
    fun k => by
      simp only [Fourier.mem_frequencyCube, norm_neg, hM]
      split_ifs <;> simp⟩

/-! Truncated Fourier symbol `+(4π²|k|²)⁻¹` of `𝒢 = (-Δ)⁻¹` on `frequencyCube n`,
vanishing at zero frequency via `0⁻¹ = 0`. -/
@[expose] def invLapSymbol (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ Fourier.frequencyCube n then ((Fourier.frequencySquare k : ℂ))⁻¹ else 0

theorem invLap_finite (n : ℕ) : Fourier.FiniteSymbol (invLapSymbol n) :=
  finiteSymbol_cube_ite (fun k => by simp [Fourier.frequencySquare_neg]) n

@[expose] def invLapCube (n : ℕ) (v : Slice) : Slice :=
  Fourier.vectorMultiplier (invLapSymbol n) v

theorem smooth_invLapCube (n : ℕ) (v : Slice) : Fourier.SmoothSlice (invLapCube n v) :=
  (invLap_finite n).smooth_vector v

@[expose] def negativeCubeSq (n : ℕ) (v : Slice) : ℝ :=
  ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy v k

@[expose] def negativeNormSq (v : Slice) : ℝ :=
  ∑' k : Axis → ℤ, (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy v k

private theorem frequencySquare_inv_le (k : Axis → ℤ) :
    (Fourier.frequencySquare k)⁻¹ ≤ ((2 * π) ^ 2)⁻¹ := by
  by_cases hk : k = 0
  · rw [hk, Fourier.frequencySquare_zero, inv_zero]; positivity
  · exact (inv_le_inv₀ (Fourier.frequencySquare_pos hk) (by positivity)).mpr
      (Fourier.frequencySquare_gap hk)

private theorem tendsto_sum_frequencyCube {f : (Axis → ℤ) → ℝ} (hf : Summable f) :
    Tendsto (fun n => ∑ k ∈ Fourier.frequencyCube n, f k) atTop (𝓝 (∑' k, f k)) :=
  hf.hasSum.comp <| tendsto_atTop_atTop.mpr fun s =>
    let ⟨N, hN⟩ := Fourier.frequencyCube_exhausts s
    ⟨N, fun _ hn => hN.trans (Fourier.frequencyCube_mono hn)⟩

/-- Summability of `w k · modeEnergy v k` for any bounded nonnegative Fourier weight `w`. -/
private theorem summable_mul_modeEnergy {w : (Axis → ℤ) → ℝ} {C : ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hwC : ∀ k, w k ≤ C) {v : Slice} (hv : MemLp v 2 dx) :
    Summable (fun k => w k * Fourier.modeEnergy v k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (hw0 k) (Fourier.modeEnergy_nonneg v k))
    (fun k => mul_le_mul_of_nonneg_right (hwC k) (Fourier.modeEnergy_nonneg v k))
    ((Regularity.hasSum_L2 hv).summable.mul_left C)

theorem negativeNormSq_nonneg (v : Slice) : 0 ≤ negativeNormSq v :=
  tsum_nonneg fun k =>
    mul_nonneg (inv_nonneg.mpr (Fourier.frequencySquare_nonneg k)) (Fourier.modeEnergy_nonneg v k)

theorem negativeNormSq_of_atRest {v : Slice} (h : AtRest v) : negativeNormSq v = 0 := by
  have hE (k : Axis → ℤ) : Fourier.modeEnergy v k = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hz : mFourierCoeff (fun x => (v x i : ℂ)) k = 0 := by
        rw [Fourier.mFourierCoeff_eq_integral_dx]
        exact integral_eq_zero_of_ae (h.mono fun x hx => by simp [hx])
      simp [Fourier.sliceCoeff, hz]
  simp [negativeNormSq, hE]

theorem tendsto_negativeCubeSq {v : Slice} (hv : MemLp v 2 dx) :
    Tendsto (fun n => negativeCubeSq n v) atTop (𝓝 (negativeNormSq v)) :=
  tendsto_sum_frequencyCube
    (summable_mul_modeEnergy (fun k => inv_nonneg.mpr (Fourier.frequencySquare_nonneg k))
      frequencySquare_inv_le hv)

/-! ### 2. `L²` Limits of Truncated Multipliers and `H¹` / `L⁶` Bounds for `∇𝒢` -/

@[expose] def truncSymbol (M : (Axis → ℤ) → ℂ) (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ Fourier.frequencyCube n then M k else 0

theorem truncSymbol_finite {M : (Axis → ℤ) → ℂ} (hM : ∀ k, M (-k) = conj (M k))
    (n : ℕ) : Fourier.FiniteSymbol (truncSymbol M n) :=
  finiteSymbol_cube_ite hM n

private theorem summable_weighted_modeEnergy {M : (Axis → ℤ) → ℂ} {C : ℝ}
    (hC : ∀ k, ‖M k‖ ≤ C) {v : Slice} (hv : MemLp v 2 dx) :
    Summable (fun k => ‖M k‖ ^ 2 * Fourier.modeEnergy v k) :=
  summable_mul_modeEnergy (fun _ => sq_nonneg _)
    (fun k => pow_le_pow_left₀ (norm_nonneg _) (hC k) 2) hv

private theorem vectorMultiplier_sub_symbol {m₁ m₂ : (Axis → ℤ) → ℂ}
    (hm₁ : Fourier.FiniteSymbol m₁) (hm₂ : Fourier.FiniteSymbol m₂) (v : Slice) :
    Fourier.vectorMultiplier (fun k => m₁ k - m₂ k) v =
      Fourier.vectorMultiplier m₁ v - Fourier.vectorMultiplier m₂ v := by
  ext x i
  have hs₁ := Fourier.summable_synthesis (hm₁.apply_real (fun y => v y i)).moments.summable x
  have hs₂ := Fourier.summable_synthesis (hm₂.apply_real (fun y => v y i)).moments.summable x
  change (Fourier.synthesis _ x).re = (Fourier.synthesis _ x).re - (Fourier.synthesis _ x).re
  rw [← Complex.sub_re]
  congr 1
  rw [Fourier.synthesis, Fourier.synthesis, Fourier.synthesis, ← hs₁.tsum_sub hs₂]
  exact tsum_congr fun k => by ring

/-- Parseval identity for the cube-truncated multiplier `vectorMultiplier (truncSymbol M n) v`. -/
private theorem truncMultiplier_norm_sq {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) (v : Slice) (n : ℕ) :
    ‖Fourier.vectorMultiplier (truncSymbol M n) v‖_{L[2]} ^ 2 =
      ∑ k ∈ Fourier.frequencyCube n, ‖M k‖ ^ 2 * Fourier.modeEnergy v k := by
  have hs := Regularity.hasSum_L2 (((truncSymbol_finite hM n).smooth_vector v).memLp 2)
  rw [← hs.tsum_eq, tsum_eq_sum (s := Fourier.frequencyCube n)]
  · exact Finset.sum_congr rfl fun k hk => by
      rw [(truncSymbol_finite hM n).modeEnergy_vector, truncSymbol, ite_eq_left hk]
  · intro k hk
    rw [(truncSymbol_finite hM n).modeEnergy_vector, truncSymbol, ite_eq_right hk]; simp

/-- Exact frequency-shell energy identity for the difference of two nested cube truncations. -/
private theorem truncMultiplier_diff_norm_sq_of_le {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) (v : Slice) {n m : ℕ} (hnm : n ≤ m) :
    ‖Fourier.vectorMultiplier (truncSymbol M n) v -
        Fourier.vectorMultiplier (truncSymbol M m) v‖_{L[2]} ^ 2 =
      ∑ k ∈ Fourier.frequencyCube m \ Fourier.frequencyCube n,
        ‖M k‖ ^ 2 * Fourier.modeEnergy v k := by
  have hn := truncSymbol_finite hM n
  have hm := truncSymbol_finite hM m
  rw [← vectorMultiplier_sub_symbol hn hm v,
    ← (Regularity.hasSum_L2 (((hn.sub hm).smooth_vector v).memLp 2)).tsum_eq,
    tsum_eq_sum (s := Fourier.frequencyCube m \ Fourier.frequencyCube n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkm, hkn⟩ := Finset.mem_sdiff.mp hk
    rw [(hn.sub hm).modeEnergy_vector]; simp [truncSymbol, hkm, hkn]
  · intro k hk
    rw [(hn.sub hm).modeEnergy_vector]
    by_cases hkm : k ∈ Fourier.frequencyCube m
    · have hkn : k ∈ Fourier.frequencyCube n := by_contra fun h => hk (Finset.mem_sdiff.mpr ⟨hkm, h⟩)
      simp [truncSymbol, hkm, hkn]
    · have hkn : k ∉ Fourier.frequencyCube n := fun h => hkm (Fourier.frequencyCube_mono hnm h)
      simp [truncSymbol, hkm, hkn]

theorem truncMultiplier_cauchySeq {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) {C : ℝ} (hC : ∀ k, ‖M k‖ ≤ C)
    {v : Slice} (hv : MemLp v 2 dx) :
    CauchySeq (fun n => (((truncSymbol_finite hM n).smooth_vector v).memLp 2).toLp
      (Fourier.vectorMultiplier (truncSymbol M n) v)) := by
  let a : (Axis → ℤ) → ℝ := fun k => ‖M k‖ ^ 2 * Fourier.modeEnergy v k
  have ha : Summable a := summable_weighted_modeEnergy hC hv
  have htail : Tendsto (fun N => (∑' k, a k) - ∑ k ∈ Fourier.frequencyCube N, a k) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k, a k)).sub (tendsto_sum_frequencyCube ha)
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
    truncMultiplier_diff_norm_sq_of_le hM v hn]
  have hshell := eq_sub_of_add_eq (Finset.sum_sdiff (f := a) (Fourier.frequencyCube_mono hn))
  have hle : ∑ k ∈ Fourier.frequencyCube n, a k ≤ ∑' k, a k :=
    ha.sum_le_tsum _ fun k _ => mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k)
  linarith

open scoped Classical in
@[expose] def truncMultiplierLimit (M : (Axis → ℤ) → ℂ)
    (hM : ∀ k, M (-k) = conj (M k)) {C : ℝ} (hC : ∀ k, ‖M k‖ ≤ C) (v : Slice) : Slice :=
  if hv : MemLp v 2 dx then
    ↑(Classical.choose (cauchySeq_tendsto_of_complete (truncMultiplier_cauchySeq hM hC hv)))
  else 0

private theorem truncMultiplierLimit_spec {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) {C : ℝ} (hC : ∀ k, ‖M k‖ ≤ C)
    {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (truncMultiplierLimit M hM hC v) 2 dx ∧
    StrongLimit dx 2 (fun n => Fourier.vectorMultiplier (truncSymbol M n) v)
      (truncMultiplierLimit M hM hC v) ∧
    ‖truncMultiplierLimit M hM hC v‖_{L[2]} ^ 2 =
      ∑' k, ‖M k‖ ^ 2 * Fourier.modeEnergy v k := by
  let L := Classical.choose (cauchySeq_tendsto_of_complete (truncMultiplier_cauchySeq hM hC hv))
  have hL : Tendsto (fun n => (((truncSymbol_finite hM n).smooth_vector v).memLp 2).toLp
      (Fourier.vectorMultiplier (truncSymbol M n) v)) atTop (𝓝 L) :=
    Classical.choose_spec (cauchySeq_tendsto_of_complete (truncMultiplier_cauchySeq hM hC hv))
  have hu_eq : truncMultiplierLimit M hM hC v = (L : Slice) := by
    simp only [truncMultiplierLimit, hv, ↓reduceDIte]; rfl
  have hmem : MemLp (truncMultiplierLimit M hM hC v) 2 dx := hu_eq ▸ Lp.memLp L
  have htoLp : hmem.toLp (truncMultiplierLimit M hM hC v) = L :=
    Lp.ext (hmem.coeFn_toLp.trans <| by rw [hu_eq])
  refine ⟨hmem, ⟨fun n => ((truncSymbol_finite hM n).smooth_vector v).memLp 2, hmem, ?_⟩, ?_⟩
  · have hed := tendsto_iff_edist_tendsto_0.mp hL
    rw [← htoLp] at hed
    simpa only [Lp.edist_toLp_toLp] using hed
  · have h1 : Tendsto (fun n => ‖Fourier.vectorMultiplier (truncSymbol M n) v‖_{L[2]} ^ 2)
        atTop (𝓝 (‖L‖ ^ 2)) := by simpa only [Lp.norm_toLp] using hL.norm.pow 2
    simp_rw [truncMultiplier_norm_sq hM v] at h1
    rw [show ‖truncMultiplierLimit M hM hC v‖_{L[2]} = ‖L‖ by rw [← htoLp, Lp.norm_toLp]]
    exact tendsto_nhds_unique h1 (tendsto_sum_frequencyCube (summable_weighted_modeEnergy hC hv))

@[expose] def gradInvLapSymbol (j : Axis) (k : Axis → ℤ) : ℂ :=
  2 * (π : ℂ) * Complex.I * k j * ((Fourier.frequencySquare k : ℂ))⁻¹

@[expose] def hessInvLapSymbol (l j : Axis) (k : Axis → ℤ) : ℂ :=
  (2 * (π : ℂ) * Complex.I * k l) * (2 * (π : ℂ) * Complex.I * k j) *
    ((Fourier.frequencySquare k : ℂ))⁻¹

theorem gradInvLapSymbol_conj (j : Axis) (k : Axis → ℤ) :
    gradInvLapSymbol j (-k) = conj (gradInvLapSymbol j k) := by
  simp [gradInvLapSymbol, Fourier.frequencySquare_neg, map_ofNat]

theorem hessInvLapSymbol_conj (l j : Axis) (k : Axis → ℤ) :
    hessInvLapSymbol l j (-k) = conj (hessInvLapSymbol l j k) := by
  simp [hessInvLapSymbol, Fourier.frequencySquare_neg, map_ofNat]

private theorem norm_two_pi_I_mul_axis_sq (j : Axis) (k : Axis → ℤ) :
    ‖2 * (π : ℂ) * Complex.I * k j‖ ^ 2 = (2 * π * (k j : ℝ)) ^ 2 := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_intCast, mul_pow, sq_abs, ← mul_pow]

private theorem sum_norm_gradInvLapSymbol_sq (k : Axis → ℤ) :
    (∑ j : Axis, ‖gradInvLapSymbol j k‖ ^ 2) = (Fourier.frequencySquare k)⁻¹ := by
  by_cases hk : k = 0
  · simp [hk, gradInvLapSymbol, Fourier.frequencySquare_zero]
  have hpos := Fourier.frequencySquare_pos hk
  have hterm (j : Axis) : ‖gradInvLapSymbol j k‖ ^ 2 =
      (2 * π * (k j : ℝ)) ^ 2 * ((Fourier.frequencySquare k)⁻¹) ^ 2 := by
    rw [gradInvLapSymbol, norm_mul, mul_pow, norm_two_pi_I_mul_axis_sq, norm_inv,
      Complex.norm_of_nonneg (Fourier.frequencySquare_nonneg k)]
  simp_rw [hterm, ← Finset.sum_mul]
  change Fourier.frequencySquare k * ((Fourier.frequencySquare k)⁻¹) ^ 2 = _
  field_simp [hpos.ne']

theorem norm_gradInvLapSymbol_le_one (j : Axis) (k : Axis → ℤ) :
    ‖gradInvLapSymbol j k‖ ≤ 1 := by
  have hpi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
  calc
    ‖gradInvLapSymbol j k‖ ^ 2
      ≤ ∑ i : Axis, ‖gradInvLapSymbol i k‖ ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg ‖gradInvLapSymbol i k‖) (Finset.mem_univ j)
    _ = (Fourier.frequencySquare k)⁻¹ := sum_norm_gradInvLapSymbol_sq k
    _ ≤ ((2 * π) ^ 2)⁻¹ := frequencySquare_inv_le k
    _ ≤ 1 ^ 2 := by rw [one_pow]; exact inv_le_one_of_one_le₀ hpi

private theorem sum_norm_hessInvLapSymbol_sq_le (k : Axis → ℤ) :
    (∑ l : Axis, ∑ j : Axis, ‖hessInvLapSymbol l j k‖ ^ 2) ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk, hessInvLapSymbol, Fourier.frequencySquare_zero]
  have hpos := Fourier.frequencySquare_pos hk
  have hterm (l j : Axis) : ‖hessInvLapSymbol l j k‖ ^ 2 =
      (2 * π * (k l : ℝ)) ^ 2 * (2 * π * (k j : ℝ)) ^ 2 *
        ((Fourier.frequencySquare k)⁻¹) ^ 2 := by
    rw [hessInvLapSymbol, norm_mul, norm_mul, mul_pow, mul_pow, norm_two_pi_I_mul_axis_sq,
      norm_two_pi_I_mul_axis_sq, norm_inv, Complex.norm_of_nonneg (Fourier.frequencySquare_nonneg k)]
  refine le_of_eq ?_
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  change Fourier.frequencySquare k * Fourier.frequencySquare k *
    ((Fourier.frequencySquare k)⁻¹) ^ 2 = 1
  field_simp [hpos.ne']

theorem norm_hessInvLapSymbol_le_one (l j : Axis) (k : Axis → ℤ) :
    ‖hessInvLapSymbol l j k‖ ≤ 1 := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
  rw [one_pow]
  exact (Finset.single_le_sum (fun j' _ => sq_nonneg ‖hessInvLapSymbol l j' k‖) (Finset.mem_univ j)).trans <|
    (Finset.single_le_sum (fun l' _ => Finset.sum_nonneg fun j' _ => sq_nonneg ‖hessInvLapSymbol l' j' k‖)
      (Finset.mem_univ l)).trans (sum_norm_hessInvLapSymbol_sq_le k)

private theorem partialSlice_invLapCube_eq (n : ℕ) (j : Axis) (v : Slice) :
    Fourier.partialSlice j (invLapCube n v) =
      Fourier.vectorMultiplier (truncSymbol (gradInvLapSymbol j) n) v := by
  rw [invLapCube, (invLap_finite n).partialSlice_vector]
  congr 1; funext k
  simp only [Fourier.derivSymbol, invLapSymbol, truncSymbol, gradInvLapSymbol]
  split_ifs <;> ring

private theorem partialSlice_partialSlice_invLapCube_eq (n : ℕ) (l j : Axis) (v : Slice) :
    Fourier.partialSlice l (Fourier.partialSlice j (invLapCube n v)) =
      Fourier.vectorMultiplier (truncSymbol (hessInvLapSymbol l j) n) v := by
  rw [invLapCube, (invLap_finite n).partialSlice_vector,
    ((invLap_finite n).deriv j).partialSlice_vector]
  congr 1; funext k
  simp only [Fourier.derivSymbol, invLapSymbol, truncSymbol, hessInvLapSymbol]
  split_ifs <;> ring

/-- Strong `L²` limit representative of `∂ⱼ 𝒢 v` (zero outside `L²`). -/
@[expose] def invLapGrad (j : Axis) (v : Slice) : Slice :=
  truncMultiplierLimit (gradInvLapSymbol j) (gradInvLapSymbol_conj j)
    (norm_gradInvLapSymbol_le_one j) v

/-- Strong `L²` limit representative of `∂ₗ ∂ⱼ 𝒢 v` (zero outside `L²`). -/
@[expose] def invLapHess (l j : Axis) (v : Slice) : Slice :=
  truncMultiplierLimit (hessInvLapSymbol l j) (hessInvLapSymbol_conj l j)
    (norm_hessInvLapSymbol_le_one l j) v

theorem memLp_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (invLapGrad j v) 2 dx :=
  (truncMultiplierLimit_spec (gradInvLapSymbol_conj j) (norm_gradInvLapSymbol_le_one j) hv).1

theorem memLp_invLapHess (l j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (invLapHess l j v) 2 dx :=
  (truncMultiplierLimit_spec (hessInvLapSymbol_conj l j) (norm_hessInvLapSymbol_le_one l j) hv).1

theorem weakPartial_invLapGrad (l j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    WeakPartial l (invLapGrad j v) (invLapHess l j v) :=
  StrongLimit.weakPartial
    (by simpa only [invLapGrad, partialSlice_invLapCube_eq] using
      (truncMultiplierLimit_spec (gradInvLapSymbol_conj j) (norm_gradInvLapSymbol_le_one j) hv).2.1)
    (by simpa only [invLapHess, partialSlice_partialSlice_invLapCube_eq] using
      (truncMultiplierLimit_spec (hessInvLapSymbol_conj l j) (norm_hessInvLapSymbol_le_one l j) hv).2.1)
    (by norm_num) l fun n =>
      Fourier.weakPartial_partialSlice (Fourier.smooth_partialSlice (smooth_invLapCube n v) j) l

/-- Plancherel sum bound for a finite family of bounded Fourier multipliers. -/
private theorem sum_truncMultiplierLimit_sq_le {ι : Type*} [Fintype ι]
    {M : ι → (Axis → ℤ) → ℂ} (hM : ∀ i k, M i (-k) = conj (M i k))
    {C B : ℝ} (hC : ∀ i k, ‖M i k‖ ≤ C) (hB : ∀ k, (∑ i : ι, ‖M i k‖ ^ 2) ≤ B)
    {v : Slice} (hv : MemLp v 2 dx) :
    (∑ i : ι, ‖truncMultiplierLimit (M i) (hM i) (hC i) v‖_{L[2]} ^ 2) ≤ B * ‖v‖_{L[2]} ^ 2 := by
  have hsum := Regularity.hasSum_L2 hv
  have hs (i : ι) := summable_weighted_modeEnergy (hC i) hv
  simp_rw [(truncMultiplierLimit_spec (hM _) (hC _) hv).2.2]
  rw [← Summable.tsum_finsetSum (fun i _ => hs i), ← hsum.tsum_eq, ← tsum_mul_left]
  refine (summable_sum fun i _ => hs i).tsum_le_tsum (fun k => ?_) (hsum.summable.mul_left B)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hB k) (Fourier.modeEnergy_nonneg v k)

theorem invLapGrad_H1_le {v : Slice} (hv : MemLp v 2 dx) :
    (∑ j : Axis, ‖invLapGrad j v‖_{L[2]} ^ 2) +
      (∑ l : Axis, ∑ j : Axis, ‖invLapHess l j v‖_{L[2]} ^ 2) ≤
      (1 + ((2 * π) ^ 2)⁻¹) * ‖v‖_{L[2]} ^ 2 := by
  have h1 := sum_truncMultiplierLimit_sq_le gradInvLapSymbol_conj norm_gradInvLapSymbol_le_one
    (fun k => (sum_norm_gradInvLapSymbol_sq k).trans_le (frequencySquare_inv_le k)) hv
  have h2 := sum_truncMultiplierLimit_sq_le (ι := Axis × Axis)
    (fun p => hessInvLapSymbol_conj p.1 p.2) (fun p => norm_hessInvLapSymbol_le_one p.1 p.2)
    (fun k => by simpa only [Fintype.sum_prod_type] using sum_norm_hessInvLapSymbol_sq_le k) hv
  rw [Fintype.sum_prod_type] at h2
  linarith [show (∑ j : Axis, ‖invLapGrad j v‖_{L[2]} ^ 2) ≤ _ from h1,
    show (∑ l : Axis, ∑ j : Axis, ‖invLapHess l j v‖_{L[2]} ^ 2) ≤ _ from h2]

/-! ### 3. Frequency-Cube Tail Identity, `L⁶` Approximation of `∇𝒢`, and Uniform Convergence -/

theorem project_sub_self_sq (n : ℕ) {v : Slice} (hv : MemLp v 2 dx) :
    ‖Regularity.project n v - v‖_{L[2]} ^ 2 =
      ‖v‖_{L[2]} ^ 2 - Regularity.squareMass n v := by
  have hp : MemLp (Regularity.project n v) 2 dx := (Regularity.smooth_project n v).memLp 2
  have hL2 {f : Slice} (hf : MemLp f 2 dx) : ‖f‖_{L[2]} ^ 2 = ∫𝕋 x, ‖f x‖ ^ 2 := by
    have h := lp_rpow_eq_integral (by norm_num : (0 : ℝ) < 2)
      (by simpa using hf : MemLp f (ENNReal.ofReal 2) dx)
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] using h
  have hi_in2 : Integrable (fun x => 2 * ⟪v x, Regularity.project n v x⟫) dx :=
    (Regularity.integrable_pair (hv.integrable (by norm_num))
      (Regularity.smooth_project n v)).const_mul 2
  have hi_sub : Integrable
      (fun x => ‖Regularity.project n v x‖ ^ 2 - 2 * ⟪v x, Regularity.project n v x⟫) dx :=
    hp.norm.integrable_sq.sub hi_in2
  have hpt : (fun x => ‖(Regularity.project n v - v) x‖ ^ 2) =
      fun x => (‖Regularity.project n v x‖ ^ 2 - 2 * ⟪v x, Regularity.project n v x⟫) +
        ‖v x‖ ^ 2 := funext fun x => by rw [Pi.sub_apply, norm_sub_sq_real, real_inner_comm]
  rw [hL2 (hp.sub hv), hL2 hv, hpt, integral_add hi_sub hv.norm.integrable_sq,
    integral_sub hp.norm.integrable_sq hi_in2, integral_const_mul,
    Regularity.mass_project, Regularity.mass_inner n (hv.integrable (by norm_num))]
  ring

theorem memLp_six_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (invLapGrad j v) 6 dx := by
  have h := Sobolev.embedded_memLp (p := 2) (u := invLapGrad j v)
    (g := fun l => invLapHess l j v) (by norm_num) (by norm_num)
    (by simpa using memLp_invLapGrad j hv)
    (fun l => by simpa using memLp_invLapHess l j hv)
    (fun l => weakPartial_invLapGrad l j hv)
  simpa only [show (3 : ℝ) * 2 / (3 - 2) = 6 by norm_num, ENNReal.ofReal_ofNat] using h

/-- Contractive `L²` tail bound for any unit-bounded Fourier multiplier against `P_{≤ n} v - v`. -/
private theorem tail_multiplier_le_project_sub {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) (hM1 : ∀ k, ‖M k‖ ≤ 1)
    {v : Slice} (hv : MemLp v 2 dx) (n : ℕ) :
    ‖Fourier.vectorMultiplier (truncSymbol M n) v - truncMultiplierLimit M hM hM1 v‖_{L[2]} ≤
      ‖Regularity.project n v - v‖_{L[2]} := by
  obtain ⟨hmem, hstrong, _⟩ := truncMultiplierLimit_spec hM hM1 hv
  have hs := Regularity.hasSum_L2 hv
  refine ge_of_tendsto (by
    simpa only [Function.comp_def, ENNReal.toReal_zero, add_zero] using
      tendsto_const_nhds (x := ‖Regularity.project n v - v‖_{L[2]}).add
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong.2.2)) ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  have hdiff_le : ‖Fourier.vectorMultiplier (truncSymbol M n) v -
        Fourier.vectorMultiplier (truncSymbol M m) v‖_{L[2]} ≤
      ‖Regularity.project n v - v‖_{L[2]} := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) ENNReal.toReal_nonneg ?_
    rw [truncMultiplier_diff_norm_sq_of_le hM v hnm, project_sub_self_sq n hv]
    have hshell := (Finset.sum_le_sum (s := Fourier.frequencyCube m \ Fourier.frequencyCube n)
      (f := fun k => ‖M k‖ ^ 2 * Fourier.modeEnergy v k)
      fun k _ => mul_le_of_le_one_left (Fourier.modeEnergy_nonneg v k)
        (by nlinarith [hM1 k, norm_nonneg (M k)])).trans_eq
      (eq_sub_of_add_eq (Finset.sum_sdiff (Fourier.frequencyCube_mono hnm)))
    have hmass : Regularity.squareMass m v ≤ ‖v‖_{L[2]} ^ 2 :=
      (hs.summable.sum_le_tsum _ fun k _ => Fourier.modeEnergy_nonneg v k).trans_eq hs.tsum_eq
    exact hshell.trans (sub_le_sub_right hmass _)
  rw [show Fourier.vectorMultiplier (truncSymbol M n) v - truncMultiplierLimit M hM hM1 v =
      (Fourier.vectorMultiplier (truncSymbol M n) v - Fourier.vectorMultiplier (truncSymbol M m) v) +
        (Fourier.vectorMultiplier (truncSymbol M m) v - truncMultiplierLimit M hM hM1 v) by abel]
  exact (eLpNorm_toReal_add_le ((hstrong.1 n).sub (hstrong.1 m)) ((hstrong.1 m).sub hmem)
    (by norm_num)).trans (add_le_add_left hdiff_le _)

/-- Real-valued form of the three-dimensional `H¹ ↪ L⁶` Sobolev inequality. -/
private theorem sobolev_two_to_six_real {u : Slice} {g : Axis → Slice}
    (hu : MemLp u 2 dx) (hg : ∀ l, MemLp (g l) 2 dx) (hw : ∀ l, WeakPartial l u (g l)) :
    ‖u‖_{L[6]} ≤ ‖u‖_{L[2]} + 2 * ∑ l : Axis, ‖g l‖_{L[2]} := by
  have hsum : (∑ l : Axis, eLpNorm (g l) 2 dx) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun l _ => (hg l).eLpNorm_ne_top
  refine (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, ENNReal.mul_ne_top (by norm_num) hsum⟩)
    (Sobolev.two_to_six hu hg hw)).trans_eq ?_
  rw [ENNReal.toReal_add hu.eLpNorm_ne_top (ENNReal.mul_ne_top (by norm_num) hsum),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_sum fun l _ => (hg l).eLpNorm_ne_top]

theorem invLapGrad_L6_sub_le (n : ℕ) (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    ‖Fourier.partialSlice j (invLapCube n v) - invLapGrad j v‖_{L[6]} ≤
      7 * ‖Regularity.project n v - v‖_{L[2]} := by
  let g_n := Fourier.partialSlice j (invLapCube n v)
  let h_n : Axis → Slice := fun l => Fourier.partialSlice l g_n
  have hg_smooth : Fourier.SmoothSlice g_n := Fourier.smooth_partialSlice (smooth_invLapCube n v) j
  have hsob := sobolev_two_to_six_real
    ((hg_smooth.memLp 2).sub (memLp_invLapGrad j hv))
    (fun l => ((Fourier.smooth_partialSlice hg_smooth l).memLp 2).sub (memLp_invLapHess l j hv))
    (fun l => Regularity.weak_sub (hg_smooth.memLp 2 |>.integrable (by norm_num))
      (memLp_invLapGrad j hv |>.integrable (by norm_num))
      ((Fourier.smooth_partialSlice hg_smooth l).memLp 2 |>.integrable (by norm_num))
      (memLp_invLapHess l j hv |>.integrable (by norm_num))
      (Fourier.weakPartial_partialSlice hg_smooth l) (weakPartial_invLapGrad l j hv))
  have hbound_grad : ‖g_n - invLapGrad j v‖_{L[2]} ≤ ‖Regularity.project n v - v‖_{L[2]} := by
    simpa only [g_n, invLapGrad, partialSlice_invLapCube_eq] using
      tail_multiplier_le_project_sub (gradInvLapSymbol_conj j) (norm_gradInvLapSymbol_le_one j) hv n
  have hbound_hess (l : Axis) : ‖h_n l - invLapHess l j v‖_{L[2]} ≤
      ‖Regularity.project n v - v‖_{L[2]} := by
    simpa only [h_n, g_n, invLapHess, partialSlice_partialSlice_invLapCube_eq] using
      tail_multiplier_le_project_sub (hessInvLapSymbol_conj l j) (norm_hessInvLapSymbol_le_one l j) hv n
  have hsum_le : (∑ l : Axis, ‖h_n l - invLapHess l j v‖_{L[2]}) ≤
      3 * ‖Regularity.project n v - v‖_{L[2]} :=
    (Finset.sum_le_sum fun l _ => hbound_hess l).trans_eq (by simp [Axis])
  linarith

theorem project_sub_le (n : ℕ) {v w : Slice} (hv : MemLp v 2 dx) (hw : MemLp w 2 dx) :
    ‖Regularity.project n v - Regularity.project n w‖_{L[2]} ≤ ‖v - w‖_{L[2]} := by
  have heq : Regularity.project n v - Regularity.project n w = Regularity.project n (v - w) :=
    ((Regularity.cube_finite n).vector_sub_integrable
      (hv.integrable (by norm_num)) (hw.integrable (by norm_num))).symm
  rw [heq, Regularity.project_L2]
  have hs := Regularity.hasSum_L2 (hv.sub hw)
  exact (Real.sqrt_le_sqrt <| (hs.summable.sum_le_tsum (Fourier.frequencyCube n)
    fun k _ => Fourier.modeEnergy_nonneg _ k).trans_eq hs.tsum_eq).trans_eq
    (Real.sqrt_sq ENNReal.toReal_nonneg)

private theorem tendsto_project_L2 {v : Slice} (hv : MemLp v 2 dx) :
    Tendsto (fun n => ‖Regularity.project n v - v‖_{L[2]}) atTop (𝓝 0) := by
  have hs := Regularity.hasSum_L2 hv
  have hsq : Tendsto (fun n => ‖Regularity.project n v - v‖_{L[2]} ^ 2) atTop (𝓝 0) := by
    simp_rw [project_sub_self_sq _ hv]
    have hsub := (tendsto_const_nhds (x := ‖v‖_{L[2]} ^ 2)).sub (tendsto_sum_frequencyCube hs.summable)
    rwa [hs.tsum_eq, sub_self] at hsub
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq ENNReal.toReal_nonneg] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Real-valued difference-norm convergence along a strongly continuous trajectory. -/
private theorem strongOn_tendsto_norm_sub {J : Set ℝ} {u : Velocity} {p : ℝ≥0∞}
    (hu : Distribution.StrongOn dx J u p) {t : ℝ} (ht : t ∈ J) :
    Tendsto (fun s => ‖u s - u t‖_{L[p]}) (𝓝[J] t) (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.2 t ht)

theorem tendstoUniformlyOn_project_L2 {K : Set ℝ} {u : Velocity}
    (hK : IsCompact K) (hu : Distribution.StrongOn dx K u 2) :
    TendstoUniformlyOn
      (fun n t => ‖Regularity.project n (u t) - u t‖_{L[2]}) 0 atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hnhds (t : K) : ∃ U : Set ℝ, IsOpen U ∧ t.1 ∈ U ∧
      ∀ s ∈ U ∩ K, ‖u s - u t.1‖_{L[2]} < ε / 4 :=
    mem_nhdsWithin.mp <| (strongOn_tendsto_norm_sub hu t.2).eventually (gt_mem_nhds (by positivity))
  choose U hU_open htU hU_bound using hnhds
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU_open fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, htU ⟨s, hs⟩⟩
  have hF_ev : ∀ᶠ n in atTop, ∀ t ∈ F, ‖Regularity.project n (u t.1) - u t.1‖_{L[2]} < ε / 2 :=
    (eventually_all_finset F).mpr fun t _ =>
      (tendsto_project_L2 (hu.1 t.1 t.2)).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hF_ev] with n hn s hs
  obtain ⟨t, htF, hsU⟩ := mem_iUnion₂.mp (hF hs)
  have hps := (Regularity.smooth_project n (u s)).memLp 2
  have hpt := (Regularity.smooth_project n (u t.1)).memLp 2
  have htri : ‖Regularity.project n (u s) - u s‖_{L[2]} ≤
      ‖Regularity.project n (u t.1) - u t.1‖_{L[2]} +
        ‖Regularity.project n (u s) - Regularity.project n (u t.1)‖_{L[2]} +
        ‖u s - u t.1‖_{L[2]} := by
    rw [show Regularity.project n (u s) - u s =
      ((Regularity.project n (u t.1) - u t.1) +
        (Regularity.project n (u s) - Regularity.project n (u t.1))) - (u s - u t.1) by abel]
    exact (eLpNorm_toReal_sub_le ((hpt.sub (hu.1 t.1 t.2)).add (hps.sub hpt))
      ((hu.1 s hs).sub (hu.1 t.1 t.2)) (by norm_num)).trans
      (add_le_add_left (eLpNorm_toReal_add_le (hpt.sub (hu.1 t.1 t.2)) (hps.sub hpt) (by norm_num)) _)
  simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
  linarith [project_sub_le n (hu.1 s hs) (hu.1 t.1 t.2), hU_bound t s ⟨hsU, hs⟩, hn t htF]

end

/-!
## Interval Evolution

Evolution theory on the closed interval `[0, T]` for weak Navier–Stokes solutions
with continuous weak-`L³` trajectories:
1. Strong `L^q` continuity and uniform norm bounds on `[0, T]` for every `0 < q < 3`;
2. Slicewise incompressibility and spatial mean conservation on `[0, T]`
   (with zero mean mode throughout `[0, T]` under zero initial data);
3. Integral evolution formulas, one-sided derivatives along fixed smooth solenoidal tests,
   and the frequency-truncated `Ḣ⁻¹` negative-Sobolev energy identity.
-/

section

open scoped NNReal ContDiff Convolution

/-! ### 1. Subcritical `L^q` Strong Continuity and Uniform Bounds on `[0, T]` -/

private theorem strongOn_of_continuousWeakThreeOn {J : Set ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn J u) {q : ℝ} (hq : 0 < q) (hs : q < 3) :
    Distribution.StrongOn dx J u (ENNReal.ofReal q) := by
  have hmem (t : ℝ) (ht : t ∈ J) : MemLp (u t) (ENNReal.ofReal q) dx :=
    Distribution.weak_memLp (hw.weakThree t ht) hq hs
  refine ⟨hmem, fun t ht => ?_⟩
  have hA : 0 < 3 / (3 - q) := div_pos (by norm_num) (sub_pos.mpr hs)
  have hpow : Tendsto (fun s => ‖u s - u t‖_{L[ENNReal.ofReal q]} ^ q) (𝓝[J] t) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (Real.rpow_nonneg ENNReal.toReal_nonneg q), fun δ hδ => ?_⟩
    let b := δ / (2 * (3 / (3 - q)))
    have hb : 0 < b := by positivity
    filter_upwards [self_mem_nhdsWithin, hw.tendsto t ht (b ^ (3 / q)) (Real.rpow_pos_of_pos hb _)]
      with s hsJ hbound
    have hm_sub : AEStronglyMeasurable (u s - u t) dx :=
      (hw.weakThree s hsJ).aestronglyMeasurable.sub (hw.weakThree t ht).aestronglyMeasurable
    refine (Distribution.finite_volume_power hm_sub
      (Distribution.torus_cubic.mpr hbound) hq hs).2.trans_lt ?_
    rw [← Real.rpow_mul hb.le, show (3 / q) * (q / 3) = (1 : ℝ) by field_simp, Real.rpow_one]
    have hcalc : 3 / (3 - q) * b = δ / 2 := by dsimp only [b]; field_simp [hA.ne']
    rw [hcalc]
    exact half_lt_self hδ
  have hreal : Tendsto (fun s => ‖u s - u t‖_{L[ENNReal.ofReal q]}) (𝓝[J] t) (𝓝 0) := by
    have hcomp := (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inr (inv_pos.mpr hq))).tendsto.comp hpow
    simp only [id_eq, Real.zero_rpow (inv_pos.mpr hq).ne'] at hcomp
    exact hcomp.congr' <| Eventually.of_forall fun _ =>
      Real.rpow_rpow_inv ENNReal.toReal_nonneg hq.ne'
  simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal hreal).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with s hsJ
    exact ENNReal.ofReal_toReal ((hmem s hsJ).sub (hmem t ht)).eLpNorm_ne_top

private theorem strongOn_mono_exponent {J : Set ℝ} {u : Velocity} {p q : ℝ≥0∞}
    (hu : Distribution.StrongOn dx J u q) (hpq : p ≤ q) :
    Distribution.StrongOn dx J u p :=
  ⟨fun t ht => (hu.1 t ht).mono_exponent hpq, fun t ht =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu.2 t ht)
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hpq)⟩

theorem strongOn_one_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u 1 := by
  simpa only [ENNReal.ofReal_one] using
    strongOn_of_continuousWeakThreeOn hw (q := 1) (by norm_num) (by norm_num)

theorem strongOn_two_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u 2 := by
  simpa only [ENNReal.ofReal_ofNat] using
    strongOn_of_continuousWeakThreeOn hw (q := 2) (by norm_num) (by norm_num)

theorem strongOn_twelve_fifths_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u (ENNReal.ofReal (12 / 5)) :=
  strongOn_of_continuousWeakThreeOn hw (by norm_num) (by norm_num)

/-- Continuity on `J` from a vanishing modulus controlling `|F s - F t|`. -/
private theorem continuousOn_of_abs_sub_le {J : Set ℝ} {F : ℝ → ℝ}
    (h : ∀ t ∈ J, ∃ G : ℝ → ℝ, Tendsto G (𝓝[J] t) (𝓝 0) ∧ ∀ s ∈ J, |F s - F t| ≤ G s) :
    ContinuousOn F J := by
  intro t ht
  obtain ⟨G, hG, hle⟩ := h t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hG.eventually (gt_mem_nhds hε)] with s hsJ hst
  rw [Real.dist_eq]
  exact (hle s hsJ).trans_lt hst

private theorem continuousOn_eLpNorm_of_strongOn {J : Set ℝ} {u : Velocity} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hu : Distribution.StrongOn dx J u p) :
    ContinuousOn (fun t => ‖u t‖_{L[p]}) J := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  refine continuousOn_of_abs_sub_le fun t ht =>
    ⟨fun s => ‖u s - u t‖_{L[p]}, strongOn_tendsto_norm_sub hu ht, fun s hsJ => ?_⟩
  have htri := abs_norm_sub_norm_le ((hu.1 s hsJ).toLp (u s)) ((hu.1 t ht).toLp (u t))
  simpa only [Lp.norm_toLp, ← MemLp.toLp_sub] using htri

theorem continuousOn_eLpNorm_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) {q : ℝ} (hq : 1 ≤ q) (hs : q < 3) :
    ContinuousOn (fun t => ‖u t‖_{L[ENNReal.ofReal q]}) (Icc 0 T) :=
  continuousOn_eLpNorm_of_strongOn (by simpa using ENNReal.ofReal_le_ofReal hq)
    (strongOn_of_continuousWeakThreeOn hw (zero_lt_one.trans_le hq) hs)

private theorem exists_bound_Lq_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) {q : ℝ} (hq : 1 ≤ q) (hs : q < 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖u t‖_{L[ENNReal.ofReal q]} ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_eLpNorm_Icc hw hq hs)
  exact ⟨max M 0, le_max_right _ _, fun t ht =>
    (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))⟩

theorem exists_bound_L2_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ t ∈ Icc 0 T, ‖u t‖_{L[2]} ≤ M₂ := by
  simpa only [ENNReal.ofReal_ofNat] using
    exists_bound_Lq_Icc hw (q := 2) (by norm_num) (by norm_num)

theorem exists_bound_L12_5_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ∃ M₁₂ : ℝ, 0 ≤ M₁₂ ∧
      ∀ t ∈ Icc 0 T, ‖u t‖_{L[ENNReal.ofReal (12 / 5)]} ≤ M₁₂ :=
  exists_bound_Lq_Icc hw (by norm_num) (by norm_num)

/-! ### 2. Pairing Continuity and Slicewise Incompressibility on `[0, T]` -/

/-- `L¹` integrability of the quadratic convective flux `f_j f` for any `f ∈ L²(𝕋³)`. -/
private theorem integrable_flux_of_memLp_two {f : Slice} (hf : MemLp f 2 dx) (j : Axis) :
    Integrable (Regularity.flux f j) dx := by
  have hf2 : MemLp f (ENNReal.ofReal (2 * 1)) dx := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using hf
  simpa only [ENNReal.ofReal_one] using
    (Regularity.flux_mem zero_lt_one hf2 j).integrable (by norm_num)

/-- Stability of smooth linear pairing under `L¹` perturbations. -/
private theorem abs_pair_sub_le {f g w : Slice} {C : ℝ}
    (hf : MemLp f 1 dx) (hg : MemLp g 1 dx) (hw : Fourier.SmoothSlice w)
    (hwC : ∀ x, ‖w x‖ ≤ C) :
    |Regularity.pair f w - Regularity.pair g w| ≤ C * ‖f - g‖_{L[1]} := by
  have hsub := hf.sub hg
  rw [← Regularity.pair_sub (hf.integrable le_rfl) (hg.integrable le_rfl) hw,
    Regularity.pair, ← Real.norm_eq_abs]
  calc
    ‖∫𝕋 x, ⟪(f - g) x, w x⟫‖
      ≤ ∫𝕋 x, C * ‖(f - g) x‖ :=
        norm_integral_le_of_norm_le ((hsub.integrable le_rfl).norm.const_mul C) <|
          ae_of_all _ fun x => (norm_inner_le_norm _ _).trans <| by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hwC x) (norm_nonneg _)
    _ = C * ‖f - g‖_{L[1]} := by
        rw [integral_const_mul]
        congr 1
        simpa only [ENNReal.ofReal_one, Real.rpow_one] using
          (lp_rpow_eq_integral zero_lt_one (by simpa only [ENNReal.ofReal_one] using hsub)).symm

private theorem continuousOn_pair {J : Set ℝ} {u : Velocity}
    (h1 : Distribution.StrongOn dx J u 1) {w : Slice} (hw : Fourier.SmoothSlice w) :
    ContinuousOn (fun t => Regularity.pair (u t) w) J := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous.continuousOn
  exact continuousOn_of_abs_sub_le fun t ht =>
    ⟨fun s => C * ‖u s - u t‖_{L[1]},
      by simpa only [mul_zero] using (strongOn_tendsto_norm_sub h1 ht).const_mul C,
      fun s hsJ => abs_pair_sub_le (h1.1 s hsJ) (h1.1 t ht) hw fun x => hC x (mem_univ x)⟩

/-- Pointwise bilinear difference estimate for the quadratic convective flux `f_j f - g_j g`. -/
private theorem norm_flux_sub_le (f g : Slice) (j : Axis) (x : Torus) :
    ‖(Regularity.flux f j - Regularity.flux g j) x‖ ≤
      ‖(f - g) x‖ * ‖f x‖ + ‖(f - g) x‖ * ‖g x‖ := by
  rw [show (Regularity.flux f j - Regularity.flux g j) x =
      (f x j - g x j) • f x + g x j • (f x - g x) by
    ext i
    change f x j * f x i - g x j * g x i = (f x j - g x j) * f x i + g x j * (f x i - g x i)
    ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le ((f - g) x) j) (norm_nonneg _)
  · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (g x) j) (norm_nonneg _)

/-- Stability of the smooth convective flux pairing under `L²` perturbations. -/
private theorem abs_pair_flux_sub_le {f g w : Slice} {C : ℝ} (hC₀ : 0 ≤ C)
    (hf : MemLp f 2 dx) (hg : MemLp g 2 dx) (hw : Fourier.SmoothSlice w)
    (hwC : ∀ x, ‖w x‖ ≤ C) (j : Axis) :
    |Regularity.pair (Regularity.flux f j) w - Regularity.pair (Regularity.flux g j) w| ≤
      C * ‖f - g‖_{L[2]} * (‖f‖_{L[2]} + ‖g‖_{L[2]}) := by
  have hsub2 : MemLp (f - g) 2 dx := hf.sub hg
  have hint1 : Integrable (fun x => ‖(f - g) x‖ * ‖f x‖) dx := hsub2.norm.integrable_mul hf.norm
  have hint2 : Integrable (fun x => ‖(f - g) x‖ * ‖g x‖) dx := hsub2.norm.integrable_mul hg.norm
  rw [← Regularity.pair_sub (integrable_flux_of_memLp_two hf j)
    (integrable_flux_of_memLp_two hg j) hw, Regularity.pair, ← Real.norm_eq_abs]
  calc
    ‖∫𝕋 x, ⟪(Regularity.flux f j - Regularity.flux g j) x, w x⟫‖
      ≤ ∫𝕋 x, C * (‖(f - g) x‖ * ‖f x‖ + ‖(f - g) x‖ * ‖g x‖) :=
        norm_integral_le_of_norm_le ((hint1.add hint2).const_mul C) <| ae_of_all _ fun x =>
          calc
            ‖⟪(Regularity.flux f j - Regularity.flux g j) x, w x⟫‖
              ≤ ‖(Regularity.flux f j - Regularity.flux g j) x‖ * ‖w x‖ := norm_inner_le_norm _ _
            _ ≤ (‖(f - g) x‖ * ‖f x‖ + ‖(f - g) x‖ * ‖g x‖) * C := by
                gcongr
                · exact norm_flux_sub_le f g j x
                · exact hwC x
            _ = C * (‖(f - g) x‖ * ‖f x‖ + ‖(f - g) x‖ * ‖g x‖) := mul_comm _ _
    _ = C * ((∫𝕋 x, ‖(f - g) x‖ * ‖f x‖) + ∫𝕋 x, ‖(f - g) x‖ * ‖g x‖) := by
        rw [integral_const_mul, integral_add hint1 hint2]
    _ ≤ C * (‖f - g‖_{L[2]} * ‖f‖_{L[2]} + ‖f - g‖_{L[2]} * ‖g‖_{L[2]}) := by
        gcongr
        · exact integral_norm_mul_le_eLpNorm_two hsub2 hf
        · exact integral_norm_mul_le_eLpNorm_two hsub2 hg
    _ = C * ‖f - g‖_{L[2]} * (‖f‖_{L[2]} + ‖g‖_{L[2]}) := by ring

private theorem continuousOn_flux_pair {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) {w : Slice} (hw : Fourier.SmoothSlice w) (j : Axis) :
    ContinuousOn (fun t => Regularity.pair (Regularity.flux (u t) j) w) J := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg (w 0)).trans (hC 0 (mem_univ 0))
  have hnorm_cont := continuousOn_eLpNorm_of_strongOn (by norm_num) h2
  refine continuousOn_of_abs_sub_le fun t ht =>
    ⟨fun s => C * ‖u s - u t‖_{L[2]} * (‖u s‖_{L[2]} + ‖u t‖_{L[2]}), ?_, fun s hsJ =>
      abs_pair_flux_sub_le hC₀ (h2.1 s hsJ) (h2.1 t ht) hw (fun x => hC x (mem_univ x)) j⟩
  simpa only [mul_zero, zero_mul] using
    ((strongOn_tendsto_norm_sub h2 ht).const_mul C).mul (Tendsto.add (hnorm_cont t ht) tendsto_const_nhds)

private theorem continuousOn_directionalPair_sum {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) {w : Slice} (hw : Fourier.SmoothSlice w) :
    ContinuousOn (fun r => ∑ j : Axis, Regularity.directionalPair (u r) w j) J :=
  continuousOn_finsetSum _ fun j _ =>
    (continuousOn_pair (strongOn_mono_exponent h2 (by norm_num))
      (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw j) j)).add
      (continuousOn_flux_pair h2 (Fourier.smooth_partialSlice hw j) j)

/-- Constant-outside-`[0, T]` continuous extension of a function defined on `[0, T]`. -/
private def clampIcc {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f (projIcc 0 T hT r)

private theorem continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) : Continuous (clampIcc hT f) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun r => (projIcc 0 T hT r).2

private theorem clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc 0 T) :
    clampIcc hT f r = f r := by
  simp [clampIcc, projIcc_of_mem hT hr]

private theorem intervalIntegral_clampIcc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (∫ r in s..t, clampIcc hT f r) = ∫ r in s..t, f r :=
  intervalIntegral.integral_congr fun _ hr => clampIcc_of_mem hT (uIcc_subset_Icc hs ht hr)

private theorem hasDerivAt_intervalIntegral_clampIcc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (a r : ℝ) (hr : r ∈ Icc 0 T) :
    HasDerivAt (fun τ => ∫ σ in a..τ, clampIcc hT f σ) (f r) r := by
  have hfc := continuous_clampIcc hT hf
  simpa only [clampIcc_of_mem hT hr] using intervalIntegral.integral_hasDerivAt_right
    (hfc.intervalIntegrable a r) (hfc.stronglyMeasurableAtFilter volume (𝓝 r)) hfc.continuousAt

/-- Compact support properties of the shifted temporal bump kernel `r ↦ φ_n(x - r)`. -/
private theorem bumpKernel_support {T : ℝ} (n : ℕ) {x : ℝ}
    (hx_lo : (Regularity.bumpSeq n).rOut < x) (hx_hi : x + (Regularity.bumpSeq n).rOut < T) :
    let ψ : ℝ → ℝ := fun r => (Regularity.bumpSeq n).normed volume (x - r)
    let K : Set ℝ := Icc (x - (Regularity.bumpSeq n).rOut) (x + (Regularity.bumpSeq n).rOut)
    ContDiff ℝ ∞ ψ ∧ IsCompact K ∧ K ⊆ Ioo 0 T ∧
      (∀ r ∉ K, ψ r = 0) ∧ (∀ r ∉ K, deriv ψ r = 0) := by
  intro ψ K
  have hψ0 : ∀ r ∉ K, ψ r = 0 := fun r hr => by
    dsimp only [ψ]
    apply Function.notMem_support.mp
    rw [(Regularity.bumpSeq n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
    exact not_lt.mpr <| not_lt.mp fun hlt =>
      hr ⟨by linarith [(abs_lt.mp hlt).2], by linarith [(abs_lt.mp hlt).1]⟩
  refine ⟨(Regularity.bump_average (Regularity.bumpSeq n) x).1, isCompact_Icc,
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩, hψ0, fun r hr => ?_⟩
  have hev : ψ =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
    (isClosed_Icc.isOpen_compl.eventually_mem hr).mono fun z hz => hψ0 z hz
  rw [hev.deriv_eq, deriv_const]

/-- Uniform sup-norm preservation for temporal bump mollification. -/
private theorem norm_bumpSeq_conv_le (n : ℕ) {F : ℝ → ℝ} {M : ℝ}
    (hM : ∀ r, ‖F r‖ ≤ M) (x : ℝ) :
    ‖((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x‖ ≤ M := by
  have hψ_avg := Regularity.bump_average (Regularity.bumpSeq n) x
  have hψ_int : Integrable (fun y => (Regularity.bumpSeq n).normed volume (x - y)) volume :=
    hψ_avg.1.continuous.integrable_of_hasCompactSupport hψ_avg.2.1
  rw [Regularity.bump_value]
  refine (norm_integral_le_of_norm_le (hψ_int.mul_const M) (ae_of_all _ fun y => ?_)).trans ?_
  · rw [norm_mul, Real.norm_of_nonneg (hψ_avg.2.2.1 y)]
    exact mul_le_mul_of_nonneg_left (hM y) (hψ_avg.2.2.1 y)
  · rw [integral_mul_const, hψ_avg.2.2.2, one_mul]

/-- Interior distributional fundamental theorem of calculus on `(0, T)` via bump mollification. -/
private theorem integral_eq_sub_of_weak_deriv_Ioo {T : ℝ} (hT : 0 < T) {A B : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hweak : ∀ (n : ℕ) (x : ℝ), (Regularity.bumpSeq n).rOut < x →
      x + (Regularity.bumpSeq n).rOut < T →
      (∫ y, deriv (fun r => (Regularity.bumpSeq n).normed volume (x - r)) y *
          clampIcc hT.le A y) +
        (∫ y, (Regularity.bumpSeq n).normed volume (x - y) * clampIcc hT.le B y) = 0)
    {a b : ℝ} (ha : a ∈ Ioo 0 T) (hb : b ∈ Ioo 0 T) :
    A b - A a = ∫ r in a..b, B r := by
  have hA_ext := continuous_clampIcc hT.le hA
  have hB_ext := continuous_clampIcc hT.le hB
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let A_n (n : ℕ) := (Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] clampIcc hT.le A
  let B_n (n : ℕ) := (Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] clampIcc hT.le B
  have hBn_cont (n : ℕ) : Continuous (B_n n) :=
    ((Regularity.bumpSeq n).hasCompactSupport_normed.contDiff_convolution_left _
      ((Regularity.bumpSeq n).contDiff_normed : ContDiff ℝ ∞ _) hB_ext.locallyIntegrable).continuous
  have hrOut : Tendsto (fun n => (Regularity.bumpSeq n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hev_ftc : ∀ᶠ n in atTop, (∫ x in a..b, B_n n x) = A_n n b - A_n n a := by
    filter_upwards [hrOut.eventually (gt_mem_nhds
      (lt_min (lt_min ha.1 hb.1) (sub_pos.mpr (max_lt ha.2 hb.2))))] with n hn
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ((hBn_cont n).intervalIntegrable a b)
    have hderiv_eq : -(∫ y, deriv (fun r => (Regularity.bumpSeq n).normed volume (x - r)) y *
        clampIcc hT.le A y) = B_n n x := by
      rw [show B_n n x = ∫ y, (Regularity.bumpSeq n).normed volume (x - y) * clampIcc hT.le B y from
        Regularity.bump_value _ _ _]
      linarith [hweak n x (lt_of_lt_of_le hn ((min_le_left _ _).trans hx.1))
        (by linarith [hx.2, lt_of_lt_of_le hn (min_le_right _ _)])]
    simpa only [A_n, hderiv_eq] using Regularity.bump_derivative (Regularity.bumpSeq n) hA_ext x
  have hlim_int : Tendsto (fun n => ∫ x in a..b, B_n n x) atTop (𝓝 (∫ x in a..b, clampIcc hT.le B x)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => MB)
      (Eventually.of_forall fun n => (hBn_cont n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun x _ =>
        norm_bumpSeq_conv_le n (fun r => hMB _ (projIcc 0 T hT.le r).2) x)
      intervalIntegrable_const (ae_of_all _ fun x _ => Regularity.tendsto_bump hB_ext x)
  have heq := tendsto_nhds_unique hlim_int
    (((Regularity.tendsto_bump hA_ext b).sub (Regularity.tendsto_bump hA_ext a)).congr'
      (hev_ftc.mono fun _ h => h.symm))
  rw [intervalIntegral_clampIcc hT.le (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb),
    clampIcc_of_mem hT.le (Ioo_subset_Icc_self ha), clampIcc_of_mem hT.le (Ioo_subset_Icc_self hb)] at heq
  exact heq.symm

/-- Extension of an integral evolution identity from `(0, T)` to `[0, T]` by continuity. -/
private theorem eq_intervalIntegral_Icc_of_Ioo {T : ℝ} (hT : 0 < T) {A B : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hIoo : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, A b - A a = ∫ r in a..b, B r)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    A t - A s = ∫ r in s..t, B r := by
  have hB_ext := continuous_clampIcc hT.le hB
  let t₀ : ℝ := T / 2
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  let G : ℝ → ℝ := fun τ => ∫ r in t₀..τ, clampIcc hT.le B r
  have hG_cont : Continuous G := Differentiable.continuous fun τ =>
    (intervalIntegral.integral_hasDerivAt_right (hB_ext.intervalIntegrable t₀ τ)
      (hB_ext.stronglyMeasurableAtFilter volume (𝓝 τ)) hB_ext.continuousAt).differentiableAt
  have hAG_Icc : EqOn (fun τ => A τ - A t₀) G (Icc 0 T) := fun r hr => by
    have : (𝓝[Ioo 0 T] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hT.ne])
    refine tendsto_nhds_unique (((hA.sub continuousOn_const) r hr).mono Ioo_subset_Icc_self)
      (((hG_cont.continuousOn r hr).mono Ioo_subset_Icc_self).congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun τ hτ => ?_))
    dsimp only [G]
    rw [intervalIntegral_clampIcc hT.le (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hτ)]
    exact (hIoo t₀ ht₀ τ hτ).symm
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hB_ext.intervalIntegrable (μ := volume) t₀ s) (hB_ext.intervalIntegrable (μ := volume) s t)
  rw [intervalIntegral_clampIcc hT.le hs ht] at hadj
  have hAt := hAG_Icc ht
  have hAs := hAG_Icc hs
  dsimp only [G] at hAt hAs
  linarith

private theorem solenoidal_slice_Icc {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {t : ℝ} (ht : t ∈ Icc 0 T) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 := by
  let P : ℝ → ℝ := fun r => ∫ x, ∑ i, u r x i * partialX i ψ x ∂dx
  have hP_cont : ContinuousOn P (Icc 0 T) :=
    (continuousOn_pair (strongOn_one_Icc hw) (Fourier.smooth_gradientX hψ)).congr fun _ _ => by
      unfold Regularity.pair; simp_rw [Regularity.inner_coords]; rfl
  have hzero : ∀ τ ∈ Icc 0 T, (∫ r in (0 : ℝ)..τ, clampIcc hT.le P r) = 0 := fun τ hτ => by
    rw [intervalIntegral_clampIcc hT.le ⟨le_rfl, hT.le⟩ hτ]
    have hev := eq_intervalIntegral_Icc_of_Ioo hT (A := fun _ => 0) continuousOn_const hP_cont
      (fun _ ha _ hb => integral_eq_sub_of_weak_deriv_Ioo hT continuousOn_const hP_cont
        (fun n x hx_lo hx_hi => ?_) ha hb) ⟨le_rfl, hT.le⟩ hτ
    · simpa using hev.symm
    · obtain ⟨hα_cd, hK_cp, hK_sub, hα0, _⟩ := bumpKernel_support (T := T) n hx_lo hx_hi
      let α : ℝ → ℝ := fun r => (Regularity.bumpSeq n).normed volume (x - r)
      obtain ⟨hi, hz⟩ := hu.div_free (fun r y => α r * ψ y)
        ⟨(hα_cd.comp contDiff_fst).mul (ContDiff.comp (g := fun y => ψ (project y)) hψ contDiff_snd),
          _, hK_cp, hK_sub, fun r hr _ => by simp [α, hα0 r hr]⟩
      unfold timeSpace at hi hz; rw [integral_prod _ hi] at hz
      rw [show (∫ y, deriv α y * clampIcc hT.le (fun _ => (0 : ℝ)) y) = 0 by simp [clampIcc],
        zero_add, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)
          fun r hr => by simp [hα0 r fun hk => hr (hK_sub hk)]]
      refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).trans hz
      rw [clampIcc_of_mem hT.le (Ioo_subset_Icc_self hr), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => by
        simp only [divPair, Fourier.partialX_const_mul hψ, Finset.mul_sum, α, mul_left_comm])
  have hd1 := (hasDerivAt_intervalIntegral_clampIcc hT.le hP_cont 0 t ht).hasDerivWithinAt (s := Icc 0 T)
  have hd2 := (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr (fun τ hτ => hzero τ hτ) (hzero t ht)
  exact (hd1.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
    (hd2.derivWithin (uniqueDiffOn_Icc hT t ht))

/-! ### 3. Solenoidal Pairing Evolution, Mean Conservation, and Truncated `Ḣ⁻¹` Identity -/

private theorem momentum_product_smooth (u : Velocity) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : Slice} (hw : Fourier.SmoothSlice w) (t : ℝ) (x : Torus) :
    momentumPair u (fun s y => ψ s • w y) (t, x) =
      deriv ψ t * ⟪u t x, w x⟫ + ψ t * ∑ j, Regularity.directionalValue (u t) w j x := by
  have hd (i : Axis) : deriv (fun s => ψ s * w x i) t = deriv ψ t * w x i :=
    (((hψ.differentiable (by simp)) t).hasDerivAt.mul_const _).deriv
  simp only [momentumPair, PiLp.smul_apply, smul_eq_mul, hd, laplacianX,
    Fourier.partialX_const_mul (hw _), Fourier.partialX_const_mul ((hw _).partialX _),
    Regularity.directionalValue, Regularity.inner_coords, Fourier.partialSlice_apply,
    show ∀ (f : Slice) (j : Axis) (x : Torus), Regularity.flux f j x = f x j • f x from
      fun _ _ _ => rfl]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => u t x i * partialX j (partialX j (fun y => w y i)) x +
      (u t x j * u t x i) * partialX j (fun y => w y i) x)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)

private theorem momentum_integral_smooth {u : Velocity} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : Slice} (hw : Fourier.SmoothSlice w) (t : ℝ) (hf : Integrable (u t) dx)
    (hi : ∀ j, Integrable (Regularity.flux (u t) j) dx) :
    (∫ x, momentumPair u (fun s y => ψ s • w y) (t, x) ∂dx) =
      deriv ψ t * Regularity.pair (u t) w + ψ t * ∑ j, Regularity.directionalPair (u t) w j := by
  have h₁ (j : Axis) :=
    Regularity.integrable_pair hf (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw j) j)
  have h₂ (j : Axis) := Regularity.integrable_pair (hi j) (Fourier.smooth_partialSlice hw j)
  have h₃ (j : Axis) : Integrable (Regularity.directionalValue (u t) w j) dx := (h₁ j).add (h₂ j)
  simp_rw [momentum_product_smooth u hψ hw]
  rw [integral_add ((Regularity.integrable_pair hf hw).const_mul _)
      ((integrable_finsetSum _ fun j _ => h₃ j).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => h₃ j]
  congr 2
  exact Finset.sum_congr rfl fun j _ => integral_add (h₁ j) (h₂ j)

/-- Weak momentum pairing against a compactly supported time test `ψ` in `(0, T)`. -/
private theorem compact_time_momentum_zero {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (h2 : Distribution.StrongOn dx (Icc 0 T) u 2)
    {w : Slice} (hw : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {ψ : ℝ → ℝ} {K : Set ℝ} (hψ : ContDiff ℝ ∞ ψ) (hK : IsCompact K) (hK_sub : K ⊆ Ioo 0 T)
    (hψ0 : ∀ y ∉ K, ψ y = 0) (hdψ0 : ∀ y ∉ K, deriv ψ y = 0) :
    (∫ y, deriv ψ y * clampIcc hT.le (fun r => Regularity.pair (u r) w) y) +
      (∫ y, ψ y * clampIcc hT.le (fun r => ∑ j : Axis, Regularity.directionalPair (u r) w j) y) = 0 := by
  have h1 : Distribution.StrongOn dx (Icc 0 T) u 1 := strongOn_mono_exponent h2 (by norm_num)
  let A_ext := clampIcc hT.le (fun r => Regularity.pair (u r) w)
  let B_ext := clampIcc hT.le (fun r => ∑ j : Axis, Regularity.directionalPair (u r) w j)
  obtain ⟨hi, hz⟩ := hu.momentum _
    ⟨(hψ.comp contDiff_fst).smul (hw.contDiff.comp contDiff_snd),
      K, hK, hK_sub, fun t ht _ => by simp [hψ0 t ht]⟩
    (Regularity.test_solenoidal ψ hw hd)
  unfold timeSpace at hi hz
  rw [integral_prod _ hi] at hz
  have h_inner : ∀ y ∈ Ioo 0 T,
      (∫𝕋 z, momentumPair u (fun s q => ψ s • w q) (y, z)) = deriv ψ y * A_ext y + ψ y * B_ext y :=
    fun y hy => by
      have hy_icc := Ioo_subset_Icc_self hy
      rw [momentum_integral_smooth hψ hw y ((h1.1 y hy_icc).integrable le_rfl)
        (fun j => integrable_flux_of_memLp_two (h2.1 y hy_icc) j)]
      simp only [A_ext, B_ext, clampIcc_of_mem hT.le hy_icc]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_inner] at hz
  have hcs {g : ℝ → ℝ} (hg : ∀ y ∉ K, g y = 0) : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy => by_contra fun h => hy (hg y h)
  have hdψA_int : Integrable (fun y => deriv ψ y * A_ext y) volume :=
    ((hψ.continuous_deriv (by simp)).mul
      (continuous_clampIcc hT.le (continuousOn_pair h1 hw))).integrable_of_hasCompactSupport
      (hcs hdψ0).mul_right
  have hψB_int : Integrable (fun y => ψ y * B_ext y) volume :=
    (hψ.continuous.mul
      (continuous_clampIcc hT.le (continuousOn_directionalPair_sum h2 hw))).integrable_of_hasCompactSupport
      (hcs hψ0).mul_right
  rwa [integral_add hdψA_int.integrableOn hψB_int.integrableOn,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [hdψ0 y (fun hk => hy (hK_sub hk)), zero_mul]),
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [hψ0 y (fun hk => hy (hK_sub hk)), zero_mul])] at hz

private theorem solenoidal_pair_evolution_of_strongOn {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (h2 : Distribution.StrongOn dx (Icc 0 T) u 2)
    {w : Slice} (hw : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Regularity.pair (u t) w - Regularity.pair (u s) w =
      ∫ r in s..t, ∑ j : Axis, Regularity.directionalPair (u r) w j :=
  eq_intervalIntegral_Icc_of_Ioo hT
    (continuousOn_pair (strongOn_mono_exponent h2 (by norm_num)) hw)
    (continuousOn_directionalPair_sum h2 hw)
    (fun _ ha _ hb => integral_eq_sub_of_weak_deriv_Ioo hT
      (continuousOn_pair (strongOn_mono_exponent h2 (by norm_num)) hw)
      (continuousOn_directionalPair_sum h2 hw)
      (fun n _ hx_lo hx_hi => by
        obtain ⟨hψ_cd, hK_cp, hK_sub, hψ0, hdψ0⟩ := bumpKernel_support (T := T) n hx_lo hx_hi
        exact compact_time_momentum_zero hT hu h2 hw hd hψ_cd hK_cp hK_sub hψ0 hdψ0) ha hb)
    hs ht

private theorem hasDerivWithinAt_solenoidal_pair {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {w : Slice} (hws : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => Regularity.pair (u τ) w)
      (∑ j : Axis, Regularity.directionalPair (u r) w j) (Icc 0 T) r := by
  have h2 := strongOn_two_Icc hw
  let B : ℝ → ℝ := fun τ => ∑ j : Axis, Regularity.directionalPair (u τ) w j
  have hF_deriv := (hasDerivAt_intervalIntegral_clampIcc hT.le
    (continuousOn_directionalPair_sum h2 hws) 0 r hr).const_add (Regularity.pair (u 0) w)
  have hcongr : ∀ τ ∈ Icc 0 T, Regularity.pair (u τ) w =
      Regularity.pair (u 0) w + ∫ σ in (0 : ℝ)..τ, clampIcc hT.le B σ := fun τ hτ => by
    rw [intervalIntegral_clampIcc hT.le ⟨le_rfl, hT.le⟩ hτ]
    linarith [solenoidal_pair_evolution_of_strongOn hT hu h2 hws hd ⟨le_rfl, hT.le⟩ hτ]
  exact hF_deriv.hasDerivWithinAt.congr hcongr (hcongr r hr)

private theorem integral_coord_zero_Icc_of_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Axis) :
    (∫ x, u t x i ∂dx) = 0 := by
  let w : Slice := fun _ => EuclideanSpace.single i (1 : ℝ)
  have hws : Fourier.SmoothSlice w := fun _ => contDiff_const
  have hd : Fourier.divergenceX w = 0 := by ext x; simp [Fourier.divergenceX, partialX, w]
  have hdir (r : ℝ) (j : Axis) : Regularity.directionalPair (u r) w j = 0 := by
    have hp1 : Fourier.partialSlice j w = 0 := by ext x l; simp [Fourier.partialSlice_apply, partialX, w]
    have hp2 : Fourier.partialSlice j (0 : Slice) = 0 := by ext x l; simp [Fourier.partialSlice_apply, partialX]
    simp [Regularity.directionalPair, hp1, hp2, Regularity.pair]
  have hev := solenoidal_pair_evolution_of_strongOn hT hu (strongOn_two_Icc hw) hws hd ⟨le_rfl, hT.le⟩ ht
  simp only [hdir, Finset.sum_const_zero, intervalIntegral.integral_zero] at hev
  have hpair (r : ℝ) : Regularity.pair (u r) w = ∫ x, u r x i ∂dx :=
    integral_congr_ae (ae_of_all _ fun x => by simp [w, Regularity.inner_coords])
  have h0_int : (∫ x, u 0 x i ∂dx) = 0 := integral_eq_zero_of_ae (h0.mono fun x hx => by simp [hx])
  rw [hpair t, hpair 0, h0_int] at hev
  exact sub_eq_zero.mp hev

private theorem integral_zero_Icc_of_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, u t x ∂dx) = 0 := by
  ext i
  change (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (∫ x, u t x ∂dx) = 0
  rw [← (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm
    (((strongOn_one_Icc hw).1 t ht).integrable le_rfl)]
  exact integral_coord_zero_Icc_of_atRest hT hu hw h0 ht i

private theorem sliceCoeff_zero_Icc_of_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Fourier.sliceCoeff (u t) 0 = 0 := by
  funext i
  change mFourierCoeff (fun x => (u t x i : ℂ)) 0 = 0
  rw [Fourier.mFourierCoeff_zero_frequency, integral_coord_zero_Icc_of_atRest hT hu hw h0 ht i,
    Complex.ofReal_zero]

/-! ### 4. Truncated Inverse-Laplacian Multiplier and Truncated `Ḣ⁻¹` Energy Identity -/

/-- Finite frequency-cube inverse-Laplacian expansion against a real/imaginary mode basis `b`. -/
private def modeExpansion (n : ℕ) (v : Slice)
    (b : (ℂ →L[ℝ] ℝ) → (Axis → ℤ) → Axis → Slice) : Slice :=
  ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ •
    ∑ i : Axis, ((Fourier.sliceCoeff v k i).re • b Complex.reCLM k i +
      (Fourier.sliceCoeff v k i).im • b Complex.imCLM k i)

/-- Any `ℝ`-linear map on `SmoothSlice` distributes over finite sums of smooth vector fields. -/
private theorem smoothLinear_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {Φ : Slice → E}
    (hadd : ∀ {w₁ w₂}, Fourier.SmoothSlice w₁ → Fourier.SmoothSlice w₂ → Φ (w₁ + w₂) = Φ w₁ + Φ w₂)
    (hsmul : ∀ {w}, Fourier.SmoothSlice w → ∀ c : ℝ, Φ (c • w) = c • Φ w)
    {ι : Type*} (s : Finset ι) {w : ι → Slice} (hw : ∀ a ∈ s, Fourier.SmoothSlice (w a)) :
    Φ (∑ a ∈ s, w a) = ∑ a ∈ s, Φ (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hsmul (w := (0 : Slice)) (fun _ => contDiff_const) 0
  | @insert a s ha ih =>
    have hs : ∀ b ∈ s, Fourier.SmoothSlice (w b) := fun b hb => hw b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hadd (hw a (Finset.mem_insert_self a s)) (Fourier.smoothSlice_sum s hs), ih hs]

/-- Any `ℝ`-linear map on `SmoothSlice` commutes with `modeExpansion`. -/
private theorem smoothLinear_modeExpansion {E : Type*} [AddCommGroup E] [Module ℝ E] {Φ : Slice → E}
    (hadd : ∀ {w₁ w₂}, Fourier.SmoothSlice w₁ → Fourier.SmoothSlice w₂ → Φ (w₁ + w₂) = Φ w₁ + Φ w₂)
    (hsmul : ∀ {w}, Fourier.SmoothSlice w → ∀ c : ℝ, Φ (c • w) = c • Φ w)
    (n : ℕ) (v : Slice) {b : (ℂ →L[ℝ] ℝ) → (Axis → ℤ) → Axis → Slice}
    (hb : ∀ L k i, Fourier.SmoothSlice (b L k i)) :
    Φ (modeExpansion n v b) =
      ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ •
        ∑ i : Axis, ((Fourier.sliceCoeff v k i).re • Φ (b Complex.reCLM k i) +
          (Fourier.sliceCoeff v k i).im • Φ (b Complex.imCLM k i)) := by
  have hinner (k : Axis → ℤ) (i : Axis) :
      Fourier.SmoothSlice ((Fourier.sliceCoeff v k i).re • b Complex.reCLM k i +
        (Fourier.sliceCoeff v k i).im • b Complex.imCLM k i) :=
    ((hb _ k i).smul _).add ((hb _ k i).smul _)
  have hsum (k : Axis → ℤ) := Fourier.smoothSlice_sum Finset.univ fun i _ => hinner k i
  rw [modeExpansion, smoothLinear_sum hadd hsmul _ fun k _ => (hsum k).smul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsmul (hsum k), smoothLinear_sum hadd hsmul _ fun i _ => hinner k i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hadd ((hb _ k i).smul _) ((hb _ k i).smul _), hsmul (hb _ k i), hsmul (hb _ k i)]

private theorem partialSlice_add {w₁ w₂ : Slice}
    (hw₁ : Fourier.SmoothSlice w₁) (hw₂ : Fourier.SmoothSlice w₂) (j : Axis) :
    Fourier.partialSlice j (w₁ + w₂) = Fourier.partialSlice j w₁ + Fourier.partialSlice j w₂ := by
  ext x i
  have h := congrFun (Fourier.partialX_sub ((hw₁.add hw₂) i) (hw₂ i) j) x
  simpa only [Fourier.partialSlice_apply, Pi.add_apply, PiLp.add_apply, add_sub_cancel_right] using
    (eq_sub_iff_add_eq.mp h).symm

private theorem pair_add_right {f : Slice} (hf : Integrable f dx) {w₁ w₂ : Slice}
    (hw₁ : Fourier.SmoothSlice w₁) (hw₂ : Fourier.SmoothSlice w₂) :
    Regularity.pair f (w₁ + w₂) = Regularity.pair f w₁ + Regularity.pair f w₂ := by
  unfold Regularity.pair; simp_rw [Pi.add_apply, inner_add_right]
  exact integral_add (Regularity.integrable_pair hf hw₁) (Regularity.integrable_pair hf hw₂)

private theorem pair_smul_right (f : Slice) {w : Slice} (_ : Fourier.SmoothSlice w) (c : ℝ) :
    Regularity.pair f (c • w) = c • Regularity.pair f w := by
  unfold Regularity.pair; simp_rw [Pi.smul_apply, real_inner_smul_right]
  exact integral_const_mul c _

private theorem partialSlice_modeExpansion (j : Axis) (n : ℕ) (v : Slice)
    {b : (ℂ →L[ℝ] ℝ) → (Axis → ℤ) → Axis → Slice}
    (hb : ∀ L k i, Fourier.SmoothSlice (b L k i)) :
    Fourier.partialSlice j (modeExpansion n v b) =
      modeExpansion n v (fun L k i => Fourier.partialSlice j (b L k i)) :=
  smoothLinear_modeExpansion (fun h₁ h₂ => partialSlice_add h₁ h₂ j)
    (fun h c => Fourier.partialSlice_smul h c j) n v hb

private theorem pair_modeExpansion {f : Slice} (hf : Integrable f dx) (n : ℕ) (v : Slice)
    {b : (ℂ →L[ℝ] ℝ) → (Axis → ℤ) → Axis → Slice}
    (hb : ∀ L k i, Fourier.SmoothSlice (b L k i)) :
    Regularity.pair f (modeExpansion n v b) =
      ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ *
        ∑ i : Axis, ((Fourier.sliceCoeff v k i).re * Regularity.pair f (b Complex.reCLM k i) +
          (Fourier.sliceCoeff v k i).im * Regularity.pair f (b Complex.imCLM k i)) := by
  simpa only [smul_eq_mul] using
    smoothLinear_modeExpansion (pair_add_right hf) (pair_smul_right f) n v hb

/-- Real-valued Fourier mode test `x ↦ L(e_{-k}(x)) · e_i` for any `ℝ`-linear functional `L : ℂ → ℝ`. -/
private def modeTest (L : ℂ →L[ℝ] ℝ) (k : Axis → ℤ) (i : Axis) : Slice :=
  fun x => L (mFourier (-k) x) • EuclideanSpace.single i (1 : ℝ)

private def lerayMode (L : ℂ →L[ℝ] ℝ) (k : Axis → ℤ) (i : Axis) : Slice :=
  Fourier.leray (modeTest L k i)

private theorem smooth_modeTest (L : ℂ →L[ℝ] ℝ) (k : Axis → ℤ) (i : Axis) :
    Fourier.SmoothSlice (modeTest L k i) := fun _ =>
  (Fourier.smooth_mFourier (-k) L).mul contDiff_const

private theorem smooth_lerayMode (L : ℂ →L[ℝ] ℝ) (k : Axis → ℤ) (i : Axis) :
    Fourier.SmoothSlice (lerayMode L k i) :=
  Fourier.smooth_leray (smooth_modeTest L k i)

private theorem pair_modeTest (L : ℂ →L[ℝ] ℝ) {f : Slice} (hf : Integrable f dx)
    (k : Axis → ℤ) (i : Axis) :
    Regularity.pair f (modeTest L k i) = L (Fourier.sliceCoeff f k i) := by
  have hi : Integrable (fun x => f x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hf
  unfold Fourier.sliceCoeff
  rw [Fourier.mFourierCoeff_eq_integral_dx,
    ← L.integral_comp_comm (Fourier.integrable_mul_mFourier hi (-k))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hL : L ((f x i : ℂ) * mFourier (-k) x) = f x i * L (mFourier (-k) x) := by
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  simp [modeTest, Regularity.inner_coords, hL]

private theorem pair_leray_eq_pair {f η : Slice} (hf : Integrable f dx)
    (hm : (∫ x, f x ∂dx) = 0)
    (hd : ∀ ψ : Torus → ℝ, SmoothScalar ψ → (∫ x, ∑ i, f x i * partialX i ψ x ∂dx) = 0)
    (hη : Fourier.SmoothSlice η) :
    Regularity.pair f (Fourier.leray η) = Regularity.pair f η := by
  let b := Fourier.solvePoisson (Fourier.divergenceX η)
  have hb := Fourier.smooth_solvePoisson (Fourier.smooth_divergenceX hη)
  let c : Vec := ∫ y, η y ∂dx
  have hc_smooth : Fourier.SmoothSlice (fun _ => c) := fun _ => contDiff_const
  have hi_η := Regularity.integrable_pair hf hη
  have hi_c := Regularity.integrable_pair hf hc_smooth
  have hi_sub : Integrable (fun x => ⟪f x, η x⟫ - ⟪f x, c⟫) dx := hi_η.sub hi_c
  rw [Regularity.pair, Regularity.pair,
    show (fun x => ⟪f x, Fourier.leray η x⟫) =
      fun x => (⟪f x, η x⟫ - ⟪f x, c⟫) - ⟪f x, Fourier.gradientX b x⟫ from
        funext fun x => by simp only [Fourier.leray, b, c, inner_sub_right],
    integral_sub hi_sub (Regularity.integrable_pair hf (Fourier.smooth_gradientX hb)),
    integral_sub hi_η hi_c,
    show (∫𝕋 x, ⟪f x, c⟫) = 0 by simp_rw [real_inner_comm c]; rw [integral_inner hf, hm, inner_zero_right],
    show (∫𝕋 x, ⟪f x, Fourier.gradientX b x⟫) = 0 by simp_rw [Regularity.inner_coords]; exact hd b hb,
    sub_zero, sub_zero]

/-- Solenoidal pairing against Leray-projected basis modes recovers each real/imaginary Fourier component. -/
private theorem pair_lerayMode_eq {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (L : ℂ →L[ℝ] ℝ) (k : Axis → ℤ) (i : Axis) :
    Regularity.pair (u τ) (lerayMode L k i) = L (Fourier.sliceCoeff (u τ) k i) := by
  have hτ_int : Integrable (u τ) dx := ((strongOn_one_Icc hw).1 τ hτ).integrable le_rfl
  rw [lerayMode, pair_leray_eq_pair hτ_int (integral_zero_Icc_of_atRest hT hu hw h0 hτ)
    (fun ψ hψ => solenoidal_slice_Icc hT hu hw hτ hψ) (smooth_modeTest L k i),
    pair_modeTest L hτ_int]

private theorem invLapCube_basis_expansion (n : ℕ) (v : Slice) :
    invLapCube n v = modeExpansion n v modeTest := by
  ext x l
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj l
  change Fourier.scalarMultiplier (invLapSymbol n) (fun y => v y l) x = L (modeExpansion n v modeTest x)
  rw [modeExpansion, Finset.sum_apply, map_sum]
  have hsum_c : (Fourier.scalarMultiplier (invLapSymbol n) (fun y => v y l) x : ℂ) =
      ∑ k ∈ Fourier.frequencyCube n,
        invLapSymbol n k * mFourierCoeff (fun y => (v y l : ℂ)) k * mFourier k x :=
    ((invLap_finite n).apply_real (fun y => v y l)).kernel_sum
      (s := Fourier.frequencyCube n) (fun k hk => by simp [invLapSymbol, hk]) x
  have hre := congrArg Complex.re hsum_c
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Pi.smul_apply, Finset.sum_apply, map_smul, map_sum,
    Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · have h_lhs : (invLapSymbol n k * mFourierCoeff (fun y => (v y l : ℂ)) k * mFourier k x).re =
        ((Fourier.frequencySquare k : ℂ)⁻¹ * Fourier.sliceCoeff v k l * mFourier k x).re := by
      rw [invLapSymbol, ite_eq_left hk]; rfl
    rw [h_lhs, ← Complex.ofReal_inv, mul_assoc, Complex.re_ofReal_mul]
    congr 1
    simp only [L, modeTest, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul,
      UnitAddTorus.mFourier_neg, Complex.mul_re, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.conj_re, Complex.conj_im]
    simp
    ring
  · intro i _ hil
    simp [L, modeTest, hil.symm]

private theorem laplacian_invLapCube_eq_neg_project (n : ℕ) {v : Slice}
    (hv0 : Fourier.sliceCoeff v 0 = 0) :
    (∑ j : Axis, Fourier.partialSlice j (Fourier.partialSlice j (invLapCube n v))) =
      -Regularity.project n v := by
  simp_rw [partialSlice_partialSlice_invLapCube_eq]
  have hfin (j : Axis) := truncSymbol_finite (hessInvLapSymbol_conj j j) n
  rw [← Fourier.vectorMultiplier_sum Finset.univ (fun j _ => hfin j) v]
  have hL := Fourier.FiniteSymbol.sum Finset.univ (fun j _ => hfin j)
  refine Fourier.smoothSlice_ext_of_coeff (hL.smooth_vector v)
    (fun i => (Regularity.smooth_project n v i).neg) fun k => ?_
  have hneg_coeff : Fourier.sliceCoeff (-Regularity.project n v) k =
      -Fourier.sliceCoeff (Regularity.project n v) k := funext fun i => by
    simp only [Fourier.sliceCoeff, Pi.neg_apply, PiLp.neg_apply, Complex.ofReal_neg,
      Fourier.mFourierCoeff_eq_integral_dx, neg_mul, integral_neg]
  rw [hL.coeff_vector, hneg_coeff, Regularity.project, (Regularity.cube_finite n).coeff_vector]
  by_cases hk0 : k = 0
  · simp [hk0, hv0]
  rw [← neg_smul]; congr 1
  by_cases hk : k ∈ Fourier.frequencyCube n
  · have hne : (Fourier.frequencySquare k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Fourier.frequencySquare_pos hk0).ne'
    have hsq : (∑ j : Axis, (2 * (π : ℂ) * Complex.I * k j) * (2 * (π : ℂ) * Complex.I * k j)) =
        -(Fourier.frequencySquare k : ℂ) := by
      rw [Fourier.frequencySquare, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; rw [← sq, mul_pow, mul_pow, Complex.I_sq]; ring
    simp only [truncSymbol, Regularity.cubeSymbol, hk, ite_true, hessInvLapSymbol, ← Finset.sum_mul,
      hsq, neg_mul, mul_inv_cancel₀ hne]
  · simp [truncSymbol, Regularity.cubeSymbol, hk]

/-- Finite-mode differentiation of `τ ↦ (1 / 2) * modeEnergy (u τ) k` on `[0, T]`. -/
private theorem hasDerivWithinAt_half_modeEnergy {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) (k : Axis → ℤ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => (1 / 2 : ℝ) * Fourier.modeEnergy (u τ) k)
      (∑ j : Axis, ∑ i : Axis,
        ((Fourier.sliceCoeff (u r) k i).re *
            Regularity.directionalPair (u r) (lerayMode Complex.reCLM k i) j +
          (Fourier.sliceCoeff (u r) k i).im *
            Regularity.directionalPair (u r) (lerayMode Complex.imCLM k i) j))
      (Icc 0 T) r := by
  have hd (L : ℂ →L[ℝ] ℝ) (i : Axis) :
      HasDerivWithinAt (fun τ => (1 / 2 : ℝ) * Regularity.pair (u τ) (lerayMode L k i) ^ 2)
        (L (Fourier.sliceCoeff (u r) k i) *
          ∑ j : Axis, Regularity.directionalPair (u r) (lerayMode L k i) j) (Icc 0 T) r := by
    have h := ((hasDerivWithinAt_solenoidal_pair (w := lerayMode L k i) hT hu hw
      (smooth_lerayMode L k i) (Fourier.divergenceX_leray (smooth_modeTest L k i)) hr).pow 2).const_mul (1 / 2 : ℝ)
    rw [pair_lerayMode_eq hT hu hw h0 hr L k i] at h
    convert h using 1; push_cast; ring
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (hd Complex.reCLM i).add (hd Complex.imCLM i)
  have hcongr : ∀ τ ∈ Icc 0 T, (1 / 2 : ℝ) * Fourier.modeEnergy (u τ) k =
      ∑ i : Axis, ((1 / 2 : ℝ) * Regularity.pair (u τ) (lerayMode Complex.reCLM k i) ^ 2 +
        (1 / 2 : ℝ) * Regularity.pair (u τ) (lerayMode Complex.imCLM k i) ^ 2) := fun τ hτ => by
    rw [Fourier.modeEnergy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pair_lerayMode_eq hT hu hw h0 hτ Complex.reCLM k i,
      pair_lerayMode_eq hT hu hw h0 hτ Complex.imCLM k i, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]; ring
  refine (hsum.congr hcongr (hcongr r hr)).congr_deriv ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

/-- Expansion of the solenoidal cube-truncated inverse Laplacian in Leray-projected modes. -/
private theorem invLapCube_leray_expansion {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    invLapCube n (u r) = modeExpansion n (u r) lerayMode := by
  have hGn_div : Fourier.divergenceX (invLapCube n (u r)) = 0 :=
    Regularity.solenoidal_multiplier (invLap_finite n) (((strongOn_one_Icc hw).1 r hr).integrable le_rfl)
      fun b hb => by
        unfold Regularity.pair; simp_rw [Regularity.inner_coords]
        exact solenoidal_slice_Icc hT hu hw hr hb
  have hGn_leray : Fourier.leray (invLapCube n (u r)) = invLapCube n (u r) :=
    Fourier.leray_eq_self ((invLap_finite n).integral_vector_zero
      (by simp [invLapSymbol, Fourier.frequencySquare_zero]) (u r)) hGn_div
  rw [← hGn_leray, invLapCube_basis_expansion n (u r)]
  exact smoothLinear_modeExpansion Fourier.leray_add Fourier.leray_smul n (u r) smooth_modeTest

/-- Viscous dissipation pairing against `Δ((-Δ)⁻¹ P_{≤ n} v)` recovers `-‖P_{≤ n} v‖_{L²}²`. -/
private theorem viscous_pair_invLapCube (n : ℕ) {v : Slice}
    (hv_int : Integrable v dx) (hv0 : Fourier.sliceCoeff v 0 = 0) :
    (∑ j : Axis, Regularity.pair v
      (Fourier.partialSlice j (Fourier.partialSlice j (invLapCube n v)))) =
      -‖Regularity.project n v‖_{L[2]} ^ 2 := by
  rw [← smoothLinear_sum (pair_add_right hv_int) (pair_smul_right v) Finset.univ
      (fun j _ => Fourier.smooth_partialSlice (Fourier.smooth_partialSlice (smooth_invLapCube n v) j) j),
    laplacian_invLapCube_eq_neg_project n hv0, ← neg_one_smul ℝ (Regularity.project n v),
    pair_smul_right v (Regularity.smooth_project n v) (-1), smul_eq_mul, neg_one_mul]
  unfold Regularity.pair
  rw [Regularity.mass_inner n hv_int, Regularity.project_L2,
    Real.sq_sqrt (Regularity.squareMass_nonneg n v)]

/-- Expansion of `directionalPair f (modeExpansion n v b) j` along a smooth mode basis `b`. -/
private theorem directionalPair_modeExpansion {f : Slice} (hf : Integrable f dx) (j : Axis)
    (hflux : Integrable (Regularity.flux f j) dx) (n : ℕ) (v : Slice)
    {b : (ℂ →L[ℝ] ℝ) → (Axis → ℤ) → Axis → Slice}
    (hb : ∀ L k i, Fourier.SmoothSlice (b L k i)) :
    Regularity.directionalPair f (modeExpansion n v b) j =
      ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ *
        ∑ i : Axis, ((Fourier.sliceCoeff v k i).re *
            Regularity.directionalPair f (b Complex.reCLM k i) j +
          (Fourier.sliceCoeff v k i).im *
            Regularity.directionalPair f (b Complex.imCLM k i) j) := by
  have hdj (L : ℂ →L[ℝ] ℝ) (k : Axis → ℤ) (i : Axis) := Fourier.smooth_partialSlice (hb L k i) j
  rw [Regularity.directionalPair, partialSlice_modeExpansion j n v hb,
    partialSlice_modeExpansion j n v hdj,
    pair_modeExpansion hf n v (fun L k i => Fourier.smooth_partialSlice (hdj L k i) j),
    pair_modeExpansion hflux n v hdj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  unfold Regularity.directionalPair; ring

private theorem hasDerivWithinAt_negativeCubeEnergy {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun τ => (1 / 2 : ℝ) * negativeCubeSq n (u τ))
      (-‖Regularity.project n (u r)‖_{L[2]} ^ 2 +
        ∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux (u r) j x,
          Fourier.partialSlice j (invLapCube n (u r)) x⟫)
      (Icc 0 T) r := by
  have hd_sum := HasDerivWithinAt.fun_sum (u := Fourier.frequencyCube n) fun k _ =>
    (hasDerivWithinAt_half_modeEnergy hT hu hw h0 k hr).const_mul (Fourier.frequencySquare k)⁻¹
  rw [show (fun τ => (1 / 2 : ℝ) * negativeCubeSq n (u τ)) =
      fun τ => ∑ k ∈ Fourier.frequencyCube n,
        (Fourier.frequencySquare k)⁻¹ * ((1 / 2 : ℝ) * Fourier.modeEnergy (u τ) k) from
    funext fun τ => by
      rw [negativeCubeSq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  refine hd_sum.congr_deriv ?_
  have hur_int : Integrable (u r) dx := ((strongOn_one_Icc hw).1 r hr).integrable le_rfl
  have hj_eq (j : Axis) := directionalPair_modeExpansion hur_int j
    (integrable_flux_of_memLp_two ((strongOn_two_Icc hw).1 r hr) j) n (u r) smooth_lerayMode
  simp_rw [← invLapCube_leray_expansion hT hu hw n hr] at hj_eq
  calc
    ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ *
        ∑ j : Axis, ∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re *
            Regularity.directionalPair (u r) (lerayMode Complex.reCLM k i) j +
          (Fourier.sliceCoeff (u r) k i).im *
            Regularity.directionalPair (u r) (lerayMode Complex.imCLM k i) j)
      = ∑ j : Axis, Regularity.directionalPair (u r) (invLapCube n (u r)) j := by
          simp_rw [hj_eq, Finset.mul_sum]; rw [Finset.sum_comm]
    _ = -‖Regularity.project n (u r)‖_{L[2]} ^ 2 +
          ∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux (u r) j x,
            Fourier.partialSlice j (invLapCube n (u r)) x⟫ := by
          unfold Regularity.directionalPair
          rw [Finset.sum_add_distrib,
            viscous_pair_invLapCube n hur_int (sliceCoeff_zero_Icc_of_atRest hT hu hw h0 hr)]
          rfl

/-- Time continuity of each individual Fourier mode energy on `[0, T]`. -/
private theorem continuousOn_modeEnergy {T : ℝ} {u : Velocity}
    (h1 : Distribution.StrongOn dx (Icc 0 T) u 1) (k : Axis → ℤ) :
    ContinuousOn (fun r => Fourier.modeEnergy (u r) k) (Icc 0 T) := by
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    ((continuousOn_pair h1 (smooth_modeTest Complex.reCLM k i)).pow 2).add
      ((continuousOn_pair h1 (smooth_modeTest Complex.imCLM k i)).pow 2)).congr fun r hr => ?_
  have hr_int := (h1.1 r hr).integrable le_rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Pi.add_apply, Pi.pow_apply]
  rw [pair_modeTest Complex.reCLM hr_int, pair_modeTest Complex.imCLM hr_int,
    Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- Time continuity of the finite-cube convective pairing sum on `[0, T]`. -/
private theorem continuousOn_flux_invLapCube_term {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) (n : ℕ) :
    ContinuousOn (fun r => ∑ j : Axis, ∫𝕋 x,
      ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫) (Icc 0 T) := by
  have h1 := strongOn_one_Icc hw
  have h2 := strongOn_two_Icc hw
  refine continuousOn_finsetSum Finset.univ fun j _ => ?_
  refine (continuousOn_finsetSum (Fourier.frequencyCube n) fun k _ =>
    (continuousOn_const (c := (Fourier.frequencySquare k)⁻¹)).mul
    (continuousOn_finsetSum Finset.univ fun i _ =>
      ((continuousOn_pair h1 (smooth_modeTest Complex.reCLM k i)).mul
        (continuousOn_flux_pair h2 (Fourier.smooth_partialSlice (smooth_modeTest Complex.reCLM k i) j) j)).add
      ((continuousOn_pair h1 (smooth_modeTest Complex.imCLM k i)).mul
        (continuousOn_flux_pair h2 (Fourier.smooth_partialSlice (smooth_modeTest Complex.imCLM k i) j) j)))).congr
    fun r hr => ?_
  have hr_int := (h1.1 r hr).integrable le_rfl
  change Regularity.pair (Regularity.flux (u r) j) (Fourier.partialSlice j (invLapCube n (u r))) = _
  rw [invLapCube_basis_expansion n (u r), partialSlice_modeExpansion j n (u r) smooth_modeTest]
  simpa only [Pi.mul_apply, Pi.add_apply, ← Complex.reCLM_apply, ← Complex.imCLM_apply,
    ← pair_modeTest Complex.reCLM hr_int, ← pair_modeTest Complex.imCLM hr_int] using
    pair_modeExpansion (integrable_flux_of_memLp_two (h2.1 r hr) j) n (u r)
      (fun L k i => Fourier.smooth_partialSlice (smooth_modeTest L k i) j)

theorem truncated_negative_energy_identity {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) (n : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * negativeCubeSq n (u t) +
      (∫ r in s..t, ‖Regularity.project n (u r)‖_{L[2]} ^ 2) =
    (1 / 2 : ℝ) * negativeCubeSq n (u s) +
      ∫ r in s..t, ∑ j : Axis, ∫𝕋 x,
        ⟪Regularity.flux (u r) j x,
          Fourier.partialSlice j (invLapCube n (u r)) x⟫ := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have h1 := strongOn_one_Icc hw
  let E : ℝ → ℝ := fun r => (1 / 2 : ℝ) * negativeCubeSq n (u r)
  let D₁ : ℝ → ℝ := fun r => ‖Regularity.project n (u r)‖_{L[2]} ^ 2
  let D₂ : ℝ → ℝ := fun r => ∑ j : Axis, ∫𝕋 x,
    ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫
  have hsub : uIcc s t ⊆ Icc 0 T :=
    uIcc_subset_Icc ⟨hs0, hlt.le.trans htT⟩ ⟨hs0.trans hlt.le, htT⟩
  have hD₁_int : IntervalIntegrable D₁ volume s t :=
    (((continuousOn_finsetSum (Fourier.frequencyCube n) fun k _ => continuousOn_modeEnergy h1 k).congr
      fun r _ => by
        change ‖Regularity.project n (u r)‖_{L[2]} ^ 2 = _
        rw [Regularity.project_L2, Real.sq_sqrt (Regularity.squareMass_nonneg n (u r))]; rfl).mono hsub).intervalIntegrable
  have hD₂_int : IntervalIntegrable D₂ volume s t :=
    ((continuousOn_flux_invLapCube_term hw n).mono hsub).intervalIntegrable
  have hftc : (∫ r in s..t, ((-D₁) r + D₂ r)) = E t - E s := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
        continuousOn_const.mul (continuousOn_modeEnergy h1 k))).mono hsub)
      (fun r hr => ?_) (hD₁_int.neg.add hD₂_int)
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hr
    exact ((hasDerivWithinAt_negativeCubeEnergy hT hu hw h0 n ⟨hs0.trans hr.1.le, hr.2.le.trans htT⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hs0 hr.1) (lt_of_lt_of_le hr.2 htT))).hasDerivWithinAt
  rw [intervalIntegral.integral_add hD₁_int.neg hD₂_int] at hftc
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hftc
  dsimp only [E, D₁, D₂] at hftc
  linarith

end

end CriticalNS
