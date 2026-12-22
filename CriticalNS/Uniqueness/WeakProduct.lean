module

public import CriticalNS.Uniqueness.WeakSize
public import CriticalNS.Uniqueness.SobolevTorus
public import CriticalNS.Uniqueness.RegularityFlux
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! 弱 L³ 与 H¹ 的端点乘积估计 (4.29) 及对流通量配对界。对光滑向量族的平方和作光滑二进水平分解，导数支集两两不交，再经统一低通逼近与 Fatou 引理推广到一般 H¹ 族。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real RealInnerProductSpace

/-- 弱 L³ 向量场在任意子集上的平方积分估计，对应论文 3 ‖f‖_{3,∞}² |A|^{1/3}。 -/
theorem setIntegral_norm_sq_le {f : Slice} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C) (A : Set Torus) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) A dx ∧
      (∫ x in A, ‖f x‖ ^ 2 ∂dx) ≤ 3 * C ^ (2 / 3 : ℝ) * (dx.real A) ^ (1 / 3 : ℝ) := by
  let μ : Measure Torus := dx.restrict A
  have hfin : FiniteLevels μ f := fun _ _ => measure_ne_top _ _
  have hC : 0 ≤ C := cube_nonneg (torus_cubic.mpr hc)
  have ha : ∀ r : ℝ, 0 < r → r ^ (0 : ℝ) * μ.real {x | r < ‖f x‖} ≤ dx.real A := by
    intro r _
    rw [Real.rpow_zero, one_mul]
    have hle : μ {x | r < ‖f x‖} ≤ dx A :=
      (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ A)
    exact ENNReal.toReal_mono (measure_ne_top dx A) hle
  have hb : ∀ r : ℝ, 0 < r → r ^ (3 : ℝ) * μ.real {x | r < ‖f x‖} ≤ C := by
    intro r hr
    have hle : μ.real {x | r < ‖f x‖} ≤ superlevel f r :=
      ENNReal.toReal_mono (measure_ne_top dx _) (Measure.restrict_apply_le A _)
    rw [Real.rpow_ofNat]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (hc r hr)
  obtain ⟨hm, hbound⟩ := weak_power hfin hf.restrict zero_lt_two zero_lt_two (by norm_num)
    measureReal_nonneg hC ha hb
  have hint : IntegrableOn (fun x => ‖f x‖ ^ 2) A dx := by
    simpa only [Real.rpow_ofNat, IntegrableOn, μ] using integral_norm_power zero_lt_two hm
  have heq : (eLpNorm f (ENNReal.ofReal 2) μ).toReal ^ (2 : ℝ) = ∫ x in A, ‖f x‖ ^ 2 ∂dx := by
    simpa only [Real.rpow_ofNat, μ] using lp_rpow_eq_integral zero_lt_two hm
  refine ⟨hint, ?_⟩
  rw [heq] at hbound
  refine hbound.trans_eq ?_
  norm_num
  ring

private def unitVec0 : Vec := PiLp.single 2 (0 : Axis) (1 : ℝ)

private theorem norm_unitVec0 : ‖unitVec0‖ = 1 := by
  simp [unitVec0]

private def liftScalar (w : Torus → ℝ) : Slice := fun x => w x • unitVec0

private theorem norm_liftScalar (w : Torus → ℝ) (x : Torus) : ‖liftScalar w x‖ = ‖w x‖ := by
  rw [liftScalar, norm_smul, norm_unitVec0, mul_one]

private theorem aestronglyMeasurable_liftScalar_iff {w : Torus → ℝ} :
    AEStronglyMeasurable (liftScalar w) dx ↔ AEStronglyMeasurable w dx := by
  constructor
  · intro h
    have hp := (EuclideanSpace.proj (0 : Axis) : Vec →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable h
    refine hp.congr (ae_of_all _ fun x => ?_)
    simp [liftScalar, unitVec0]
  · intro h
    exact h.smul_const unitVec0

private theorem eLpNorm_liftScalar (w : Torus → ℝ) (p : ℝ≥0∞) :
    eLpNorm (liftScalar w) p dx = eLpNorm w p dx := by
  have henorm (x : Torus) : ‖liftScalar w x‖ₑ = ‖w x‖ₑ := by
    simp only [eNorm_eq_nnNorm, ← norm_toNNReal, norm_liftScalar]
  unfold eLpNorm eLpNormEssSup eLpNorm'
  simp_rw [henorm]
  by_cases hw : AEStronglyMeasurable w dx
  · simp [hw, aestronglyMeasurable_liftScalar_iff.mpr hw]
  · have hl : ¬ AEStronglyMeasurable (liftScalar w) dx :=
      fun h => hw (aestronglyMeasurable_liftScalar_iff.mp h)
    simp [hw, hl]

private theorem memLp_liftScalar {w : Torus → ℝ} {p : ℝ≥0∞} (hw : MemLp w p dx) :
    MemLp (liftScalar w) p dx := by
  simpa only [MemLp, eLpNorm_liftScalar] using hw

private theorem smoothSlice_liftScalar {w : Torus → ℝ} (hw : SmoothScalar w) :
    Fourier.SmoothSlice (liftScalar w) := by
  intro i
  change SmoothScalar (fun x => w x * unitVec0 i)
  exact hw.mul contDiff_const

private theorem partialSlice_liftScalar {w : Torus → ℝ} (hw : SmoothScalar w) (l : Axis) :
    Fourier.partialSlice l (liftScalar w) = liftScalar (partialX l w) := by
  ext x i
  rw [Fourier.partialSlice_apply]
  simp only [liftScalar, PiLp.smul_apply, smul_eq_mul, mul_comm _ (unitVec0 i)]
  exact congrFun (Fourier.partialX_const_mul hw (unitVec0 i) l) x

/-- 标量周期函数的弱偏导定义。 -/
abbrev ScalarWeakPartial (j : Axis) (w dw : Torus → ℝ) : Prop :=
  ∀ ψ : Torus → ℝ, SmoothScalar ψ →
    (∫ x, dw x * ψ x ∂dx) = -(∫ x, w x * partialX j ψ x ∂dx)

private theorem weakPartial_liftScalar {j : Axis} {w dw : Torus → ℝ}
    (h : ScalarWeakPartial j w dw) :
    WeakPartial j (liftScalar w) (liftScalar dw) := by
  intro i ψ hψ
  simp only [liftScalar, PiLp.smul_apply, smul_eq_mul]
  calc
    (∫ x, dw x * unitVec0 i * ψ x ∂dx)
      = unitVec0 i * ∫ x, dw x * ψ x ∂dx := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
    _ = -(unitVec0 i * ∫ x, w x * partialX j ψ x ∂dx) := by
        rw [h ψ hψ, mul_neg]
    _ = -(∫ x, w x * unitVec0 i * partialX j ψ x ∂dx) := by
        congr 1
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem scalar_two_to_six_sq {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (eLpNorm ψ 6 dx).toReal ^ 2 ≤
      13 * ((eLpNorm ψ 2 dx).toReal ^ 2 +
        ∑ l : Axis, (eLpNorm (partialX l ψ) 2 dx).toReal ^ 2) := by
  have hu : Fourier.SmoothSlice (liftScalar ψ) := smoothSlice_liftScalar hψ
  have hmem : MemLp (liftScalar ψ) 2 dx := memLp_liftScalar (hψ.memLp 2)
  have hdmem : ∀ l : Axis, MemLp (Fourier.partialSlice l (liftScalar ψ)) 2 dx := by
    intro l
    rw [partialSlice_liftScalar hψ l]
    exact memLp_liftScalar ((hψ.partialX l).memLp 2)
  have hsob := Sobolev.two_to_six hmem hdmem (Fourier.weakPartial_partialSlice hu)
  simp_rw [partialSlice_liftScalar hψ, eLpNorm_liftScalar] at hsob
  have hfin2 : eLpNorm ψ 2 dx ≠ ∞ := (hψ.memLp 2).eLpNorm_ne_top
  have hfind (l : Axis) : eLpNorm (partialX l ψ) 2 dx ≠ ∞ :=
    ((hψ.partialX l).memLp 2).eLpNorm_ne_top
  have hsum_ne : (∑ l : Axis, eLpNorm (partialX l ψ) 2 dx) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun l _ => hfind l
  have hrhs_ne : eLpNorm ψ 2 dx + 2 * ∑ l : Axis, eLpNorm (partialX l ψ) 2 dx ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfin2, ENNReal.mul_ne_top (by norm_num) hsum_ne⟩
  have hreal := ENNReal.toReal_mono hrhs_ne hsob
  rw [ENNReal.toReal_add hfin2 (ENNReal.mul_ne_top (by norm_num) hsum_ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun l _ => hfind l)] at hreal
  have hsq : (eLpNorm ψ 6 dx).toReal ^ 2 ≤
      ((eLpNorm ψ 2 dx).toReal + 2 * ∑ l : Axis, (eLpNorm (partialX l ψ) 2 dx).toReal) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  refine hsq.trans ?_
  simp only [Fin.sum_univ_three]
  let a := (eLpNorm ψ 2 dx).toReal
  let b0 := (eLpNorm (partialX 0 ψ) 2 dx).toReal
  let b1 := (eLpNorm (partialX 1 ψ) 2 dx).toReal
  let b2 := (eLpNorm (partialX 2 ψ) 2 dx).toReal
  change (a + 2 * (b0 + b1 + b2)) ^ 2 ≤ 13 * (a ^ 2 + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2))
  nlinarith [sq_nonneg (2 * a - b0), sq_nonneg (2 * a - b1), sq_nonneg (2 * a - b2),
    sq_nonneg (b0 - b1), sq_nonneg (b0 - b2), sq_nonneg (b1 - b2)]

/-- 光滑过渡函数导数的全局上界常数。 -/
def transitionSlope : ℝ :=
  max (sSup ((fun t : ℝ => |deriv Real.smoothTransition t|) '' Icc 0 1)) 1

theorem one_le_transitionSlope : 1 ≤ transitionSlope := le_max_right _ _

private theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := (1 : ℕ))).continuous_deriv le_rfl

private theorem deriv_smoothTransition_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hneg : ∀ s : ℝ, s < 0 → deriv Real.smoothTransition s = 0 := by
    intro s hs
    have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      (isOpen_Iio.eventually_mem hs).mono fun u hu =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
    rw [hev.deriv_eq, deriv_const]
  have hseq : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  have hlim := (continuous_deriv_smoothTransition.tendsto t).comp hseq
  have hzero : ∀ n : ℕ, deriv Real.smoothTransition (t - 1 / ((n : ℝ) + 1)) = 0 := by
    intro n
    apply hneg
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (.of_forall fun n => (hzero n).symm))

private theorem deriv_smoothTransition_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hgt : ∀ s : ℝ, 1 < s → deriv Real.smoothTransition s = 0 := by
    intro s hs
    have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      (isOpen_Ioi.eventually_mem hs).mono fun u hu =>
        Real.smoothTransition.one_of_one_le (le_of_lt hu)
    rw [hev.deriv_eq, deriv_const]
  have hseq : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have hlim := (continuous_deriv_smoothTransition.tendsto t).comp hseq
  have hzero : ∀ n : ℕ, deriv Real.smoothTransition (t + 1 / ((n : ℝ) + 1)) = 0 := by
    intro n
    apply hgt
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (.of_forall fun n => (hzero n).symm))

private theorem abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ transitionSlope := by
  by_cases h0 : t ≤ 0
  · rw [deriv_smoothTransition_zero_of_nonpos h0, abs_zero]
    exact zero_le_one.trans one_le_transitionSlope
  by_cases h1 : 1 ≤ t
  · rw [deriv_smoothTransition_zero_of_one_le h1, abs_zero]
    exact zero_le_one.trans one_le_transitionSlope
  push Not at h0 h1
  have hbdd : BddAbove ((fun s : ℝ => |deriv Real.smoothTransition s|) '' Icc 0 1) :=
    (isCompact_Icc.image continuous_deriv_smoothTransition.abs).bddAbove
  exact (le_csSup hbdd ⟨t, ⟨h0.le, h1.le⟩, rfl⟩).trans (le_max_left _ _)

/-- 端点乘积不等式 (4.29) 的普适常数。 -/
def productConst : ℝ := 40 * transitionSlope

theorem productConst_pos : 0 < productConst := by
  have := one_le_transitionSlope
  unfold productConst
  positivity

private def familySq {ι : Type*} [Fintype ι] (G : ι → Slice) (x : Torus) : ℝ :=
  ∑ a : ι, ‖G a x‖ ^ 2

private theorem familySq_nonneg {ι : Type*} [Fintype ι] (G : ι → Slice) (x : Torus) :
    0 ≤ familySq G x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_sq_vec (v : Vec) : ‖v‖ ^ 2 = ∑ i : Axis, v i * v i := by
  rw [← real_inner_self_eq_norm_sq, Regularity.inner_coords]

private theorem familySq_coords {ι : Type*} [Fintype ι] (G : ι → Slice) (x : Torus) :
    familySq G x = ∑ a : ι, ∑ i : Axis, G a x i * G a x i := by
  unfold familySq
  exact Finset.sum_congr rfl fun a _ => norm_sq_vec (G a x)

private theorem smooth_familySq {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) : SmoothScalar (familySq G) := by
  unfold SmoothScalar
  simp_rw [familySq_coords]
  exact ContDiff.sum fun a _ => ContDiff.sum fun i _ => (hG a i).mul (hG a i)

private theorem partialX_familySq {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) (l : Axis) (x : Torus) :
    partialX l (familySq G) x =
      2 * ∑ a : ι, ⟪G a x, Fourier.partialSlice l (G a) x⟫ := by
  have h1 : familySq G = fun y => ∑ a : ι, ∑ i : Axis, G a y i * G a y i :=
    funext (familySq_coords G)
  rw [h1]
  have hinner (a : ι) : SmoothScalar (fun y => ∑ i : Axis, G a y i * G a y i) :=
    ContDiff.sum fun i _ => (hG a i).mul (hG a i)
  rw [congrFun (Fourier.partialX_sum Finset.univ (fun a _ => hinner a) l) x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [congrFun (Fourier.partialX_sum Finset.univ
    (g := fun i y => G a y i * G a y i)
    (fun i _ => (hG a i).mul (hG a i)) l) x, Regularity.inner_coords, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fourier.partialX_mul (hG a i) (hG a i) l x, Fourier.partialSlice_apply]
  ring

private theorem sq_partialX_familySq_le {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) (l : Axis) (x : Torus) :
    (partialX l (familySq G) x) ^ 2 ≤
      4 * familySq G x * familySq (fun a => Fourier.partialSlice l (G a)) x := by
  rw [partialX_familySq hG l x, mul_pow]
  have hsum : |∑ a : ι, ⟪G a x, Fourier.partialSlice l (G a) x⟫| ≤
      ∑ a : ι, ‖G a x‖ * ‖Fourier.partialSlice l (G a) x‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => abs_real_inner_le_norm _ _)
  have hsq : (∑ a : ι, ⟪G a x, Fourier.partialSlice l (G a) x⟫) ^ 2 ≤
      (∑ a : ι, ‖G a x‖ * ‖Fourier.partialSlice l (G a) x‖) ^ 2 := by
    rw [← sq_abs (∑ a : ι, _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun a => ‖G a x‖) (fun a => ‖Fourier.partialSlice l (G a) x‖)
  calc
    (2 : ℝ) ^ 2 * (∑ a : ι, ⟪G a x, Fourier.partialSlice l (G a) x⟫) ^ 2
      ≤ 4 * ((∑ a : ι, ‖G a x‖ ^ 2) * ∑ a : ι, ‖Fourier.partialSlice l (G a) x‖ ^ 2) := by
        have := hsq.trans hcs
        nlinarith
    _ = 4 * familySq G x * familySq (fun a => Fourier.partialSlice l (G a)) x := by
        unfold familySq
        ring

private def dyadicArg (s : ℝ) (k : ℤ) : ℝ :=
  (s - (4 : ℝ) ^ (k - 1)) / (3 * (4 : ℝ) ^ (k - 1))

private def dyadicLevel {ι : Type*} [Fintype ι] (G : ι → Slice) (k : ℤ) (x : Torus) : ℝ :=
  (2 : ℝ) ^ (k - 1) * Real.smoothTransition (dyadicArg (familySq G x) k)

private theorem two_zpow_sq (m : ℤ) : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
  rw [sq, ← mul_zpow]
  norm_num

private theorem four_zpow_succ (m : ℤ) : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by
  rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0), mul_comm]

private theorem four_zpow_pred_mul (k : ℤ) : 4 * (4 : ℝ) ^ (k - 1) = (4 : ℝ) ^ k := by
  have := four_zpow_succ (k - 1)
  rw [sub_add_cancel] at this
  exact this.symm

private theorem smooth_dyadicLevel {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) (k : ℤ) :
    SmoothScalar (dyadicLevel G k) := by
  unfold SmoothScalar dyadicLevel dyadicArg
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((smooth_familySq hG).sub contDiff_const).div_const _))

private theorem dyadicLevel_nonneg {ι : Type*} [Fintype ι] (G : ι → Slice) (k : ℤ) (x : Torus) :
    0 ≤ dyadicLevel G k x :=
  mul_nonneg (zpow_nonneg (by norm_num) _) (Real.smoothTransition.nonneg _)

private theorem dyadicLevel_le {ι : Type*} [Fintype ι] (G : ι → Slice) (k : ℤ) (x : Torus) :
    dyadicLevel G k x ≤ (2 : ℝ) ^ (k - 1) :=
  mul_le_of_le_one_right (zpow_nonneg (by norm_num) _) (Real.smoothTransition.le_one _)

private theorem dyadicLevel_zero_of_le {ι : Type*} [Fintype ι] (G : ι → Slice) {k : ℤ} {x : Torus}
    (hx : familySq G x ≤ (4 : ℝ) ^ (k - 1)) : dyadicLevel G k x = 0 := by
  unfold dyadicLevel dyadicArg
  have h4 : 0 < 3 * (4 : ℝ) ^ (k - 1) := mul_pos (by norm_num) (zpow_pos (by norm_num) _)
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) h4.le),
    mul_zero]

private theorem dyadicLevel_eq_of_ge {ι : Type*} [Fintype ι] (G : ι → Slice) {k : ℤ} {x : Torus}
    (hx : (4 : ℝ) ^ k ≤ familySq G x) : dyadicLevel G k x = (2 : ℝ) ^ (k - 1) := by
  unfold dyadicLevel dyadicArg
  have h4 : 0 < 3 * (4 : ℝ) ^ (k - 1) := mul_pos (by norm_num) (zpow_pos (by norm_num) _)
  have h1 : 1 ≤ (familySq G x - (4 : ℝ) ^ (k - 1)) / (3 * (4 : ℝ) ^ (k - 1)) := by
    rw [le_div_iff₀ h4]
    have hk := four_zpow_pred_mul k
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, mul_one]

private theorem dyadic_measure_le_lp_six {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) (k : ℤ) :
    (4 : ℝ) ^ k * (dx.real {x | (4 : ℝ) ^ k < familySq G x}) ^ (1 / 3 : ℝ) ≤
      4 * (eLpNorm (dyadicLevel G k) 6 dx).toReal ^ 2 := by
  let A : Set Torus := {x | (4 : ℝ) ^ k < familySq G x}
  let ψ := dyadicLevel G k
  have hψ : SmoothScalar ψ := smooth_dyadicLevel hG k
  have hA_meas : MeasurableSet A := isOpen_lt continuous_const (smooth_familySq hG).continuous |>.measurableSet
  have hmem6 : MemLp ψ (ENNReal.ofReal 6) dx := hψ.memLp _
  have hint6 : Integrable (fun x => ‖ψ x‖ ^ (6 : ℝ)) dx := integral_norm_power (by norm_num) hmem6
  have heq6 : (eLpNorm ψ 6 dx).toReal ^ 6 = ∫ x, ‖ψ x‖ ^ (6 : ℝ) ∂dx := by
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] using lp_rpow_eq_integral (by norm_num) hmem6
  have hsub : ((2 : ℝ) ^ (k - 1)) ^ 6 * dx.real A ≤ (eLpNorm ψ 6 dx).toReal ^ 6 := by
    rw [heq6]
    have hconst : ((2 : ℝ) ^ (k - 1)) ^ 6 * dx.real A =
        ∫ x in A, ‖ψ x‖ ^ (6 : ℝ) ∂dx := by
      have hon : ∀ x ∈ A, ‖ψ x‖ ^ (6 : ℝ) = ((2 : ℝ) ^ (k - 1)) ^ 6 := by
        intro x hx
        have hval : ψ x = (2 : ℝ) ^ (k - 1) := dyadicLevel_eq_of_ge G (le_of_lt hx)
        rw [hval, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _), Real.rpow_ofNat]
      rw [setIntegral_congr_fun hA_meas hon, setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_le_integral hint6 (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
  let X : ℝ := (4 : ℝ) ^ (k - 1) * (dx.real A) ^ (1 / 3 : ℝ)
  let Y : ℝ := (eLpNorm ψ 6 dx).toReal ^ 2
  have hX : 0 ≤ X := mul_nonneg (zpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg measureReal_nonneg _)
  have hY : 0 ≤ Y := sq_nonneg _
  have hX3 : X ^ 3 = ((2 : ℝ) ^ (k - 1)) ^ 6 * dx.real A := by
    dsimp only [X]
    rw [mul_pow, ← two_zpow_sq (k - 1), ← pow_mul, ← Real.rpow_natCast ((dx.real A) ^ _),
      ← Real.rpow_mul measureReal_nonneg]
    norm_num
  have hY3 : Y ^ 3 = (eLpNorm ψ 6 dx).toReal ^ 6 := by
    dsimp only [Y]
    ring
  have hXY : X ≤ Y := by
    apply (pow_le_pow_iff_left₀ hX hY (by norm_num : 3 ≠ 0)).mp
    linarith
  have hk := four_zpow_pred_mul k
  calc
    (4 : ℝ) ^ k * (dx.real A) ^ (1 / 3 : ℝ) = 4 * X := by
      dsimp only [X]
      rw [← mul_assoc, hk]
    _ ≤ 4 * Y := mul_le_mul_of_nonneg_left hXY (by norm_num)

private theorem geom_down_sum_le (m : ℕ) :
    ∀ K : ℤ, (∑ i ∈ Finset.range m, (4 : ℝ) ^ (K - (i : ℤ) - 1)) ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ (K - 1) := by
  induction m with
  | zero =>
    intro K
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m ih =>
    intro K
    rw [Finset.sum_range_succ']
    have hshift : (∑ i ∈ Finset.range m, (4 : ℝ) ^ (K - ((i + 1 : ℕ) : ℤ) - 1)) =
        ∑ i ∈ Finset.range m, (4 : ℝ) ^ ((K - 1) - (i : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring_nf
    rw [hshift, Nat.cast_zero, sub_zero]
    have hih := ih (K - 1)
    have hpred : (4 : ℝ) ^ (K - 1) = 4 * (4 : ℝ) ^ (K - 1 - 1) := by
      simpa only [sub_add_cancel] using four_zpow_succ (K - 1 - 1)
    linarith

private theorem sum_sq_dyadicLevel_le {ι : Type*} [Fintype ι] (G : ι → Slice)
    (N : ℕ) (x : Torus) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (dyadicLevel G k x) ^ 2) ≤
      (4 / 3 : ℝ) * familySq G x := by
  let F := Finset.Icc (-(N : ℤ)) N
  let S := F.filter fun k => (4 : ℝ) ^ (k - 1) < familySq G x
  have hfilter : (∑ k ∈ F, (dyadicLevel G k x) ^ 2) = ∑ k ∈ S, (dyadicLevel G k x) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun k => (4 : ℝ) ^ (k - 1) < familySq G x)]
    have hzero : (∑ k ∈ F.filter (fun k => ¬ (4 : ℝ) ^ (k - 1) < familySq G x),
        (dyadicLevel G k x) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hle : familySq G x ≤ (4 : ℝ) ^ (k - 1) := not_lt.mp (Finset.mem_filter.mp hk).2
      rw [dyadicLevel_zero_of_le G hle, zero_pow (by norm_num)]
    rw [hzero, add_zero]
  rw [hfilter]
  by_cases hne : S.Nonempty
  · let K := S.max' hne
    have hKmem : K ∈ S := Finset.max'_mem S hne
    have hKs : (4 : ℝ) ^ (K - 1) < familySq G x := (Finset.mem_filter.mp hKmem).2
    have hle1 : (∑ k ∈ S, (dyadicLevel G k x) ^ 2) ≤ ∑ k ∈ S, (4 : ℝ) ^ (k - 1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← two_zpow_sq (k - 1)]
      exact pow_le_pow_left₀ (dyadicLevel_nonneg G k x) (dyadicLevel_le G k x) 2
    let M : ℕ := (K + (N : ℤ)).toNat + 1
    let img := (Finset.range M).image fun i : ℕ => K - (i : ℤ)
    have hsub : S ⊆ img := by
      intro k hk
      have hkF : k ∈ F := (Finset.mem_filter.mp hk).1
      have hklo : -(N : ℤ) ≤ k := (Finset.mem_Icc.mp hkF).1
      have hkhi : k ≤ K := Finset.le_max' S k hk
      refine Finset.mem_image.mpr ⟨(K - k).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · dsimp only [M]
        omega
      · omega
    have hle2 : (∑ k ∈ S, (4 : ℝ) ^ (k - 1)) ≤ ∑ k ∈ img, (4 : ℝ) ^ (k - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zpow_nonneg (by norm_num) _
    have hinj : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M,
        K - (a : ℤ) = K - (b : ℤ) → a = b := by
      intro a _ b _ hab
      omega
    rw [Finset.sum_image hinj] at hle2
    exact (hle1.trans hle2).trans ((geom_down_sum_le M K).trans
      (mul_le_mul_of_nonneg_left hKs.le (by norm_num)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (familySq_nonneg G x)

private theorem partialX_dyadicLevel {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) (k : ℤ) (l : Axis) (x : Torus) :
    partialX l (dyadicLevel G k) x =
      (2 : ℝ) ^ (k - 1) * deriv Real.smoothTransition (dyadicArg (familySq G x) k) *
        (partialX l (familySq G) x / (3 * (4 : ℝ) ^ (k - 1))) := by
  have hshift := Fourier.hasDerivAt_shift (smooth_familySq hG) l x 0
  have hzero : project 0 = 0 := by ext i; rfl
  simp only [Pi.single_zero, hzero, add_zero] at hshift
  have harg : HasDerivAt (fun h : ℝ => dyadicArg (familySq G (x + project (Pi.single l h))) k)
      (partialX l (familySq G) x / (3 * (4 : ℝ) ^ (k - 1))) 0 :=
    (hshift.sub_const ((4 : ℝ) ^ (k - 1))).div_const (3 * (4 : ℝ) ^ (k - 1))
  have h0 : dyadicArg (familySq G (x + project (Pi.single l 0))) k = dyadicArg (familySq G x) k := by
    simp [hzero]
  have htrans : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (dyadicArg (familySq G x) k))
      (dyadicArg (familySq G (x + project (Pi.single l 0))) k) := by
    rw [h0]
    exact ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero _).hasDerivAt
  have hcomp : HasDerivAt
      (fun h : ℝ => dyadicLevel G k (x + project (Pi.single l h)))
      ((2 : ℝ) ^ (k - 1) * (deriv Real.smoothTransition (dyadicArg (familySq G x) k) *
        (partialX l (familySq G) x / (3 * (4 : ℝ) ^ (k - 1))))) 0 := by
    unfold dyadicLevel
    simpa only [Function.comp_def] using
      (HasDerivAt.comp (0 : ℝ) htrans harg).const_mul ((2 : ℝ) ^ (k - 1))
  simpa only [partialX, mul_assoc] using hcomp.deriv

private theorem partialX_dyadicLevel_zero_outside {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) {k : ℤ} {l : Axis} {x : Torus}
    (hx : ¬ ((4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k)) :
    partialX l (dyadicLevel G k) x = 0 := by
  rw [partialX_dyadicLevel hG k l x]
  have h4 : 0 < 3 * (4 : ℝ) ^ (k - 1) := mul_pos (by norm_num) (zpow_pos (by norm_num) _)
  by_cases hlo : familySq G x ≤ (4 : ℝ) ^ (k - 1)
  · have harg : dyadicArg (familySq G x) k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) h4.le
    rw [deriv_smoothTransition_zero_of_nonpos harg]
    ring
  · push Not at hlo
    have hhi : (4 : ℝ) ^ k ≤ familySq G x := not_lt.mp fun hlt => hx ⟨hlo, hlt⟩
    have harg : 1 ≤ dyadicArg (familySq G x) k := by
      unfold dyadicArg
      rw [le_div_iff₀ h4]
      have hk := four_zpow_pred_mul k
      linarith
    rw [deriv_smoothTransition_zero_of_one_le harg]
    ring

private theorem sq_partialX_dyadicLevel_le {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) {k : ℤ} (l : Axis) {x : Torus}
    (hx : (4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k) :
    (partialX l (dyadicLevel G k) x) ^ 2 ≤
      ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
        familySq (fun a => Fourier.partialSlice l (G a)) x := by
  rw [partialX_dyadicLevel hG k l x]
  have h4pos : 0 < (4 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) _
  have hderiv : (deriv Real.smoothTransition (dyadicArg (familySq G x) k)) ^ 2 ≤
      transitionSlope ^ 2 := by
    rw [← sq_abs (deriv Real.smoothTransition _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_smoothTransition_le _) 2
  have hgrad := sq_partialX_familySq_le hG l x
  have hlt : familySq G x ≤ 4 * (4 : ℝ) ^ (k - 1) := by
    rw [four_zpow_pred_mul]
    exact hx.2.le
  have hgrad' : (partialX l (familySq G) x) ^ 2 ≤
      16 * (4 : ℝ) ^ (k - 1) * familySq (fun a => Fourier.partialSlice l (G a)) x := by
    refine hgrad.trans ?_
    have hfn := familySq_nonneg (fun a => Fourier.partialSlice l (G a)) x
    nlinarith
  calc
    ((2 : ℝ) ^ (k - 1) * deriv Real.smoothTransition (dyadicArg (familySq G x) k) *
        (partialX l (familySq G) x / (3 * (4 : ℝ) ^ (k - 1)))) ^ 2
      = ((2 : ℝ) ^ (k - 1)) ^ 2 *
          (deriv Real.smoothTransition (dyadicArg (familySq G x) k)) ^ 2 *
          (partialX l (familySq G) x) ^ 2 / (9 * ((4 : ℝ) ^ (k - 1)) ^ 2) := by ring
    _ = (4 : ℝ) ^ (k - 1) *
          (deriv Real.smoothTransition (dyadicArg (familySq G x) k)) ^ 2 *
          (partialX l (familySq G) x) ^ 2 / (9 * ((4 : ℝ) ^ (k - 1)) ^ 2) := by
        rw [two_zpow_sq]
    _ ≤ (4 : ℝ) ^ (k - 1) * transitionSlope ^ 2 *
          (16 * (4 : ℝ) ^ (k - 1) * familySq (fun a => Fourier.partialSlice l (G a)) x) /
          (9 * ((4 : ℝ) ^ (k - 1)) ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have := mul_le_mul hderiv hgrad' (sq_nonneg _) (by positivity)
        nlinarith [h4pos]
    _ = ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
          familySq (fun a => Fourier.partialSlice l (G a)) x := by
        have hne : (4 : ℝ) ^ (k - 1) ≠ 0 := h4pos.ne'
        field_simp
        ring

private theorem sum_sq_partialX_dyadicLevel_le {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) (F : Finset ℤ) (l : Axis) (x : Torus) :
    (∑ k ∈ F, (partialX l (dyadicLevel G k) x) ^ 2) ≤
      ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
        familySq (fun a => Fourier.partialSlice l (G a)) x := by
  by_cases hex : ∃ k ∈ F, (4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k
  · obtain ⟨k₀, hk₀F, hk₀⟩ := hex
    have hsingle : (∑ k ∈ F, (partialX l (dyadicLevel G k) x) ^ 2) =
        (partialX l (dyadicLevel G k₀) x) ^ 2 := by
      refine Finset.sum_eq_single k₀ (fun k _ hne => ?_) (fun hnot => absurd hk₀F hnot)
      have hnot_in : ¬ ((4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k) := by
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : k ≤ k₀ - 1 := by omega
          have hz : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (k₀ - 1) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hle
          linarith [hk₀.1]
        · have hle : k₀ ≤ k - 1 := by omega
          have hz : (4 : ℝ) ^ k₀ ≤ (4 : ℝ) ^ (k - 1) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hle
          linarith [hk₀.2]
      rw [partialX_dyadicLevel_zero_outside hG hnot_in, zero_pow (by norm_num)]
    rw [hsingle]
    exact sq_partialX_dyadicLevel_le hG l hk₀
  · push Not at hex
    have hzero : (∑ k ∈ F, (partialX l (dyadicLevel G k) x) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hnot : ¬ ((4 : ℝ) ^ (k - 1) < familySq G x ∧ familySq G x < (4 : ℝ) ^ k) :=
        fun h => not_lt_of_ge (hex k hk h.1) h.2
      rw [partialX_dyadicLevel_zero_outside hG hnot, zero_pow (by norm_num)]
    rw [hzero]
    exact mul_nonneg (sq_nonneg _) (familySq_nonneg _ _)

private theorem nat_lt_four_pow (n : ℕ) : (n : ℝ) < (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ']
    linarith

private theorem exists_dyadic_shell {s : ℝ} (hs : 0 < s) :
    ∃ k : ℤ, (4 : ℝ) ^ k < s ∧ s ≤ (4 : ℝ) ^ (k + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt s
  have hhi : s ≤ (4 : ℝ) ^ (m : ℤ) := by
    rw [zpow_natCast]
    exact hm.le.trans (nat_lt_four_pow m).le
  obtain ⟨n, hn⟩ := exists_nat_gt s⁻¹
  have hlo : (4 : ℝ) ^ (-(n : ℤ)) < s := by
    rw [zpow_neg, zpow_natCast]
    have hpos : 0 < s⁻¹ := inv_pos.mpr hs
    have hlt : s⁻¹ < (4 : ℝ) ^ n := hn.trans (nat_lt_four_pow n)
    simpa only [inv_inv] using (inv_lt_inv₀ (by positivity) hpos).mpr hlt
  let S := (Finset.Icc (-(n : ℤ)) (m : ℤ)).filter fun k => (4 : ℝ) ^ k < s
  have hne : S.Nonempty := ⟨-(n : ℤ), Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlo⟩⟩
  let k := S.max' hne
  have hkS : k ∈ S := Finset.max'_mem S hne
  have hk1 : (4 : ℝ) ^ k < s := (Finset.mem_filter.mp hkS).2
  have hk_le_m : k ≤ (m : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).2
  have hk_lt_m : k < (m : ℤ) := lt_of_le_of_ne hk_le_m fun heq => by
    rw [heq] at hk1
    exact hk1.not_ge hhi
  have hsucc_in : k + 1 ∈ Finset.Icc (-(n : ℤ)) (m : ℤ) :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).1; omega,
      by omega⟩
  have hk2 : s ≤ (4 : ℝ) ^ (k + 1) := by
    by_contra hnot
    push Not at hnot
    have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨hsucc_in, hnot⟩
    have := Finset.le_max' S (k + 1) hmem
    omega
  exact ⟨k, hk1, hk2⟩

private theorem integral_familySq_eq {ι : Type*} [Fintype ι] {G : ι → Slice}
    (hG : ∀ a, Fourier.SmoothSlice (G a)) :
    (∫ x, familySq G x ∂dx) = ∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2 := by
  unfold familySq
  rw [integral_finsetSum _ fun a _ => Fourier.integrable_norm_sq_slice (hG a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm : MemLp (G a) (ENNReal.ofReal 2) dx := (hG a).continuous.memLp_of_hasCompactSupport
    (.of_compactSpace _)
  simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] using (lp_rpow_eq_integral zero_lt_two hm).symm

private theorem weak_product_smooth_sq {ι : Type*} [Fintype ι] {f : Slice} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C)
    {G : ι → Slice} (hG : ∀ a, Fourier.SmoothSlice (G a)) :
    (∫ x, ‖f x‖ ^ 2 * familySq G x ∂dx) ≤
      productConst ^ 2 * C ^ (2 / 3 : ℝ) *
        ((∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
          ∑ l : Axis, ∑ a : ι, (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2) := by
  have hC : 0 ≤ C := cube_nonneg (torus_cubic.mpr hc)
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) dx := by
    simpa only [IntegrableOn, Measure.restrict_univ] using (setIntegral_norm_sq_le hf hc univ).1
  have hS_smooth : SmoothScalar (familySq G) := smooth_familySq hG
  have hprod_int : Integrable (fun x => ‖f x‖ ^ 2 * familySq G x) dx := by
    simp_rw [mul_comm (‖f _‖ ^ 2)]
    exact hf2.smul_of_top_right (hS_smooth.memLp ∞)
  let B (k : ℤ) : Set Torus :=
    {x | (4 : ℝ) ^ k < familySq G x ∧ familySq G x ≤ (4 : ℝ) ^ (k + 1)}
  have hB_meas (k : ℤ) : MeasurableSet (B k) :=
    (isOpen_lt continuous_const hS_smooth.continuous).measurableSet.inter
      (isClosed_le hS_smooth.continuous continuous_const).measurableSet
  have hB_disj : Pairwise fun j k => Disjoint (B j) (B k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hz : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ k :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)
      linarith [hxj.2, hxk.1]
    · have hz : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ j :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)
      linarith [hxk.2, hxj.1]
  let RHS : ℝ := productConst ^ 2 * C ^ (2 / 3 : ℝ) *
    ((∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
      ∑ l : Axis, ∑ a : ι, (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2)
  let U (N : ℕ) : Set Torus := ⋃ k ∈ Finset.Icc (-(N : ℤ)) N, B k
  have hU_meas (N : ℕ) : MeasurableSet (U N) :=
    Finset.measurableSet_biUnion _ fun k _ => hB_meas k
  have hU_bound (N : ℕ) : (∫ x in U N, ‖f x‖ ^ 2 * familySq G x ∂dx) ≤ RHS := by
    let F := Finset.Icc (-(N : ℤ)) N
    rw [integral_biUnion_finset F (fun k _ => hB_meas k)
      (fun j _ k _ hjk => hB_disj hjk) (fun k _ => hprod_int.integrableOn)]
    have hshell (k : ℤ) : (∫ x in B k, ‖f x‖ ^ 2 * familySq G x ∂dx) ≤
        624 * C ^ (2 / 3 : ℝ) *
          ((eLpNorm (dyadicLevel G k) 2 dx).toReal ^ 2 +
            ∑ l : Axis, (eLpNorm (partialX l (dyadicLevel G k)) 2 dx).toReal ^ 2) := by
      have h1 : (∫ x in B k, ‖f x‖ ^ 2 * familySq G x ∂dx) ≤
          4 * (4 : ℝ) ^ k * ∫ x in B k, ‖f x‖ ^ 2 ∂dx := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hprod_int.integrableOn
          (hf2.integrableOn.const_mul _) (hB_meas k) fun x hx => ?_
        rw [← four_zpow_succ k, mul_comm (‖f x‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
      have h2 : (∫ x in B k, ‖f x‖ ^ 2 ∂dx) ≤
          ∫ x in {y | (4 : ℝ) ^ k < familySq G y}, ‖f x‖ ^ 2 ∂dx :=
        setIntegral_mono_set hf2.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
          (Eventually.of_forall fun _ hx => hx.1)
      have h3 := (setIntegral_norm_sq_le hf hc {y | (4 : ℝ) ^ k < familySq G y}).2
      have h4 := dyadic_measure_le_lp_six hG k
      have h5 := scalar_two_to_six_sq (smooth_dyadicLevel hG k)
      have h4pos : 0 ≤ (4 : ℝ) ^ k := zpow_nonneg (by norm_num) k
      have hCpow : 0 ≤ C ^ (2 / 3 : ℝ) := Real.rpow_nonneg hC _
      calc
        (∫ x in B k, ‖f x‖ ^ 2 * familySq G x ∂dx)
          ≤ 4 * (4 : ℝ) ^ k * (3 * C ^ (2 / 3 : ℝ) *
              (dx.real {y | (4 : ℝ) ^ k < familySq G y}) ^ (1 / 3 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
        _ = 12 * C ^ (2 / 3 : ℝ) *
              ((4 : ℝ) ^ k * (dx.real {y | (4 : ℝ) ^ k < familySq G y}) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ 12 * C ^ (2 / 3 : ℝ) * (4 * (eLpNorm (dyadicLevel G k) 6 dx).toReal ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 48 * C ^ (2 / 3 : ℝ) * (eLpNorm (dyadicLevel G k) 6 dx).toReal ^ 2 := by ring
        _ ≤ 48 * C ^ (2 / 3 : ℝ) * (13 * ((eLpNorm (dyadicLevel G k) 2 dx).toReal ^ 2 +
              ∑ l : Axis, (eLpNorm (partialX l (dyadicLevel G k)) 2 dx).toReal ^ 2)) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 624 * C ^ (2 / 3 : ℝ) * ((eLpNorm (dyadicLevel G k) 2 dx).toReal ^ 2 +
              ∑ l : Axis, (eLpNorm (partialX l (dyadicLevel G k)) 2 dx).toReal ^ 2) := by ring
    have hsum1 : (∑ k ∈ F, (eLpNorm (dyadicLevel G k) 2 dx).toReal ^ 2) ≤
        (4 / 3 : ℝ) * ∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2 := by
      have heq (k : ℤ) : (eLpNorm (dyadicLevel G k) 2 dx).toReal ^ 2 =
          ∫ x, (dyadicLevel G k x) ^ 2 ∂dx := by
        have hm := (smooth_dyadicLevel hG k).memLp (ENNReal.ofReal 2)
        have h := lp_rpow_eq_integral zero_lt_two hm
        simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h
      have hint_sq (k : ℤ) : Integrable (fun x => (dyadicLevel G k x) ^ 2) dx := by
        have hs : SmoothScalar (fun x => dyadicLevel G k x * dyadicLevel G k x) :=
          (smooth_dyadicLevel hG k).mul (smooth_dyadicLevel hG k)
        simpa only [sq] using (hs.memLp 1).integrable le_rfl
      simp_rw [heq]
      rw [← integral_finsetSum F fun k _ => hint_sq k,
        ← integral_familySq_eq hG, ← integral_const_mul]
      exact integral_mono
        (integrable_finsetSum F fun k _ => hint_sq k)
        (((hS_smooth.memLp 1).integrable le_rfl).const_mul _)
        (sum_sq_dyadicLevel_le G N)
    have hsum2 (l : Axis) :
        (∑ k ∈ F, (eLpNorm (partialX l (dyadicLevel G k)) 2 dx).toReal ^ 2) ≤
          ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
            ∑ a : ι, (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2 := by
      have heq (k : ℤ) : (eLpNorm (partialX l (dyadicLevel G k)) 2 dx).toReal ^ 2 =
          ∫ x, (partialX l (dyadicLevel G k) x) ^ 2 ∂dx := by
        have hm := ((smooth_dyadicLevel hG k).partialX l).memLp (ENNReal.ofReal 2)
        have h := lp_rpow_eq_integral zero_lt_two hm
        simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h
      have hint_dsq (k : ℤ) : Integrable (fun x => (partialX l (dyadicLevel G k) x) ^ 2) dx := by
        have hs : SmoothScalar (fun x => partialX l (dyadicLevel G k) x *
            partialX l (dyadicLevel G k) x) :=
          ((smooth_dyadicLevel hG k).partialX l).mul ((smooth_dyadicLevel hG k).partialX l)
        simpa only [sq] using (hs.memLp 1).integrable le_rfl
      simp_rw [heq]
      have hdG : ∀ a, Fourier.SmoothSlice (Fourier.partialSlice l (G a)) :=
        fun a => Fourier.smooth_partialSlice (hG a) l
      rw [← integral_finsetSum F fun k _ => hint_dsq k,
        ← integral_familySq_eq hdG, ← integral_const_mul]
      exact integral_mono
        (integrable_finsetSum F fun k _ => hint_dsq k)
        ((((smooth_familySq hdG).memLp 1).integrable le_rfl).const_mul _)
        (sum_sq_partialX_dyadicLevel_le hG F l)
    have hsum2_all :
        (∑ k ∈ F, ∑ l : Axis, (eLpNorm (partialX l (dyadicLevel G k)) 2 dx).toReal ^ 2) ≤
          ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
            ∑ l : Axis, ∑ a : ι, (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => hsum2 l
    calc
      (∑ k ∈ F, ∫ x in B k, ‖f x‖ ^ 2 * familySq G x ∂dx)
        ≤ ∑ k ∈ F, 624 * C ^ (2 / 3 : ℝ) *
            ((eLpNorm (dyadicLevel G k) 2 dx).toReal ^ 2 +
              ∑ l : Axis, (eLpNorm (partialX l (dyadicLevel G k)) 2 dx).toReal ^ 2) :=
          Finset.sum_le_sum fun k _ => hshell k
      _ = 624 * C ^ (2 / 3 : ℝ) *
            ((∑ k ∈ F, (eLpNorm (dyadicLevel G k) 2 dx).toReal ^ 2) +
              ∑ k ∈ F, ∑ l : Axis, (eLpNorm (partialX l (dyadicLevel G k)) 2 dx).toReal ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 624 * C ^ (2 / 3 : ℝ) *
            ((4 / 3 : ℝ) * (∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
              ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
                ∑ l : Axis, ∑ a : ι,
                  (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2) := by
          apply mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2_all)
          exact mul_nonneg (by norm_num) (Real.rpow_nonneg hC _)
      _ ≤ RHS := by
          dsimp only [RHS, productConst]
          have hts : 1 ≤ transitionSlope ^ 2 := by
            nlinarith [one_le_transitionSlope]
          have hCpow : 0 ≤ C ^ (2 / 3 : ℝ) := Real.rpow_nonneg hC _
          have hS0 : 0 ≤ ∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hS1 : 0 ≤ ∑ l : Axis, ∑ a : ι,
              (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hquad : 624 * ((4 / 3 : ℝ) * (∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
              ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
                ∑ l : Axis, ∑ a : ι,
                  (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2) ≤
              (40 * transitionSlope) ^ 2 *
                ((∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
                  ∑ l : Axis, ∑ a : ι,
                    (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2) := by
            nlinarith
          calc
            624 * C ^ (2 / 3 : ℝ) *
                ((4 / 3 : ℝ) * (∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
                  ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
                    ∑ l : Axis, ∑ a : ι,
                      (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2)
              = C ^ (2 / 3 : ℝ) * (624 *
                  ((4 / 3 : ℝ) * (∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
                    ((4 / 3 : ℝ) * transitionSlope) ^ 2 *
                      ∑ l : Axis, ∑ a : ι,
                        (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2)) := by ring
            _ ≤ C ^ (2 / 3 : ℝ) * ((40 * transitionSlope) ^ 2 *
                  ((∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
                    ∑ l : Axis, ∑ a : ι,
                      (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2)) :=
                mul_le_mul_of_nonneg_left hquad hCpow
            _ = (40 * transitionSlope) ^ 2 * C ^ (2 / 3 : ℝ) *
                  ((∑ a : ι, (eLpNorm (G a) 2 dx).toReal ^ 2) +
                    ∑ l : Axis, ∑ a : ι,
                      (eLpNorm (Fourier.partialSlice l (G a)) 2 dx).toReal ^ 2) := by ring
  have hlim_int : Tendsto
      (fun N : ℕ => ∫ x, (U N).indicator (fun y => ‖f y‖ ^ 2 * familySq G y) x ∂dx)
      atTop (𝓝 (∫ x, ‖f x‖ ^ 2 * familySq G x ∂dx)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2 * familySq G x)
      (fun N => hprod_int.aestronglyMeasurable.indicator (hU_meas N)) hprod_int
      (fun N => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun y _ =>
        mul_nonneg (sq_nonneg _) (familySq_nonneg G y)) x)]
      exact indicator_le_self' (fun y _ => mul_nonneg (sq_nonneg _) (familySq_nonneg G y)) x
    · rcases (familySq_nonneg G x).eq_or_lt with h0 | hpos
      · refine tendsto_const_nhds.congr' (.of_forall fun N => ?_)
        by_cases hx : x ∈ U N <;> simp [hx, ← h0]
      · obtain ⟨k, hk⟩ := exists_dyadic_shell hpos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k.natAbs] with N hN
        have hkF : k ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hxU : x ∈ U N := mem_biUnion hkF hk
        rw [indicator_of_mem hxU]
  refine le_of_tendsto hlim_int (.of_forall fun N => ?_)
  rw [integral_indicator (hU_meas N)]
  exact hU_bound N

/-- 有限族 H¹ 切片与弱 L³ 场的乘积 L² 估计。 -/
theorem weak_product_family {ι : Type*} [Fintype ι] {f : Slice} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C)
    {g : ι → Slice} (hg : ∀ a : ι, MemLp (g a) 2 dx)
    {dg : Axis → ι → Slice} (hdg : ∀ l : Axis, ∀ a : ι, MemLp (dg l a) 2 dx)
    (hw : ∀ l : Axis, ∀ a : ι, WeakPartial l (g a) (dg l a)) :
    MemLp (fun x => ‖f x‖ * Real.sqrt (∑ a : ι, ‖g a x‖ ^ 2)) 2 dx ∧
      (eLpNorm (fun x => ‖f x‖ * Real.sqrt (∑ a : ι, ‖g a x‖ ^ 2)) 2 dx).toReal ≤
        productConst * C ^ (1 / 3 : ℝ) *
          Real.sqrt ((∑ a : ι, (eLpNorm (g a) 2 dx).toReal ^ 2) +
            ∑ l : Axis, ∑ a : ι, (eLpNorm (dg l a) 2 dx).toReal ^ 2) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hC : 0 ≤ C := cube_nonneg (torus_cubic.mpr hc)
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let G (n : ℕ) (a : ι) : Slice := Fourier.vectorMultiplier (Fourier.lowSymbol (r n)) (g a)
  have hG_smooth (n : ℕ) (a : ι) : Fourier.SmoothSlice (G n a) :=
    (Fourier.finite_lowSymbol (hr n)).smooth_vector (g a)
  have hG_lim (a : ι) : StrongLimit dx 2 (fun n => G n a) (g a) :=
    Fourier.strongLimit_low_lp (by norm_num) (by norm_num) (hg a) hr
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hdG_lim (l : Axis) (a : ι) :
      StrongLimit dx 2 (fun n => Fourier.partialSlice l (G n a)) (dg l a) := by
    have he (n : ℕ) : Fourier.partialSlice l (G n a) =
        Fourier.vectorMultiplier (Fourier.lowSymbol (r n)) (dg l a) :=
      (Fourier.finite_lowSymbol (hr n)).vector_weakPartial
        ((hg a).integrable (by norm_num)) ((hdg l a).integrable (by norm_num)) (hw l a)
    simp_rw [he]
    exact Fourier.strongLimit_low_lp (by norm_num) (by norm_num) (hdg l a) hr
      tendsto_one_div_add_atTop_nhds_zero_nat
  let P (n : ℕ) : Lp ℝ 1 dx :=
    ∑ a : ι, ∑ i : Axis,
      ((memLp_component ((hG_lim a).1 n) i).mul (r := 1)
        (memLp_component ((hG_lim a).1 n) i)).toLp (fun x => G n a x i * G n a x i)
  let P_lim : Lp ℝ 1 dx :=
    ∑ a : ι, ∑ i : Axis,
      ((memLp_component (hG_lim a).2.1 i).mul (r := 1)
        (memLp_component (hG_lim a).2.1 i)).toLp (fun x => g a x i * g a x i)
  have hP_tendsto : Tendsto P atTop (𝓝 P_lim) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ => (hG_lim a).product i i
  have hP_ae (n : ℕ) : (P n : Torus → ℝ) =ᵐ[dx] familySq (G n) := by
    refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
    have hae_a : ∀ᵐ x ∂dx, ∀ a : ι,
        (∑ i : Axis, ((memLp_component ((hG_lim a).1 n) i).mul (r := 1)
          (memLp_component ((hG_lim a).1 n) i)).toLp
          (fun y => G n a y i * G n a y i)) x = ∑ i : Axis, G n a x i * G n a x i := by
      rw [ae_all_iff]
      intro a
      refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
      have hae_i : ∀ᵐ x ∂dx, ∀ i : Axis,
          (((memLp_component ((hG_lim a).1 n) i).mul (r := 1)
            (memLp_component ((hG_lim a).1 n) i)).toLp
            (fun y => G n a y i * G n a y i)) x = G n a x i * G n a x i :=
        ae_all_iff.mpr fun i => ((memLp_component ((hG_lim a).1 n) i).mul
          (memLp_component ((hG_lim a).1 n) i)).coeFn_toLp
      filter_upwards [hae_i] with x hx
      exact Finset.sum_congr rfl fun i _ => hx i
    filter_upwards [hae_a] with x hx
    rw [familySq_coords]
    exact Finset.sum_congr rfl fun a _ => hx a
  have hPlim_ae : (P_lim : Torus → ℝ) =ᵐ[dx] familySq g := by
    refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
    have hae_a : ∀ᵐ x ∂dx, ∀ a : ι,
        (∑ i : Axis, ((memLp_component (hG_lim a).2.1 i).mul (r := 1)
          (memLp_component (hG_lim a).2.1 i)).toLp
          (fun y => g a y i * g a y i)) x = ∑ i : Axis, g a x i * g a x i := by
      rw [ae_all_iff]
      intro a
      refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
      have hae_i : ∀ᵐ x ∂dx, ∀ i : Axis,
          (((memLp_component (hG_lim a).2.1 i).mul (r := 1)
            (memLp_component (hG_lim a).2.1 i)).toLp
            (fun y => g a y i * g a y i)) x = g a x i * g a x i :=
        ae_all_iff.mpr fun i => ((memLp_component (hG_lim a).2.1 i).mul
          (memLp_component (hG_lim a).2.1 i)).coeFn_toLp
      filter_upwards [hae_i] with x hx
      exact Finset.sum_congr rfl fun i _ => hx i
    filter_upwards [hae_a] with x hx
    rw [familySq_coords]
    exact Finset.sum_congr rfl fun a _ => hx a
  have hL1 : Tendsto (fun n => eLpNorm (familySq (G n) - familySq g) 1 dx) atTop (𝓝 0) := by
    have hed := tendsto_iff_edist_tendsto_0.mp hP_tendsto
    refine hed.congr' (.of_forall fun n => ?_)
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hP_ae n).sub hPlim_ae)
  obtain ⟨ns, hns, hae_subseq⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
  let RHS_fn (n : ℕ) : ℝ :=
    productConst ^ 2 * C ^ (2 / 3 : ℝ) *
      ((∑ a : ι, (eLpNorm (G n a) 2 dx).toReal ^ 2) +
        ∑ l : Axis, ∑ a : ι, (eLpNorm (Fourier.partialSlice l (G n a)) 2 dx).toReal ^ 2)
  let H1_sq : ℝ :=
    (∑ a : ι, (eLpNorm (g a) 2 dx).toReal ^ 2) +
      ∑ l : Axis, ∑ a : ι, (eLpNorm (dg l a) 2 dx).toReal ^ 2
  have hH1_nonneg : 0 ≤ H1_sq := add_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let RHS_lim : ℝ := productConst ^ 2 * C ^ (2 / 3 : ℝ) * H1_sq
  have hRHS_tendsto : Tendsto RHS_fn atTop (𝓝 RHS_lim) := by
    have hg_norm (a : ι) :
        Tendsto (fun n => (eLpNorm (G n a) 2 dx).toReal ^ 2) atTop
          (𝓝 ((eLpNorm (g a) 2 dx).toReal ^ 2)) := by
      have h := (hG_lim a).tendsto.norm
      simp only [Lp.norm_toLp] at h
      exact h.pow 2
    have hdg_norm (l : Axis) (a : ι) :
        Tendsto (fun n => (eLpNorm (Fourier.partialSlice l (G n a)) 2 dx).toReal ^ 2) atTop
          (𝓝 ((eLpNorm (dg l a) 2 dx).toReal ^ 2)) := by
      have h := (hdG_lim l a).tendsto.norm
      simp only [Lp.norm_toLp] at h
      exact h.pow 2
    exact ((tendsto_finsetSum _ fun a _ => hg_norm a).add
      (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun a _ => hdg_norm l a)).const_mul _
  let ϕ (x : Torus) : ℝ := ‖f x‖ * Real.sqrt (familySq g x)
  have hS_meas : AEStronglyMeasurable (familySq g) dx := by
    unfold familySq
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
      (hg a).aestronglyMeasurable.norm.pow 2
  have hϕ_meas : AEStronglyMeasurable ϕ dx :=
    hf.norm.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hS_meas)
  have hlint_le : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 * familySq g x) ∂dx) ≤
      ENNReal.ofReal RHS_lim := by
    let F_k (k : ℕ) (x : Torus) : ℝ≥0∞ :=
      ENNReal.ofReal (‖f x‖ ^ 2 * familySq (G (ns k)) x)
    have hFk_meas (k : ℕ) : AEMeasurable (F_k k) dx :=
      ((hf.norm.pow 2).mul (smooth_familySq (hG_smooth (ns k))).continuous.aestronglyMeasurable)
        |>.aemeasurable.ennreal_ofReal
    have hae_eq : (fun x => ENNReal.ofReal (‖f x‖ ^ 2 * familySq g x)) =ᵐ[dx]
        fun x => liminf (fun k => F_k k x) atTop := by
      filter_upwards [hae_subseq] with x hx
      exact (ENNReal.tendsto_ofReal (hx.const_mul (‖f x‖ ^ 2))).liminf_eq.symm
    have hfatou := (lintegral_congr_ae hae_eq).trans_le (lintegral_liminf_le' hFk_meas)
    have hstep (k : ℕ) : (∫⁻ x, F_k k x ∂dx) ≤ ENNReal.ofReal (RHS_fn (ns k)) := by
      have hf2 : Integrable (fun x => ‖f x‖ ^ 2) dx := by
        simpa only [IntegrableOn, Measure.restrict_univ] using (setIntegral_norm_sq_le hf hc univ).1
      have hint : Integrable (fun x => ‖f x‖ ^ 2 * familySq (G (ns k)) x) dx := by
        simp_rw [mul_comm (‖f _‖ ^ 2)]
        exact hf2.smul_of_top_right ((smooth_familySq (hG_smooth (ns k))).memLp ∞)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (familySq_nonneg _ x))]
      exact ENNReal.ofReal_le_ofReal (weak_product_smooth_sq hf hc (hG_smooth (ns k)))
    have hlim_rhs : Tendsto (fun k => ENNReal.ofReal (RHS_fn (ns k))) atTop
        (𝓝 (ENNReal.ofReal RHS_lim)) :=
      ENNReal.tendsto_ofReal (hRHS_tendsto.comp hns.tendsto_atTop)
    exact hfatou.trans ((liminf_le_liminf (.of_forall hstep)).trans_eq hlim_rhs.liminf_eq)
  have heLp : eLpNorm ϕ (ENNReal.ofReal 2) dx ^ (2 : ℝ) ≤ ENNReal.ofReal RHS_lim := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top hϕ_meas,
      ENNReal.toReal_ofReal zero_le_two, one_div,
      ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
    refine (lintegral_congr fun x => ?_).trans_le hlint_le
    have hϕ0 : 0 ≤ ϕ x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.eNorm_eq_ofReal hϕ0, ENNReal.ofReal_rpow_of_nonneg hϕ0 zero_le_two,
      Real.rpow_ofNat]
    dsimp only [ϕ]
    rw [mul_pow, Real.sq_sqrt (familySq_nonneg g x)]
  have hRHS_nonneg : 0 ≤ RHS_lim :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hC _)) hH1_nonneg
  obtain ⟨hmem, hsq_le⟩ := norm_of_power_le zero_lt_two hRHS_nonneg heLp
  simp only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] at hmem hsq_le
  refine ⟨hmem, ?_⟩
  let target : ℝ := productConst * C ^ (1 / 3 : ℝ) * Real.sqrt H1_sq
  have ht_nonneg : 0 ≤ target :=
    mul_nonneg (mul_nonneg productConst_pos.le (Real.rpow_nonneg hC _)) (Real.sqrt_nonneg _)
  have ht_sq : target ^ 2 = RHS_lim := by
    dsimp only [target, RHS_lim]
    rw [mul_pow, mul_pow, Real.sq_sqrt hH1_nonneg, ← Real.rpow_natCast (C ^ (1 / 3 : ℝ)),
      ← Real.rpow_mul hC]
    norm_num
  rw [← ht_sq] at hsq_le
  exact (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg ht_nonneg (by norm_num : 2 ≠ 0)).mp hsq_le

/-- 单个 H¹ 向量切片与弱 L³ 向量场的乘积 L² 估计。 -/
theorem weak_product_slice {f g : Slice} {dg : Axis → Slice} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C)
    (hg : MemLp g 2 dx) (hdg : ∀ l : Axis, MemLp (dg l) 2 dx)
    (hw : ∀ l : Axis, WeakPartial l g (dg l)) :
    MemLp (fun x => ‖f x‖ * ‖g x‖) 2 dx ∧
      (eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 dx).toReal ≤
        productConst * C ^ (1 / 3 : ℝ) *
          Real.sqrt ((eLpNorm g 2 dx).toReal ^ 2 +
            ∑ l : Axis, (eLpNorm (dg l) 2 dx).toReal ^ 2) := by
  have h := weak_product_family (ι := Unit) hf hc (fun _ => hg) (fun l _ => hdg l)
    (fun l _ => hw l)
  have hcongr : (fun x => ‖f x‖ * Real.sqrt (∑ _ : Unit, ‖g x‖ ^ 2)) =
      fun x => ‖f x‖ * ‖g x‖ := by
    funext x
    rw [Finset.univ_unique, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
  rw [← hcongr]
  simpa only [Finset.univ_unique, Finset.sum_singleton] using h

/-- 标量 H¹ 函数与弱 L³ 向量场的数乘 L² 估计，对应论文公式 (4.29)。 -/
theorem weak_product_scalar {f : Slice} {w : Torus → ℝ} {dw : Axis → Torus → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : WeakThreeBound f C)
    (hw : MemLp w 2 dx) (hdw : ∀ l : Axis, MemLp (dw l) 2 dx)
    (hweak : ∀ l : Axis, ScalarWeakPartial l w (dw l)) :
    MemLp (fun x => w x • f x) 2 dx ∧
      (eLpNorm (fun x => w x • f x) 2 dx).toReal ≤
        productConst * C ^ (1 / 3 : ℝ) *
          Real.sqrt ((eLpNorm w 2 dx).toReal ^ 2 +
            ∑ l : Axis, (eLpNorm (dw l) 2 dx).toReal ^ 2) := by
  obtain ⟨hmem_norm, hle⟩ := weak_product_slice hf hc
    (memLp_liftScalar hw) (fun l => memLp_liftScalar (hdw l))
    (fun l => weakPartial_liftScalar (hweak l))
  simp_rw [norm_liftScalar, eLpNorm_liftScalar] at hmem_norm hle
  have hsmul_meas : AEStronglyMeasurable (fun x => w x • f x) dx :=
    hw.aestronglyMeasurable.smul hf
  have heq_norm : eLpNorm (fun x => w x • f x) 2 dx =
      eLpNorm (fun x => ‖f x‖ * ‖w x‖) 2 dx := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsmul_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hmem_norm.aestronglyMeasurable]
    refine congrArg (· ^ _) (lintegral_congr fun x => ?_)
    have hnorm : ‖w x • f x‖ = ‖‖f x‖ * ‖w x‖‖ := by
      rw [norm_smul, mul_comm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp_rw [eNorm_eq_nnNorm, ← norm_toNNReal, hnorm]
  rw [← heq_norm] at hle
  exact ⟨heq_norm.trans_lt hmem_norm.eLpNorm_lt_top, hle⟩

/-- 标量弱 L³ 函数与标量 H¹ 函数的乘积 L² 估计 (4.29) 实标量形式。 -/
theorem weak_product_scalar_real {f w : Torus → ℝ} {dw : Axis → Torus → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f dx) (hc : Cubic dx f C)
    (hw : MemLp w 2 dx) (hdw : ∀ l : Axis, MemLp (dw l) 2 dx)
    (hweak : ∀ l : Axis, ScalarWeakPartial l w (dw l)) :
    MemLp (fun x => f x * w x) 2 dx ∧
      (eLpNorm (fun x => f x * w x) 2 dx).toReal ≤
        productConst * C ^ (1 / 3 : ℝ) *
          Real.sqrt ((eLpNorm w 2 dx).toReal ^ 2 +
            ∑ l : Axis, (eLpNorm (dw l) 2 dx).toReal ^ 2) := by
  have hwt : WeakThreeBound (liftScalar f) C := by
    intro r hr
    simpa only [superlevel, norm_liftScalar] using hc.bound r hr
  obtain ⟨hmem, hle⟩ := weak_product_scalar (aestronglyMeasurable_liftScalar_iff.mpr hf)
    hwt hw hdw hweak
  have heq : (fun x => w x • liftScalar f x) = liftScalar (fun x => f x * w x) := by
    funext x
    simp only [liftScalar, smul_smul, mul_comm (w x)]
  rw [heq, eLpNorm_liftScalar] at hle
  have hlt : eLpNorm (fun x => f x * w x) 2 dx < ∞ := by
    rw [← eLpNorm_liftScalar, ← heq]
    exact hmem.eLpNorm_lt_top
  exact ⟨hlt, hle⟩

/-- 对流通量 u_j u 与 H¹ 矩阵列族 g_j 的空间积分配对上界。 -/
theorem flux_pairing_le {u : Slice} {C : ℝ}
    (hu : MemLp u 2 dx) (hc : WeakThreeBound u C)
    {g : Axis → Slice} (hg : ∀ j : Axis, MemLp (g j) 2 dx)
    {dg : Axis → Axis → Slice} (hdg : ∀ l j : Axis, MemLp (dg l j) 2 dx)
    (hw : ∀ l j : Axis, WeakPartial l (g j) (dg l j)) :
    (∀ j : Axis, Integrable (fun x => ⟪Regularity.flux u j x, g j x⟫) dx) ∧
      |∑ j : Axis, ∫ x, ⟪Regularity.flux u j x, g j x⟫ ∂dx| ≤
        productConst * C ^ (1 / 3 : ℝ) * (eLpNorm u 2 dx).toReal *
          Real.sqrt ((∑ j : Axis, (eLpNorm (g j) 2 dx).toReal ^ 2) +
            ∑ l : Axis, ∑ j : Axis, (eLpNorm (dg l j) 2 dx).toReal ^ 2) := by
  obtain ⟨hV_mem, hV_le⟩ := weak_product_family hu.aestronglyMeasurable hc hg hdg hw
  let U (x : Torus) : ℝ := ‖u x‖
  let V (x : Torus) : ℝ := ‖u x‖ * Real.sqrt (∑ j : Axis, ‖g j x‖ ^ 2)
  have hU_mem : MemLp U 2 dx := hu.norm
  have hUV_int : Integrable (fun x => U x * V x) dx := hU_mem.integrable_mul hV_mem
  have hint_each : ∀ j : Axis, Integrable (fun x => ⟪Regularity.flux u j x, g j x⟫) dx := by
    intro j
    have hmeas : AEStronglyMeasurable (fun x => ⟪Regularity.flux u j x, g j x⟫) dx :=
      ((memLp_component hu j).aestronglyMeasurable.smul hu.aestronglyMeasurable).inner
        (hg j).aestronglyMeasurable
    refine hUV_int.mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    change |⟪u x j • u x, g j x⟫| ≤ U x * V x
    have h1 : |⟪u x j • u x, g j x⟫| ≤ ‖u x j • u x‖ * ‖g j x‖ := abs_real_inner_le_norm _ _
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 : |u x j| ≤ ‖u x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u x) j
    have h3 : ‖g j x‖ ≤ Real.sqrt (∑ k : Axis, ‖g k x‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (g j x))]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => ‖g k x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    calc
      |⟪u x j • u x, g j x⟫| ≤ |u x j| * ‖u x‖ * ‖g j x‖ := h1
      _ ≤ ‖u x‖ * ‖u x‖ * Real.sqrt (∑ k : Axis, ‖g k x‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) h3
          (norm_nonneg _) (by positivity)
      _ = U x * V x := by dsimp only [U, V]; ring
  refine ⟨hint_each, ?_⟩
  rw [← integral_finsetSum Finset.univ fun j _ => hint_each j]
  have hpt (x : Torus) : |∑ j : Axis, ⟪Regularity.flux u j x, g j x⟫| ≤ U x * V x := by
    have h1 : |∑ j : Axis, ⟪Regularity.flux u j x, g j x⟫| ≤
        ‖u x‖ * ∑ j : Axis, |u x j| * ‖g j x‖ := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      change |⟪u x j • u x, g j x⟫| ≤ ‖u x‖ * (|u x j| * ‖g j x‖)
      rw [real_inner_smul_left, abs_mul]
      have := abs_real_inner_le_norm (u x) (g j x)
      nlinarith [abs_nonneg (u x j)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Axis)
      (fun j => |u x j|) (fun j => ‖g j x‖)
    have hsum_u : (∑ j : Axis, |u x j| ^ 2) = ‖u x‖ ^ 2 := by
      simp_rw [sq_abs]
      rw [norm_sq_vec]
      exact Finset.sum_congr rfl fun j _ => sq (u x j)
    rw [hsum_u] at hcs
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    calc
      |∑ j : Axis, ⟪Regularity.flux u j x, g j x⟫|
        ≤ ‖u x‖ * (‖u x‖ * Real.sqrt (∑ j : Axis, ‖g j x‖ ^ 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsqrt (norm_nonneg _))
      _ = U x * V x := rfl
  have hint_le : |∫ x, ∑ j : Axis, ⟪Regularity.flux u j x, g j x⟫ ∂dx| ≤
      ∫ x, U x * V x ∂dx :=
    (abs_integral_le_integral_abs).trans (integral_mono
      (integrable_finsetSum Finset.univ fun j _ => hint_each j).abs hUV_int hpt)
  have hUV_nonneg : ∀ x, 0 ≤ U x * V x := fun x =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have hholder : ∫ x, U x * V x ∂dx ≤ (eLpNorm u 2 dx).toReal * (eLpNorm V 2 dx).toReal := by
    let _ : ENNReal.HolderTriple 2 2 1 :=
      (Regularity.double_holder (p := 1) zero_lt_one).ennrealOfReal |> fun h => by
        simpa only [mul_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_one] using h
    have heq1 : ENNReal.ofReal (∫ x, U x * V x ∂dx) = eLpNorm (fun x => U x • V x) 1 dx := by
      have habs : (∫ x, U x * V x ∂dx) = ∫ x, ‖U x * V x‖ ∂dx :=
        integral_congr_ae (ae_of_all _ fun x => (Real.norm_of_nonneg (hUV_nonneg x)).symm)
      rw [habs, ofReal_integral_norm_eq_lintegral_eNorm hUV_int,
        ← eLpNorm_one_eq_lintegral_eNorm hUV_int.aestronglyMeasurable]
      rfl
    have hle_enn : ENNReal.ofReal (∫ x, U x * V x ∂dx) ≤ eLpNorm U 2 dx * eLpNorm V 2 dx := by
      rw [heq1]
      exact eLpNorm_smul_le_mul_eLpNorm hU_mem.aestronglyMeasurable hV_mem.aestronglyMeasurable
    have hfin : eLpNorm U 2 dx * eLpNorm V 2 dx ≠ ∞ :=
      ENNReal.mul_ne_top hU_mem.eLpNorm_ne_top hV_mem.eLpNorm_ne_top
    have hreal := ENNReal.toReal_mono hfin hle_enn
    rwa [ENNReal.toReal_ofReal (integral_nonneg hUV_nonneg), ENNReal.toReal_mul,
      show eLpNorm U 2 dx = eLpNorm u 2 dx from eLpNorm_norm u hu.aestronglyMeasurable] at hreal
  calc
    |∫ x, ∑ j : Axis, ⟪Regularity.flux u j x, g j x⟫ ∂dx|
      ≤ (eLpNorm u 2 dx).toReal * (eLpNorm V 2 dx).toReal := hint_le.trans hholder
    _ ≤ (eLpNorm u 2 dx).toReal *
          (productConst * C ^ (1 / 3 : ℝ) *
            Real.sqrt ((∑ j : Axis, (eLpNorm (g j) 2 dx).toReal ^ 2) +
              ∑ l : Axis, ∑ j : Axis, (eLpNorm (dg l j) 2 dx).toReal ^ 2)) :=
        mul_le_mul_of_nonneg_left hV_le ENNReal.toReal_nonneg
    _ = productConst * C ^ (1 / 3 : ℝ) * (eLpNorm u 2 dx).toReal *
          Real.sqrt ((∑ j : Axis, (eLpNorm (g j) 2 dx).toReal ^ 2) +
            ∑ l : Axis, ∑ j : Axis, (eLpNorm (dg l j) 2 dx).toReal ^ 2) := by ring

end CriticalNS.Distribution
