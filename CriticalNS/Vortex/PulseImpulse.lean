module

public import CriticalNS.Vortex.OrbitFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-! 振幅导数的可测代表与理想轨道上的积分分部。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open MeasureTheory Set Filter Rotations
open scoped NNReal Topology RealInnerProductSpace ContDiff

variable {A : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} {ξ : Vec} {X : ℝ → Vec}

/-- 非负振幅直接使用 Mathlib 的导数代表，包括零点与不可微点。 -/
theorem amplitude_deriv_spec (hA : LipschitzWith K A) (hpos : ∀ t, 0 ≤ A t) :
    Measurable (deriv A) ∧ (∀ t, |deriv A t| ≤ K) ∧
    (∀ t, A t = 0 → deriv A t = 0) ∧
    (∀ t, ¬ DifferentiableAt ℝ A t → deriv A t = 0) ∧
    (∀ᵐ t, HasDerivAt A (deriv A t) t) := by
  refine ⟨measurable_deriv _, fun t => ?_, fun t ht => ?_,
    fun _ ht => deriv_zero_of_not_differentiableAt ht,
    hA.ae_differentiableAt_real.mono fun _ ht => ht.hasDerivAt⟩
  · rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hA
  · have hmin : IsLocalMin A t :=
      Eventually.of_forall fun s => ht.le.trans (hpos s)
    exact hmin.deriv_eq_zero

theorem amplitude_deriv_rescale (A : ℝ → ℝ) (c d t : ℝ) :
    deriv (fun s => A (c*s+d)) t = c * deriv A (c*t+d) := by
  rw [deriv_comp_mul_left c (fun x => A (x+d)), deriv_comp_add_const, smul_eq_mul]


theorem ideal_contDiffOn (hab : a < b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : ContinuousOn A (Icc a b)) : ContDiffOn ℝ 1 X (Icc a b) := by
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
    ⟨fun t ht => (hX t ht).differentiableWithinAt, ?_⟩
  exact (hA.smul (continuousOn_const (c := ξ))).congr
    fun t ht => (hX t ht).derivWithin (uniqueDiffOn_Icc hab t ht)

/-- 测试函数 φ 是给定方向与测试向量的内积。右侧使用理想轨道，散度给出负号。 -/
theorem ideal_impulse (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    {φ : Vec → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ t in a..b, deriv A t * φ (X t)) =
      -(∫ t in a..b, A t ^ 2 * (fderiv ℝ φ (X t)) ξ) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hX' := ideal_contDiffOn h hX (uIcc_of_le h.le ▸ hA.continuousOn)
  have hf : AbsolutelyContinuousOnInterval (φ ∘ X) a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le h.le]
    exact hφ.comp_contDiffOn hX'
  have hp := hf.integral_mul_deriv_eq_deriv_mul hA
  simp only [ha, hb, mul_zero, sub_zero, zero_sub] at hp
  simp_rw [mul_comm (deriv A _) (φ _)]
  refine hp.trans (congrArg Neg.neg (intervalIntegral.integral_congr_ae ?_))
  filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)] with t ht
  rw [uIoc_of_le h.le]
  intro ht'
  have hi : t ∈ Ioo a b := (show t ∈ Ioo a b ↔ t ∈ Ioc a b from ht).mpr ht'
  have hd := (hX t (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
  rw [(((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hd).deriv,
    map_smul, smul_eq_mul]
  ring


end CriticalNS.Pulse
