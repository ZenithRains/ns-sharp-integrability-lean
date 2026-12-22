module

public import CriticalNS.Vortex.PulseImpulse
public import CriticalNS.Vortex.ResidualCutoff
public import CriticalNS.Vortex.StressAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 把理想轨道的欧氏积分分部转到物理环面。移动基点 y 与实际轨道分离。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

open CriticalNS.Fourier Chart Rotations MeasureTheory
open scoped RealInnerProductSpace

variable {D a b : ℝ} {ξ : Vec} {X : ℝ → Vec} {A : ℝ → ℝ}

def probe (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) (x : Vec) :=
  ⟪ξ, φ.val (y + scaledWrap D⁻¹ x)⟫

theorem probe_lift (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) :
    probe D y ξ φ = (innerSL ℝ ξ) ∘ (φ.val ∘ wrap) ∘ (fun x => rep y + D⁻¹ • x) := by
  ext x
  simp [probe,wrap_add,wrap_rep,scaledWrap]

theorem smooth_lift (φ : SpatialTest) : ContDiff ℝ ∞ (φ.val ∘ wrap) :=
  ContDiff.comp (g := fun y => φ.val (project y)) (test_smooth φ).contDiff PiLp.contDiff_ofLp

theorem smooth_probe (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) :
    ContDiff ℝ 1 (probe D y ξ φ) := by
  rw [probe_lift]
  exact (innerSL ℝ ξ).contDiff.comp (((smooth_lift φ).of_le (by simp)).comp
    (show ContDiff ℝ 1 (fun x : Vec => rep y + D⁻¹ • x) by fun_prop))

theorem probe_deriv (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) (x v : Vec) :
    fderiv ℝ (probe D y ξ φ) x v =
      ⟪ξ, D⁻¹ • fderiv ℝ (φ.val ∘ wrap) (rep y + D⁻¹ • x) v⟫ := by
  have h : HasFDerivAt (fun z : Vec => rep y + D⁻¹ • z)
      (D⁻¹ • ContinuousLinearMap.id ℝ Vec) x := (((hasFDerivAt_id (𝕜 := ℝ) x).const_smul D⁻¹).const_add (rep y))
  have h' := (((smooth_lift φ).differentiable (by simp) _).hasFDerivAt.comp x h)
  rw [probe_lift, ((innerSL ℝ ξ).hasFDerivAt.comp x h').fderiv]
  simp [real_inner_smul_right]

def rankPair (D : ℝ) (ξ : Vec) (φ : SpatialTest) (z : Torus) :=
  ∑ i, ∑ j, ξ i * ξ j * stressEntry D φ i j z

theorem rankPair_continuous (D : ℝ) (ξ : Vec) (φ : SpatialTest) :
    Continuous (rankPair D ξ φ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (stressEntry_smooth _ _ i j).continuous

theorem probe_rank (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) (x : Vec) :
    -fderiv ℝ (probe D y ξ φ) x ξ = rankPair D ξ φ (y + scaledWrap D⁻¹ x) := by
  rw [probe_deriv]
  have h := congrArg (fderiv ℝ (φ.val ∘ wrap) (rep y + D⁻¹ • x)) (axis_decomposition ξ)
  rw [map_sum] at h
  rw [← h,Finset.smul_sum,inner_sum,rankPair,Finset.sum_comm]
  simp_rw [← Finset.sum_neg_distrib, map_smul, fderiv_wrap_axis (test_smooth φ),
    wrap_add, wrap_rep, real_inner_smul_right, Hill.inner_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [partialSlice_apply,stressEntry,scaledWrap]
  ring

theorem torus_impulse (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    (D : ℝ) (y : Torus) (φ : SpatialTest) :
    (∫ t in Ioc a b, deriv A t * probe D y ξ φ (X t)) =
      ∫ t in Ioc a b, A t ^ 2 * rankPair D ξ φ (y + scaledWrap D⁻¹ (X t)) := by
  have h := ideal_impulse hab hX hA ha hb (smooth_probe D y ξ φ)
  simp_rw [intervalIntegral.integral_of_le hab] at h
  rw [h,← integral_neg]
  simp_rw [← mul_neg,probe_rank]

theorem rankPair_le (hD : 0 < D) (ξ : Vec) (φ : SpatialTest) (z : Torus) :
    |rankPair D ξ φ z| ≤ ‖ξ‖^2 * ‖spatialGradient D φ.val z‖ := by
  rw [show z = z + scaledWrap D⁻¹ 0 by simp [scaledWrap, wrap_zero], ← probe_rank,
    abs_neg, probe_deriv]
  simp only [smul_zero, add_zero, scaledWrap, wrap_zero]
  have h := norm_fderiv_wrap_le hD (test_smooth φ) (rep z)
  rw [wrap_rep] at h
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (((fderiv ℝ (φ.val ∘ wrap) (rep z)).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg ξ))) (inv_pos.mpr hD).le) (norm_nonneg ξ)).trans_eq
  field_simp

theorem motion_continuous (hX : IdealMotion (Icc a b) A ξ X) : ContinuousOn X (Icc a b) :=
  fun t ht => (hX t ht).continuousWithinAt

theorem probe_integrable (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (D : ℝ) (y : Torus) (φ : SpatialTest) :
    Integrable (fun t => deriv A t * probe D y ξ φ (X t)) (volume.restrict (Ioc a b)) := by
  apply (hA.intervalIntegrable_deriv.mul_continuousOn (g := probe D y ξ φ ∘ X) ?_).1
  rw [uIcc_of_le hab]
  exact (smooth_probe D y ξ φ).continuous.comp_continuousOn (motion_continuous hX)

def windowImpulse (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (D r : ℝ) (y : Torus) : Residual where
  toFun φ := 2 * Real.pi * r^3 * ∫ t in Ioc a b, deriv A t * probe D y ξ φ (X t)
  map_add' := by
    intro φ ψ
    have he (x) : probe D y ξ (φ+ψ) x = probe D y ξ φ x + probe D y ξ ψ x :=
      inner_add_right _ _ _
    simp only [he, mul_add]
    rw [integral_add (probe_integrable hab hX hA D y φ) (probe_integrable hab hX hA D y ψ), mul_add]
  map_smul' := by
    intro c φ
    have he (x) : probe D y ξ (c • φ) x = c * probe D y ξ φ x := real_inner_smul_right _ _ _
    simp only [he, mul_left_comm (deriv _ _) c, integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end CriticalNS.Pulse
