module

public import Hexagon.HillMass
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Hill 涡外区的任意阶导数

用三阶负齐次的算子值场同时处理所有方向。常数只由单位球面上的
算子导数决定，不依赖于取向或半径。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Hill

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} {x ξ : Vec}

theorem dilation_jet (hr : 0 < r) (f : Vec → F) (j : ℕ) (y : Vec) :
    iteratedFDeriv ℝ j (fun z => f (r • z)) y = r^j • iteratedFDeriv ℝ j f (r • y) := by
  let g := (LinearEquiv.smulOfNeZero ℝ Vec r hr.ne').toContinuousLinearEquiv
  have h := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g y)) j
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at h
  refine h.trans ?_
  ext u
  change (iteratedFDeriv ℝ j f (r • y)) (fun i => r • u i) =
    r^j • iteratedFDeriv ℝ j f (r • y) u
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

theorem homogeneous_jet_decay {f : Vec → F} {m : ℕ}
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ f y)
    (hh : ∀ r : ℝ, 0 < r → ∀ y : Vec, f (r • y) = (r^m)⁻¹ • f y)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec, x ≠ 0 →
      ‖iteratedFDeriv ℝ j f x‖ ≤ C / ‖x‖^(m+j) := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ j f) (sphere (0:Vec) 1) := by
    intro y hy
    have hy₀ : y ≠ 0 := by intro h; simp [h] at hy
    exact ((hf _ hy₀).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hcont
  refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
  have hx' := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero hx'.ne') hx
  have hy₁ : y ∈ sphere (0:Vec) 1 := by simp [y,norm_smul,hx'.ne']
  have he := dilation_jet hx' f j y
  have hhom : (fun z => f (‖x‖ • z)) = (‖x‖^m)⁻¹ • f := funext (hh _ hx')
  have hd : ContDiffAt ℝ j f y := (hf _ hy).of_le (by simp)
  rw [hhom,iteratedFDeriv_const_smul_apply hd,show ‖x‖ • y = x from smul_inv_smul₀ hx'.ne' _] at he
  have he' := congrArg norm he
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖^m)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^j)] at he'
  rw [le_div_iff₀' (by positivity),pow_add,mul_assoc,← he',mul_inv_cancel_left₀ (by positivity)]
  exact (hC y hy₁).trans (le_max_left _ _)

def farField (x : Vec) : Vec →L[ℝ] Vec :=
  (-(1 / (2 * ‖x‖ ^ 3))) • ContinuousLinearMap.id ℝ Vec +
    (3 / (2 * ‖x‖ ^ 5)) • (innerSL ℝ x).smulRight x

theorem farField_apply (x ξ : Vec) :
    farField x ξ = (-(1 / (2 * ‖x‖ ^ 3))) • ξ + (3 / (2 * ‖x‖ ^ 5) * z ξ x) • x := by
  simp only [farField,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    smul_smul,z]

theorem farField_smooth (x : Vec) (hx : x ≠ 0) : ContDiffAt ℝ ∞ farField x := by
  have hh : ContDiffAt ℝ ∞ (innerSL ℝ (E := Vec)) x :=
    (innerSL ℝ (E := Vec) : Vec →L[ℝ] Vec →L[ℝ] ℝ).contDiff.contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun y : Vec => ‖y‖) x := contDiffAt_norm ℝ hx
  have hp := norm_pos_iff.mpr hx
  have h₁ : ContDiffAt ℝ ∞ (fun y : Vec => -(1/(2*‖y‖^3))) x :=
    (contDiffAt_const.div (contDiffAt_const.mul (hnorm.pow 3)) (by dsimp; positivity)).neg
  have h₂ : ContDiffAt ℝ ∞ (fun y : Vec => 3/(2*‖y‖^5)) x :=
    contDiffAt_const.div (contDiffAt_const.mul (hnorm.pow 5)) (by dsimp; positivity)
  exact (h₁.smul contDiffAt_const).add (h₂.smul (hh.smulRight contDiffAt_id))

theorem farField_scale (r : ℝ) (hr : 0 < r) (x : Vec) :
    farField (r • x) = (r^3)⁻¹ • farField x := by
  apply ContinuousLinearMap.ext
  intro ξ
  rw [smul_apply,farField_apply,farField_apply,z,z,real_inner_smul_left,
    norm_smul,Real.norm_of_nonneg hr.le,smul_add,smul_smul,smul_smul,smul_smul]
  congr 2 <;> field_simp

theorem farField_local (ξ : Vec) (hx : 1 < ‖x‖) :
    V ξ =ᶠ[𝓝 x] fun y => farField y ξ := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact (V_outside ξ (le_of_lt hy)).trans (farField_apply _ _).symm

theorem V_smooth_exterior (ξ : Vec) (hx : 1 < ‖x‖) : ContDiffAt ℝ ∞ (V ξ) x :=
  ((farField_smooth x (norm_pos_iff.mp (zero_lt_one.trans hx))).clm_apply
    contDiffAt_const).congr_of_eventuallyEq (farField_local ξ hx)

theorem V_exterior_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ξ x : Vec}, ‖ξ‖ = 1 → 1 < ‖x‖ →
      ‖iteratedFDeriv ℝ j (V ξ) x‖ ≤ C / ‖x‖^(3+j) := by
  obtain ⟨C,hC,hb⟩ := homogeneous_jet_decay farField_smooth farField_scale j
  refine ⟨C,hC,?_⟩
  intro ξ x hξ hx
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have h := norm_iteratedFDeriv_clm_apply_const (c := ξ) (n := j)
    (farField_smooth x hx₀) (by simp)
  rw [hξ,one_mul] at h
  rw [((farField_local ξ hx).iteratedFDeriv ℝ j).eq_of_nhds]
  exact h.trans (hb x hx₀)

end Hexagon.Hill
