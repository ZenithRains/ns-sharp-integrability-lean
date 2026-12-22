module

public import CriticalNS.Iteration.PulseAssembly
public import CriticalNS.Correction.DampedRaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 直接配对低通后的点力与真实紧支撑输入。低通误差在理想中心计算，
位移代价只需原测试函数的 Lipschitz 常数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Scale Hill
open scoped Real RealInnerProductSpace ENNReal

variable {μ : Measure Torus} {u : Slice} {ξ : Vec} {l D r A h R : ℝ}
    {K : Hill.Kernel} {p y : Torus}

theorem impulse_mass_error {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {u φ : X → V} {m a : V} {R : ℝ}
    (hu : Integrable u μ) (hm : (∫ x, u x ∂μ) = m)
    (hp : Integrable (fun x => ⟪φ x,u x⟫) μ)
    (hr : ∀ᵐ x ∂μ, u x ≠ 0 → ‖φ x - a‖ ≤ R) :
    |(∫ x, ⟪φ x,u x⟫ ∂μ) - ⟪a,m⟫| ≤ R * (∫ x, ‖u x‖ ∂μ) := by
  have hi : Integrable (fun x => ⟪a,u x⟫) μ := (innerSL ℝ a).integrable_comp hu
  rw [← hm,← integral_inner hu,← integral_sub hp hi,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hu.norm.const_mul R)
  filter_upwards [hr] with x hx
  by_cases hz : u x = 0
  · simp [hz]
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx hz) (norm_nonneg _))

theorem inputProfile_integral (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    (∫ x, (A • inputProfile l r K ξ p) x ∂boxVolume l) = (2*π*r^3*A) • ξ := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  simp only [Pi.smul_apply, inputProfile]
  rw [integral_smul,boxVolume,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_sub_right_eq_self,integral_periodInput (mul_pos hl hr)]
  simp only [smul_smul]
  congr 1
  field_simp

theorem impulse_test_error (hh : 0 < h) (hu : Integrable u μ)
    (hm : (∫ x, u x ∂μ) = A • ξ) (φ : SpatialTest)
    (hr : ∀ᵐ x ∂μ, u x ≠ 0 → ‖φ.val x - (lowTest hh φ).val y‖ ≤ R) :
    |(forceAction μ u hu - lowResidual hh (projectForce (A • forceAt y ξ))) φ| ≤
      R * (∫ x, ‖u x‖ ∂μ) := by
  change |(∫ x, ⟪φ.val x,u x⟫ ∂μ) - A * ⟪ξ,(lowTest hh φ).val y⟫| ≤ _
  rw [real_inner_comm _ ξ,← real_inner_smul_right]
  exact impulse_mass_error hu hm (integrable_inner_continuous (test_smooth φ).continuous hu) hr

theorem impulse_force (hh : 0 < h) (hu : Integrable u μ)
    (hm : (∫ x, u x ∂μ) = A • ξ) (y : Torus) :
    forceNorm (forceAction μ u hu - lowResidual hh (projectForce (A • forceAt y ξ))) ≤
      ENNReal.ofReal ((1+lowMass) * (∫ x, ‖u x‖ ∂μ)) := by
  refine (forceNorm_le_iff (mul_nonneg (add_nonneg zero_le_one lowMass_pos.le)
    (integral_nonneg fun _ => norm_nonneg _))).mpr fun φ hφ => impulse_test_error hh hu hm φ ?_
  apply Eventually.of_forall
  intro x _
  rw [lowTest_eq]
  apply (norm_sub_le _ _).trans
  have h₀ := (finite_lowSymbol hh).norm_vector_le (test_smooth φ).integrable (ae_of_all _ hφ) y
  rw [mul_one] at h₀
  exact add_le_add (hφ x) (h₀.trans (integral_abs_low hh))

theorem impulse_stress (hh : 0 < h) (hD : 0 < D) (hu : Integrable u μ)
    (hm : (∫ x, u x ∂μ) = A • ξ) (hR : 0 ≤ R)
    (hs : ∀ᵐ x ∂μ, u x ≠ 0 → D * flatDist y x ≤ R) :
    stressNorm D (forceAction μ u hu - lowResidual hh (projectForce (A • forceAt y ξ))) ≤
      ENNReal.ofReal ((R + lowMoment*h*D) * (∫ x, ‖u x‖ ∂μ)) := by
  have hc := lowMoment_pos
  refine (stressNorm_le_iff (mul_nonneg (by positivity : 0 ≤ R + lowMoment*h*D)
    (integral_nonneg fun _ => norm_nonneg _))).mpr fun φ hφ => impulse_test_error hh hu hm φ ?_
  filter_upwards [hs] with x hx
  intro hu'
  have hl := gradient_lipschitz hD (test_smooth φ) hφ
  have hp := hl y x
  rw [mul_one] at hp
  rw [lowTest_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (φ.val y) _).trans
    (add_le_add (hp.trans (hx hu')) ?_)
  rw [norm_sub_rev]
  exact (norm_low_sub_le hh (test_smooth φ).integrable (mul_nonneg hD.le zero_le_one)
    hl y).trans_eq (by unfold lowMoment; ring)

def impulseMass (r A : ℝ) := 2*π*(|A| * r^3)

def modulationRadius (l r : ℝ) (K : Hill.Kernel) (p y : Torus) :=
  r*(1+K.rOut) + l⁻¹ * flatDist y p

theorem modulationRadius_nonneg (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel) (p y : Torus) :
    0 ≤ modulationRadius l r K p y := by
  have hk := K.rOut_pos
  exact add_nonneg (by positivity) (mul_nonneg (inv_pos.mpr hl).le (flatDist_nonneg _ _))

theorem inputProfile_modulationRadius (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel) (ξ : Vec)
    (p y : Torus) (A : ℝ) {x : Torus} (hx : (A • inputProfile l r K ξ p) x ≠ 0) :
    l⁻¹ * flatDist y x ≤ modulationRadius l r K p y := by
  have hs : flatDist p x ≤ l*r*(1+K.rOut) := by
    rw [flatDist_comm]
    exact le_of_not_ge fun h => hx (by rw [Pi.smul_apply,inputProfile_zero hl hr K ξ p x h,smul_zero])
  refine (mul_le_mul_of_nonneg_left ((flatDist_triangle y p x).trans
    (add_le_add le_rfl hs)) (inv_pos.mpr hl).le).trans_eq ?_
  unfold modulationRadius
  field_simp
  ring

theorem profile_modulation (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hh : 0 < h) (y : Torus)
    (hu : SmoothSlice (A • inputProfile l r K ξ p)) :
    let G := sliceResidual l⁻¹ hu -
      lowResidual hh (projectForce ((2*π*r^3*A) • forceAt y ξ))
    forceNorm G ≤ ENNReal.ofReal ((1+lowMass) * impulseMass r A) ∧
    stressNorm l⁻¹ G ≤ ENNReal.ofReal
      ((modulationRadius l r K p y + lowMoment*h*l⁻¹) * impulseMass r A) := by
  have hm : (∫ x, (A • inputProfile l r K ξ p) x ∂boxVolume (l⁻¹)⁻¹) = (2*π*r^3*A) • ξ := by
    rw [inv_inv,inputProfile_integral hl hr]
  have hv : (∫ x, ‖(A • inputProfile l r K ξ p) x‖ ∂boxVolume (l⁻¹)⁻¹) = impulseMass r A := by
    rw [inv_inv,inputProfile_mass hl hr hk hξ,impulseMass]
  intro G
  rw [← hv]
  exact ⟨impulse_force hh (smooth_integrable_finite hu) hm y,
    impulse_stress hh (inv_pos.mpr hl) (smooth_integrable_finite hu) hm
      (modulationRadius_nonneg hl hr K p y) (ae_of_all _ fun _ =>
        inputProfile_modulationRadius hl hr K ξ p y A)⟩

end CriticalNS.Pulse
