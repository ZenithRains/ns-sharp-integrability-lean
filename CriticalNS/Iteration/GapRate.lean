module

public import CriticalNS.Iteration.KineticRate
public import CriticalNS.Iteration.LocalVelocity
public import CriticalNS.Iteration.DampedRescale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旧解的能量差商。用无散场自身测试，在速度和涡量的叉乘中逐点消去输运。直接使用速度的上界和拉普拉斯的物理质量。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale
open scoped RealInnerProductSpace NNReal

variable {D ν r M b a : ℝ} {u X : Slice} {F : Residual}

theorem StepEquation.self_test (h : StepEquation D ν u X F) (hD : 0 < D)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) (hX : SmoothSlice X)
    (hm : (∫ x, u x ∂dx) = 0) :
    let φ := (⟨u,(mem_projectedTests u).mpr ⟨hu,hm,hd⟩⟩ : SpatialTest)
    F φ = (∫ x, ⟪u x,X x⟫ ∂boxVolume D⁻¹) -
      ν * (∫ x, ⟪u x,physicalLaplace D u x⟫ ∂boxVolume D⁻¹) := by
  intro φ
  have hs : SmoothSlice (physicalDiv D (outerTensor u u)) := (smooth_outerTensor hu hu).div.smul _
  have hz : boxPair D φ (lamb D u u) = 0 := by
    change (∫ x, ⟪u x,lamb D u u x⟫ ∂boxVolume D⁻¹) = 0
    simp only [lamb_orthogonal,integral_zero]
  rw [h φ,momentum,boxPair_add D φ (hX.sub ((smooth_physicalLaplace hu _).smul _)) hs,
    boxPair_square hD φ hu hd,hz,add_zero,boxPair_sub D φ hX ((smooth_physicalLaplace hu _).smul _),
    boxPair_smul]
  rfl

theorem StepEquation.work (h : StepEquation D ν u X F) (hD : 0 < D)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) (hX : SmoothSlice X)
    (hm : (∫ x, u x ∂dx) = 0) (hb : ∀ x, ‖u x‖ ≤ M)
    (hr : 0 ≤ r) (hf : forceNorm F ≤ ENNReal.ofReal r) :
    |∫ x, ⟪u x,X x⟫ ∂boxVolume D⁻¹| ≤
      (r + |ν| * physicalL1 D (physicalLaplace D u)) * M := by
  let φ : SpatialTest := ⟨u,(mem_projectedTests u).mpr ⟨hu,hm,hd⟩⟩
  have hh := forceNorm_bound hr hf φ hb
  have hΔ := inner_le_top hD (smooth_physicalLaplace hu D) hb
  have he (x y : Vec) : ⟪x,y⟫ = ⟪y,x⟫ := real_inner_comm _ _
  simp_rw [he (physicalLaplace D u _)] at hΔ
  have heq := h.self_test hD hu hd hX hm
  dsimp only at heq
  rw [eq_add_of_sub_eq heq.symm,add_mul,mul_assoc]
  refine (abs_add_le _ _).trans (add_le_add hh ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)

theorem physicalEnergy_rate {v H : Velocity} {F : ℝ → Residual} (hD : 0 < D) (hb : 0 < b)
    (hv : ∀ t, SmoothSlice (v t)) (hd : ∀ t, divergenceX (v t) = 0)
    (hm : ∀ t, (∫ x, v t x ∂dx) = 0)
    (hM : 0 ≤ M) (hu : ∀ t x, ‖v t x‖ ≤ M)
    (hl : ∀ s t, TimeLipschitzOn v s t)
    (hΔ : ∀ t, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hr : 0 ≤ r) (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r)
    (hh : ∀ᵐ t, SmoothSlice (H t) ∧
      (∀ᵐ x ∂boxVolume D⁻¹, HasDerivAt (fun s => v s x) (H t x) t) ∧
      StepEquation D (√b)⁻¹ (v t) (H t) (F t)) (s t : ℝ) :
    |physicalEnergy D (v s) - physicalEnergy D (v t)| ≤ 2*(r+1)*M * |s-t| := by
  refine abs_sub_le_of_ae_rate (kinetic_ac (μ := boxVolume D⁻¹) hM hv hu hl) ?_ s t
  filter_upwards [hf,hh] with t hf ht
  obtain ⟨hH,hder,he⟩ := ht
  have hw := he.work hD (hv _) (hd _) hH (hm _) (hu t) hr hf
  rw [physicalL1_laplace hD,abs_of_pos (by positivity : 0 < (√b)⁻¹)] at hw
  have h₁ := (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
    (show D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b * 1 by simpa using hΔ t)
  rw [(kinetic_derivative hM hv hu hl hH hder).deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right h₁ _) hM)) zero_le_two


end CriticalNS.Scheme
