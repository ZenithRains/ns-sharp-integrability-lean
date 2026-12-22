module

public import CriticalNS.Iteration.PulseScale
public import CriticalNS.Correction.DampedFrobenius
import CriticalNS.Correction.DampedFineProd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
中心运动吸收的常向量从输运速度中扣除。只对保留的漂移差使用均值估计，
因而散度的质量恰由速度质量和中心梯度矩控制。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real RealInnerProductSpace

variable {l r b A P F G : ℝ} {K : Hill.Kernel} {ξ : Vec} {u w : Slice}

def driftStress (y : Torus) (u w : Slice) :=
  outerTensor w (u - fun _ => u y) + outerTensor u w

theorem driftStress_split (y : Torus) (u w : Slice) :
    driftStress y u w + outerTensor w (fun _ => u y) = advectiveStress u w := by
  ext i j x
  simp only [driftStress, advectiveStress, outerTensor, Pi.add_apply, Pi.sub_apply, PiLp.sub_apply]
  ring

theorem centered_smooth (hu : SmoothSlice u) (y : Torus) :
    SmoothSlice (u - fun _ => u y) :=
  fun i => ContDiff.sub (hu i) contDiff_const

theorem centered_solenoidal (hu : SmoothSlice u) (hu₀ : divergenceX u = 0) (y : Torus) :
    divergenceX (u - fun _ => u y) = 0 := by
  have hc : SmoothSlice (fun _ => u y) := fun _ => contDiff_const
  rw [divergenceX_sub hu hc, hu₀]
  ext x
  simp [divergenceX, partialX]

theorem smooth_driftStress (hu : SmoothSlice u) (hw : SmoothSlice w) (y : Torus) :
    SmoothTensor (driftStress y u w) :=
  smoothTensor_add (smooth_outerTensor hw (centered_smooth hu y)) (smooth_outerTensor hu hw)

theorem div_driftStress (hu : SmoothSlice u) (hw : SmoothSlice w)
    (hu₀ : divergenceX u = 0) (hw₀ : divergenceX w = 0) (D : ℝ) (y : Torus) :
    physicalDiv D (driftStress y u w) =
      physicalAdvection D (u - fun _ => u y) w + physicalAdvection D w u := by
  have hc := centered_smooth hu y
  rw [driftStress, physicalDiv_add (smooth_outerTensor hw hc) (smooth_outerTensor hu hw),
    physicalDiv_outer hw hc (centered_solenoidal hu hu₀ y), physicalDiv_outer hu hw hw₀]

theorem norm_driftStress (hF : ∀ x, ‖u x‖ ≤ F) (w : Slice) (y x : Torus) :
    ‖tensorValue (driftStress y u w) x‖ ≤ 3 * F * ‖w x‖ := by
  have he : tensorValue (driftStress y u w) x =
      tensorValue (outerTensor w (u - fun _ => u y)) x + tensorValue (outerTensor u w) x := by
    ext i j
    rfl
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_outerTensor, norm_outerTensor, Pi.sub_apply]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (hF x) (hF y))) (norm_nonneg (w x)))
    (mul_le_mul_of_nonneg_right (hF x) (norm_nonneg (w x)))).trans_eq ?_
  ring

theorem norm_div_driftStress (hu : SmoothSlice u) (hw : SmoothSlice w)
    (hu₀ : divergenceX u = 0) (hw₀ : divergenceX w = 0)
    (hl : 0 < l) (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G) (y x : Torus) :
    ‖physicalDiv l⁻¹ (driftStress y u w) x‖ ≤
      G * (‖w x‖ + flatDist x y/l * ‖spatialGradient l⁻¹ w x‖) := by
  have hc := gradient_lipschitz (inv_pos.mpr hl) hu hG y x
  rw [flatDist_comm] at hc
  rw [div_driftStress hu hw hu₀ hw₀, Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  have had := norm_advection l⁻¹ (u - fun _ => u y) w x
  rw [Pi.sub_apply] at had
  have hwd := norm_advection l⁻¹ w u x
  refine (add_le_add (had.trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg (spatialGradient l⁻¹ w x)))) (hwd.trans
      (mul_le_mul_of_nonneg_left (hG x) (norm_nonneg (w x))))).trans_eq ?_
  ring

theorem drift_mass (hw : SmoothSlice w) (hF : ∀ x, ‖u x‖ ≤ F) (l : ℝ) (y : Torus) :
    tensorMass (boxVolume l) (driftStress y u w) ≤
      3*F * (∫ x, ‖w x‖ ∂boxVolume l) := by
  have hi : Integrable (fun x => ‖w x‖) (boxVolume l) :=
    hw.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.const_mul _) (ae_of_all _ (norm_driftStress hF w y))

theorem drift_div_mass (hu : SmoothSlice u) (hw : SmoothSlice w)
    (hu₀ : divergenceX u = 0) (hw₀ : divergenceX w = 0)
    (hl : 0 < l) (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G) (y : Torus) :
    physicalL1 l⁻¹ (physicalDiv l⁻¹ (driftStress y u w)) ≤
      G * ((∫ x, ‖w x‖ ∂boxVolume l) +
        (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ w x‖ ∂boxVolume l)) := by
  have hi : Integrable (fun x => ‖w x‖) (boxVolume l) :=
    hw.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun x => flatDist x y/l * ‖spatialGradient l⁻¹ w x‖) (boxVolume l) :=
    (((continuous_flatDist y).div_const l).mul (continuous_spatialGradient l⁻¹ hw).norm
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv, ← integral_add hi hj, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hi.add hj).const_mul _) (ae_of_all _ (norm_div_driftStress hu hw hu₀ hw₀ hl hG y))

theorem wave_solenoidal (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (y : Torus) (A : ℝ) : divergenceX (A • profile l r K ξ y) = 0 := by
  have hd : divergenceX (profile l r K ξ y) = 0 := by
    unfold profile
    simp only [sub_eq_add_neg, divergenceX_translate, periodVelocity_div (mul_pos hl hr) hk]
    rfl
  rw [divergenceX_smul (smooth_profile hl hr hk ξ y), hd]
  ext x
  simp

def waveMassCost (P L : ℝ) := 4*π * velocityCost * P * L

theorem wave_mass_bound {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (h₃ : |A| * r^3 ≤ P * τ b)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (y : Torus) :
    let v := A • profile l r K ξ y
    (∫ x, ‖v x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ v x‖ ∂boxVolume l) ≤
      waveMassCost P L * τ b := by
  have hv := velocityCost_pos
  refine (wave_mass_moment hl hr hr' hK hξ y A).trans
    ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*π*velocityCost))
    hL).trans_eq (by unfold waveMassCost; ring)

theorem wave_drift {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (h₃ : |A| * r^3 ≤ P * τ b)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L)
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ)))
    (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G * b^((7/5:ℝ))) (y : Torus) :
    let v := A • profile l r K ξ y
    let T := driftStress y u v
    tensorMass (boxVolume l) T ≤ 3*F * waveMassCost P L * b^(-(11/20:ℝ)) ∧
    physicalL1 l⁻¹ (physicalDiv l⁻¹ T) ≤ G * waveMassCost P L * b^(-(1/10:ℝ)) ∧
    |∫ x, ⟪u x,v x⟫ ∂boxVolume l| ≤ F * waveMassCost P L * b^(-(11/20:ℝ)) := by
  intro v T
  have ha := mul_pos hl hr
  have hk : l*r*K.rOut < 1/2 := by nlinarith
  have hv : SmoothSlice v := (smooth_profile hl hr hk ξ y).smul A
  have hv₀ : divergenceX v = 0 := wave_solenoidal hl hr hk ξ y A
  have hm := wave_mass_bound hl hr hr' hK hξ h₃ hL hlog y
  have hs : (∫ x, ‖v x‖ ∂boxVolume l) ≤ waveMassCost P L * τ b :=
    (le_add_of_nonneg_right (integral_nonneg (fun x =>
      mul_nonneg (div_nonneg (flatDist_nonneg x y) hl.le) (norm_nonneg _)))).trans hm
  have hF₀ := (norm_nonneg _).trans (hF 0)
  have hG₀ := (norm_nonneg _).trans (hG 0)
  obtain ⟨h₁,h₂,_⟩ := drift_exponents hb
  refine ⟨?_, ?_, ?_⟩
  · refine (drift_mass hv hF l y).trans
      ((mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hF₀)).trans_eq ?_)
    rw [← h₁]
    ring
  · refine (drift_div_mass hu hv hu₀ hv₀ hl hG y).trans
      ((mul_le_mul_of_nonneg_left hm hG₀).trans_eq ?_)
    rw [← h₂]
    ring
  · have he := inner_le_top (inv_pos.mpr hl) hv hF
    rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv] at he
    simp_rw [real_inner_comm (v _) (u _)]
    refine he.trans ((mul_le_mul_of_nonneg_right hs hF₀).trans_eq ?_)
    rw [← h₁]
    ring

end CriticalNS.Pulse
