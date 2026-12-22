module

public import CriticalNS.Iteration.PulseSlope
public import CriticalNS.Iteration.PulseStress
public import CriticalNS.Correction.RawEquation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
单脉冲的瞬时方程。平移速度中的常向量在输运张量内单列。
周期旅行公式消去自身方向导数，留下输入振幅导数与剖面误差的散度。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Damped CriticalNS.Scheme

variable {l r A A' : ℝ} {K : Hill.Kernel} {ξ : Vec} {M : TensorField} {u : Slice}

def movedTensor (p : Torus) (M : TensorField) : TensorField := fun i j x => M i j (x-p)

theorem smooth_movedTensor (hM : SmoothTensor M) (p : Torus) :
    SmoothTensor (movedTensor p M) := by
  intro i j
  unfold movedTensor
  simpa only [sub_eq_add_neg] using smooth_translate (hM i j) (-p)

theorem tensorDiv_moved (M : TensorField) (p : Torus) :
    tensorDiv (movedTensor p M) = fun x => tensorDiv M (x-p) := by
  ext x i
  rw [tensorDiv_apply, tensorDiv_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold movedTensor
  simp only [sub_eq_add_neg]
  exact congrFun (partialX_translate (M i j) (-p) j) x

theorem projected_moved (hM : SmoothTensor M) (l A : ℝ) (p : Torus) :
    leray (physicalDiv l⁻¹ (A • movedTensor p M)) =
      l • A • fun x => leray (tensorDiv M) (x-p) := by
  have hs := smoothTensor_smul (smooth_movedTensor hM p) A
  rw [physicalDiv, inv_inv, leray_smul hs.div, tensorDiv_smul (smooth_movedTensor hM p),
    leray_smul (smooth_movedTensor hM p).div, tensorDiv_moved]
  simp only [sub_eq_add_neg]
  rw [leray_translate hM.div]

theorem outer_profile (l r A : ℝ) (K : Hill.Kernel) (ξ : Vec) (p : Torus) :
    outerTensor (A • profile l r K ξ p) (A • profile l r K ξ p) =
      A^2 • movedTensor p (squareTensor (periodVelocity (l*r) K ξ)) := by
  ext i j x
  simp only [profile, squareTensor, movedTensor, outerTensor, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

theorem along_profile (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    along (A • ξ) (A • profile l r K ξ p) =
      A^2 • fun x => along ξ (periodVelocity (l*r) K ξ) (x-p) := by
  have hs := smooth_profile hl hr hk ξ p
  ext x i
  rw [along_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, along_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : partialX j (fun z => profile l r K ξ p z i) x =
      partialX j (fun z => periodVelocity (l*r) K ξ z i) (x-p) :=
    congrArg (fun f : Slice => f x i) (partialSlice_center _ _ j)
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, partialX_const_mul (hs i), he]
  ring

theorem profile_travel (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hξ : ‖ξ‖ = 1) (p : Torus) (A : ℝ) :
    let w := A • profile l r K ξ p
    leray (physicalDiv l⁻¹ (outerTensor w w)) =
      l • along (A • ξ) w + leray (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) := by
  have ha := mul_pos hl hr
  have h := sub_eq_iff_eq_add'.mp (periodic_travel_error ha hk hξ)
  dsimp only
  rw [outer_profile, projected_moved (smooth_squareTensor (smooth_periodVelocity ha hk ξ)),
    along_profile hl hr hk, show shiftedError l r K ξ p A =
      A^2 • movedTensor p (periodError (l*r) K ξ) by rfl,
    projected_moved (smooth_periodError ha hk hξ), h]
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_add]

def pulseTransport (u : Slice) (c : Vec) :=
  outerTensor u u + outerTensor u (fun _ => c)

theorem smooth_pulseTransport (hu : SmoothSlice u) (c : Vec) :
    SmoothTensor (pulseTransport u c) :=
  smoothTensor_add (smooth_outerTensor hu hu) (smooth_outerTensor hu (fun _ => contDiff_const))

theorem pulse_transport_div (hu : SmoothSlice u) (l : ℝ) (c : Vec) :
    physicalDiv l⁻¹ (pulseTransport u c) = physicalDiv l⁻¹ (outerTensor u u) + l • along c u := by
  have hc : SmoothSlice (fun _ => c) := fun _ => contDiff_const
  have he : outerTensor u (fun _ => c) = directionalTensor u c := by
    ext i j x
    exact mul_comm _ _
  rw [pulseTransport, physicalDiv_add (smooth_outerTensor hu hu) (smooth_outerTensor hu hc), he,
    physicalDiv, physicalDiv, tensorDiv_directionalTensor hu, inv_inv]

theorem along_add_direction (a c : Vec) (u : Slice) :
    along (a+c) u = along a u + along c u := by
  simp only [along, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

theorem pulse_equation (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hξ : ‖ξ‖ = 1) (p : Torus) (A A' : ℝ) (V : Slice) :
    let w := A • profile l r K ξ p
    leray (inputSlope l r K ξ p A A' V) +
      leray (physicalDiv l⁻¹ (pulseTransport w (V p))) =
    leray (A' • inputProfile l r K ξ p) +
      leray (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) := by
  intro w
  have hw : SmoothSlice w := (smooth_profile hl hr hk ξ p).smul A
  have hw₀ : leray w = w :=
    leray_eq_self (wave_mean hl hr hk ξ p A) (wave_solenoidal hl hr hk ξ p A)
  have hd : SmoothSlice (physicalDiv l⁻¹ (outerTensor w w)) :=
    (smooth_outerTensor hw hw).div.smul _
  have hi := inputProfile_smooth hl hr hk ξ p
  rw [pulse_transport_div hw, leray_add hd ((smooth_along hw _).smul l),
    leray_smul (smooth_along hw _), leray_along hw, hw₀,
    leray_inputSlope hl hr hk, leray_smul hi, inputProfile_leray hl hr hk,
    along_add_direction, smul_add]
  dsimp only [w]
  rw [profile_travel hl hr hk hξ p A]
  abel

theorem pulse_equation_pair (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hξ : ‖ξ‖ = 1) (p : Torus) (A A' : ℝ) (V : Slice) (φ : SpatialTest) :
    let w := A • profile l r K ξ p
    boxPair l⁻¹ φ (leray (inputSlope l r K ξ p A A' V)) +
      boxPair l⁻¹ φ (physicalDiv l⁻¹ (pulseTransport w (V p))) =
    boxPair l⁻¹ φ (A' • inputProfile l r K ξ p) +
      boxPair l⁻¹ φ (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) := by
  intro w
  have hw : SmoothSlice w := (smooth_profile hl hr hk ξ p).smul A
  have hZ := smooth_inputSlope hl hr hk ξ p A A' V
  have hT : SmoothSlice (physicalDiv l⁻¹ (pulseTransport w (V p))) :=
    (smooth_pulseTransport hw _).div.smul _
  have hQ : SmoothSlice (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) :=
    (smooth_shiftedError hl hr hk hξ p A).div.smul _
  have hI := (inputProfile_smooth hl hr hk ξ p).smul A'
  have he := congrArg (boxPair l⁻¹ φ) (pulse_equation hl hr hk hξ p A A' V)
  rw [boxPair_add _ _ (smooth_leray hZ) (smooth_leray hT),
    boxPair_add _ _ (smooth_leray hI) (smooth_leray hQ), boxPair_leray (inv_pos.mpr hl) _ hT,
    boxPair_leray (inv_pos.mpr hl) _ hI, boxPair_leray (inv_pos.mpr hl) _ hQ] at he
  exact he

end CriticalNS.Pulse
