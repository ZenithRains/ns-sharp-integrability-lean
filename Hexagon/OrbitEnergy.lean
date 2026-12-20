module

public import Hexagon.FinitePulseEnergy
public import Hexagon.PulsePairing
public import Hexagon.PulseDefectScale
public import Hexagon.OrbitHill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
旋转轨道的配对与自能。等变场只需测试一个代表；
两个轨道的交叉和只需枚举 24 个相对旋转，完整保留各重数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse
open MeasureTheory Chart Hexagon.Fourier Hill Scale Rotations
open scoped Real RealInnerProductSpace

variable {l r s b A B P Q F E T : ℝ} {K K' : Hill.Kernel}
  {ξ η : Vec} {u v : Slice} {x y : Torus}

theorem energyPair_push (hl : 0 < l) (g : Gamma) (u v : Slice) :
    energyPair l (push g u) (push g v) = energyPair l u v := by
  simp only [energyPair, integral_boxVolume hl, push, rotate_inner]
  rw [integral_act g⁻¹ (fun x => ⟪u x, v x⟫)]

theorem energyPair_equivariant (hl : 0 < l) (he : Equivariant u) (g : Gamma) (v : Slice) :
    energyPair l u (push g v) = energyPair l u v := by
  have h := energyPair_push hl g u v
  rwa [(equivariant_iff_push u).mp he g] at h

theorem energyPair_orbit (hl : 0 < l) (hu : SmoothSlice u) (hv : SmoothSlice v)
    (he : Equivariant u) :
    energyPair l u (orbit v) = 24 * energyPair l u v := by
  have hs : orbit v = ∑ g, push g v := by ext x : 1; simp [orbit, Finset.sum_apply]
  rw [hs, energyPair_sum_right hu (fun g _ => smooth_push hv g)]
  simp only [energyPair_equivariant hl he, Finset.sum_const, Finset.card_univ, card_gamma,
    nsmul_eq_mul]
  norm_num

theorem energyPair_orbits (hl : 0 < l) (hu : SmoothSlice u) (hv : SmoothSlice v) :
    energyPair l (orbit u) (orbit v) = 24 * ∑ g, energyPair l (push g u) v := by
  have hs : orbit u = ∑ g, push g u := by ext x : 1; simp [orbit, Finset.sum_apply]
  rw [energyPair_orbit hl (smooth_orbit hu) hv (orbit_equivariant u), hs,
    energyPair_sum_left (fun g _ => smooth_push hu g) hv]

theorem orbit_square (hl : 0 < l) (hu : SmoothSlice u) :
    (∫ z, ‖orbit u z‖^2 ∂boxVolume l) =
      24 * ((∫ z, ‖u z‖^2 ∂boxVolume l) +
      ∑ g ∈ Finset.univ.erase (1 : Gamma), energyPair l (push g u) u) := by
  rw [← energyPair_self, energyPair_orbits hl hu hu,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1:Gamma)), push_one, energyPair_self]

theorem orbit_energy_error (hl : 0 < l) (hu : SmoothSlice u)
    (he : |(∫ z, ‖u z‖^2 ∂boxVolume l) - F| ≤ E)
    (hc : ∀ g : Gamma, g ≠ 1 → |energyPair l (push g u) u| ≤ T) :
    |(∫ z, ‖orbit u z‖^2 ∂boxVolume l) - 24 * F| ≤ 24 * (E + 23 * T) := by
  rw [orbit_square hl hu, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 24),
    add_sub_right_comm]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add he ((Finset.abs_sum_le_sum_abs _ _).trans ?_))) (by norm_num)
  refine (Finset.sum_le_sum fun g hg => hc g (Finset.ne_of_mem_erase hg)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_gamma, nsmul_eq_mul]
  norm_num

theorem orbits_pair_bound (hl : 0 < l) (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hc : ∀ g : Gamma, |energyPair l (push g u) v| ≤ T) :
    |energyPair l (orbit u) (orbit v)| ≤ 24 * (24 * T) := by
  rw [energyPair_orbits hl hu hv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 24)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  refine (Finset.sum_le_sum fun g _ => hc g).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_gamma, nsmul_eq_mul]
  norm_num

theorem push_profile (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hK : ∀ g : Gamma, ∀ z, K.normed volume (rotate g z) = K.normed volume z)
    (ξ : Vec) (x : Torus) (A : ℝ) (g : Gamma) :
    push g (A • profile l r K ξ x) = A • profile l r K (rotate g ξ) (act g x) := by
  have he := push_translated g (periodVelocity (l*r) K ξ) x A
  rw [periodVelocity_push g (mul_pos hl hr) hk (hK g)] at he
  exact he

theorem profile_orbit (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hK : ∀ g : Gamma, ∀ z, K.normed volume (rotate g z) = K.normed volume z)
    (ξ : Vec) (x : Torus) (A : ℝ) :
    pulseOrbit (periodVelocity (l*r) K) ξ x A = orbit (A • profile l r K ξ x) :=
  pulseOrbit_eq (fun g => periodVelocity_push g (mul_pos hl hr) hk (hK g) ξ) x A

theorem orbit_profile_local_pair (hl : 0 < l) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2)
    (hK : ∀ g : Gamma, ∀ z, K.normed volume (rotate g z) = K.normed volume z)
    (hξ : ‖ξ‖ = 1) (hu : SmoothSlice u) (he : Equivariant u) (hd : divergenceX u = 0)
    (hF : ∀ t, flatDist t x < l*r*(1+K.rOut) → ‖u t‖ ≤ F) (A : ℝ) :
    |energyPair l u (pulseOrbit (periodVelocity (l*r) K) ξ x A)| ≤
      24 * (2*π * (|A| * r^3) * F) := by
  have hk' : l*r*K.rOut < 1/2 := by linarith [mul_pos hl hr]
  rw [profile_orbit hl hr hk' hK, energyPair_orbit hl hu
    ((smooth_profile hl hr hk' ξ x).smul A) he, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 24)]
  exact mul_le_mul_of_nonneg_left
    (local_pair_bound hl hr hk hξ hu he.integral_eq_zero hd hF A) (by norm_num)

theorem orbit_profile_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1)
    (hrot : ∀ g : Gamma, ∀ z, K.normed volume (rotate g z) = K.normed volume z)
    (hξ : ‖ξ‖ = 1) (hcore : r*(1+K.rOut) ≤ separation b/2)
    (hsep : ∀ g : Gamma, g ≠ 1 → l * separation b ≤ flatDist x (act g x))
    (hA : |A| * r^3 ≤ P * τ b) :
    |(∫ t, ‖pulseOrbit (periodVelocity (l*r) K) ξ x A t‖^2 ∂boxVolume l) -
      nominal orbitCount CV r A| ≤
      24 * (A^2 * r^3 * (smoothingEnergyCost*K.rOut^2 + periodicEnergyCost greenCost * (l*r)^3) +
        23 * (crossValueCost * P * P * b^(-(27/10:ℝ)))) := by
  have ha := mul_pos hl hr
  have hk : l*r*K.rOut < 1/2 := by nlinarith
  have hk' : l*r*(1+K.rOut) < 1/2 := by nlinarith
  have hn : nominal orbitCount CV r A = 24*(CV*r^3*A^2) := by
    rw [nominal, orbitCount_eq]
    norm_num
    ring
  rw [profile_orbit hl hr hk hrot, hn]
  refine orbit_energy_error hl ((smooth_profile hl hr hk ξ x).smul A)
    (profile_energy hl hr hr' hK hξ x A) ?_
  intro g hg
  rw [push_profile hl hr hk hrot]
  have he : ‖rotate g ξ‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hξ
  exact new_pair_energy hl hb hr hk' hξ hr hr' hK he hcore (hsep g hg) hA hA

theorem orbit_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2)
    (hrot : ∀ g : Gamma, ∀ z, K.normed volume (rotate g z) = K.normed volume z)
    (hξ : ‖ξ‖ = 1) (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1)
    (hrot' : ∀ g : Gamma, ∀ z, K'.normed volume (rotate g z) = K'.normed volume z)
    (hη : ‖η‖ = 1) (hcore : r*(1+K.rOut) ≤ separation b/2)
    (hsep : ∀ g : Gamma, l * separation b ≤ flatDist x (act g y))
    (hA : |A| * r^3 ≤ P * τ b) (hB : |B| * s^3 ≤ Q * τ b) :
    |energyPair l (pulseOrbit (periodVelocity (l*s) K') η y B)
      (pulseOrbit (periodVelocity (l*r) K) ξ x A)| ≤
      24 * (24 * (crossValueCost * P * Q * b^(-(27/10:ℝ)))) := by
  have hki : l*r*K.rOut < 1/2 := by linarith [mul_pos hl hr]
  have hkj : l*s*K'.rOut < 1/2 := by nlinarith [mul_pos hl hs]
  rw [profile_orbit hl hs hkj hrot', profile_orbit hl hr hki hrot]
  refine orbits_pair_bound hl ((smooth_profile hl hs hkj η y).smul B)
    ((smooth_profile hl hr hki ξ x).smul A) fun g => ?_
  rw [push_profile hl hs hkj hrot']
  have he : ‖rotate g η‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hη
  exact new_pair_energy hl hb hr hk hξ hs hs' hK' he hcore (hsep g) hA hB

end Hexagon.Pulse
