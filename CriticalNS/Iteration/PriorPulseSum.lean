module

public import CriticalNS.Iteration.PulseMixScale
public import CriticalNS.Correction.DampedEnergy
public import CriticalNS.Correction.DampedVelocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旧脉冲按整条轨道的半径分类。大核控制漂移及导数，小核按各自对数控制物理质量。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {κ : Type} {I : Finset κ} {v : κ → Slice}
  {K : κ → Hill.Kernel} {ξ : κ → Vec} {X : κ → Torus} {r A S J : κ → ℝ}
  {b l Z D : ℝ}

theorem spatialGradient_finset (hv : ∀ i ∈ I, SmoothSlice (v i)) (D : ℝ) :
    spatialGradient D (∑ i ∈ I, v i) = ∑ i ∈ I, spatialGradient D (v i) := by
  rw [← I.sum_attach v,← I.sum_attach (fun i => spatialGradient D (v i))]
  exact spatialGradient_sum (U := fun i : ↥I => v i) (fun i => hv i i.2) D

theorem divergenceX_finset (hv : ∀ i ∈ I, SmoothSlice (v i)) :
    divergenceX (∑ i ∈ I, v i) = ∑ i ∈ I, divergenceX (v i) := by
  rw [← I.sum_attach v,← I.sum_attach (fun i => divergenceX (v i))]
  exact divergenceX_sum (V := fun i : ↥I => v i) (fun i => hv i i.2)

theorem waves_solenoidal (hl : 0 < l) (hr : ∀ i ∈ I, 0 < r i)
    (hs : ∀ i ∈ I, l*r i ≤ 1/100) (hK : ∀ i ∈ I, (K i).rOut ≤ 1)
    (ξ : κ → Vec) (X : κ → Torus) (A : κ → ℝ) :
    divergenceX (∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)) = 0 := by
  rw [divergenceX_finset (smooth_wave_family (a := A) hl hr hs hK ξ X)]
  exact Finset.sum_eq_zero fun i hi => wave_solenoidal hl (hr i hi)
    (by nlinarith [mul_pos hl (hr i hi),hs i hi,hK i hi] : l*r i*(K i).rOut < 1/2) _ _ _

theorem broad_amplitude {a s : ℝ} (hb : 0 < b)
    (hs : b^(-(9/20:ℝ)) ≤ s) (ha : |a| * s ≤ Z * √b) :
    |a| ≤ Z * b^((19/20:ℝ)) ∧ |a| / s ≤ Z * b^((7/5:ℝ)) := by
  have h := (Real.rpow_pos_of_pos hb (-(9/20:ℝ))).trans_le hs
  have hZ := nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg a) h.le).trans ha)
    (Real.sqrt_pos.mpr hb)
  have h₁ : |a| ≤ Z * b^((19/20:ℝ)) := by
    rw [← mul_le_mul_iff_left₀ h,mul_assoc]
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ hZ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos hb _).le)
    rw [← Real.rpow_add hb,Real.sqrt_eq_rpow]
    norm_num
  refine ⟨h₁,(div_le_iff₀ h).mpr ?_⟩
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hZ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos hb _).le)
  rw [← Real.rpow_add hb]
  norm_num

theorem broad_wave {s a : ℝ} {η : Vec} {k : Hill.Kernel}
    (hl : 0 < l) (hb : 0 < b) (hs : b^(-(9/20:ℝ)) ≤ s) (hs' : l*s ≤ 1/100)
    (hk : k.rOut ≤ 1) (hη : ‖η‖ = 1) (ha : |a| * s ≤ Z * √b) (y x : Torus) :
    let u := a • profile l s k η y
    ‖u x‖ ≤ valueTailCost greenCost * (Z * b^((19/20:ℝ))) ∧
    ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * (Z * b^((7/5:ℝ))) := by
  obtain ⟨h₁,h₂⟩ := wave_top hl ((Real.rpow_pos_of_pos hb _).trans_le hs) hs' hk hη y a x
  obtain ⟨ha₁,ha₂⟩ := broad_amplitude hb hs ha
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left ha₁ value_cost_pos.le),
    h₂.trans (mul_le_mul_of_nonneg_left ha₂ gradient_cost_pos.le)⟩

theorem broad_sum (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, b^(-(9/20:ℝ)) ≤ r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (ha : ∀ i ∈ I, |A i| * r i ≤ S i * √b)
    (hz : ∑ i ∈ I, S i ≤ Z) (X : κ → Torus) (x : Torus) :
    let u := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)
    ‖u x‖ ≤ valueTailCost greenCost * Z * b^((19/20:ℝ)) ∧
    ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * Z * b^((7/5:ℝ)) := by
  have hu := smooth_wave_family (a := A) hl
    (fun i hi => (Real.rpow_pos_of_pos hb _).trans_le (hr i hi)) hs hK ξ X
  have h i hi := broad_wave hl hb (hr i hi) (hs i hi) (hK i hi) (hξ i hi) (ha i hi) (X i) x
  dsimp only
  rw [spatialGradient_finset hu]
  simp only [Finset.sum_apply]
  constructor
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => (h i hi).1).trans ?_)
    rw [← Finset.mul_sum,← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz value_cost_pos.le)
      (Real.rpow_pos_of_pos hb _).le
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => (h i hi).2).trans ?_)
    rw [← Finset.mul_sum,← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz gradient_cost_pos.le)
      (Real.rpow_pos_of_pos hb _).le

theorem small_wave_mass {s a L : ℝ} {η : Vec} {k : Hill.Kernel}
    (hl : 0 < l) (hb : 0 < b) (hs : 0 < s) (hs' : l*s ≤ 1/100)
    (hk : k.rOut ≤ 1) (hη : ‖η‖ = 1) (hs₀ : s ≤ b^(-(9/20:ℝ)))
    (ha : |a| * s ≤ Z * √b) (hL : 0 ≤ L) (hj : profileLog (l*s) ≤ L) (y : Torus) :
    let u := a • profile l s k η y
    (∫ x, ‖u x‖ ∂boxVolume l) ≤ 4*π * velocityCost * (Z * L) * b^(-(2/5:ℝ)) ∧
    (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤ profileSlopeCost * Z * b^((1/20:ℝ)) := by
  have hu := velocityCost_pos
  have hg := profileSlopeCost_pos
  obtain ⟨h₃,h₂⟩ := prior_moments hb hs hs₀ ha
  rw [Real.sqrt_eq_rpow,← Real.rpow_add hb,show (1/2:ℝ) + -(18/20) = -(2/5) by norm_num] at h₃
  intro u
  constructor
  · refine (le_add_of_nonneg_right (integral_nonneg (μ := boxVolume l) (fun x =>
      mul_nonneg (div_nonneg (flatDist_nonneg x y) hl.le)
        (norm_nonneg (spatialGradient l⁻¹ u x))))).trans
      ((wave_mass_moment hl hs hs' hk hη y a).trans ?_)
    refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ 4*π*velocityCost)) hL).trans_eq ?_
    ring
  · refine (wave_gradient_mass hl hs hs' hk hη y a).trans ?_
    refine (mul_le_of_le_one_right (by positivity) ?_).trans ?_
    · exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr
        (by linarith [mul_pos hl hs]))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ hg.le

theorem small_sum (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (hs₀ : ∀ i ∈ I, r i ≤ b^(-(9/20:ℝ)))
    (ha : ∀ i ∈ I, |A i| * r i ≤ S i * √b)
    (hj : ∀ i ∈ I, 0 ≤ J i ∧ profileLog (l*r i) ≤ J i)
    (X : κ → Torus) :
    let u := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)
    (∫ x, ‖u x‖ ∂boxVolume l) ≤
      4*π * velocityCost * (∑ i ∈ I, S i * J i) * b^(-(2/5:ℝ)) ∧
    (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      profileSlopeCost * (∑ i ∈ I, S i) * b^((1/20:ℝ)) := by
  have hu := smooth_wave_family (a := A) hl hr hs hK ξ X
  have h i hi := small_wave_mass hl hb (hr i hi) (hs i hi) (hK i hi) (hξ i hi)
    (hs₀ i hi) (ha i hi) (hj i hi).1 (hj i hi).2 (X i)
  dsimp only
  rw [spatialGradient_finset hu]
  simp only [Finset.sum_apply]
  constructor
  · refine (integral_norm_finset_le (fun i hi => (hu i hi).continuous) _).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (h i hi).1
  · refine (integral_norm_finset_le (fun i hi => continuous_spatialGradient l⁻¹ (hu i hi)) _).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (h i hi).2

theorem small_sum_uniform {L : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (hs₀ : ∀ i ∈ I, r i ≤ b^(-(9/20:ℝ)))
    (ha : ∀ i ∈ I, |A i| * r i ≤ S i * √b)
    (hz : ∑ i ∈ I, S i ≤ Z) (hL : 0 ≤ L) (hj : ∀ i ∈ I, profileLog (l*r i) ≤ L)
    (X : κ → Torus) :
    let u := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)
    (∫ x, ‖u x‖ ∂boxVolume l) ≤ 4*π * velocityCost * (Z*L) * b^(-(2/5:ℝ)) ∧
    (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤ profileSlopeCost * Z * b^((1/20:ℝ)) := by
  obtain ⟨hm,hg⟩ := small_sum (J := fun _ => L) hl hb hr hs hK hξ hs₀ ha
    (fun i hi => ⟨hL,hj i hi⟩) X
  have hv := velocityCost_pos
  rw [← Finset.sum_mul] at hm
  exact ⟨hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz hL) (by positivity)) (Real.rpow_pos_of_pos hb _).le),
    hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz profileSlopeCost_pos.le)
      (Real.rpow_pos_of_pos hb _).le)⟩

end CriticalNS.Pulse
