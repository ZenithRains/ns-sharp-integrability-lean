module

public import CriticalNS.Iteration.DampedAdjKernel
public import CriticalNS.Correction.DampedBoxMass
public import CriticalNS.Iteration.DampedLocalTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 移动局域算子的质量界

r、b、梯度均为单位坐标。积分始终采用 D 盒的物理体积。
ψ 为截断函数的时间导数，q 为半径对数导数。两种变化分别计价。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric
open scoped ContDiff

variable {D r b q A G H : ℝ} {ρ : Vec → ℝ} {u v : Slice} {χ ψ : Torus → ℝ}

theorem physicalL1_add (hD : 0 < D) (hu : SmoothSlice u) (hv : SmoothSlice v) :
    physicalL1 D (u + v) ≤ physicalL1 D u + physicalL1 D v := by
  simp only [physicalL1_boxVolume hD,Pi.add_apply]
  exact integral_norm_add_le hu.continuous hv.continuous _

theorem physicalL1_sub (hD : 0 < D) (hu : SmoothSlice u) (hv : SmoothSlice v) :
    physicalL1 D (u - v) ≤ physicalL1 D u + physicalL1 D v := by
  simpa only [sub_eq_add_neg,neg_one_smul,physicalL1,Pi.neg_apply,norm_neg] using
    physicalL1_add hD hu (hv.smul (-1))

theorem physicalL1_cutoffCross (hD : 0 < D) (hu : SmoothSlice u)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ x, ‖gradientX χ x‖ ≤ G) :
    physicalL1 D (cutoffCross χ u) ≤ G * localBoxMass D b u := by
  refine physicalL1_le_localBoxMass hD hu (cutoffCross_outside hc u) (fun x => ?_)
  rw [mul_comm]
  exact (norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _))

theorem AdjKernel.cross_mass (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (hg : ∀ x, ‖gradientX χ x‖ ≤ G) :
    physicalL1 D (unitAdj ρ (cutoffCross χ u)) ≤
      1/2 * (r/16+b) * mass ρ * G * localBoxMass D b u := by
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) h₀
  have hm := mass_nonneg ρ
  rw [mul_assoc _ G]
  exact (h.mass_bound hD hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u)).trans
    (mul_le_mul_of_nonneg_left (physicalL1_cutoffCross hD hu hc hg) (by positivity))

theorem physicalL1_unitLocal (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (hA : ∀ x, |χ x| ≤ A) (hG : ∀ x, ‖gradientX χ x‖ ≤ G) :
    physicalL1 D (unitLocal hr χ u) ≤
      (A + 1/2*(r/16+b)*G) * localBoxMass D b u := by
  have hi : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  have he := cutoffCross_outside hc u
  have hj := unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hu) he
  refine (physicalL1_add hD hi hj).trans ?_
  rw [add_mul]
  refine add_le_add (physicalL1_le_localBoxMass hD hu (fun x hx => by rw [hc x hx,zero_smul])
    (fun x => ?_)) ?_
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  rw [unitCurlAdj_eq_adj hr h₀ hb he]
  have h := (AdjKernel.center hr).cross_mass hD hr h₀ hb hχ hc hu hG
  rwa [show mass (density hr) = 1 from integral_norm_density hr,mul_one] at h

theorem unitLocalMotion_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (q : ℝ) (u : Slice) (x : Torus) (hx : b < flatDist x 0) :
    unitLocalMotion hr χ ψ q u x = 0 := by
  rw [unitLocalMotion,Pi.add_apply,unitLocal_outside hr h₀ hb hd u x hx,Pi.smul_apply,
    unitCurlAdjRate_eq_adj,(AdjKernel.rate hr).outside h₀ hb (cutoffCross_outside hc u) x hx,
    smul_zero,add_zero]

theorem unitLocalMotion_mass (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (hA : ∀ x, |ψ x| ≤ A) (hG : ∀ x, ‖gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖gradientX ψ x‖ ≤ H) (q : ℝ) :
    physicalL1 D (unitLocalMotion hr χ ψ q u) ≤
      (A + 1/2*(r/16+b)*(H + |q| * densityRateMass * G)) * localBoxMass D b u := by
  have hi := unitLocal_smooth hr h₀ hb hψ hd hu
  have hj := unitCurlAdjRate_smooth hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u)
  have he := (AdjKernel.rate hr).cross_mass hD hr h₀ hb hχ hc hu hG
  rw [mass_densityRate] at he
  refine (physicalL1_add hD hi (hj.smul q)).trans ?_
  rw [physicalL1_smul_eq,unitCurlAdjRate_eq_adj]
  exact (add_le_add (physicalL1_unitLocal hD hr h₀ hb hψ hd hu hA hH)
    (mul_le_mul_of_nonneg_left he (abs_nonneg q))).trans_eq (by ring)

theorem unitLocalMotion_ball (hD : 0 < D) (hr : 0 < r) (hb : r < 1/2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, r < flatDist x 0 → χ x = 0) (hd : ∀ x, r < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (hA : ∀ x, |ψ x| ≤ A) (hG : ∀ x, ‖gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖gradientX ψ x‖ ≤ H) (q : ℝ) :
    physicalL1 D (unitLocalMotion hr χ ψ q u) ≤
      (A + 17/32*r*(H + |q| * densityRateMass * G)) * localBoxMass D r u := by
  refine (unitLocalMotion_mass hD hr (div_le_self hr.le (by norm_num)) hb
    hχ hψ hc hd hu hA hG hH q).trans_eq ?_
  ring

end CriticalNS.Fourier
