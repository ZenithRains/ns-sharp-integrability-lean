module

public import CriticalNS.Iteration.DampedLinearCut
public import CriticalNS.Iteration.DampedMovingGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 线性交换子逐带界

保留精确最大值及两种质量的最小值。用于求和的简式保留
原始 d⁻¹，零阶项与方向导数项只使用一次联合预算。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Bogovskii Pulse Rotations MeasureTheory Set Scale
open scoped Real ENNReal

variable {D R B d P Q ν q M : ℝ} {u : Slice} {χ ψ : Torus → ℝ} {K : ℕ → ℝ}

namespace Fourier

theorem moving_mass (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hs : R/D < 1/2)
    (hχ : CutJet (R/D) (layerCutCost n 13 17) χ)
    (hψ : CutJet (R/D) (fun k => movingCost n k * (M / R^2)) ψ)
    (hq : |q| ≤ (1/2)*(M/R^2)) (hu : SmoothSlice u) :
    physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      cutMotionCost n * (M/R^2) * localBoxMass D (R/D) u := by
  have hr := div_pos hR hD
  have hh := unitLocalMotion_ball hD hr hs hχ.smooth hψ.smooth hχ.outside hψ.outside hu
    (hψ.value []) (hχ.grad []) (hψ.grad []) q
  simp only [List.length_nil,Nat.zero_add,pow_zero,pow_one,div_one] at hh
  have hc := hχ.nonneg hr 1
  have hd := densityRateMass_nonneg
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (localBoxMass_nonneg _ _ _))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hd)
      (div_nonneg hc hr.le))) (by positivity))).trans_eq ?_
  unfold cutMotionCost
  field_simp

theorem linearForceCost_split (hR : 0 < R) (hd : 0 < d) (hK : ∀ k, 0 ≤ K k) (M : ℝ) :
    max ((M + 3 * cutDoubleCost K) / R^2) (2 * cutSingleCost K / R / d) ≤
      linearForceCost K M * (R⁻¹^2 + R⁻¹*d⁻¹) := by
  have ht := linearForceCost_nonneg (M := M) hK
  rw [inv_pow,mul_add]
  apply max_le
  · rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

end Fourier

namespace Damped.VelocityBounds

theorem linear_mass_exact (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) (hν : 0 ≤ ν)
    (hχ : CutJet (R/D) K χ) (hψ : SmoothScalar ψ)
    (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      ν * M / R^2 * localBoxMass D (R/D) u) :
    physicalL1 D (linearInput D ν (div_pos hR hD) χ ψ q u) ≤
      ν * (max ((M + 3 * cutDoubleCost K) / R^2) (2 * cutSingleCost K / R / d) *
        localBandBudget B R d P Q) := by
  have hh := cutDoubleCost_nonneg (hχ.nonneg (div_pos hR hD))
  exact (hχ.linear_mass hD hR hs hν h.smooth hψ hp hm).trans (mul_le_mul_of_nonneg_left
    (h.localBox_linear hD hd hB hP hQ hR hs (by positivity) _) hν)

theorem linear_mass (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) (hχ : CutJet (R/D) K χ) (hψ : SmoothScalar ψ)
    (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      (√B)⁻¹ * M / R^2 * localBoxMass D (R/D) u) :
    physicalL1 D (linearInput D (√B)⁻¹ (div_pos hR hD) χ ψ q u) ≤
      (linearForceCost K M * max Q (π*4/3*P)) * linearForce B R d := by
  have hk := hχ.nonneg (div_pos hR hD)
  have hf := linearForceCost_nonneg (M := M) hk
  have hb : 0 ≤ localBandBudget B R d P Q :=
    (localBoxMass_nonneg _ _ _).trans (by
      simpa only [List.length_nil,pow_zero,div_one,physicalPartial_nil,localBandBudget] using
        h.localBox_exact hD hd hB hP hQ hR hs [] (by simp))
  refine (h.linear_mass_exact hD hd hB hP hQ hR hs (by positivity) hχ hψ hp hM hm).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (linearForceCost_split hR hd hk M) (localBandBudget_le hB hR hd P hQ) hb
    (by positivity)) (by positivity : 0 ≤ (√B)⁻¹)).trans_eq ?_
  unfold linearForce
  ring

theorem linear_stress (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) (hχ : CutJet (R/D) K χ) (hψ : SmoothScalar ψ)
    (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0) (he : Equivariant u)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (heq : Equivariant (unitLocalMotion (div_pos hR hD) χ ψ q u)) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      (√B)⁻¹ * M / R^2 * localBoxMass D (R/D) u) :
    stressNorm D (sliceResidual D (linearInput_smooth D (√B)⁻¹ (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs hχ.smooth hψ hχ.outside hp h.smooth q)) ≤
      ENNReal.ofReal ((linearStressCost K M * max Q (π*4/3*P)) * linearStress B R d) := by
  have hk := linearStressCost_nonneg (hχ.nonneg (div_pos hR hD)) hM
  have hu : localBoxMass D (R/D) u ≤ max Q (π*4/3*P) * localMass B R d := by
    simpa only [List.length_nil,pow_zero,div_one,physicalPartial_nil] using
      h.localBox hD hd hB hP hQ hR hs [] (by simp)
  refine (hχ.linear_stress hD hR hs (by positivity) h.smooth he ha hψ hp heq hM hm).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  unfold linearStress
  ring

end Damped.VelocityBounds
end CriticalNS
