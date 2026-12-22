module

public import CriticalNS.Iteration.DampedLinearBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 真实时间开关与线性交换子的逐带估计

扩展半径使界覆盖闭窗口的全部能量水平。在失活区，原场与时间斜率
同时消失。支撑沿真正的第十七层移动，质量使用整球作为输入区域。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations MeasureTheory Set Filter
open scoped Real ENNReal NNReal

variable {E : ℝ → ℝ} {b a c q P Q : ℝ} {K : ℝ≥0}

def motionFactor (n : ℕ) (c K : ℝ) := cutMotionCost n * (c^2 * K)

def linearForceFactor (n : ℕ) (c K P Q : ℝ) :=
  linearForceCost (layerCutCost n 13 17) (motionFactor n c K) * max Q (π*4/3*P)

def linearStressFactor (n : ℕ) (c K P Q : ℝ) :=
  linearStressCost (layerCutCost n 13 17) (motionFactor n c K) * max Q (π*4/3*P)

theorem motionFactor_nonneg (n : ℕ) (c : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ motionFactor n c K :=
  mul_nonneg (cutMotionCost_nonneg n) (mul_nonneg (sq_nonneg _) hK)

theorem linearForceFactor_nonneg (n : ℕ) (c K P : ℝ) (hQ : 0 ≤ Q) :
    0 ≤ linearForceFactor n c K P Q :=
  mul_nonneg (linearForceCost_nonneg (layerCutCost_nonneg n (by norm_num)))
    (le_max_of_le_left hQ)

theorem linearStressFactor_nonneg (n : ℕ) (c P : ℝ) {K : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    0 ≤ linearStressFactor n c K P Q :=
  mul_nonneg (linearStressCost_nonneg (layerCutCost_nonneg n (by norm_num))
    (motionFactor_nonneg n c hK)) (le_max_of_le_left hQ)

theorem moving_linear (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (α β : ℝ) :
    let D := b/a
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    ∀ᵐ t ∂volume.restrict (Icc α β), ∀ d, 0 < d → ∀ V : Velocity,
      VelocityBounds D d b P Q (V t) → Equivariant (V t) →
      LinearBounds D (layer n (R t) 17 / D)
        (linearForceFactor n c K P Q * linearForce b (R t) d)
        (linearStressFactor n c K P Q * linearStress b (R t) d)
        (m.linear D (√b)⁻¹ V t) := by
  intro D R m
  let r := relativeRadius D R
  let S (s : ℝ) := layer n (R s) 17 / D
  let χ := movingGate n E c b a q
  let ψ := movingSlope n E c b a q
  have hD : 0 < D := div_pos hb ha
  have hr (t : ℝ) : 0 < R t := by
    have h := extendedRadius_floor hc hb ha hq E t
    exact h.1.trans_le h.2
  have hs (t : ℝ) : R t ≤ D/40 := by
    have h := extendedRadius_upper hE hc hsmall hb ha hδ t
    exact h.1.trans h.2.le
  have h₀ (t : ℝ) : r t/16 ≤ S t :=
    (layer_bounds n (hr t) hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have ht (t : ℝ) : S t < 1/2 := layer_small n (hr t) (hs t) (by norm_num) (by norm_num)
  have hχ (t : ℝ) (x : Torus) (hx : S t < flatDist x 0) : χ t x = 0 := by
    have he := layerCut_outside n (hr t) hD (by norm_num : (13:ℝ) < 17) x hx
    exact (congrArg (gateTime E b a q t * ·) he).trans (mul_zero _)
  have hR : Continuous R := (extendedRadius_lipschitz hK hc hb ha hq).continuous
  have hS : Continuous S := (continuous_const.mul hR).div_const _
  have hα := m.linear_support hS.continuousOn (fun t _ => h₀ t) (fun t _ => ht t)
    (fun t _ => hχ t)
  have hβ := m.motion_equivariant (fun t _ => movingGate_act n E c b a q t)
  filter_upwards [hα,hβ,ae_restrict_of_ae
    (movingSlope_jet n hE hK hc hsmall hb ha hq hδ)] with t hout heq hψ
  intro d hd V hv he
  have hχ' := movingGate_jet n hE hc hsmall hb ha hq hδ t
  have hR₀ := hr t
  have hr₀ : 0 < R t/D := div_pos hR₀ hD
  have hr' : R t/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith [hs t])
  have hh := div_le_self hr₀.le (by norm_num : (1:ℝ) ≤ 16)
  have hM := motionFactor_nonneg n c K.coe_nonneg
  have hmass : physicalL1 D (unitLocalMotion hr₀ (χ t) (ψ t) (deriv r t / r t) (V t)) ≤
      (√b)⁻¹ * motionFactor n c K / R t^2 * localBoxMass D (R t/D) (V t) := by
    refine (moving_mass n hD hR₀ hr' hχ' hψ.1 hψ.2 hv.smooth).trans_eq ?_
    rw [Real.rpow_neg hb.le,← Real.sqrt_eq_rpow,motionFactor]
    ring
  have hh' := heq (V t) hv.smooth he
  refine ⟨linearInput_smooth D _ hr₀ hh hr' hχ'.smooth hψ.1.smooth hχ'.outside
    hψ.1.outside hv.smooth _,?_,hout _ _ V,?_,?_⟩
  · exact linearInput_equivariant D _ hr₀ hh hr' hχ'.smooth hχ'.outside
      (movingGate_act n E c b a q t) hv.smooth he hh'
  · exact hv.linear_mass hD hd hb hP hQ hR₀ hr' hχ' hψ.1.smooth hψ.1.outside hM hmass
  exact hv.linear_stress hD hd hb hP hQ hR₀ hr' hχ' hψ.1.smooth hψ.1.outside he
    (movingGate_act n E c b a q t) hh' hM hmass

theorem moving_linear_off (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (α β : ℝ) {t : ℝ}
    (ht : energyTime E b a t ≤ 2*q) (V H : Velocity) :
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    m.localInput V t = 0 ∧ m.projected V t = 0 ∧ m.slope V H t = 0 ∧
    m.projectedSlope V H t = 0 ∧ m.linear (b/a) (√b)⁻¹ V t = 0 := by
  intro m
  obtain ⟨hχ,hψ⟩ := moving_off n hq ht c
  exact m.off hχ hψ _ _ _ _

end CriticalNS.Scale
