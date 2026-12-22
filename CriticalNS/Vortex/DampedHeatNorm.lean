module

public import CriticalNS.Vortex.DampedNormOps
public import CriticalNS.Transport.HeatStress
public import CriticalNS.Vortex.DampedCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 热演化脉冲的物理范数

力与应力允许用不同控制测度表示。取两种估计中较小的一种，
保留热导数因子与原有指数衰减，不向输运方程多借空间导数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d ν t c : ℝ} {μ η : Measure Torus} {G : Slice} {M : TensorField}

/-- 对热位势先作任意阶时间微分，再作有序物理偏导。 -/
theorem physicalPartial_mixed_potential (hd : 0 < d) (hL : 0 < L) (ν t : ℝ)
    (hG : Integrable G μ) (i : ℕ) (l : List Axis) :
    physicalPartial L l (physicalMixed L i [] (physicalPotential L d ν μ G) t) =
      physicalMixed L i l (physicalPotential L d ν μ G) t := by
  have hm := finite_mixedBandSymbol hd hL ν t i []
  rw [physicalPartial, physicalMixed_potential hd hL ν t hG, physicalMixed_potential hd hL ν t hG,
    partialsSlice_smul (smooth_vectorPotential (hm.smooth_vectorDensity hG)),
    partialsSlice_potential (hm.smooth_vectorDensity hG), hm.partials_vectorDensity hG,
    smul_smul, List.length_nil, pow_zero, inv_one, one_mul]
  rfl

def impulseSize (d : ℝ) (μ : Measure Torus) (G : Slice) (η : Measure Torus)
    (M : TensorField) : ℝ :=
  min (d * ∫ x, ‖G x‖ ∂μ) (tensorMass η M)

theorem impulseSize_nonneg (hd : 0 ≤ d) (μ : Measure Torus) (G : Slice) (η : Measure Torus)
    (M : TensorField) : 0 ≤ impulseSize d μ G η M :=
  le_min (mul_nonneg hd (integral_nonneg fun _ => norm_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)

theorem impulseSize_le {A : ℝ} (hd : 0 < d)
    (hG : (∫ x, ‖G x‖ ∂μ) ≤ A) (hM : tensorMass η M ≤ A) :
    impulseSize d μ G η M ≤ A * d * sigma d := by
  have hA : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hG
  rw [sigma, mul_min_of_nonneg _ _ (mul_nonneg hA hd.le), mul_one, mul_inv_cancel_right₀ hd.ne']
  exact min_le_min (by rw [mul_comm A]; exact mul_le_mul_of_nonneg_left hG hd.le) hM

theorem heatFactor_cancel (hd : 0 < d) (b t c : ℝ) (i j : ℕ) :
    d ^ j * heatFactor d b t c i j = heatFactor d b t c i 0 := by
  simp only [heatFactor, pow_zero, div_one, mul_div_cancel₀ _ (pow_ne_zero j hd.ne')]

private theorem smaller_mass {A B b X y z : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : X ≤ A * (b * y)) (ha' : X ≤ B * (b * z)) :
    X ≤ max A B * (b * min y z) := by
  rw [mul_min_of_nonneg _ _ hb, mul_min_of_nonneg _ _ (hA.trans (le_max_left _ _))]
  exact le_min
    (ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hb hy)))
    (ha'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hb hz)))

/-- 每个空间阶的常数仅依赖热衰减率、时间阶上限和空间阶。 -/
theorem mixed_order_estimates (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0 : ℝ), ∀ i ≤ n, ∀ l : List Axis, l.length = j →
      ∀ {L d ν t : ℝ}, 0 < d → 0 < L → 0 ≤ ν*t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        d ^ j * physicalL1 L (physicalMixed L i l (physicalPotential L d ν μ G) t) ≤
          C * (heatFactor d (ν/d^2) t c i 0 * impulseSize d μ G η M) ∧
        ∀ x, d ^ j * ‖physicalMixed L i l (physicalPotential L d ν μ G) t x‖ ≤
          C * (heatFactor d (ν/d^2) t c i 0 / d^3 * impulseSize d μ G η M) := by
  obtain ⟨A, hA, h₁⟩ := physicalPotential_estimates hc n j
  obtain ⟨B, _, h₂⟩ := physicalStress_estimates hc n j
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro i hi l hl L d ν t hd hL ht μ η _ _ G M hG hM he
  obtain ⟨a, a'⟩ := h₁ i hi l hl hd hL ht hG
  obtain ⟨b, b'⟩ := h₂ i hi l hl hd hL ht hM
  rw [← he] at b b'
  have hy := mul_nonneg hd.le (show 0 ≤ ∫ x, ‖G x‖ ∂μ from integral_nonneg fun _ => norm_nonneg _)
  have hz : 0 ≤ tensorMass η M := integral_nonneg fun _ => norm_nonneg _
  have hh := heatFactor_nonneg hd.le (ν/d^2) t c i 0
  have hp := pow_nonneg hd.le j
  constructor
  · refine smaller_mass hA.le hh hy hz
      ((mul_le_mul_of_nonneg_left a hp).trans_eq ?_)
      ((mul_le_mul_of_nonneg_left b hp).trans_eq ?_)
    all_goals rw [← heatFactor_cancel hd _ _ _ _ j]; ring
  · intro x
    refine smaller_mass hA.le (div_nonneg hh (pow_pos hd _).le) hy hz
      ((mul_le_mul_of_nonneg_left (a' x) hp).trans_eq ?_)
      ((mul_le_mul_of_nonneg_left (b' x) hp).trans_eq ?_)
    all_goals rw [← heatFactor_cancel hd _ _ _ _ j]; ring


/-- 汇总有序偏导后，两个端点共用同一个常数。 -/
theorem mixed_norm_estimates (hc : c < 1/4) (n k : ℕ) :
    ∃ C > (0 : ℝ), ∀ i ≤ n, ∀ {L d ν t : ℝ}, 0 < d → 0 < L → 0 ≤ ν*t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        sliceNorm L d k 1 (physicalMixed L i [] (physicalPotential L d ν μ G) t) ≤
          ENNReal.ofReal (C * (heatFactor d (ν/d^2) t c i 0 * impulseSize d μ G η M)) ∧
        sliceNorm L d k ∞ (physicalMixed L i [] (physicalPotential L d ν μ G) t) ≤
          ENNReal.ofReal (C * (heatFactor d (ν/d^2) t c i 0 / d^3 * impulseSize d μ G η M)) := by
  choose C hC hc' using fun j => mixed_order_estimates hc n j
  refine ⟨∑ l ∈ words k, C l.length, Finset.sum_pos (fun l _ => hC _) ⟨[], by simp⟩, ?_⟩
  intro i hi L d ν t hd hL ht μ η _ _ G M hG hM he
  have hs := smooth_physicalMixed_potential hd hL ν t hG i []
  have hb (l : List Axis) := hc' l.length i hi l rfl hd hL ht hG hM he
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · apply sliceNorm_one_of_orders hL hd.le hs
    intro l _
    rw [physicalPartial_mixed_potential hd hL ν t hG]
    exact (hb l).1
  · apply sliceNorm_top_of_orders L hd.le hs
    intro l _
    rw [physicalPartial_mixed_potential hd hL ν t hG]
    exact (hb l).2

/-- 时间零阶，原子大小取 Aτ。保留非负热龄的指数，不限制热演化的上限。 -/
theorem heat_impulse_bounds (hc : c < 1/4) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L d ν t A τ : ℝ}, 0 < d → 0 < L → 0 ≤ ν*t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        (∫ x, ‖G x‖ ∂μ) ≤ A * τ → tensorMass η M ≤ A * τ →
        sliceNorm L d k 1 (physicalPotential L d ν μ G t) ≤
          ENNReal.ofReal (C * A * d * sigma d * (τ * Real.exp (-(c * (ν/d^2) * t)))) ∧
        sliceNorm L d k ∞ (physicalPotential L d ν μ G t) ≤
          ENNReal.ofReal (C * A / d^2 * sigma d * (τ * Real.exp (-(c * (ν/d^2) * t)))) := by
  obtain ⟨C, hC, hb⟩ := mixed_norm_estimates hc 0 k
  refine ⟨C, hC, ?_⟩
  intro L d ν t A τ hd hL ht μ η _ _ G M hG hM he hG' hM'
  obtain ⟨h₁, h₂⟩ := hb 0 le_rfl hd hL ht hG hM he
  have hb' := impulseSize_le hd hG' hM'
  simp only [physicalMixed_zero, heatFactor, pow_zero, one_mul, div_one] at h₁ h₂
  constructor
  · refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le) hC.le).trans_eq ?_
    rw [mul_assoc c]; ring
  · refine h₂.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (div_nonneg (Real.exp_pos _).le (pow_pos hd _).le))
      hC.le).trans_eq ?_
    rw [mul_assoc c]; field_simp

end CriticalNS.Damped
