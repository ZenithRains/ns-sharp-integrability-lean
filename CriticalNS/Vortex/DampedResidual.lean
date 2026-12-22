module

public import CriticalNS.Vortex.DampedPrefixNorm
public import CriticalNS.Vortex.ResidualHeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 由残差对偶范数得到实际热脉冲

力和应力分别选取极分解代表，只需它们在零均值无散测试场上的作用相同。
对热龄微分不增加后续输运估计需要的空间阶数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d ν s t c R A τ : ℝ} {Y : ℝ → Slice} {G : Residual}

def residualInput (hd : 0 < d) (hL : 0 < L) (ν s : ℝ) (G : Residual) (t : ℝ) :=
  residualPotential hd hL ν G (t-s)

theorem heatImpulse_of_residual (hd : 0 < d) (hL : 0 < L) (ν s : ℝ)
    (hR : 0 ≤ R) (hf : forceNorm G ≤ ENNReal.ofReal R)
    (hm : stressNorm L G ≤ ENNReal.ofReal R) :
    HeatImpulse L d ν s R (residualInput hd hL ν s G) := by
  obtain ⟨μ, hμ, _, u, hu, hu', eu⟩ :=
    forceNorm_density (hf.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨η, hη, _, M, hM, hM', eM⟩ :=
    stressNorm_density (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have h₁ := residualPotential_force hd hL ν hu eu
  have h₂ := residualPotential_stress hd hL ν hM eM
  refine ⟨μ, η, u, M, inferInstance, inferInstance, hu, hM, h₁.symm.trans h₂,
    hu'.trans_le (ENNReal.toReal_le_of_le_ofReal hR hf),
    hM'.trans_le (ENNReal.toReal_le_of_le_ofReal hR hm), ?_⟩
  funext t
  exact congrFun h₁ _

theorem HeatImpulse.smooth (h : HeatImpulse L d ν s R Y) (hd : 0 < d) (hL : 0 < L)
    (t : ℝ) : SmoothSlice (Y t) := by
  obtain ⟨μ, _, u, _, _, _, hu, _, _, _, _, rfl⟩ := h
  exact smooth_physicalPotential hd hL ν _ hu

theorem HeatImpulse.hasDerivAt (h : HeatImpulse L d ν s R Y) (hd : 0 < d) (hL : 0 < L)
    (t : ℝ) (x : Torus) : HasDerivAt (fun z => Y z x)
      ((ν / L^2) • laplacianSlice (Y t) x) t := by
  obtain ⟨μ, _, u, _, _, _, hu, _, _, _, _, rfl⟩ := h
  have h' := physicalPotential_heat_equation hd hL ν (t-s) hu x
  simpa only [one_smul, Function.comp_def] using
    h'.scomp t ((hasDerivAt_id' t).sub_const s)

theorem physicalMixed_one_eq (hd : 0 < d) (hL : 0 < L) (ν t : ℝ)
    {μ : Measure Torus} {u : Slice} (hu : Integrable u μ) :
    physicalMixed L 1 [] (physicalPotential L d ν μ u) t =
      (ν / L^2) • laplacianSlice (physicalPotential L d ν μ u t) := by
  funext x
  rw [physicalMixed_iterated, iteratedDeriv_one]
  simp_rw [physicalMixed_zero]
  exact (physicalPotential_heat_equation hd hL ν t hu x).deriv


def derivativeConstant (hc : c < 1/4) (k : ℕ) := (mixed_norm_estimates hc 1 k).choose

theorem derivativeConstant_pos (hc : c < 1/4) (k : ℕ) : 0 < derivativeConstant hc k :=
  (mixed_norm_estimates hc 1 k).choose_spec.1

/-- 每次热微分产生 T₀⁻¹，空间估计仍只需同一个 k。 -/
theorem HeatImpulse.deriv_bounds (h : HeatImpulse L d ν s (A*τ) Y)
    (hc : c < 1/4) (k : ℕ) (hd : 0 < d) (hL : 0 < L) (hν : 0 ≤ ν) (ht : s ≤ t) :
    sliceNorm L d k 1 ((ν/L^2) • laplacianSlice (Y t)) ≤
      ENNReal.ofReal (derivativeConstant hc k * A * d * sigma d / bandTime d ν *
        (τ * Real.exp (-(c / bandTime d ν * (t-s))))) ∧
    sliceNorm L d k ∞ ((ν/L^2) • laplacianSlice (Y t)) ≤
      ENNReal.ofReal (derivativeConstant hc k * A / d^2 * sigma d / bandTime d ν *
        (τ * Real.exp (-(c / bandTime d ν * (t-s))))) := by
  obtain ⟨μ, η, u, M, _, _, hu, hM, he, hu', hM', rfl⟩ := h
  obtain ⟨h₁, h₂⟩ := (mixed_norm_estimates hc 1 k).choose_spec.2 1 le_rfl hd hL
    (mul_nonneg hν (sub_nonneg.mpr ht)) hu hM he
  have hm := impulseSize_le hd hu' hM'
  have hC := derivativeConstant_pos hc k
  have hh := heatFactor_nonneg hd.le (ν/d^2) (t-s) c 1 0
  rw [physicalMixed_one_eq hd hL ν (t-s) hu] at h₁ h₂
  constructor
  · refine h₁.trans <| ENNReal.ofReal_le_ofReal <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hh) hC.le).trans_eq ?_
    rw [heatFactor_bandTime _ _ _ _ hν, pow_one, pow_zero, div_one, div_mul_eq_mul_div c,
      mul_div_assoc c]
    ring
  · refine h₂.trans <| ENNReal.ofReal_le_ofReal <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
        (div_nonneg hh (pow_pos hd _).le)) hC.le).trans_eq ?_
    rw [heatFactor_bandTime _ _ _ _ hν, pow_one, pow_zero, div_one, div_mul_eq_mul_div c,
      mul_div_assoc c]
    have hD : (d^2)⁻¹ = d * (d^3)⁻¹ := by field_simp
    simp only [div_eq_mul_inv, hD]
    ring

end CriticalNS.Damped
