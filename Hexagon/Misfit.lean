module

public import Hexagon.CellPosition
public import Hexagon.OrbitFinite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 5 节完整选项的均值误差。三个来源分列，局部修补不预设为零，
截频保留波长，截去的位置质量只在力范数中另乘变化率。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open ChoiceSpace Directions
open scoped ENNReal

variable {a b D γ τ r d₀ : ℝ} {k : ℕ} {F : TensorField} {G H J E : Residual}

theorem averaged_misfit (hG : EquivariantResidual G)
    (hJ : τ⁻¹ • J = H - E) (K : Residual) :
    G + τ⁻¹ • residualAverage J =
      residualAverage ((G + K) + ((H - K) - E)) := by
  rw [← map_smul, hJ, map_add, map_add, hG.average_eq_self, map_sub, map_sub, map_sub]
  abel

theorem option_mean_residual {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [Fintype ι] [BorelSpace ι] {A : Unit ⊕ ι → ℝ → ℝ}
    (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)
    (μ : Measure (Primary ι)) [IsProbabilityMeasure μ]
    (D γ Q τ r : ℝ) (d : ι → ℝ) :
    meanResidual (optionLaw μ) (orbitOption hab hA hac D γ Q τ r d)
      (option_continuous hab hA hac ha hb D γ Q τ r d) =
      residualAverage (meanResidual μ (primarySource D γ Q τ d)
        (primarySource_continuous D γ Q τ d)) := by
  ext φ
  exact option_mean hab hA hac ha hb μ D γ Q τ r d φ


theorem misfit_bounds (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F)
    (hG : EquivariantResidual G)
    {P S L : ℝ} (hp : 0 ≤ P) (hs : 0 ≤ S) (hl : 0 ≤ L)
    (hpf : forceNorm (G + stressResidual D hF) ≤ ENNReal.ofReal P)
    (hps : stressNorm D (G + stressResidual D hF) ≤ ENNReal.ofReal S)
    (hef : forceNorm E ≤ ENNReal.ofReal (variationRate 2 * L))
    (hes : stressNorm D E ≤ ENNReal.ofReal L)
    (hJ : τ⁻¹ • J =
      lowResidual (div_pos (wavelength_pos h₀ k) hD) (stressResidual D hF) - E) :
    let A := G + τ⁻¹ • residualAverage J
    forceNorm A ≤ ENNReal.ofReal
      (P + (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F + variationRate 2 * L)) ∧
    stressNorm D A ≤ ENNReal.ofReal
      (S + (lowMoment * wavelength d₀ k * tensorGradientMass D F + L)) := by
  have h := positionBand_residual_bounds hD h₀ hF k
  dsimp only at h ⊢
  rw [positionBand_residual_sum hD h₀ hF] at h
  have hm := lowMass_pos
  have ht := lowMoment_pos
  have hd := wavelength_pos h₀ k
  have hv := variationRate_nonneg 2
  have hw := tensorGradientMass_nonneg D F
  rw [averaged_misfit hG hJ (stressResidual D hF)]
  exact ⟨(forceNorm_average_le _).trans
      (dual_add hp (by positivity) hpf (dual_sub (by positivity) (by positivity) h.1 hef)),
    (stressNorm_average_le _ _).trans
      (dual_add hs (by positivity) hps (dual_sub (by positivity) hl h.2 hes))⟩


variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {A : Unit ⊕ ι → ℝ → ℝ}

theorem blank_mean (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)
    (D γ Q τ r : ℝ) (d : ι → ℝ) :
    meanResidual (optionLaw (Measure.dirac blank)) (orbitOption hab hA hac D γ Q τ r d)
      (option_continuous hab hA hac ha hb D γ Q τ r d) = 0 := by
  rw [option_mean_residual hab hA hac ha hb]
  suffices meanResidual (Measure.dirac blank) (primarySource D γ Q τ d)
      (primarySource_continuous D γ Q τ d) = 0 by rw [this, map_zero]
  ext φ
  rw [mean_apply, integral_dirac' _ _ (primarySource_continuous D γ Q τ d φ).stronglyMeasurable]
  rfl

theorem misfit_equivariant (hG : EquivariantResidual G) (τ : ℝ) (J : Residual) :
    EquivariantResidual (G + τ⁻¹ • residualAverage J) := by
  intro g
  rw [map_add, map_smul, hG g, residualAverage_equivariant J g]

theorem lossRate_nonneg {ρ : ℝ} (h₀ : 0 ≤ d₀) (hρ : 0 < ρ) :
    0 ≤ lossRate d₀ ρ := by
  have hc := positionCost_nonneg h₀ hρ
  have ht := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  unfold lossRate
  positivity


open Radial
/-- 由第四层应力构造完整选项的原概率。两个预算 P、S 只用于局部修补项。 -/
theorem cell_misfit (n : ℕ) {R M P S : ℝ} (hR : 0 < R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hg : 0 < γ) (hF : SmoothTensor F)
    (hsym : ∀ x i j, F i j x = F j i x) (hm : tensorW11 D F ≤ M)
    (hout : ∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0)
    (hsmall : positionBudget γ M k ≤ 1)
    (hG : EquivariantResidual G) (hp : 0 ≤ P) (hs : 0 ≤ S)
    (hpf : forceNorm (G + stressResidual D hF) ≤ ENNReal.ofReal P)
    (hps : stressNorm D (G + stressResidual D hF) ≤ ENNReal.ofReal S) :
    ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
      (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
      (tensorMass (boxVolume D⁻¹) F = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ →
        let d := gridBand d₀ k
        let J := residualAverage (meanResidual μ (primarySource D γ 2 τ d)
          (primarySource_continuous D γ 2 τ d))
        let A := G + τ⁻¹ • J
        let L := lossRate d₀ (zeta n*R) * tensorMass (boxVolume D⁻¹) F
        EquivariantResidual A ∧
        forceNorm A ≤ ENNReal.ofReal
          (P + (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F + variationRate 2 * L)) ∧
        stressNorm D A ≤ ENNReal.ofReal
          (S + (lowMoment * wavelength d₀ k * tensorGradientMass D F + L)) := by
  obtain ⟨m,hμ,_,_,hsupp,hzero,hmean⟩ :=
    cell_position_law n hR hD h₀ h₂ hg hF hsym hm hout hsmall
  have h := zero_lt_one.trans_le h₀
  have hρ := mul_pos (zeta_pos n) hR
  have hL := mul_nonneg (lossRate_nonneg h.le hρ) (tensorMass_nonneg (boxVolume D⁻¹) F)
  refine ⟨_, hμ, hsupp, hzero, ?_⟩
  intro τ ht
  obtain ⟨E,hef,hes,hJ⟩ := hmean τ ht
  refine ⟨misfit_equivariant hG _ _, misfit_bounds (k := k) (τ := τ)
    (by linarith) h hF hG hp hs hL hpf hps hef hes ?_⟩
  ext φ
  exact hJ φ


end Hexagon.Positive
