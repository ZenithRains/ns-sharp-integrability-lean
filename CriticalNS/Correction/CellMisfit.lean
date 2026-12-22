module

public import CriticalNS.Correction.LayerMisfit
public import CriticalNS.Correction.Misfit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
每个时间胞只抽取一次主选项分布，对所有正格宽同时给出均值误差。
总体 W¹,¹ 预算共用时，质量和导数的系数取最大值即可。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Damped Radial ChoiceSpace CriticalNS.Scheme
open scoped Real ENNReal

variable {D d d₀ R γ ρ s M : ℝ} {k : ℕ} {G : Residual} {F : TensorField}

def cellMisfit (D γ d₀ τ : ℝ) (G : Residual)
    (μ : Measure (Primary (Fin (k+1)))) [IsFiniteMeasure μ] : Residual :=
  G + τ⁻¹ • residualAverage (meanResidual μ (primarySource D γ 2 τ (gridBand d₀ k))
    (primarySource_continuous D γ 2 τ (gridBand d₀ k)))

def cellForceBound (n : ℕ) (R d₀ ρ M : ℝ) : ℝ :=
  layerForceLoss n 2 4 * ρ +
    max (Real.sqrt 3 * (1 + lowMass)) (variationRate 2 * lossRate d₀ (zeta n*R)) * M

def cellStressBound (n : ℕ) (R d₀ d ρ M : ℝ) : ℝ :=
  layerStressLoss n 2 4 * d * ρ +
    max (lowMoment * d) (lossRate d₀ (zeta n*R)) * M

theorem tensorW11_weighted {a b : ℝ} (ha : 0 ≤ a) (hm : tensorW11 D F ≤ M) :
    a * tensorGradientMass D F + b * tensorMass (boxVolume D⁻¹) F ≤ max a b * M := by
  refine (add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b)
    (tensorGradientMass_nonneg _ _)) (mul_le_mul_of_nonneg_right (le_max_right a b)
      (tensorMass_nonneg _ _))).trans ?_
  rw [← mul_add, add_comm (tensorGradientMass D F)]
  exact mul_le_mul_of_nonneg_left hm (ha.trans (le_max_left _ _))

theorem layer_cell_misfit (n N : ℕ) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hg : 0 < γ)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hM : layerPatchCost n N R 2 4 * ρ ≤ M) (hsmall : positionBudget γ M k ≤ 1) :
    ∃ F : TensorField, SmoothTensor F ∧ EquivariantTensor F ∧
      (∀ x i j, F i j x = F j i x) ∧
      (∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0) ∧ tensorW11 D F ≤ M ∧
    ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
      (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
      (G = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ →
        let A := cellMisfit D γ d₀ τ G μ
        let B := lossRate d₀ (zeta n*R) * tensorMass (boxVolume D⁻¹) F
        EquivariantResidual A ∧
        forceNorm A ≤ ENNReal.ofReal
          (layerForceLoss n 2 4 * ρ +
            (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F + variationRate 2 * B)) ∧
        stressNorm D A ≤ ENNReal.ofReal
          (layerStressLoss n 2 4 * wavelength D N * ρ +
            (lowMoment * wavelength d₀ k * tensorGradientMass D F + B)) := by
  obtain ⟨F,hF,heF,hsym,hout,hm,hz,hpf,hps⟩ :=
    exists_cellStress n N hR hD hs ha he hρ hf ht
  have hp := layerForceLoss_pos n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)
  have hq := layerStressLoss_pos n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)
  have hd := wavelength_pos (by linarith : 0 < D) N
  obtain ⟨μ,hμ,hx,hzero,hmean⟩ := cell_misfit n (zero_lt_one.trans_le hR) hD h₀ h₂ hg
    hF hsym (hm.trans hM) hout hsmall he (by positivity) (by positivity) hpf hps
  exact ⟨F,hF,heF,hsym,hout,hm.trans hM,μ,hμ,hx,hzero ∘ hz,hmean⟩

theorem cell_misfit_budget (n N : ℕ) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hscale : wavelength d₀ k = wavelength D N) (hg : 0 < γ)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hM : layerPatchCost n N R 2 4 * ρ ≤ M) (hsmall : positionBudget γ M k ≤ 1) :
    ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
      (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
      (G = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ →
        let A := cellMisfit D γ d₀ τ G μ
        EquivariantResidual A ∧
        forceNorm A ≤ ENNReal.ofReal (cellForceBound n R d₀ ρ M) ∧
        stressNorm D A ≤ ENNReal.ofReal (cellStressBound n R d₀ (wavelength D N) ρ M) := by
  obtain ⟨F,_,_,_,_,hm,μ,hμ,hx,hzero,hmean⟩ :=
    layer_cell_misfit n N hR hD h₀ h₂ hg hs ha he hρ hf ht hM hsmall
  refine ⟨μ,hμ,hx,hzero,?_⟩
  intro τ hτ
  obtain ⟨he',hp,hq⟩ := hmean τ hτ
  have hm₀ := lowMass_pos
  have hm₁ := lowMoment_pos
  have hd := wavelength_pos (by linarith : 0 < D) N
  refine ⟨he',hp.trans (ENNReal.ofReal_le_ofReal ?_),hq.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · unfold cellForceBound
    rw [← mul_assoc (variationRate 2)]
    exact add_le_add_right (tensorW11_weighted (by positivity) hm) _
  · unfold cellStressBound
    rw [hscale]
    exact add_le_add_right (tensorW11_weighted (by positivity) hm) _

theorem cellForceBound_nonneg (n : ℕ) (R d₀ : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) :
    0 ≤ cellForceBound n R d₀ ρ M := by
  have hp := layerForceLoss_pos n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)
  have hm := lowMass_pos
  unfold cellForceBound
  positivity

theorem cellStressBound_nonneg (n : ℕ) (R d₀ : ℝ) (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) :
    0 ≤ cellStressBound n R d₀ d ρ M := by
  have hp := layerStressLoss_pos n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)
  have hm := lowMoment_pos
  unfold cellStressBound
  positivity

end CriticalNS.Fourier
