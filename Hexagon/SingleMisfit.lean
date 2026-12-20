module

public import Hexagon.MeanPrimary
public import Hexagon.MeanResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 全环面一步构造的主脉冲概率。在首个物理波长 D 开始，所有非零长波都被保留。
同一个概率对全部正格宽有效，误差恰为格平均的高频部分。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Chart Damped ChoiceSpace Hexagon.Positive
open scoped ENNReal

variable {k : ℕ} {D γ τ r d : ℝ} {G : Residual}

def singleMisfit (D γ d₀ τ : ℝ) (G : Residual)
    (μ : Measure (Primary (Fin (k+1)))) [IsFiniteMeasure μ] : Residual :=
  G + τ⁻¹ • meanResidual μ (primarySource D γ 2 τ (gridBand d₀ k))
    (primarySource_continuous D γ 2 τ (gridBand d₀ k))

theorem singleMisfit_eq (hD : 0 < D) (ht : 0 < τ)
    (μ : Measure (Primary (Fin (k+1)))) [IsFiniteMeasure μ]
    (hm : ∀ φ : SpatialTest, (∫ o, primarySource D γ 2 τ (gridBand D k) o φ ∂μ) =
      -τ * lowResidual (div_pos (wavelength_pos hD k) hD) G φ) :
    singleMisfit D γ D τ G μ = highResidual (div_pos (wavelength_pos hD k) hD) G := by
  rw [highResidual_eq]
  ext φ
  rw [singleMisfit,LinearMap.add_apply,LinearMap.smul_apply,mean_apply,hm,smul_eq_mul,
    LinearMap.sub_apply,← mul_assoc,mul_neg,inv_mul_cancel₀ ht.ne',
    neg_one_mul,sub_eq_add_neg]

theorem single_source_bound (hd : 0 < d) (hD : 0 < D)
    (hf : forceNorm G ≤ ENNReal.ofReal r) :
    forceNorm (lowResidual (div_pos hd hD) G) ≤ ENNReal.ofReal (lowMass*r) ∧
    forceNorm (highResidual (div_pos hd hD) G) ≤ ENNReal.ofReal ((1+lowMass)*r) ∧
    stressNorm D (highResidual (div_pos hd hD) G) ≤ ENNReal.ofReal (lowMoment*r*d) := by
  have hm := lowMass_pos
  have hp := lowMoment_pos
  rw [mul_right_comm lowMoment r d,ENNReal.ofReal_mul hm.le,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1+lowMass),
    ENNReal.ofReal_mul (by positivity : 0 ≤ lowMoment*d)]
  exact ⟨(lowResidual_force _ G).trans (mul_le_mul_of_nonneg_left hf zero_le),
    (highResidual_force _ G).trans (mul_le_mul_of_nonneg_left hf zero_le),
    (highResidual_stress_physical hd hD G).trans (mul_le_mul_of_nonneg_left hf zero_le)⟩

theorem single_primary (hD : 0 < D) (hg : 0 < γ) (hf : forceNorm G ≠ ⊤)
    (ho : occupation hD γ k G ≤ 1) :
    ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
    (G = 0 → μ = Measure.dirac blank) ∧
    ∀ s : ℝ, 0 < s → singleMisfit D γ D s G μ =
      highResidual (div_pos (wavelength_pos hD k) hD) G := by
  obtain ⟨w,_,_,_,hμ,hz,hm⟩ := mean_primary hD hg hf ho
  exact ⟨_,hμ,hz,fun s hs => singleMisfit_eq hD hs _ (hm s)⟩

theorem single_primary_price (hD : 0 < D) (hg : 0 < γ)
    (hf : forceNorm G ≤ ENNReal.ofReal r) (ho : occupation hD γ k G ≤ 1) :
    ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
    (G = 0 → μ = Measure.dirac blank) ∧ ∀ s : ℝ, 0 < s →
      forceNorm (singleMisfit D γ D s G μ) ≤ ENNReal.ofReal ((1+lowMass)*r) ∧
      stressNorm D (singleMisfit D γ D s G μ) ≤ ENNReal.ofReal (lowMoment*r*wavelength D k) := by
  obtain ⟨μ,hμ,hz,hm⟩ := single_primary hD hg (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf) ho
  refine ⟨μ,hμ,hz,fun s hs => ?_⟩
  rw [hm s hs]
  exact (single_source_bound (wavelength_pos hD k) hD hf).2

theorem singleMisfit_mean (hD : 0 < D) (ht : 0 < τ)
    (μ : Measure (Primary (Fin (k+1)))) [IsFiniteMeasure μ]
    (hm : singleMisfit D γ D τ G μ = highResidual (div_pos (wavelength_pos hD k) hD) G)
    (φ : SpatialTest) :
    (∫ o, primarySource D γ 2 τ (gridBand D k) o φ ∂μ) =
      -τ * lowResidual (div_pos (wavelength_pos hD k) hD) G φ := by
  have he := congrArg (fun F : Residual => F φ) hm
  simp only [singleMisfit,highResidual_eq,LinearMap.add_apply,LinearMap.smul_apply,mean_apply,
    smul_eq_mul,LinearMap.neg_apply,sub_eq_add_neg] at he
  rw [neg_mul,← mul_neg,← add_left_cancel he,mul_inv_cancel_left₀ ht.ne']

end Hexagon.Fourier
