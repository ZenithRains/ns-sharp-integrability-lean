module

public import Hexagon.SingleMisfit
public import Hexagon.CellWindow
import Mathlib.Tactic.Positivity

/-! 无空间支撑假设的全环面主选项律。格平均只在投影测试上取，
可用一步选定的同一深度处理所有时间格。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Damped Scale Pulse ChoiceSpace
open scoped ENNReal

variable {D b a r d : ℝ} {k : ℕ} {E : ℝ → ℝ} {I : Finset ℤ} {F : ℝ → Residual}

theorem single_cells_exact (hD : 0 < D) (hb : 0 < b) (ha : 0 < a) (hr : 0 ≤ r)
    (hi : ∀ j : ↥I, CellIntegrable (τ b) (midpoint b j) F)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r)
    (hs : ∀ᵐ t, stressNorm D (F t) ≤ ENNReal.ofReal r)
    (hz : ∀ᵐ t, energyTime E b a t ≤ 2 → F t = 0)
    (ho : ∀ G, forceNorm G ≤ ENNReal.ofReal r → stressNorm D G ≤ ENNReal.ofReal r →
      occupation hD amplitudeFactor k G ≤ 1) :
    ∃ μ : ↥I → Measure (Primary (Fin (k+1))), ∃ _ : ∀ j, IsProbabilityMeasure (μ j),
    ∀ j : ↥I, (¬activeCell (energyAt E b a) j → μ j = Measure.dirac blank) ∧
      ∀ s : ℝ, 0 < s → singleMisfit D amplitudeFactor D s (cellMean (hi j)) (μ j) =
        highResidual (div_pos (wavelength_pos hD k) hD) (cellMean (hi j)) := by
  have ht := τ_pos hb
  have hf' (j : ↥I) : forceNorm (cellMean (hi j)) ≤ ENNReal.ofReal r :=
    cellMean_dual ht _ hr (ae_restrict_of_ae hf)
  have hs' (j : ↥I) : stressNorm D (cellMean (hi j)) ≤ ENNReal.ofReal r :=
    cellMean_dual ht _ hr (ae_restrict_of_ae hs)
  choose μ hμ he hm using fun j : ↥I => single_primary hD amplitudeFactor_pos
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf' j)) (ho _ (hf' j) (hs' j))
  exact ⟨μ,hμ,fun j => ⟨fun hj => he j (inactive_mean hb ha (hi j) hz hj),hm j⟩⟩

theorem single_cells (hD : 0 < D) (hb : 0 < b) (ha : 0 < a) (hr : 0 ≤ r)
    (hi : ∀ j : ↥I, CellIntegrable (τ b) (midpoint b j) F)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r)
    (hs : ∀ᵐ t, stressNorm D (F t) ≤ ENNReal.ofReal r)
    (hz : ∀ᵐ t, energyTime E b a t ≤ 2 → F t = 0)
    (ho : ∀ G, forceNorm G ≤ ENNReal.ofReal r → stressNorm D G ≤ ENNReal.ofReal r →
      occupation hD amplitudeFactor k G ≤ 1) :
    ∃ μ : ↥I → Measure (Primary (Fin (k+1))), ∃ _ : ∀ j, IsProbabilityMeasure (μ j),
    ∃ A : ↥I → Residual, ∀ j : ↥I,
      (¬activeCell (energyAt E b a) j → μ j = Measure.dirac blank) ∧
      A j = singleMisfit D amplitudeFactor D (τ b) (cellMean (hi j)) (μ j) ∧
      forceNorm (A j) ≤ ENNReal.ofReal ((1+lowMass)*r) ∧
      stressNorm D (A j) ≤ ENNReal.ofReal (lowMoment*r*wavelength D k) := by
  obtain ⟨μ,hμ,hm⟩ := single_cells_exact hD hb ha hr hi hf hs hz ho
  refine ⟨μ,hμ,fun j => highResidual (div_pos (wavelength_pos hD k) hD) (cellMean (hi j)),
    fun j => ⟨(hm j).1,((hm j).2 _ (τ_pos hb)).symm,?_⟩⟩
  exact (single_source_bound (wavelength_pos hD k) hD
    (cellMean_dual (τ_pos hb) (hi j) hr (ae_restrict_of_ae hf))).2

theorem eventual_single_cells (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / L d γ₁ N n
      let hD : 0 < D := one_div_pos.mpr (L_pos hd γ₁ N n)
      let q := η (B N n) γ₂
      let r := ρ N n
      ∃ k : ℕ, (k:ℝ)+1 ≤ depthCost d γ₁ γ₂ * m N n ^ 4 ∧
        q ≤ wavelength D k ∧ wavelength D k < 2*q ∧
        ∀ G, forceNorm G ≤ ENNReal.ofReal r → stressNorm D G ≤ ENNReal.ofReal r →
          occupation hD amplitudeFactor k G ≤ 1 := by
  filter_upwards [eventual_occupation hd γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le
    amplitudeFactor_pos zero_lt_one] with N hN
  intro n
  obtain ⟨k,hl,hu,hk,ho⟩ := hN n
  exact ⟨k,hk,hl,hu,fun G hf hs => (ho G hf hs).le⟩

/-- 逐测试从格平均提取时空滤波等式，保留原文逐时低通的源。 -/
theorem single_cell_low_mean (hD : 0 < D) (hb : 0 < b) {j : ℤ}
    (hi : CellIntegrable (τ b) (midpoint b j) F)
    (μ : Measure (Primary (Fin (k+1)))) [IsFiniteMeasure μ]
    (hm : singleMisfit D amplitudeFactor D (τ b) (cellMean hi) μ =
      highResidual (div_pos (wavelength_pos hD k) hD) (cellMean hi))
    (φ : SpatialTest) :
    (∫ o, primarySource D amplitudeFactor 2 (τ b) (gridBand D k) o φ ∂μ) =
      -(∫ t in cell (τ b) (midpoint b j),
        lowResidual (div_pos (wavelength_pos hD k) hD) (F t) φ) := by
  rw [singleMisfit_mean hD (τ_pos hb) μ hm φ]
  simp only [lowResidual,LinearMap.comp_apply,cellMean_apply,neg_mul,
    mul_inv_cancel_left₀ (τ_pos hb).ne']

theorem single_low_source (hD : 0 < D) (hd : 0 < d)
    (hm : ∀ φ, AEStronglyMeasurable (fun t => F t φ) volume)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r) :
    let F₀ := fun t => lowResidual (div_pos hd hD) (F t)
    (∀ φ, AEStronglyMeasurable (fun t => F₀ t φ) volume) ∧
    ∀ᵐ t, forceNorm (F₀ t) ≤ ENNReal.ofReal (lowMass*r) ∧
      forceNorm (F t - F₀ t) ≤ ENNReal.ofReal ((1+lowMass)*r) ∧
      stressNorm D (F t - F₀ t) ≤ ENNReal.ofReal (lowMoment*r*d) := by
  intro F₀
  refine ⟨fun φ => hm (lowTest (div_pos hd hD) φ),?_⟩
  filter_upwards [hf] with t ht
  simpa only [highResidual_eq] using single_source_bound hd hD ht

end Hexagon.Positive
