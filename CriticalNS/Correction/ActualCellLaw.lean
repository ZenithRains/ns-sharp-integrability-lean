module

public import CriticalNS.Correction.CellWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 同一概率选择准则同时覆盖活动格和空格。半径为零时只用空主选项。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial ChoiceSpace
open scoped ENNReal NNReal
variable {B a c g D R γ d₀ r P S : ℝ} {E : ℝ → ℝ} {K : ℝ≥0} {n k : ℕ} {j : ℤ}
    {F : ℝ → Residual}

theorem anchor_blank {ι : Type} {p : Primary ι} (h : kind p = Sum.inl ()) : anchor p = 0 := by
  rcases p with ⟨⟩ | ⟨i,y⟩
  · rfl
  · cases h

theorem blank_misfit (D γ d₀ t : ℝ) (k : ℕ) :
    cellMisfit (k := k) D γ d₀ t 0 (Measure.dirac blank) = 0 := by
  have h : meanResidual (Measure.dirac blank) (primarySource D γ 2 t (gridBand d₀ k))
      (primarySource_continuous D γ 2 t (gridBand d₀ k)) = 0 := by
    ext φ
    rw [mean_apply,integral_dirac' _ _ (primarySource_continuous D γ 2 t (gridBand d₀ k) φ
      ).stronglyMeasurable]
    rfl
  rw [cellMisfit,h,map_zero,smul_zero,add_zero]

theorem blank_law (n k : ℕ) (D γ d₀ P S : ℝ) (hR : 0 ≤ R) :
    CellLaw n k D γ d₀ R 0 P S := by
  refine ⟨Measure.dirac blank,inferInstance,?_,fun _ => rfl,?_⟩
  · intro o ho
    rw [anchor_blank (blank_support ho),flatDist_self,mul_zero,layer]
    have h := (beta_mem n).1
    have hz := zeta_pos n
    exact mul_nonneg (by linarith) hR
  · intro t _
    dsimp only
    rw [blank_misfit]
    exact ⟨fun _ => map_zero _,by simp [forceNorm,dualSize],by simp [stressNorm,dualSize]⟩

theorem actual_cell_law (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < B) (ha : 0 < a) (hD : 0 < D)
    (hη : 6 * η B g ≤ 2) (hw : windowRate K B a g < zeta n/20)
    (hi : CellIntegrable (τ B) (midpoint B j) F)
    (hs : ∀ᵐ s, LocalResidualAt (beta n * shellRadius E c B a s / D) (F s))
    (hz : ∀ᵐ s, energyTime E B a s ≤ 2 → F s = 0)
    (hr : 0 ≤ r) (hf : ∀ᵐ s, forceNorm (F s) ≤ ENNReal.ofReal r)
    (ht : ∀ᵐ s, stressNorm D (F s) ≤ ENNReal.ofReal r)
    (heq : ∀ᵐ s, EquivariantResidual (F s))
    (hpos : ∀ s, 2 * η B g < energyTime E B a s →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
        stressNorm D G ≤ ENNReal.ofReal r →
        LocalResidualAt (layer n (shellRadius E c B a s) 2 / D) G →
        CellLaw n k D γ d₀ (shellRadius E c B a s) G P S) :
    CellLaw n k D γ d₀ (shellRadius E c B a (midpoint B j)) (cellMean hi) P S := by
  by_cases h : activeCell (energyAt E B a) j
  · obtain ⟨hp,hl⟩ := mean_support he hK hc hb ha hD hη hw hi hs h
    exact hpos _ hp _ (cellMean_equivariant hi (ae_restrict_of_ae heq))
      (cellMean_dual (τ_pos hb) hi hr (ae_restrict_of_ae hf))
      (cellMean_dual (τ_pos hb) hi hr (ae_restrict_of_ae ht)) hl
  · rw [inactive_mean hb ha hi hz h]
    exact blank_law n k D γ d₀ P S (shellRadius_nonneg hc.le hb ha E _)


end CriticalNS.Scheme
