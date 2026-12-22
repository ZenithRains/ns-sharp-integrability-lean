module

public import CriticalNS.Correction.StartChange
public import CriticalNS.Vortex.PositionResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 局域构造中含零模的位置频带。先选起点密度，期望等式对所有格宽成立。
截断后的权重可以失去有限频谱。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse ChoiceSpace
open scoped ENNReal
variable {D d₀ γ M ρ : ℝ} {s : Set Torus} {F : TensorField}
  {n : ℕ} {χ : Torus → ℝ}

def positionBudget (γ M : ℝ) (n : ℕ) :=
  ((n:ℝ) + 1) * (bandCost 2 γ * (max lowMass bandMoment * M))

theorem position_starts (hD : 0 < D) (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2)
    (hg : 0 < γ) (hF : SmoothTensor F) (hsym : ∀ x i j, F i j x = F j i x)
    (hM : tensorMass (boxVolume D⁻¹) F ≤ M) (hG : tensorGradientMass D F ≤ M)
    (hsmall : positionBudget γ M n ≤ 1) :
    ∃ w : Fin (n+1) → Dir → Torus → ℝ,
      (∀ b e, w b e ∈ band (freqBall (gridBand d₀ n b/D) (majorantRadius 2))) ∧
      (∀ b e x, 0 ≤ w b e x ∧ w b e x ≤ 6 * lowCost (2*π/2) *
        positiveAverage (gridBand d₀ n b/D) (positionBand D d₀ b.val F) x) ∧
      (∀ b, (∑ e, ∫ x, |w b e x| ∂boxVolume D⁻¹) ≤
        densityCost 2 * tensorMass (boxVolume D⁻¹) (positionBand D d₀ b.val F)) ∧
      IsProbabilityMeasure (primaryLaw D γ 2 (gridBand d₀ n) w) ∧
      (∀ χ : Torus → ℝ, Continuous χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        IsProbabilityMeasure (primaryLaw D γ 2 (gridBand d₀ n) (fun b => clip χ (w b)))) ∧
      ∀ (τ : ℝ) (φ : SpatialTest),
        (∫ o, primarySource D γ 2 τ (gridBand d₀ n) o φ ∂primaryLaw D γ 2 (gridBand d₀ n) w) =
          τ * lowResidual (div_pos (wavelength_pos (zero_lt_one.trans_le h₀) n) hD)
            (stressResidual D hF) φ := by
  have h := zero_lt_one.trans_le h₀
  have hd := gridBand_pos h n
  have hQ : (0:ℝ) < 2 := by norm_num
  have hh (b : Fin (n+1)) := lemma_2_5 hQ (hd b) hD (positionBand_mem hD h b.val F)
    (positionBand_symmetric D d₀ b.val hsym)
  choose w hw hp he hm ht using fun b => (hh b).2.2
  have hpos (b e x) := (hp b e x).1
  have hwc (b e) := (hw b e).1.continuous
  have hmass (b : Fin (n+1)) := positionBand_mass hD h₀ h₂ hF hM hG b.val
  have hB : Fintype.card (Fin (n+1)) * (bandCost 2 γ * (max lowMass bandMoment * M)) ≤ 1 := by
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      (show ((n:ℝ)+1) * (bandCost 2 γ * (max lowMass bandMoment * M)) ≤ 1 from hsmall)
  have hr := mul_nonneg (lowMass_pos.le.trans (le_max_left lowMass bandMoment))
    ((tensorMass_nonneg _ _).trans hM)
  have hμ := primaryLaw_probability D hg hQ hd hr hB hwc hpos hm hmass
  refine ⟨w,hw,hp,hm,hμ,?_,?_⟩
  · intro χ hχ hc
    exact primaryLaw_probability D hg hQ hd hr hB
      (fun b e => hχ.mul (hwc b e)) (fun b e x => mul_nonneg (hc x).1 (hpos b e x))
      (fun b => (clip_mass D hχ hc (hwc b)).trans (hm b)) hmass
  · intro τ φ
    rw [primarySource_mean hD hg 2 τ hd hw hpos he (fun b => positionBand_smooth hD h b.val F)
        (fun b => (hh b).2.1.1) φ, ← positionBand_residual_sum hD h hF n,
      LinearMap.sum_apply]
    rfl


theorem position_zero_law {w : Fin (n+1) → Dir → Torus → ℝ}
    (hD : 0 < D) (h₀ : 0 < d₀) (hg : 0 < γ)
    (hF : Integrable (tensorValue F) dx) (hz : tensorMass (boxVolume D⁻¹) F = 0)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hm : ∀ b, (∑ e, ∫ x, |w b e x| ∂boxVolume D⁻¹) ≤
      densityCost 2 * tensorMass (boxVolume D⁻¹) (positionBand D d₀ b.val F)) :
    primaryLaw D γ 2 (gridBand d₀ n) w = Measure.dirac blank := by
  have hH (b : Fin (n+1)) : tensorMass (boxVolume D⁻¹) (positionBand D d₀ b.val F) ≤
      0 * min (gridBand d₀ n b) 1 := by
    simpa only [hz,mul_zero,zero_mul] using positionBand_L1 hD h₀ hF b.val
  have hsum := totalWeight D hg (by norm_num : (0:ℝ) < 2) (gridBand_pos h₀ n)
    le_rfl hw hp hm hH
  have hzero : occupied (starts D γ 2 (gridBand d₀ n) w) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [occupied_mass]
    simpa using hsum
  simp [primaryLaw,law,completeLaw,hzero]

theorem position_law (hD : 0 < D) (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hr : 0 < ρ)
    (hg : 0 < γ) (hF : SmoothTensor F) (hsym : ∀ x i j, F i j x = F j i x)
    (hM : tensorMass (boxVolume D⁻¹) F ≤ M) (hG : tensorGradientMass D F ≤ M)
    (hsmall : positionBudget γ M n ≤ 1) (hχ : Continuous χ)
    (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1) (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y) :
    ∃ m : Fin (n+1) → Dir → Torus → ℝ,
      let d := gridBand d₀ n
      let μ := primaryLaw D γ 2 d m
      let B := lossRate d₀ ρ * tensorMass (boxVolume D⁻¹) F
      IsProbabilityMeasure μ ∧ (∀ b e, Continuous (m b e)) ∧ (∀ b e x, 0 ≤ m b e x) ∧
      (∀ b e x, χ x = 0 → m b e x = 0) ∧
      (tensorMass (boxVolume D⁻¹) F = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ → ∃ E : Residual,
        forceNorm E ≤ ENNReal.ofReal (variationRate 2 * B) ∧
        stressNorm D E ≤ ENNReal.ofReal B ∧
        ∀ φ : SpatialTest, τ⁻¹ * (∫ o, primarySource D γ 2 τ d o φ ∂μ) =
          (lowResidual (div_pos (wavelength_pos (zero_lt_one.trans_le h₀) n) hD)
            (stressResidual D hF) - E) φ := by
  obtain ⟨w,hw,hp,hm,hμ,hν,he⟩ := position_starts hD h₀ h₂ hg hF hsym hM hG hsmall
  have h := zero_lt_one.trans_le h₀
  have hd := gridBand_pos h n
  have hi : Integrable (tensorValue F) dx := (continuous_tensorValue hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hwc (b e) := (hw b e).1.continuous
  have hclip (b e) : Continuous (clip χ (w b) e) := hχ.mul (hwc b e)
  have hn (b e x) : 0 ≤ clip χ (w b) e x := mul_nonneg (hc x).1 (hp b e x).1
  have hν' := hν χ hχ hc
  refine ⟨fun b => clip χ (w b), hν',hclip,hn,fun b e x hx => by simp [clip,hx],?_,?_⟩
  · exact fun hz => position_zero_law hD h hg hi hz hclip hn
      (fun b => (clip_mass D hχ hc (hwc b)).trans (hm b))
  intro τ ht
  have hl := weightedLoss_le hD h₀ hr hi hχ hc hs hone hsep hwc hp
  obtain ⟨hf,hs'⟩ := removedResidual_bounds (Q := 2) hD hg ht hd hwc
    (fun b e x => (hp b e x).1) hχ (fun x => (hc x).1)
  refine ⟨removedResidual D γ 2 τ (gridBand d₀ n) χ w,
    hf.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl (variationRate_nonneg 2))),
    hs'.trans (ENNReal.ofReal_le_ofReal ((total_removed hd D χ w).trans hl)),?_⟩
  intro φ
  simp only [removedResidual, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    primaryMean_apply,he]
  rw [mul_sub, inv_mul_cancel_left₀ ht.ne',sub_sub_cancel]

end CriticalNS.Scheme
