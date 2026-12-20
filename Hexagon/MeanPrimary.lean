module

public import Hexagon.PrimaryBudget
public import Hexagon.ResidualDyadic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 公开版 (meanpr)。任意投影测试下的主脉冲平均等于负的格宽乘以低通残差。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse ChoiceSpace
open scoped ENNReal
variable {D γ : ℝ} {G : Residual} {k : ℕ}

theorem occupation_zero (hD : 0 < D) (hg : 0 < γ) (k : ℕ) :
    occupation hD γ k 0 ≤ 0 := by
  obtain ⟨C,_,hb⟩ := occupation_le hg
  have hf : forceNorm 0 ≤ ENNReal.ofReal 0 := by simp [forceNorm, dualSize]
  have hs : stressNorm D 0 ≤ ENNReal.ofReal 0 := by simp [stressNorm, dualSize]
  simpa using hb hD k 0 le_rfl hf hs

theorem primary_empty {w : Fin (k+1) → Dir → Torus → ℝ} (hD : 0 < D) (hg : 0 < γ)
    (he : (∑ a, starts D γ 2 (gridBand D k) w a univ) = ENNReal.ofReal (occupation hD γ k 0)) :
    primaryLaw D γ 2 (gridBand D k) w = Measure.dirac blank := by
  have hzero : occupied (starts D γ 2 (gridBand D k) w) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [occupied_mass,he,ENNReal.ofReal_eq_zero.mpr (occupation_zero hD hg k)]
  simp [primaryLaw,law,completeLaw,hzero]

theorem mean_primary (hD : 0 < D) (hg : 0 < γ) (hG : forceNorm G ≠ ⊤)
    (hr : occupation hD γ k G ≤ 1) :
    ∃ w : Fin (k+1) → Dir → Torus → ℝ,
      (∀ b e, w b e ∈ band (freqBall (gridBand D k b/D) (majorantRadius 2))) ∧
      (∀ b e x, 0 ≤ w b e x ∧ w b e x ≤ 6 * lowCost (2*π/2) *
        positiveAverage (gridBand D k b/D) (bandStress (gridBand_pos hD k b) hD G) x) ∧
      (∑ a, starts D γ 2 (gridBand D k) w a univ) = ENNReal.ofReal (occupation hD γ k G) ∧
      IsProbabilityMeasure (primaryLaw D γ 2 (gridBand D k) w) ∧
      (G = 0 → primaryLaw D γ 2 (gridBand D k) w = Measure.dirac blank) ∧
      ∀ (τ : ℝ) (φ : SpatialTest),
        (∫ o, primarySource D γ 2 τ (gridBand D k) o φ ∂primaryLaw D γ 2 (gridBand D k) w) =
          -τ * lowResidual (div_pos (wavelength_pos hD k) hD) G φ := by
  obtain ⟨w,hw,hp,he,hμ,hm⟩ := primaryBand_law hD (gridBand_pos hD k) hg hG hr
  refine ⟨w,hw,hp,he,hμ,?_,?_⟩
  · rintro rfl
    exact primary_empty hD hg he
  intro τ φ
  rw [hm]
  exact congrArg (fun x => -τ * x) (residualBand_action_sum hD hG k φ)

/-- s 为步内格宽。这里只用旧残差的两种预算，对任意真实格宽成立。 -/
theorem eventual_mean_primary {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∃ k : ℕ,
      let D := 1 / Scale.L d Scale.γ₁ N n
      let hD : 0 < D := one_div_pos.mpr (Scale.L_pos hd _ _ _)
      let a := Scale.η (Scale.B N n) Scale.γ₂
      let r := Scale.ρ N n
      a ≤ wavelength D k ∧ wavelength D k < 2*a ∧
      ∀ (G : Residual), forceNorm G ≤ ENNReal.ofReal r → stressNorm D G ≤ ENNReal.ofReal r →
        ∃ w : Fin (k+1) → Dir → Torus → ℝ,
          let μ := primaryLaw D amplitudeFactor 2 (gridBand D k) w
          IsProbabilityMeasure μ ∧ (G = 0 → μ = Measure.dirac blank) ∧
          (∑ a, starts D amplitudeFactor 2 (gridBand D k) w a univ) < 1 ∧
          ∀ (s : ℝ) (φ : SpatialTest),
            (∫ o, primarySource D amplitudeFactor 2 s (gridBand D k) o φ ∂μ) =
              -s * lowResidual (div_pos (wavelength_pos hD k) hD) G φ := by
  filter_upwards [eventual_occupation hd Scale.γ₁_pos.le
    (Scale.γ₁_pos.trans Scale.γ₁_lt_γ₂).le amplitudeFactor_pos zero_lt_one] with N hN
  intro n
  obtain ⟨k,hl,hu,hk,ho⟩ := hN n
  refine ⟨k,hl,hu,?_⟩
  intro G hf hs
  have hG := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hD := one_div_pos.mpr (Scale.L_pos hd Scale.γ₁ N n)
  have hr := ho G hf hs
  obtain ⟨w,hw,hp,he,hμ,hz,hm⟩ := mean_primary hD amplitudeFactor_pos hG hr.le
  refine ⟨w,hμ,hz,?_,hm⟩
  · rw [he]
    exact ENNReal.ofReal_lt_one.mpr hr

end Hexagon.Positive
