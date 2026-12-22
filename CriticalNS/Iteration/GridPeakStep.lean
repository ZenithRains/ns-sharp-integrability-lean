module

public import CriticalNS.Scales.Interpolation
public import CriticalNS.Scales.RatePeaks

public import CriticalNS.Iteration.RateSeries
public import CriticalNS.Iteration.GridPeakCore
public import CriticalNS.Iteration.PriorCorrection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! 正能量时刻的物理峰值。单步结论只需 E(t) 达到当前能量尺度 δ，之后利用 δ 收敛到零。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {d b l a C Q T t : ℝ} {N n : ℕ} {E : ℝ → ℝ} {u v : Velocity}
    {K : Hill.Kernel} {k : ℕ} {w : Fin (k+1) → ℝ}

/-- 在给定步能量阈值以上，每个时刻的增量都在一个完整核上达到指定高度。 -/
def StepPeak (d : ℝ) (N n : ℕ) (E : ℝ → ℝ) (w : Velocity) : Prop :=
  ∀ t, pace.δ d γ₁ N n ≤ E t → ∃ y : Torus, ∀ x, flatDist x y ≤ pace.coreRadius d γ₁ N n →
    coreFactor * pace.peakLevel d γ₁ N n ≤ ‖w t x‖

theorem peak_grid_time (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) :
    (timeUnit b l)⁻¹ * t = τ b * (t / spacing b a) := by
  subst a
  rw [← time_spacing hb hl]
  have h := τ_pos hb
  have g := timeUnit_pos hb hl
  field_simp

theorem restored_grid_peak
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    {X : GridIndex (timeCells (T/spacing b a)) → ℝ → Vec}
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b*l = a) (hw : ∀ i, 0 < w i)
    (hk : K.rOut ≤ 1/4) (hr : ∀ i ∈ selectedOrbits z, l*gridRadius Q w b z i ≤ 1/100)
    (hf : √3 * greenCost 0 * (l/b)^3 ≤ 1/4) (hη : η b γ₁ ≤ 1/16)
    (hsize : 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hg : ∀ s, gap (E s) a (energy v s))
    (hsep : ∀ s, GridSeparated l b z X s) (hu : ∀ s x, ‖u s x‖ ≤ 1)
    (ht : a ≤ E t) :
    let W := gridWave l Q w b (η b γ₁) (energyAt E b a) (gapAt E v b a) z K X
    ∃ j : ↥(timeCells (T/spacing b a)), ∀ x,
      flatDist x (scaledWrap l (X (j,true) ((timeUnit b l)⁻¹*t))) ≤ l/b/4 →
      coreFactor * (b^2/l) ≤ ‖restoreVelocity b l (u + W) t x‖ := by
  have hb₀ := zero_lt_one.trans_le hb
  have ha : 0 < a := heq ▸ mul_pos hb₀ hl
  have hσ := spacing_pos hb₀ ha
  let s := t / spacing b a
  have he : 1 ≤ energyAt E b a s := by
    rw [energyAt,show spacing b a * s = t from mul_div_cancel₀ _ hσ.ne']
    exact (one_le_div ha).mpr ht
  have hj : adjacent s ⊆ timeCells (T/spacing b a) := by
    rw [timeCells_eq]
    exact grid_covers hσ ((hT t (ha.trans_le ht).ne').trans (by linarith))
  obtain ⟨j,_,_,h⟩ := grid_peak_copy hb hl hw (fun s => (gapAt_mem ha hg s).2.1)
    hk hr hf hη he (gapAt_mem ha hg s).1 hj (hsep _) (hu _) hsize
  intro W
  refine ⟨j,fun x hx => ?_⟩
  rw [peak_grid_time hb₀ hl heq] at hx
  rw [restoreVelocity,pullVelocity,peak_grid_time hb₀ hl heq]
  exact h x hx

theorem eventual_peak_threshold (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      1/b^4 ≤ 1/4 ∧ √3 * greenCost 0 * (l/b)^3 ≤ 1/4 ∧
        η b γ₁ ≤ 1/16 ∧ 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b := by
  have h : ∀ᶠ b : ℝ in atTop, 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b :=
    eventually_ge_atTop _
  filter_upwards [core_parameters (pace := pace) hd γ₁_pos.le (√3 * greenCost 0),
    pace.eventually_η_small γ₁_pos, pace.eventually_B h] with N h₀ h₁ h₂
  intro n b l
  obtain ⟨hb,hl,hc,_⟩ := h₀ n
  have h4 : (4:ℝ) ≤ b^4 := hb.trans
    (le_self_pow₀ (pace.B_ge_one N n) (by decide : (4:ℕ) ≠ 0))
  exact ⟨one_div_le_one_div_of_le (by norm_num) h4,
    comparison_small (pace.B_ge_one N n) (pace.L_pos hd γ₁ N n) hl
      (mul_nonneg (Real.sqrt_nonneg _) (greenCost_nonneg _)) hc,h₁ n,h₂ n⟩

theorem eventual_grid_peak (hd : 0 < d) (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ {u v : Velocity} {K : Hill.Kernel} {w : Fin (k+1) → ℝ},
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let J := timeCells (T/spacing b a)
      ∀ {z : ↥J → OptionSpace (Fin (k+1))} {X : GridIndex J → ℝ → Vec},
      let wave : SavedWave := ⟨J,k,w,z,η b γ₁,energyAt E b a,gapAt E v b a,K,X⟩
      (∀ t, gap (E t) a (energy v t)) → K.rOut ≤ 1/b^4 → wave.Valid Q b l →
      (∀ t, GridSeparated l b z X t) → Prior.GoodCorrection (1/l) u →
      StepPeak pace d N n E (restoreVelocity b l (u + wave.wave Q b l)) := by
  filter_upwards [eventual_peak_threshold (pace := pace) hd] with N hN
  intro n k u v K w b l a J z X wave hg hK hw hsep hu t ht
  obtain ⟨hk,hf,hη,hs⟩ := hN n
  obtain ⟨j,h⟩ := restored_grid_peak (w := w) (Q := Q) (pace.B_ge_one N n)
    (pace.L_pos hd γ₁ N n) (pace.B_mul_L d γ₁ N n) hw.bands (hK.trans hk)
    hw.small hf hη hs hT hg hsep hu.top ht
  exact ⟨_,h⟩

theorem hasPeaks_of_steps {W : ℕ → Velocity} (hd : 0 < d) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖W n t x‖ ≤ C * pace.peakLevel d γ₁ N n)
    (h : ∀ᶠ n in atTop, StepPeak pace d N n E (W n)) (ht : 0 < E t) :
    HasPeaks (pace.B N) (pace.L d γ₁ N) W t := by
  refine pace.hasPeaks_of_core hd γ₁_pos hC hw coreFactor_pos ?_
  filter_upwards [h,(pace.δ_tendsto hd γ₁_pos N).eventually_le_const ht] with n hn hs
  exact hn t hs

theorem rough_of_steps {W : ℕ → Velocity} (hd : 0 < d) (hC : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (W n)))
    (ha : ∀ n t, (eLpNorm (W n t) 2 dx).toReal ≤ C * √(pace.δ d γ₁ N n))
    (hs : ∀ n t x, ‖W n t x‖ ≤ C * pace.peakLevel d γ₁ N n)
    (h : ∀ᶠ n in atTop, StepPeak pace d N n E (W n)) (ht : 0 < E t) :
    ¬ WeakThree (limitField W t) := by
  refine pace.rough_of_core hd γ₁_pos hC hw ha hs coreFactor_pos ?_
  filter_upwards [h,(pace.δ_tendsto hd γ₁_pos N).eventually_le_const ht] with n hn he
  exact hn t he

end CriticalNS.Scheme
