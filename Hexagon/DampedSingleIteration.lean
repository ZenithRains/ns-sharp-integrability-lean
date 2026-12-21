module

public import Hexagon.DampedSingleHypotheses
public import Hexagon.DampedSingleReady
public import Hexagon.DampedSingleRecord
public import Hexagon.PlainMotion
public import Hexagon.SingleAdvance
import Mathlib.Tactic.Positivity

/-!
# 公开命题 2.1 的全环面单步

先同时选取所有理想脉冲和时间修正，再安放实际中心。旧脉冲允许任意时间
原点，每层每格至多四十八条。新脉冲每格至多两条。所有代共用同一组常数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Hexagon.Fourier Damped Scale Pulse Chart ChoiceSpace
open scoped Real ENNReal NNReal ContDiff

variable {E : ℝ → ℝ} {d c C P κ : ℝ} {N n : ℕ} {v Y : Velocity} {W : SavedWave}
    {w : Fin n → SavedWave} {Z : Fin n → Velocity}

/-- 单步结果。P 为修正的导数常数，随代数的增长只在显式 m⁴ 因子中出现。 -/
structure StepConclusion (E : ℝ → ℝ) (d c C P : ℝ) (N n : ℕ)
    (v : Velocity) (W : SavedWave) (Y : Velocity) : Prop where
  pulse : NewWave W c C (B N n) (L d γ₁ N n)
  correction : GoodCorrection (1/L d γ₁ N n) Y
  output :
    let b := B N n
    let l := L d γ₁ N n
    let a := δ d γ₁ N n
    let U := amplitudePrice (peakCost C)
    ∃ S, StepOutput E 2 b l a (η b γ₁) (P*m N n^4)
      (singleStepForce 2 U) (singleStepStress 2 U * η b γ₂) (B N (n+1)) (ρ N (n+1))
      (rescaledVelocity b l v) Y (W.wave b l) S

theorem StepConclusion.advance (h : StepConclusion E d c C P N n v W Y) (hd : 0 < d)
    (hh : History w Z d c C N v) :
    let v' := v + increment d N n W Y
    StageConditions E (B N (n+1)) (δ d γ₁ N (n+1)) (ρ N (n+1)) v' ∧
    History (Fin.snoc w W) (Fin.snoc Z Y) d c C N v' := by
  intro v'
  obtain ⟨S,hs⟩ := h.output
  refine ⟨?_,hh.next h.pulse.valid h.correction rfl⟩
  have hnext := StageConditions.of_input hs.physical hs.bounds
  rw [add_assoc,restore_add,restore_rescale (B_pos N n) (L_pos hd γ₁ N n)] at hnext
  rw [δ_succ]
  exact hnext

theorem eventual_step (hE : LipEnergy E) (hs : ContDiff ℝ 2 E) (hd : 0 < d)
    (hc : 0 < c) (hC : 0 < C) (hBC : RecordBounds 2 c C)
    (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {w : Fin n → SavedWave} {Z : Fin n → Velocity} {v : Velocity},
      History w Z d c C N v → StageConditions E (B N n) (δ d γ₁ N n) (ρ N n) v →
      ∃ W Y, StepConclusion E d c C (correctionSlopeCost d (amplitudePrice (peakCost C)) hκ)
        N n v W Y := by
  obtain ⟨T,hT,hbound⟩ := support_bound hE
  obtain ⟨K,hK⟩ := hE.2.2
  have hC₀ := (peakCost_pos hC).le
  have hF := (add_pos one_pos (wideValue_pos hc hC)).le
  have hH := (add_pos one_pos (wideGradient_pos hc hC)).le
  have hP := correctionSlopeCost_nonneg d (amplitudePrice_nonneg hC₀) hκ
  have hp : 0 < κ/2 := by positivity
  have hpκ : 2*(κ/2) ≤ κ := (mul_div_cancel₀ κ (by norm_num : (2:ℝ) ≠ 0)).le
  filter_upwards [eventual_short hd hC,eventually_η_small γ₁_pos,
    eventually_scaled_lip hK hd γ₁_pos.le (by norm_num [γ₁]),
    eventual_ready hE hs hd (zero_le_one.trans hT) hbound hC₀ hp hpκ hκ zero_lt_one,
    eventual_motion hd hc hC 2,
    eventual_single_advance hd hc hC 2 hK hbound hC₀ hF hH hP]
    with N hshort hη he hgrid hflow hstep
  intro n w Z v hh hv
  let b := B N n
  let l := L d γ₁ N n
  let D := 1/l
  let a := δ d γ₁ N n
  let q := η b γ₁
  have hb : 0 < b := B_pos N n
  have hl : 0 < l := L_pos hd γ₁ N n
  have hD : 0 < D := one_div_pos.mpr hl
  have ha : 0 < a := δ_pos hd γ₁ N n
  have hq : 0 < q := η_pos hb _
  have h := hv.input
  have g := hv.physical
  have htop := hh.top hd hc hC hshort
  obtain ⟨k,_,hℓ,hℓ',hop⟩ := hgrid n
  obtain ⟨z,hz,y,y',htrace,hy₀,hym,hyd,hytop,hyLap,hpair,hcorrect⟩ := hop h g htop
  have hw : ∀ i, η b γ₂ ≤ gridBand D k i := gridBand_lower hD hℓ
  have hw₀ := gridBand_pos hD k
  have hG (s) : gapAt E v b a s ≤ 10 := (gapAt_mem ha g.energy_gap s).2.1
  have hg₀ := h.gap_rate g hb hl (B_mul_L d γ₁ N n) hC₀ (hη n)
    (ρ_pos N n).le (ρ_le_one N n) (he n) htop
  have hA (i) := (gridAmplitude_uniform hb ha hw₀ (hη n) g.energy_gap (he n) hg₀ 2 z i
    ).continuous.continuousOn (s := gridWindow b i)
  obtain ⟨X,hm⟩ := hflow n hh h.trace.continuous hv.smooth hv.div hℓ hℓ'.le hw₀ hq hG hA
  obtain ⟨_,hv₀,hv₁,hv₂⟩ := hh.drift_good hd hc hC hshort h.trace.continuous hv.smooth hv.div
  obtain ⟨hlip,hout⟩ := hstep n k (z := z) (X := X) (K := profileKernel hb)
    h g htop hz hw (profileKernel_radius hb).le hℓ hℓ'.le hm.motion hm.speed hv₀ hv₁ hv₂
    hm.separated (fun t => hm.old_separated hh.valid hd hc hshort (hh.split hd t))
    (fun t i hi => hm.displacement hA hv₁ hi)
    htrace hy₀ hym hyd hytop hyLap hpair hcorrect
  have hnew := record_new hBC (B_ge_one N n) hl hw hq hG hlip hm.motion hm.speed
  refine ⟨_,y,hnew,⟨htrace.smooth,hytop⟩,?_⟩
  dsimp only
  rw [record_wave hb]
  exact ⟨_,hout⟩

/-- 新方程的两种预算也直接作用在速度确定的残差上。 -/
theorem StepConclusion.price (h : StepConclusion E d c C P N n v W Y) :
    let b := B N n
    let l := L d γ₁ N n
    let V := rescaledVelocity b l v + Y + W.wave b l
    let U := amplitudePrice (peakCost C)
    ∀ᵐ t, DualPrice (1/l) (canonicalResidual (1/l) (√b)⁻¹ V t)
      (singleStepForce 2 U) (singleStepStress 2 U * η b γ₂) := by
  intro b l V U
  obtain ⟨_,hs⟩ := h.output
  have he := residual_unique hs.regular.trace (hs.balance.mono fun _ ht => ht.1)
  filter_upwards [he,hs.balance] with t ht hp
  rw [ht]
  exact hp.2

end Hexagon.Positive.Plain

namespace Hexagon

open Filter Scale Positive.Plain
open scoped ContDiff

/-- 公开版命题 2.1。先固定每层的振幅与半径常数，再给定能量。
阈值对所有层数和满足先验条件的历史同时有效。 -/
theorem proposition21 :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ E : ℝ → ℝ, (∀ t, 0 ≤ E t) → ContDiff ℝ ∞ E → HasCompactSupport E →
      let d := 1+supEnergy E
      let P := correctionSlopeCost d (Positive.amplitudePrice (peakCost C))
        (show (1:ℝ)/8 < 1/4 by norm_num)
      ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {w : Fin n → SavedWave} {Z : Fin n → Velocity} {v : Velocity},
        History w Z d c C N v → StageConditions E (B N n) (δ d γ₁ N n) (ρ N n) v →
        ∃ W Y, StepConclusion E d c C P N n v W Y ∧
          StageConditions E (B N (n+1)) (δ d γ₁ N (n+1)) (ρ N (n+1))
            (v + increment d N n W Y) ∧
          History (Fin.snoc w W) (Fin.snoc Z Y) d c C N (v + increment d N n W Y) := by
  obtain ⟨c,C,hc,hcC,hBC⟩ := exists_recordBounds 2
  refine ⟨c,C,hc,hcC,?_⟩
  intro E he hs hsup d P
  have hE : LipEnergy E := ⟨he,hsup,hs.lipschitzWith_of_hasCompactSupport hsup (by simp)⟩
  have hd := start_pos hE
  filter_upwards [eventual_step hE (hs.of_le (by simp)) hd hc (hc.trans hcC) hBC
    (by norm_num : (0:ℝ) < 1/8) (by norm_num)] with N hh
  intro n w Z v h hv
  obtain ⟨W,Y,hs'⟩ := hh n h hv
  exact ⟨W,Y,hs',hs'.advance hd h⟩

end Hexagon
