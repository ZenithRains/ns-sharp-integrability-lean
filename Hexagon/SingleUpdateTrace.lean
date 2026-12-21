module

public import Hexagon.SingleIncrement
public import Hexagon.PlainRecord
public import Hexagon.PlainHistory
public import Hexagon.GridSourceFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 全环面更新的时间正则性。实际速度场在每个时刻由投影恢复，
静默、空间均值和无散性均在工作单位下给出。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

variable {V W Y Z Z' : Velocity} {E : ℝ → ℝ} {c C : ℝ}

theorem singleWave_project (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*singleRadius Q d b z i*K.rOut < 1/2) :
    projectVelocity (singleWaveInput l Q d b m e G z K X) = singleWave l Q d b m e G z K X :=
  funext fun _ => singleWaveInput_project hb hl hd hk

theorem singleWave_trace (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*singleRadius Q d b z i*K.rOut < 1/2)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ∃ R, LipschitzWith R (gridAmplitude Q d b m e G z i))
    (hX : ∀ i ∈ selectedOrbits z, CenterMotion l (gridWindow b i) V
      (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hV : ∀ t x, ‖V t x‖ ≤ b^(3/2:ℝ)) :
    let w := singleWave l Q d b m e G z K X
    let w' := projectVelocity (singleWaveRate l Q d b m e G z K X V)
    GlobalTrace w w' ∧ (∀ t, (∫ x, w t x ∂dx) = 0) ∧ ∀ t, divergenceX (w t) = 0 := by
  have hL (i) (hi : i ∈ selectedOrbits z) : ∃ L, LipschitzOnWith L (X i) (gridWindow b i) :=
    ⟨_,gridCenter_lip hb hd hm hG (hX i hi) (fun t _ => hV t _)⟩
  have ht := singleWaveInput_trace hb hl hd hk hX hL (fun i _ => hA i)
  dsimp only
  rw [← singleWave_project hb hl hd hk]
  exact ⟨ht.leray,fun t => integral_leray (ht.smooth t),fun t => divergenceX_leray (ht.smooth t)⟩

theorem update_trace (h : Input E a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (hm : 0 < m) (hm' : m ≤ 1)
    (hZ : GlobalTrace Z Z') (hM : ∀ t, (∫ x, Z t x ∂dx) = 0)
    (hD : ∀ t, divergenceX (Z t) = 0)
    (h₀ : ∀ t, energyTime E b a t ≤ 2*m → Z t = 0)
    (hd : ∀ k, 0 < d k) (hk : ∀ i ∈ selectedOrbits z, l*singleRadius Q d b z i*K.rOut < 1/2)
    (hG : ∀ s, G s ≤ 10) (hA : ∀ i, ∃ R, LipschitzWith R (gridAmplitude Q d b m e G z i))
    (hz : ∀ t, energyTime E b a t ≤ 6*m → ∀ i, gridAmplitude Q d b m e G z i t = 0)
    (hX : ∀ i ∈ selectedOrbits z, CenterMotion l (gridWindow b i) V
      (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hV : ∀ t x, ‖V t x‖ ≤ b^(3/2:ℝ)) :
    let w := singleWave l Q d b m e G z K X
    let w' := projectVelocity (singleWaveRate l Q d b m e G z K X V)
    Input (energyTime E b a) m (rescaledVelocity b l W + Z + w)
      (rescaledSlope b l Y + Z' + w') := by
  intro w w'
  obtain ⟨ht,hmean,hdiv⟩ := singleWave_trace hb hl hd hk hm hG hA hX hV
  have hu := h.trace.rescale hb hl
  have hv := hu.add hZ
  refine ⟨hv.add ht,?_,?_,?_⟩
  · intro t ht
    have hW := h.rescaled_quiet hb hl he t (by linarith)
    have hw : w t = 0 := by simp [w,singleWave,hz t (by linarith)]
    rw [Pi.add_apply,Pi.add_apply,hW,h₀ t ht,hw,add_zero,add_zero]
  · intro t
    have hi {u v : Slice} (hu : SmoothSlice u) (hv : SmoothSlice v)
        (hm : (∫ x, u x ∂dx) = 0) (hn : (∫ x, v x ∂dx) = 0) :
        (∫ x, (u+v) x ∂dx) = 0 := by
      simp only [Pi.add_apply,integral_add hu.integrable hv.integrable,hm,hn,zero_add]
    exact hi (hv.smooth t) (ht.smooth t)
      (hi (hu.smooth t) (hZ.smooth t) (h.rescaled_mean b l t) (hM t)) (hmean t)
  intro t
  exact gridSolenoidal_add (hv.smooth t) (ht.smooth t)
    (gridSolenoidal_add (hu.smooth t) (hZ.smooth t) (h.rescaled_div b l t) (hD t)) (hdiv t)

theorem History.update {d₀ : ℝ} {N n : ℕ} {old : Fin n → SavedWave} {past : Fin n → Velocity}
    (h : History old past d₀ c C N W) (hd : 0 < d₀)
    (hr : (record (L d₀ γ₁ N n) Q d (B N n) m e G z K X).Valid c C (B N n) (L d₀ γ₁ N n))
    (hz : GoodCorrection (1/L d₀ γ₁ N n) Z) :
    let l := L d₀ γ₁ N n
    let b := B N n
    let w := singleWave l Q d b m e G z K X
    let w' := record l Q d b m e G z K X
    History (Fin.snoc old w') (Fin.snoc past Z) d₀ c C N
      (restoreVelocity b l (rescaledVelocity b l W + Z + w)) := by
  intro l b w w'
  refine h.next hr hz ?_
  rw [add_assoc,restore_add,restore_rescale (B_pos N n) (L_pos hd _ _ _)]
  unfold increment w'
  rw [record_wave (B_pos N n)]

end Hexagon.Positive.Plain
