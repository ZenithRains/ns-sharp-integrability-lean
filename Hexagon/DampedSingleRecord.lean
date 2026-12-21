module

public import Hexagon.PlainRecord
public import Hexagon.PlainHistory
public import Hexagon.RadialKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 每格两条脉冲的实际记录

旧记录允许每格四十八条。新记录至多两条，核使用固定单位径向光滑函数
在 B⁻⁴ 的伸缩。每个中心都有物理空间的提升，在整个闭窗内给出速度，
包括振幅的零点和两端。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions
open scoped Real Topology ENNReal NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι} {d : ι → ℝ}
    {l b c C m Q : ℝ} {e G : ℝ → ℝ} {K : Hill.Kernel}
    {X : GridIndex J → ℝ → Vec} {V : Velocity}

def profileKernel {b : ℝ} (hb : 0 < b) : Hill.Kernel :=
  Hill.bump (show 0 < 1/b^4 by positivity)

theorem profileKernel_radius (hb : 0 < b) : (profileKernel hb).rOut = 1/b^4 := rfl

theorem profileKernel_radial (hb : 0 < b) (g : Vec ≃ₗᵢ[ℝ] Vec) (x : Vec) :
    (profileKernel hb).normed volume (g x) = (profileKernel hb).normed volume x :=
  Hill.bump_normed_isometry (show 0 < 1/b^4 by positivity) g x

structure NewWave (w : SavedWave) (c C b l : ℝ) : Prop where
  valid : w.Valid c C b l
  count : ∀ j, (w.fiber j).card ≤ 2
  fixed : ∃ hb : 0 < b, ∀ i, w.K i = profileKernel hb
  lift : ∀ i, ∃ X : ℝ → Vec,
    (∀ t, w.path i t = scaledWrap l (X t)) ∧
    LipschitzOnWith (C*b^(3/2:ℝ)).toNNReal X (w.window b i) ∧
    ∀ t ∈ w.window b i, ∃ v, HasDerivWithinAt X v (w.window b i) t ∧ ‖v‖ ≤ C*b^(3/2:ℝ)

theorem record_two (j : ℤ) : ((record l Q d b m e G z K X).fiber j).card ≤ 2 := by
  refine le_trans (b := (Finset.univ : Finset Bool).card) ?_ (by simp)
  apply Finset.card_le_card_of_injOn (fun i => i.val.2) (fun _ _ => Finset.mem_univ _)
  intro i hi k hk hik
  exact Subtype.ext (Prod.ext (Subtype.ext ((Finset.mem_filter.mp hi).2.trans
    (Finset.mem_filter.mp hk).2.symm)) hik)

theorem record_new (hBC : RecordBounds Q c C) (hb : 1 ≤ b) (hl : 0 < l)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hm : 0 < m) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ∃ R, LipschitzWith R (gridAmplitude Q d b m e G z i))
    (hX : ∀ i ∈ selectedOrbits z, CenterMotion l (gridWindow b i) V
      (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hV : ∀ t x, ‖V t x‖ ≤ b^(3/2:ℝ)) :
    NewWave (record l Q d b m e G z (profileKernel (zero_lt_one.trans_le hb)) X) c C b l := by
  have hb' := zero_lt_one.trans_le hb
  have hd' (k) := (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hk : (profileKernel hb').rOut ≤ 1 :=
    (one_div_le_one_div_of_le one_pos (one_le_pow₀ hb)).trans_eq (one_div_one)
  have hh := mul_le_mul_of_nonneg_right hBC.height (Real.rpow_pos_of_pos hb' (3/2:ℝ)).le
  refine ⟨record_valid hBC hb hl hd hm hG hk hA hX hV,record_two,
    ⟨hb',fun _ => rfl⟩,fun i => ?_⟩
  rw [record_window]
  refine ⟨X i.val,fun _ => rfl,?_,fun t ht => ?_⟩
  · refine (gridCenter_lip hb' hd' hm hG (hX i.val i.property)
      (fun t _ => hV t _)).weaken (Real.toNNReal_mono ?_)
    simpa only [add_mul,one_mul] using hh
  obtain ⟨v,hv,hbnd⟩ := gridCenter_speed hb' hd' hm hG (hX i.val i.property) ht (hV t _)
  exact ⟨v,hv,hbnd.trans hh⟩

end Hexagon.Positive.Plain
