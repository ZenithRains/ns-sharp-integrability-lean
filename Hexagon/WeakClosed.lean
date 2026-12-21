module

public import Hexagon.WeakInterpolation
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 强二次收敛保持同一个弱三次常数。只移动超水平集的阈值，不选空间子列。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f g : X → F} {q C D r : ℝ} {s : ℝ}

def tailMeasure (μ : Measure X) (f : X → F) (r : ℝ) :=
  μ.real {x | r < ‖f x‖}

theorem superlevel_sub (hf : FiniteLevels μ f) (hg : FiniteLevels μ g)
    (hr : 0 < r) (hs : 0 < s) :
    μ {x | r+s < ‖(f-g) x‖} ≠ ∞ ∧
    tailMeasure μ (f-g) (r+s) ≤ tailMeasure μ f r + tailMeasure μ g s := by
  have hU := (measure_union_le (μ := μ) {x | r < ‖f x‖} {x | s < ‖g x‖}).trans_lt
    (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (hf r hr),lt_top_iff_ne_top.mpr (hg s hs)⟩)
  suffices h : {x | r+s < ‖(f-g) x‖} ⊆ {x | r < ‖f x‖} ∪ {x | s < ‖g x‖} from
    ⟨((measure_mono h).trans_lt hU).ne,(measureReal_mono h hU.ne).trans (measureReal_union_le _ _)⟩
  intro x hx
  change r+s < ‖f x-g x‖ at hx
  by_contra h
  simp only [mem_union,mem_ofPred_eq,not_or,not_lt] at h
  exact hx.not_ge ((norm_sub_le _ _).trans (add_le_add h.1 h.2))

theorem sub_bound (hf : Cubic μ f C) (hg : Cubic μ g D) :
    Cubic μ (f-g) (8*(C+D)) := by
  have h (r : ℝ) (hr : 0 < r) := superlevel_sub hf.finite hg.finite
    (half_pos hr) (half_pos hr)
  simp only [add_halves] at h
  refine ⟨fun r hr => (h r hr).1,?_⟩
  intro r hr
  change r^3 * tailMeasure μ (f-g) r ≤ _
  have h0 := half_pos hr
  calc
    _ ≤ r^3*(tailMeasure μ f (r/2)+tailMeasure μ g (r/2)) :=
      mul_le_mul_of_nonneg_left (h r hr).2 (by positivity)
    _ = 8*((r/2)^3*tailMeasure μ f (r/2)+(r/2)^3*tailMeasure μ g (r/2)) := by ring
    _ ≤ 8*(C+D) := mul_le_mul_of_nonneg_left (add_le_add (hf.bound _ h0) (hg.bound _ h0)) (by norm_num)

theorem approx_bound (hg : Cubic μ g C) (hf : MemLp (g-f) 2 μ)
    (hs : 0 < s) (hr : s < r) :
    tailMeasure μ f r ≤ C/s^3 + (eLpNorm (g-f) 2 μ).toReal^2/(r-s)^2 := by
  have he := sub_pos.mpr hr
  have h := (superlevel_sub hg.finite (finiteLevels_of_memLp hf (by norm_num) (by norm_num)) hs he).2
  rw [sub_sub_cancel,add_sub_cancel] at h
  refine h.trans (add_le_add ((le_div_iff₀' (by positivity)).mpr (hg.bound s hs))
    ((le_div_iff₀' (by positivity)).mpr ?_))
  simpa only [Real.rpow_two,tailMeasure] using quadratic_bound hf (r-s) he

theorem closed_bound {ι : Type*} {l : Filter ι} {u : ι → X → F}
    (hm : ∀ᶠ i in l, MemLp (u i-f) 2 μ)
    (ht : Tendsto (fun i => eLpNorm (u i-f) 2 μ) l (𝓝 0))
    (hc : ∃ᶠ i in l, Cubic μ (u i) C) :
    Cubic μ f C := by
  obtain ⟨i,hi,hm'⟩ := (hc.and_eventually hm).exists
  have fin := finiteLevels_of_memLp hm' (by norm_num) (by norm_num)
  constructor
  · intro r hr
    simpa only [add_halves,sub_sub_cancel] using
      (superlevel_sub hi.finite fin (half_pos hr) (half_pos hr)).1
  intro r hr
  have he : Tendsto (fun i => (eLpNorm (u i-f) 2 μ).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have h (s : ℝ) (hs : 0 < s) (hsr : s < r) : s^3*tailMeasure μ f r ≤ C := by
    have hb := (((he.pow 2).div_const ((r-s)^2)).const_add (C/s^3))
    simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hb
    refine (le_div_iff₀' (by positivity : 0 < s^3)).mp (ge_of_tendsto_of_frequently hb ?_)
    exact (hc.and_eventually hm).mono fun _ hi => approx_bound hi.1 hi.2 hs hsr
  have hl : Tendsto (fun t : ℝ => t) (𝓝[<] r) (𝓝 r) := nhdsWithin_le_nhds
  apply le_of_tendsto ((hl.pow 3).mul_const (tailMeasure μ f r))
  filter_upwards [hl.eventually (lt_mem_nhds hr),self_mem_nhdsWithin] with s hs hsr
  exact h s hs hsr

end Hexagon.Distribution
