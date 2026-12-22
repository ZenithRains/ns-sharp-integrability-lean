module

public import CriticalNS.Uniqueness.WeakInterpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! 弱 L³ 的严格超水平集拟范数。用扩展非负实数保留无穷体积的情形，和论文的三次方预算逐点等价。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {f g : X → F} {C : ℝ}

def weakSize (μ : Measure X) (f : X → F) :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, ENNReal.ofReal r * μ {x | r < ‖f x‖} ^ (1/3 : ℝ)

theorem weakSize_cube (μ : Measure X) (f : X → F) :
    weakSize μ f ^ 3 =
      ⨆ r : ℝ, ⨆ _ : 0 < r, ENNReal.ofReal (r^3) * μ {x | r < ‖f x‖} := by
  rw [weakSize, ← ENNReal.rpow_natCast, ENNReal.iSup_rpow_of_pos (by norm_num)]
  refine iSup_congr fun r => ?_
  rw [ENNReal.iSup_rpow_of_pos (by norm_num)]
  refine iSup_congr fun hr => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_mul]
  norm_num

theorem weakSize_cube_le (hC : 0 ≤ C) :
    weakSize μ f ^ 3 ≤ ENNReal.ofReal C ↔ Cubic μ f C := by
  rw [weakSize_cube]
  simp only [iSup_le_iff]
  constructor
  · intro h
    have hfin (r : ℝ) (hr : 0 < r) : μ {x | r < ‖f x‖} ≠ ∞ :=
      (ENNReal.lt_top_of_mul_ne_top_right
        ((h r hr).trans_lt ENNReal.ofReal_lt_top).ne (by positivity)).ne
    refine ⟨hfin, fun r hr => ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_mul (by positivity),
      Measure.real_def, ENNReal.ofReal_toReal (hfin r hr)]
    exact h r hr
  · intro h r hr
    have hb := ENNReal.ofReal_le_ofReal (h.bound r hr)
    rwa [ENNReal.ofReal_mul (by positivity), Measure.real_def,
      ENNReal.ofReal_toReal (h.finite r hr)] at hb

theorem weakSize_ne_top :
    weakSize μ f ≠ ∞ ↔ ∃ C : ℝ, Cubic μ f C := by
  constructor
  · intro h
    refine ⟨(weakSize μ f ^ 3).toReal,(weakSize_cube_le ENNReal.toReal_nonneg).mp ?_⟩
    rw [ENNReal.ofReal_toReal (by simp [h])]
  · rintro ⟨C, h⟩
    have hb := (weakSize_cube_le (cube_nonneg h)).mpr h
    intro he
    rw [he, ENNReal.top_pow (by decide)] at hb
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hb)

theorem weakSize_congr (he : f =ᵐ[μ] g) : weakSize μ f = weakSize μ g := by
  unfold weakSize
  refine iSup_congr fun r => iSup_congr fun _ => ?_
  have hs : {x | r < ‖f x‖} =ᵐ[μ] {x | r < ‖g x‖} := by
    filter_upwards [he] with x hx
    simp [hx]
  rw [measure_congr hs]

theorem torus_weakSize {v : Slice} :
    WeakThree v ↔ AEStronglyMeasurable v dx ∧ weakSize dx v ≠ ∞ := by
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, weakSize_ne_top.mpr (by simpa only [torus_cubic] using h)⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, by simpa only [← torus_cubic] using weakSize_ne_top.mp h⟩

theorem tendsto_weakSize_iff {T : Type*} {l : Filter T} {v : T → X → F} :
    Tendsto (fun t => weakSize μ (v t)) l (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, Cubic μ (v t) ε := by
  constructor
  · intro h ε hε
    have hc : Tendsto (fun t => weakSize μ (v t) ^ 3) l (𝓝 0) := by
      simpa only [ENNReal.rpow_natCast, zero_pow (by decide : (3:ℕ) ≠ 0)] using
        h.ennrpow_const ((3:ℕ):ℝ)
    exact (hc.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).mono
      fun t ht => (weakSize_cube_le hε.le).mp (le_of_lt ht)
  · intro h
    have hc : Tendsto (fun t => weakSize μ (v t) ^ 3) l (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun a ha => .of_forall fun t => ha.trans_le bot_le, ?_⟩
      intro b hb
      obtain ⟨a,ha,hab⟩ := exists_between hb
      have ht := (hab.trans_le le_top).ne
      have hp := ENNReal.toReal_pos ha.ne' ht
      filter_upwards [h a.toReal hp] with t hbound
      exact ((weakSize_cube_le hp.le).mpr hbound).trans_lt
        (lt_of_eq_of_lt (ENNReal.ofReal_toReal ht) hab)
    have hr := hc.ennrpow_const (1/3 : ℝ)
    simp_rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
    norm_num at hr
    exact hr

theorem torus_continuous_weakSize {J : Set ℝ} {u : Velocity} :
    ContinuousWeakThreeOn J u ↔
      (∀ t ∈ J, AEStronglyMeasurable (u t) dx ∧ weakSize dx (u t) ≠ ∞) ∧
      ∀ t ∈ J, Tendsto (fun s => weakSize dx (u s - u t)) (𝓝[J] t) (𝓝 0) := by
  constructor
  · rintro ⟨hw, ht⟩
    exact ⟨fun t h => torus_weakSize.mp (hw t h),
      fun t h => tendsto_weakSize_iff.mpr fun ε hε =>
        (ht t h ε hε).mono fun s hs => torus_cubic.mpr hs⟩
  · rintro ⟨hw, ht⟩
    exact ⟨fun t h => torus_weakSize.mpr (hw t h),
      fun t h ε hε => (tendsto_weakSize_iff.mp (ht t h) ε hε).mono fun s hs => torus_cubic.mp hs⟩

end CriticalNS.Distribution
