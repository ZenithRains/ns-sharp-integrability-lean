module

public import CriticalNS.Uniqueness.SobolevTorus
public import CriticalNS.Uniqueness.WeakTime
public import CriticalNS.Uniqueness.RegularityControl
public import CriticalNS.Foundation.TailMoment
import Mathlib.Tactic.NormNum

/-! Sobolev 嵌入的时间连续性和正能量时刻的临界正则性排除。在任意时间集合的相对拓扑中取极限。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Sobolev

open CriticalNS.Distribution MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {J : Set ℝ} {u : Velocity} {p : ℝ}

theorem strongOn_embedding (hp : 1 ≤ p) (ht : p < 3)
    (hu : StrongOn dx J u (ENNReal.ofReal p))
    (hg : ∀ j, ∃ g : Velocity, StrongOn dx J g (ENNReal.ofReal p) ∧
      ∀ t ∈ J, WeakPartial j (u t) (g t)) :
    StrongOn dx J u (ENNReal.ofReal (3*p/(3-p))) := by
  choose g hgm hgd using hg
  refine ⟨fun t h => embedded_memLp (g := fun j => g j t) hp ht (hu.1 t h)
    (fun j => (hgm j).1 t h) (fun j => hgd j t h), ?_⟩
  intro t h
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hsum : Tendsto (fun s => ∑ j, eLpNorm (g j s - g j t) (ENNReal.ofReal p) dx)
      (𝓝[J] t) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset Axis) (fun j _ => (hgm j).2 t h)
  have hl := (hu.2 t h).add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (p/(3-p)))
    hsum (.inr ENNReal.ofReal_ne_top))
  simp only [mul_zero, add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine embedding (g := fun j => g j s - g j t) hp ht ((hu.1 s hs).sub (hu.1 t h))
    (fun j => ((hgm j).1 s hs).sub ((hgm j).1 t h)) fun j => ?_
  exact Regularity.weak_sub ((hu.1 s hs).integrable hp') ((hu.1 t h).integrable hp')
    (((hgm j).1 s hs).integrable hp') (((hgm j).1 t h).integrable hp')
    (hgd j s hs) (hgd j t h)

theorem continuous_embedding (hp : 1 ≤ p) (ht : p < 3) (hu : ContinuousW1p p u) :
    ContinuousLp (3*p/(3-p)) u := by
  have h := strongOn_embedding (J := univ) (u := u) hp ht
    ⟨fun t _ => hu.continuous_lp.memLp t,
      fun t _ => (hu.continuous_lp.tendsto t).mono_left nhdsWithin_le_nhds⟩
    (fun j => by
      obtain ⟨g, hg, hpart⟩ := hu.weak_partials j
      exact ⟨g, ⟨fun t _ => hg.memLp t, fun t _ => (hg.tendsto t).mono_left nhdsWithin_le_nhds⟩,
        fun t _ => hpart t⟩)
  exact ⟨fun t => h.1 t (mem_univ _), fun t => by simpa only [nhdsWithin_univ] using h.2 t (mem_univ _)⟩

theorem cubic_level {v : Slice} (hv : MemLp v 3 dx) :
    WeakThreeBound v ((eLpNorm v 3 dx).toReal ^ 3) := by
  intro r hr
  simpa only [superlevel, ENNReal.ofReal_ofNat, Real.rpow_ofNat] using
    Tail.strict_level (p := 3) (f := v) (μ := dx) (by norm_num) hr (by simpa using hv)

theorem strongOn_weakThree (hu : StrongOn dx J u 3) : ContinuousWeakThreeOn J u := by
  refine ⟨fun t ht => ⟨(hu.1 t ht).aestronglyMeasurable, _, cubic_level (hu.1 t ht)⟩,
    fun t ht ε hε => ?_⟩
  have hl := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.2 t ht)).pow 3
  simp only [Function.comp_def, ENNReal.toReal_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with s h hs
  intro r hr
  exact (cubic_level ((hu.1 s hs).sub (hu.1 t ht)) r hr).trans (le_of_lt h)

theorem endpoint (hu : StrongOn dx J u (3/2))
    (hg : ∀ j, ∃ g : Velocity, StrongOn dx J g (3/2) ∧ ∀ t ∈ J, WeakPartial j (u t) (g t)) :
    ContinuousWeakThreeOn J u := by
  have he : ENNReal.ofReal (3/2) = 3/2 := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [← he] at hu hg
  have hs := strongOn_embedding (p := 3/2) (by norm_num) (by norm_num) hu hg
  rw [show (3:ℝ)*(3/2)/(3-3/2)=3 by norm_num, ENNReal.ofReal_ofNat] at hs
  exact strongOn_weakThree hs

theorem not_critical_at_positive {E : ℝ → ℝ} {t : ℝ} (hu : Profile E u) (ht : 0 < E t) :
    ¬ ∀ j, ∃ g, MemLp g (3/2) dx ∧ WeakPartial j (u t) g := by
  intro hg
  choose g hm hd using hg
  have he : ENNReal.ofReal (3/2) = 3/2 := by norm_num [ENNReal.ofReal_div_of_pos]
  have hf := (hu.continuous_lp (3/2) (by norm_num) (by norm_num)).memLp t
  rw [← he] at hm
  have h := embedded_memLp (p := 3/2) (by norm_num) (by norm_num) hf hm hd
  rw [show (3:ℝ)*(3/2)/(3-3/2)=3 by norm_num, ENNReal.ofReal_ofNat] at h
  exact hu.not_weakThree t ht ⟨h.aestronglyMeasurable, _, cubic_level h⟩

theorem missing_direction_at_positive {E : ℝ → ℝ} {t : ℝ} (hu : Profile E u)
    (ht : 0 < E t) :
    ∃ j : Axis, ∀ p : ℝ≥0∞, 3/2 ≤ p → ∀ g, WeakPartial j (u t) g → ¬ MemLp g p dx := by
  by_contra! h
  refine not_critical_at_positive hu ht fun j => ?_
  obtain ⟨p,hp,g,hd,hg⟩ := h j
  exact ⟨g, hg.mono_exponent hp, hd⟩

theorem continuous_three (hu : ContinuousW1p (3/2) u) : ContinuousLp 3 u := by
  simpa only [show (3:ℝ)*(3/2)/(3-3/2)=3 by norm_num] using
    continuous_embedding (by norm_num) (by norm_num) hu

theorem continuous_weakThree (hu : ContinuousLp 3 u) (J : Set ℝ) : ContinuousWeakThreeOn J u := by
  have h3 : ENNReal.ofReal 3 = 3 := by norm_num
  refine strongOn_weakThree ⟨fun t _ => by simpa only [h3] using hu.memLp t, fun t _ => ?_⟩
  have ht : Tendsto (fun s => eLpNorm (u s - u t) 3 dx) (𝓝 t) (𝓝 0) := by
    simpa only [h3] using hu.tendsto t
  exact ht.mono_left nhdsWithin_le_nhds

end CriticalNS.Sobolev
