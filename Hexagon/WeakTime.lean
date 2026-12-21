module

public import Hexagon.WeakClosed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 将时间本性上界延伸到闭区间的两个端点。适用于欧氏空间与环面。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f g : X → F} {q C D r : ℝ}
variable {u : ℝ → X → F} {J : Set ℝ} {t : ℝ}

theorem frequent_of_ae {P : ℝ → Prop} (hJ : J ⊆ closure (interior J))
    (hp : ∀ᵐ s ∂volume.restrict J, P s) (ht : t ∈ J) : ∃ᶠ s in 𝓝[J] t, P s := by
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict hp)
  have h : interior J ⊆ closure {s | P s ∧ s ∈ J} := by
    intro x hx
    apply mem_closure_iff_frequently.mpr
    have h₁ := mem_closure_iff_frequently.mp (hd x)
    have h₂ : ∀ᶠ y in 𝓝 x, y ∈ J := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    exact (h₁.and_eventually h₂).mono fun y hy => ⟨hy.1 hy.2,hy.2⟩
  exact frequently_nhdsWithin_iff.mpr
    (mem_closure_iff_frequently.mp (closure_minimal h isClosed_closure (hJ ht)))

def StrongOn (μ : Measure X) (J : Set ℝ) (u : ℝ → X → F) (p : ℝ≥0∞) : Prop :=
  (∀ t ∈ J, MemLp (u t) p μ) ∧
  ∀ t ∈ J, Tendsto (fun s => eLpNorm (u s-u t) p μ) (𝓝[J] t) (𝓝 0)

theorem bound_each_time (hJ : J ⊆ closure (interior J))
    (hu : StrongOn μ J u 2) (hc : ∀ᵐ s ∂volume.restrict J, Cubic μ (u s) C)
    (ht : t ∈ J) : Cubic μ (u t) C := by
  refine closed_bound ?_ (hu.2 t ht) (frequent_of_ae hJ hc ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hu.1 s hs).sub (hu.1 t ht)

theorem tendsto_interpolation {ι : Type*} {l : Filter ι} {v : ι → X → F}
    (hp : 2 < q) (hs : q < 3) (hm : ∀ᶠ i in l, MemLp (v i) 2 μ)
    (ht : Tendsto (fun i => eLpNorm (v i) 2 μ) l (𝓝 0))
    (hc : ∀ᶠ i in l, Cubic μ (v i) C) :
    Tendsto (fun i => eLpNorm (v i) (ENNReal.ofReal q) μ) l (𝓝 0) := by
  have hq := zero_lt_two.trans hp
  have hweight : 0 < 6/q-2 := sub_pos.mpr ((lt_div_iff₀ hq).mpr (by linarith))
  have he : Tendsto (fun i => (eLpNorm (v i) 2 μ).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hlim := ((he.rpow_const_nhds_zero hweight).const_mul ((q/(q-2)+q/(3-q))^(1/q))).mul_const
    (C^((q-2)/q))
  simp only [mul_zero,zero_mul] at hlim
  have hr : Tendsto (fun i => (eLpNorm (v i) (ENNReal.ofReal q) μ).toReal) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      ((hm.and hc).mono fun _ h => interpolation h.1 h.2 hp hs) hlim
  have h' := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hm,hc] with i hmi hci
  exact ENNReal.ofReal_toReal (interpolation_power hmi hci hp hs).1.eLpNorm_ne_top

theorem strong_intermediate (hJ : J ⊆ closure (interior J))
    (hu : StrongOn μ J u 2) (hc : ∀ᵐ s ∂volume.restrict J, Cubic μ (u s) C)
    (hp : 2 ≤ q) (hs : q < 3) : StrongOn μ J u (ENNReal.ofReal q) := by
  rcases hp.eq_or_lt with h | h
  · simpa [← h] using hu
  have hbound := fun t (ht : t ∈ J) => bound_each_time hJ hu hc ht
  refine ⟨fun t ht => (interpolation_power (hu.1 t ht) (hbound t ht) h hs).1,?_⟩
  intro t ht
  refine tendsto_interpolation (C := 8*(C+C)) h hs ?_ (hu.2 t ht) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    exact (hu.1 s hs').sub (hu.1 t ht)
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    exact sub_bound (hbound s hs') (hbound t ht)

theorem strong_Icc {a b : ℝ} (hab : a < b)
    (hu : StrongOn μ (Icc a b) u 2)
    (hc : ∀ᵐ s ∂volume.restrict (Icc a b), Cubic μ (u s) C) :
    (∀ t ∈ Icc a b, Cubic μ (u t) C) ∧
      ∀ q : ℝ, 2 ≤ q → q < 3 → StrongOn μ (Icc a b) u (ENNReal.ofReal q) := by
  have hJ := (closure_interior_Icc hab.ne).symm.subset
  exact ⟨fun _ => bound_each_time hJ hu hc, fun _ => strong_intermediate hJ hu hc⟩

theorem strong_univ (hu : StrongOn μ univ u 2) (hc : ∀ᵐ s, Cubic μ (u s) C) :
    (∀ t, Cubic μ (u t) C) ∧
      ∀ q : ℝ, 2 ≤ q → q < 3 → StrongOn μ univ u (ENNReal.ofReal q) := by
  have hJ : (univ : Set ℝ) ⊆ closure (interior univ) := by simp
  have h := ae_restrict_of_ae (s := univ) hc
  exact ⟨fun t => bound_each_time hJ hu h (mem_univ t),fun _ => strong_intermediate hJ hu h⟩

theorem continuous_of_ae_weak {v : Velocity} (hu : ContinuousLp 2 v)
    (hc : ∀ᵐ s, WeakThreeBound (v s) C) :
    (∀ t, WeakThreeBound (v t) C) ∧ ∀ q : ℝ, 2 ≤ q → q < 3 → ContinuousLp q v := by
  have h2 : StrongOn dx univ v 2 := by
    simpa [StrongOn,ContinuousLp] using hu
  obtain ⟨h,h'⟩ := strong_univ h2 (hc.mono fun _ h => torus_cubic.mpr h)
  exact ⟨fun t => torus_cubic.mp (h t),fun q hp hs => by
    simpa [StrongOn,ContinuousLp] using h' q hp hs⟩

end Hexagon.Distribution
