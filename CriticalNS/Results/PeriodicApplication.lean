module

public import CriticalNS.Results.Applications
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 固定时间段上的周期解。两条轨道的初值都为零，同一对解同时落在所有 1 ≤ q < 3 的连续函数空间。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real ContDiff

variable {u : Velocity} {q T : ℝ}

theorem ContinuousLp.as_path (hu : ContinuousLp q u) [Fact (1 ≤ ENNReal.ofReal q)]
    (J : Set ℝ) :
    ∃ a : C(J, Lp Vec (ENNReal.ofReal q) dx), ∀ t : J, ⇑(a t) =ᵐ[dx] u t := by
  have h : Continuous (fun t => (hu.memLp t).toLp (u t)) := by
    refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_edist_tendsto_0.mpr ?_
    simpa only [Lp.edist_toLp_toLp] using hu.tendsto t
  exact ⟨⟨_,h.comp continuous_subtype_val⟩,fun t => (hu.memLp t).coeFn_toLp⟩

theorem bump_positive_on (hT : 0 < T) (hu : Profile (exampleEnergy T) u)
    {t : ℝ} (ht : t ∈ Ioo (T/4) (3*T/4)) :
    0 < energy u t ∧ ¬ AtRest (u t) := by
  have h : exampleEnergy T t ≠ 0 := by
    rw [← Function.mem_support,exampleEnergy_support hT]
    exact ht
  rw [hu.energy_eq t,hu.rest_iff]
  exact ⟨lt_of_le_of_ne (exampleEnergy_nonneg T t) (Ne.symm h),h⟩

theorem bump_violates_trace (hT : 0 < T) (hu : Profile (exampleEnergy T) u)
    (h₀ : AtRest (u 0)) {D : ℝ → ℝ}
    (hD : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ D t) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo 0 T), energy u t + D t ≤ energy u 0 := by
  intro h
  have he := (energy_eq_zero_iff (hu.memLp_two 0)).mpr h₀
  have hsub : Ioo (T/4) (3*T/4) ⊆ Ioo 0 T :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have : NeZero (volume.restrict (Ioo (T/4) (3*T/4))) :=
    ⟨mt Measure.restrict_eq_zero.mp
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))).ne'⟩
  obtain ⟨t,⟨ht,hd⟩,hm⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub
    (h.and hD)).and (ae_restrict_mem measurableSet_Ioo)).exists
  linarith [(bump_positive_on hT hu hm).1]

/-- 周期零迹非唯一性和从初迹出发的能量不等式失效。
D 可以取累积耗散，也可直接取零。 -/
theorem periodic_zero_trace_pair (hT : 0 < T) :
    ∃ u v : Velocity, SolvesOn (Ioo 0 T) u ∧ SolvesOn (Ioo 0 T) v ∧
      AtRest (u 0) ∧ AtRest (v 0) ∧ AtRest (u T) ∧ AtRest (v T) ∧
      (∀ (q : ℝ) (_hq : 1 ≤ q), q < 3 →
        letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal _hq⟩
        ∃ a b : C(Icc 0 T, Lp Vec (ENNReal.ofReal q) dx),
          (∀ t, ⇑(a t) =ᵐ[dx] u t) ∧ (∀ t, ⇑(b t) =ᵐ[dx] v t) ∧
          ∀ t : Icc 0 T, (t : ℝ) ∈ Ioo (T/4) (3*T/4) → a t ≠ b t) ∧
      (∀ t ∈ Ioo (T/4) (3*T/4), ¬ (u t =ᵐ[dx] v t)) ∧
      (∀ D : ℝ → ℝ, (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ D t) →
        ¬ ∀ᵐ t ∂volume.restrict (Ioo 0 T), energy u t + D t ≤ energy u 0) := by
  obtain ⟨u,hu,h₀,_⟩ := exists_bump_solution hT
  have hrest : AtRest (u T) := by
    rw [hu.rest_iff,← not_ne_iff,← Function.mem_support,exampleEnergy_support hT]
    exact fun h => by linarith [h.2]
  refine ⟨u,0,hu.solves.restrict _,solvesOn_zero _,h₀,EventuallyEq.rfl,hrest,EventuallyEq.rfl,
    ?_,fun t ht => (bump_positive_on hT hu ht).2,fun _ => bump_violates_trace hT hu h₀⟩
  intro q hq hq'
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  obtain ⟨a,ha⟩ := (hu.continuous_lp q hq hq').as_path (Icc 0 T)
  obtain ⟨b,hb⟩ := (continuousLp_zero q).as_path (Icc 0 T)
  refine ⟨a,b,ha,hb,?_⟩
  intro t ht heq
  apply (bump_positive_on hT hu ht).2
  exact (ha t).symm.trans (heq.symm ▸ hb t : ⇑(a t) =ᵐ[dx] (0 : Velocity) t)

end CriticalNS
