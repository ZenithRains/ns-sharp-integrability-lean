module

public import CriticalNS.Foundation.WeakLimit
public import CriticalNS.Scales.Peaks
import Mathlib.Tactic.Linarith

/-! 从逐时空间收敛和能量上界得到时空收敛。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → Vec}

theorem integral_sq_eq_norm_sq (h : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖h.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem integral_sub_sq_eq_dist_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) = dist (hf.toLp f) (hg.toLp g) ^ 2 := by
  rw [dist_eq_norm, ← hf.toLp_sub hg]
  exact integral_sq_eq_norm_sq (hf.sub hg)

theorem StrongLimit.integral_sq {v : ℕ → X → Vec} (h : StrongLimit μ 2 v f) :
    Tendsto (fun n => ∫ x, ‖v n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  simp_rw [fun n => integral_sq_eq_norm_sq (h.1 n), integral_sq_eq_norm_sq h.2.1]
  exact h.tendsto.norm.pow 2

theorem StrongLimit.integral_sub_sq {v : ℕ → X → Vec} (h : StrongLimit μ 2 v f) :
    Tendsto (fun n => ∫ x, ‖v n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  simp_rw [fun n => integral_sub_sq_eq_dist_sq (h.1 n) h.2.1]
  simpa using (tendsto_iff_dist_tendsto_zero.mp h.tendsto).pow 2

theorem strongLimit_of_integral_sub_sq {v : ℕ → X → Vec} (hv : ∀ n, MemLp (v n) 2 μ)
    (hf : MemLp f 2 μ)
    (h : Tendsto (fun n => ∫ x, ‖v n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    StrongLimit μ 2 v f := by
  simp_rw [fun n => integral_sub_sq_eq_dist_sq (hv n) hf] at h
  have ht : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using h.sqrt
  refine ⟨hv, hf, ?_⟩
  simpa only [Lp.edist_toLp_toLp] using tendsto_iff_edist_tendsto_0.mp ht

theorem integral_sub_sq_le {a : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ a) (h2 : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ a) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ 4 * a := by
  rw [integral_sq_eq_norm_sq hf] at h1
  rw [integral_sq_eq_norm_sq hg] at h2
  rw [integral_sub_sq_eq_dist_sq hf hg]
  refine (pow_le_pow_left₀ dist_nonneg (dist_le_norm_add_norm _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖hf.toLp f‖ - ‖hg.toLp g‖)]

end

variable {v : ℕ → Velocity} {u : Velocity} {E : ℝ → ℝ}

theorem LipEnergy.integrable (h : LipEnergy E) : Integrable E := by
  obtain ⟨_, hc, ⟨_, hL⟩⟩ := h
  exact hL.continuous.integrable_of_hasCompactSupport hc

theorem memLp_spaceTime (hE : Integrable E)
    (hm : AEStronglyMeasurable (Function.uncurry u) (volume.prod dx))
    (h2 : ∀ t, MemLp (u t) 2 dx) (he : ∀ t, energy u t ≤ E t) :
    MemLp (Function.uncurry u) 2 (volume.prod dx) := by
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hms : AEStronglyMeasurable (fun z => ‖Function.uncurry u z‖ ^ 2) (volume.prod dx) :=
    hm.norm.pow 2
  apply (integrable_prod_iff hms).mpr
  refine ⟨ae_of_all _ fun t => (memLp_two_iff_integrable_sq_norm
    (h2 t).aestronglyMeasurable).mp (h2 t), ?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  refine hE.mono' (hm.norm.pow 2).integral_prod_right' (ae_of_all _ fun t => ?_)
  change ‖energy u t‖ ≤ E t
  rw [Real.norm_of_nonneg (energy_nonneg u t)]
  exact he t

/-- 支配函数仅依赖能量，允许逐时极限的速度支撑集变化。 -/
theorem strongLimit_spaceTime (hE : Integrable E)
    (hm : ∀ n, Measurable (Function.uncurry (v n)))
    (hu : Measurable (Function.uncurry u))
    (h : ∀ t, StrongLimit dx 2 (fun n => v n t) (u t))
    (he : ∀ n t, energy (v n) t ≤ E t) :
    StrongLimit (timeSpace univ) 2 (fun n => Function.uncurry (v n)) (Function.uncurry u) := by
  rw [timeSpace, Measure.restrict_univ]
  have he' (t : ℝ) : energy u t ≤ E t :=
    le_of_tendsto (h t).integral_sq (Eventually.of_forall fun n => he n t)
  have hv (n : ℕ) := memLp_spaceTime hE (hm n).aestronglyMeasurable
    (fun t => (h t).1 n) (he n)
  have hmem := memLp_spaceTime hE hu.aestronglyMeasurable (fun t => (h t).2.1) he'
  have hi (n : ℕ) : Integrable (fun z : ℝ × Torus => ‖v n z.1 z.2 - u z.1 z.2‖ ^ 2)
      (volume.prod dx) :=
    (memLp_two_iff_integrable_sq_norm ((hv n).sub hmem).aestronglyMeasurable).mp ((hv n).sub hmem)
  refine strongLimit_of_integral_sub_sq hv hmem ?_
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n t => ∫ x, ‖v n t x - u t x‖ ^ 2 ∂dx) (f := fun _ => (0 : ℝ))
    (fun t => 4 * E t) (fun n => (hi n).aestronglyMeasurable.integral_prod_right')
    (hE.const_mul 4) (fun n => ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact integral_sub_sq_le ((h t).1 n) (h t).2.1 (he n t) (he' t))
    (ae_of_all _ fun t => (h t).integral_sub_sq)
  rw [integral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (integral_prod _ (hi n)).symm)

end CriticalNS
