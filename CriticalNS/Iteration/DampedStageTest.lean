module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedSpatialTest
public import CriticalNS.Iteration.IterateSeries
import Mathlib.Tactic.Linarith

/-!
# Solenoidal Testing and Compact-Support Time Integration for Inductive Stages

Residual errors are charged strictly to the measure of the compact time support `K`.
An enclosing interval is chosen solely to apply the fundamental theorem of calculus
to absolutely continuous time pairings, allowing `K` to be empty.
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

variable (pace : Pace)

open CriticalNS.Fourier Damped MeasureTheory Set Filter
open scoped Topology ContDiff

variable {E : ℝ → ℝ} {c : ℝ} {N n : ℕ} {K : Set ℝ} {f g : ℝ → ℝ} {D : ℝ}

section StageTests
variable [CriticalNS.Scale.Exponents]

theorem Stage.localL2 {pace : Pace} (s : Stage pace E c N n) : LocalL2 univ s.velocity := by
  have hc : Continuous (Function.uncurry s.velocity) := s.located.trace.leray.continuous
  refine ⟨hc.aestronglyMeasurable,fun K hK _ => ?_⟩
  rw [timeSpace,Measure.restrict_prod_eq_prod_univ]
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (ContinuousOn.integrableOn_compact (hK.prod isCompact_univ) (hc.norm.pow 2).continuousOn)

theorem Stage.div {pace : Pace} (s : Stage pace E c N n) {ψ : ℝ → Torus → ℝ} (hψ : Test univ ψ) :
    (∫ z, divPair s.velocity ψ z ∂timeSpace univ) = 0 := by
  rw [timeSpace,integral_prod _ (s.localL2.integrable_divPair hψ)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  have hs : SmoothScalar (ψ t) :=
    hψ.smooth.comp (g := fun z : ℝ × (Axis → ℝ) => ψ z.1 (project z.2))
      (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)
  exact solenoidal_spatial_test (s.located.trace.leray.smooth t)
    (divergenceX_leray (s.located.trace.smooth t)) hs

end StageTests

theorem compact_derivative_zero (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hK : IsCompact K) (hf₀ : ∀ t ∉ K, f t = 0) :
    (∀ t ∉ K, deriv f t = 0) ∧ Integrable (deriv f) ∧ (∫ t, deriv f t) = 0 := by
  have hd (t : ℝ) (ht : t ∉ K) : deriv f t = 0 := by
    have he : f =ᶠ[𝓝 t] (fun _ => 0) :=
      (hK.isClosed.isOpen_compl.eventually_mem ht).mono fun y hy => hf₀ y hy
    rw [he.deriv_eq,deriv_const]
  obtain ⟨a,ha⟩ := hK.bddBelow
  obtain ⟨b,hb⟩ := hK.bddAbove
  let l := a-1
  let r := max a b+1
  have hl : l < a := sub_lt_self _ zero_lt_one
  have hr : b < r := (le_max_right a b).trans_lt (lt_add_one _)
  have hlr : l ≤ r := hl.le.trans ((le_max_left a b).trans (lt_add_one _).le)
  have h₀ : l ∉ K := fun h => hl.not_ge (ha h)
  have h₁ : r ∉ K := fun h => hr.not_ge (hb h)
  have h₂ : K ⊆ Ioc l r := fun _ h => ⟨hl.trans_le (ha h),(hb h).trans hr.le⟩
  have h₃ (t : ℝ) (ht : t ∉ Ioc l r) := hd t (fun h => ht (h₂ h))
  have hs : Function.support (deriv f) ⊆ Ioc l r :=
    fun t ht => by_contra fun h => ht (h₃ t h)
  refine ⟨hd,(integrableOn_iff_integrable_of_support_subset hs).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp
      (hf l r).intervalIntegrable_deriv),?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h₃,
    ← intervalIntegral.integral_of_le hlr,(hf l r).integral_deriv_eq_sub,
    hf₀ r h₁,hf₀ l h₀,sub_zero]

theorem compact_derivative_error (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hg : Integrable g) (hK : IsCompact K) (hf₀ : ∀ t ∉ K, f t = 0) (hg₀ : ∀ t ∉ K, g t = 0)
    (hD : ∀ᵐ t, |deriv f t - g t| ≤ D) :
    |∫ t, g t| ≤ volume.real K * D := by
  obtain ⟨hd,hi,hz⟩ := compact_derivative_zero hf hK hf₀
  have ht : ∀ᵐ t ∂volume.restrict K, ‖deriv f t - g t‖ ≤ D := by
    simpa only [Real.norm_eq_abs] using (ae_restrict_of_ae (s := K) hD)
  have he (t : ℝ) (ht : t ∉ K) : deriv f t - g t = 0 := by rw [hd t ht,hg₀ t ht,sub_zero]
  have h := norm_setIntegral_le_of_norm_le_const_ae hK.measure_lt_top ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,integral_sub hi hg,hz,zero_sub,
    norm_neg,Real.norm_eq_abs,mul_comm] at h
  exact h

end CriticalNS.Scheme
