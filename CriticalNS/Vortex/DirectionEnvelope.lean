module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Transport.HillVortex
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotropic Direction Laws, Positive Stress Frames, and Weighted Path Inverses

Monograph chapter `CriticalNS.Vortex.DirectionEnvelope` consolidating 11 topological layer sections.
-/

public section
noncomputable section

section Shard_ExteriorTail

/-! Exact exterior integrals of homogeneous kernels for derivatives of various orders of the exterior velocity and tensor. -/

namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open scoped Real

private theorem exterior_radial_mass {R : ℝ} (hR : 0 < R) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r^2 * (1 / r^(n+4))) (Ioi R) ∧
    (∫ r in Ioi R, r^2 * (1 / r^(n+4))) =
       1 / (((n:ℝ)+1) * R^(n+1)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha : -((n : ℝ) + 2) < -1 := by linarith
  have h_eq : EqOn (fun r : ℝ => r ^ (-((n : ℝ) + 2))) (fun r : ℝ => r^2 * (1 / r^(n+4))) (Ioi R) := by
    intro r hr
    dsimp only
    have hr_pos : 0 < r := lt_trans hR hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hexp : -((n : ℝ) + 2) = -(((n + 2 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hexp, Real.rpow_neg (le_of_lt hr_pos), Real.rpow_natCast]
    have hpow : r ^ (n + 4) = r ^ (n + 2) * r ^ 2 := by ring
    rw [hpow]
    field_simp
  refine ⟨?_, ?_⟩
  · exact (integrableOn_Ioi_rpow_of_lt ha hR).congr_fun h_eq measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi h_eq]
    rw [integral_Ioi_rpow_of_lt ha hR]
    have hexp1 : -((n : ℝ) + 2) + 1 = -(((n + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    have hR_pow_ne : R ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (ne_of_gt hR)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
    rw [hexp1, Real.rpow_neg (le_of_lt hR), Real.rpow_natCast]
    push_cast
    field_simp

private theorem radial_exterior (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (Metric.closedBall (0 : Vec) R)ᶜ, f ‖x‖) = 4*π * ∫ r in Ioi R, r^2 * f r := by
  have he : (Metric.closedBall (0 : Vec) R)ᶜ.indicator (fun x => f ‖x‖) =
      (fun x : Vec => (Ioi R).indicator f ‖x‖) := by
    funext x
    simp only [indicator, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi]
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl, he,
    Hill.radial_integral ((Ioi R).indicator f)]
  refine congrArg (fun z : ℝ => 4*π*z) ?_
  conv_rhs => rw [← inter_eq_self_of_subset_right (Ioi_subset_Ioi hR), ← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  by_cases ht : t ∈ Ioi R <;> simp [ht]

private theorem exterior_mass {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (∫ x in (Metric.closedBall (0 : Vec) R)ᶜ, 1 / ‖x‖^(n+4)) =
      4*π / (((n:ℝ)+1)*R^(n+1)) := by
  rw [radial_exterior (fun r => 1/r^(n+4)) hR.le, (exterior_radial_mass hR n).2]
  ring

private theorem exterior_integrable {R : ℝ} (hR : 0 < R) (n : ℕ) :
    IntegrableOn (fun x : Vec => 1 / ‖x‖^(n+4)) (Metric.closedBall 0 R)ᶜ := by
  by_contra h
  have he := exterior_mass hR n
  rw [integral_undef h] at he
  exact (ne_of_gt (by positivity)) he.symm


end CriticalNS.Chart

end Shard_ExteriorTail

section Shard_HillTranslation

/-! Global and far-field velocity translation bounds obtained via line integration. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {ξ x y h : Vec}

private theorem line_formula (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (x : Vec) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, dV ξ (x + r • h) h) = V ξ (x + t • h) - V ξ x := by
  have hc : Continuous (fun r : ℝ => x + r • h) := continuous_const.add
    (continuous_id.smul continuous_const)
  have hm := (dV_measurable ξ h).comp hc.measurable
  have hi : IntervalIntegrable (fun r : ℝ => dV ξ (x + r • h) h) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (integrable_const (μ := volume.restrict (Ioc 0 t)) (22 : ℝ)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun r =>
        (dV_decay hξ _ hh).trans (div_le_self (by norm_num) (one_le_pow₀ (R_one _))))
  have he := integral_deriv_off_finite (unit_line_finite x hh)
    ((V_continuous ξ).comp hc) ht hi (fun r _ hr => deriv_V (line_deriv x h r) hr ξ)
  simpa only [Function.comp_apply, zero_smul, add_zero] using he

private theorem velocity_line_bound (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (x : Vec) {t C : ℝ}
    (ht : 0 ≤ t) (hb : ∀ r ∈ Ioc 0 t, 22 / R (x + r • h) ^ 4 ≤ C) :
    ‖V ξ (x + t • h) - V ξ x‖ ≤ C * t := by
  rw [← line_formula hξ hh x ht]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun r => dV ξ (x + r • h) h) (C := C) (fun r hr =>
      (dV_decay hξ _ hh).trans (hb r (by rwa [uIoc_of_le ht] at hr)))
  simpa only [sub_zero, abs_of_nonneg ht] using he

private theorem segment_direction {x y : Vec} (hxy : x ≠ y) :
    ∃ h : Vec, ‖h‖ = 1 ∧ y = x + ‖y - x‖ • h := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  refine ⟨‖y - x‖⁻¹ • (y - x), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  · rw [smul_inv_smul₀ hn.ne', add_sub_cancel]

private theorem V_lipschitz (hξ : ‖ξ‖ = 1) : LipschitzWith 22 (V ξ) := by
  apply LipschitzWith.of_dist_le_mul
  intro y x
  by_cases hxy : x = y
  · simp [hxy]
  obtain ⟨h, hh, he⟩ := segment_direction hxy
  have h1 := velocity_line_bound hξ hh x (norm_nonneg (y - x)) (C := 22)
    (fun _ _ => div_le_self (by norm_num) (one_le_pow₀ (R_one _)))
  rw [← he] at h1
  simpa [dist_eq_norm] using h1

private theorem R_shift (x y : Vec) (hy : ‖y‖ ≤ 1) : R x ≤ 2 * R (x + y) := by
  rw [R]
  have h := norm_sub_norm_le x (-y)
  rw [norm_neg, sub_neg_eq_add] at h
  exact max_le (by linarith [R_one (x + y)])
    (by linarith [norm_le_R (x + y), R_one (x + y)])

private theorem V_translate (hξ : ‖ξ‖ = 1) (hxy : ‖y - x‖ ≤ 1) :
    ‖V ξ y - V ξ x‖ ≤ 352 / R x ^ 4 * ‖y - x‖ := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨h, hh, he⟩ := segment_direction he
  have h1 (r : ℝ) (hr : r ∈ Ioc 0 ‖y - x‖) :
      22 / R (x + r • h) ^ 4 ≤ 352 / R x ^ 4 := by
    have hu := R_shift x (r • h) (by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, hh, mul_one]
      exact hr.2.trans hxy)
    rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (pow_pos (R_pos _) _)]
    have h2 := pow_le_pow_left₀ (R_pos x).le hu 4
    rw [mul_pow] at h2
    linarith
  have ht := velocity_line_bound hξ hh x (norm_nonneg (y - x)) h1
  rwa [← he] at ht

private theorem average_V_error (hξ : ‖ξ‖ = 1) {K : Kernel} (hK : K.rOut ≤ 1) (x : Vec) :
    ‖average K (V ξ) x - V ξ x‖ ≤ 352 / R x ^ 4 * K.rOut := by
  rw [← dist_eq_norm]
  have hp := R_pos x
  have hK' := K.rOut_pos
  refine dist_convolution_le (by positivity) K.support_normed_eq.subset
    K.nonneg_normed K.integral_normed (V_continuous ξ).aestronglyMeasurable ?_
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [dist_eq_norm]
  exact (V_translate hξ (hy.le.trans hK)).trans (mul_le_mul_of_nonneg_left hy.le (by positivity))

end CriticalNS.Hill

end Shard_HillTranslation

section Shard_LocalPeriod

/-! When the support stays away from the boundary of the fundamental cell, each local representation of the lattice sum requires only a single fixed translation. -/
namespace CriticalNS.Chart

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {F : Type*} [NormedAddCommGroup F] {f : Vec → F} {r : ℝ}

/-! Inside the fundamental cell, periodization of a compactly supported input does not overlap with other lattice translates. -/
theorem period_eq_rep (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r) (x : Torus) :
    period f x = f (rep x) := by
  unfold period periodSum
  rw [tsum_eq_single 0]
  · simp
  intro k hk
  by_contra h
  have hu := hs (subset_tsupport _ h)
  rw [mem_closedBall, dist_zero_right] at hu
  have he := rep_wrap (cube_of_norm_lt (hu.trans_lt hr))
  rw [wrap_shift, wrap_rep] at he
  exact hk (lattice_injective (by rw [map_zero]; exact (add_left_cancel
    (he.symm.trans (add_zero _).symm))))

theorem period_zero_of_dist_gt (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    {x : Torus} (hx : r < flatDist x 0) : period f x = 0 := by
  rw [period_eq_rep hr hs]
  by_contra h
  have hu := hs (subset_tsupport _ h)
  rw [mem_closedBall, dist_zero_right, rep_norm] at hu
  exact hx.not_ge hu

/-- Once a lattice shift is chosen at x, it remains valid on a neighborhood
of x; if the chosen representative jumps across a cell boundary, both sides lie
outside the support. -/
private theorem periodSum_uniform_germ (F : Type*) [NormedAddCommGroup F]
    (hr : r < 1/2) (x : Vec) (k : Index) (hk : rep (wrap x) = x + lattice k) :
    ∀ᶠ y in 𝓝 x, ∀ f : Vec → F, tsupport f ⊆ closedBall 0 r →
      periodSum f y = f (y + lattice k) := by
  have hn : Continuous (fun z : Vec => ‖z + lattice k‖) :=
    (continuous_id.add continuous_const).norm
  by_cases hx : ‖x + lattice k‖ < 1/2
  · filter_upwards [hn.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    intro f hs
    rw [← period_wrap, period_eq_rep hr hs, ← wrap_shift y k, rep_wrap (cube_of_norm_lt hy)]
  · have h : r < ‖x + lattice k‖ := hr.trans_le (le_of_not_gt hx)
    have h' : r < flatDist (wrap x) 0 := by rw [← rep_norm, hk]; exact h
    have hc : Continuous (fun z => flatDist (wrap z) 0) := (continuous_flatDist 0).comp wrap_continuous
    filter_upwards [hn.continuousAt.eventually (lt_mem_nhds h),
      hc.continuousAt.eventually (lt_mem_nhds h')] with y hy hy'
    intro f hs
    rw [← period_wrap, period_zero_of_dist_gt hr hs hy']
    symm
    by_contra hne
    have hu := hs (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at hu
    exact (not_le_of_gt hy) hu

private theorem periodSum_germ (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (x : Vec) (k : Index) (hk : rep (wrap x) = x + lattice k) :
    periodSum f =ᶠ[𝓝 x] fun y => f (y + lattice k) :=
  (periodSum_uniform_germ F hr x k hk).mono fun _ h => h f hs

variable [NormedSpace ℝ F]

/-- Requires a common support bound only near the parameter point, allowing arbitrary smoothness order. -/
private theorem contDiffAt_periodSum_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P → Vec → F} {p : P} {x : Vec} {n : WithTop ℕ∞}
    (hr : r < 1/2) (hs : ∀ᶠ a in 𝓝 p, tsupport (u a) ⊆ closedBall 0 r)
    (hu : ContDiffAt ℝ n (fun q : P × Vec => u q.1 q.2) (p, rep (wrap x))) :
    ContDiffAt ℝ n (fun q : P × Vec => periodSum (u q.1) q.2) (p, x) := by
  obtain ⟨k, hk⟩ := (wrap_eq_iff _ _).mp (wrap_rep (wrap x))
  let g : P × Vec → P × Vec := fun q => (q.1, q.2 + lattice k)
  have hg : ContDiff ℝ n g := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  rw [hk] at hu
  refine (hu.comp (f := g) (p, x) hg.contDiffAt).congr_of_eventuallyEq ?_
  have hs' : ∀ᶠ q : P × Vec in 𝓝 (p, x), tsupport (u q.1) ⊆ closedBall 0 r :=
    (continuous_fst.tendsto (p, x)).eventually hs
  filter_upwards [hs', (continuous_snd.tendsto (p,x)).eventually
    (periodSum_uniform_germ F hr x k hk)] with q hq hgerm
  exact hgerm _ hq


private theorem contDiff_periodSum (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (periodSum f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨k, hk⟩ := (wrap_eq_iff _ _).mp (wrap_rep (wrap x))
  exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (periodSum_germ hr hs x k hk)

/-- Preserves exact Euclidean representative values for all derivatives, requiring smoothness of the input only at the given point. -/
private theorem iteratedFDeriv_periodSum (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (n : ℕ) (x : Vec) :
    iteratedFDeriv ℝ n (periodSum f) x = iteratedFDeriv ℝ n f (rep (wrap x)) := by
  obtain ⟨k, hk⟩ := (wrap_eq_iff _ _).mp (wrap_rep (wrap x))
  rw [((periodSum_germ hr hs x k hk).iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, hk]
  exact iteratedFDeriv_comp_add_right n _ _

theorem fderiv_periodSum (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r) (x : Vec) :
    fderiv ℝ (periodSum f) x = fderiv ℝ f (rep (wrap x)) := by
  obtain ⟨k, hk⟩ := (wrap_eq_iff _ _).mp (wrap_rep (wrap x))
  rw [(periodSum_germ hr hs x k hk).fderiv_eq, hk, fderiv_comp_add_right]

omit [NormedSpace ℝ F] in
theorem integral_norm_period (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : Integrable f) : (∫ x, ‖period f x‖ ∂dx) = ∫ y, ‖f y‖ := by
  have hn : tsupport (fun y => ‖f y‖) ⊆ closedBall 0 r :=
    (tsupport_comp_subset (g := fun z : F => ‖z‖) norm_zero f).trans hs
  rw [← integral_period hf.norm]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [period_eq_rep hr hs, period_eq_rep hr hn])

theorem contDiff_local_period (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun y => period f (project y)) :=
  contDiff_of_lift (period_wrap f) (contDiff_periodSum hr hs hf)

theorem partialX_local_period {v : Vec → ℝ}
    (hr : r < 1/2) (hs : tsupport v ⊆ closedBall 0 r) (hv : ContDiff ℝ ∞ v)
    (x : Torus) (j : Axis) :
    partialX j (period v) x = fderiv ℝ v (rep x) (Hill.axis j) := by
  have h := partialX_lift (period_wrap v)
    ((contDiff_periodSum hr hs hv).differentiable (by simp)) (rep x) j
  rw [fderiv_periodSum hr hs, wrap_rep] at h
  exact h

omit [NormedSpace ℝ F] in
theorem tsupport_scaled_subset {a : ℝ} (ha : 0 < a)
    (hs : tsupport f ⊆ closedBall 0 r) : tsupport (scaled a f) ⊆ closedBall 0 (a*r) := by
  have h := tsupport_comp_subset_preimage (f := fun x : Vec => a⁻¹ • x) f
    (continuous_id.const_smul a⁻¹)
  intro x hx
  have he : a⁻¹ • x ∈ closedBall 0 r := hs (h hx)
  rwa [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,
    inv_mul_le_iff₀ ha, ← dist_zero_right, ← mem_closedBall] at he

omit [NormedSpace ℝ F] in
theorem integral_norm_period_scaled {a : ℝ} (ha : 0 < a) (hr : a*r < 1/2)
    (hs : tsupport f ⊆ closedBall 0 r) (hf : Integrable f) :
    (∫ x, ‖period (scaled a f) x‖ ∂dx) = a^3 * ∫ y, ‖f y‖ := by
  rw [integral_norm_period hr (tsupport_scaled_subset ha hs)
    (hf.comp_smul (inv_ne_zero ha.ne'))]
  exact integral_scaled ha (fun y => ‖f y‖)

omit [NormedSpace ℝ F] in
/-- Arbitrary nonnegative pointwise L∞ bounds are preserved in both directions. -/
private theorem norm_period_le_iff (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    {C : ℝ} (hC : 0 ≤ C) : (∀ x, ‖period f x‖ ≤ C) ↔ ∀ y, ‖f y‖ ≤ C := by
  constructor
  · intro h y
    by_cases hy : f y = 0
    · simpa [hy] using hC
    have he := hs (subset_tsupport _ hy)
    rw [mem_closedBall, dist_zero_right] at he
    simpa only [period_eq_rep hr hs, rep_wrap (cube_of_norm_lt (he.trans_lt hr))] using
      h (wrap y)
  · intro h x
    rw [period_eq_rep hr hs]
    exact h _

private theorem integral_norm_iterated_period (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (n : ℕ) (hn : Integrable (iteratedFDeriv ℝ n f)) :
    (∫ x, ‖iteratedFDeriv ℝ n (periodSum f) (rep x)‖ ∂dx) =
      ∫ y, ‖iteratedFDeriv ℝ n f y‖ := by
  have hj : tsupport (iteratedFDeriv ℝ n f) ⊆ closedBall 0 r :=
    (tsupport_iteratedFDeriv_subset n).trans hs
  rw [← integral_norm_period hr hj hn]
  simp only [period_eq_rep hr hj, iteratedFDeriv_periodSum hr hs, wrap_rep]

end CriticalNS.Chart

end Shard_LocalPeriod

section Shard_Moments

/-!
# Finite Moment Selection for Positive Weights

Corresponds to lines 1101–1111 of the public manuscript. Taking dimension plus
one as the Carathéodory bound over the union of finitely many compact images,
all retained moments are placed in a single finite-dimensional vector space while
selected points remain in the original feasible set.
-/

namespace CriticalNS

open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem positive_combination {s : Set E} {y : E} (hy : y ∈ convexHull ℝ s) :
    ∃ (n : ℕ) (z : Fin n → E) (w : Fin n → ℝ),
      n ≤ Module.finrank ℝ E + 1 ∧ (∀ i, z i ∈ s) ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • z i = y := by
  obtain ⟨ι, hι, z, w, hz, ha, hw, hsum, hbar⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, z ∘ e, w ∘ e,
    ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1),
    fun i => hz (mem_range_self _), fun i => hw _, (e.sum_comp w).trans hsum,
    (e.sum_comp (fun i => w i • z i)).trans hbar⟩

private theorem compact_convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let f (n : ℕ) (p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → s)) : E :=
    ∑ i, p.1.weights i • (p.2 i).val
  have heq : convexHull ℝ s = ⋃ n : Fin (Module.finrank ℝ E + 2), range (f n) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => ?_)
    · obtain ⟨n, z, w, hn, hz, hw, hsum, hbar⟩ := positive_combination hx
      have hws : w ∈ range (fun q : Convexity.StdSimplex ℝ (Fin n) => (q.weights : Fin n → ℝ)) := by
        rw [Convexity.StdSimplex.range_toFun_comp_weights]
        exact ⟨mem_iInter.mpr fun i => (hw i).le, hsum⟩
      obtain ⟨q, rfl⟩ := hws
      exact mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, (q, fun i => ⟨z i, hz i⟩), hbar⟩
    · rintro _ ⟨⟨w, z⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => w.weights_nonneg i)
        w.total_of_fintype (fun i _ => subset_convexHull ℝ s (z i).property)
  rw [heq]
  refine isCompact_iUnion fun n => isCompact_range (f := f n) ?_
  unfold f
  apply continuous_finsetSum
  intro i _
  exact ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

theorem finite_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} {f : Ω → E} (hs : IsCompact (f '' s))
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hf : Integrable f μ) :
    ∃ (n : ℕ) (x : Fin n → Ω) (w : Fin n → ℝ),
      n ≤ Module.finrank ℝ E + 1 ∧ (∀ i, x i ∈ s) ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • f (x i) = ∫ x, f x ∂μ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hmem : (∫ x, f x ∂μ) ∈ convexHull ℝ (f '' s) :=
    (convex_convexHull ℝ _).integral_mem (compact_convexHull hs).isClosed
      (hμ.mono fun x hx => subset_convexHull ℝ _ (mem_image_of_mem f hx)) hf
  obtain ⟨n, z, w, hn, hz, hw, hsum, hbar⟩ := positive_combination hmem
  choose x hx hx' using (fun i => show ∃ x ∈ s, f x = z i from hz i)
  exact ⟨n, x, w, hn, hx, hw, hsum, by simp_rw [hx']; exact hbar⟩

end CriticalNS

end Shard_Moments

section Shard_RotationAxis

/-!
# Separation Within a Single Orbit

For each non-identity element, a three-dimensional determinant identity yields a
fixed axis, and reflection decomposition rules out a two-dimensional fixed
subspace. The displacement is invertible on the orthogonal complement of the
axis, with inverse norm uniformly bounded over the finite group.
-/

namespace CriticalNS.Rotations

open Module Submodule
open scoped RealInnerProductSpace

@[expose] def displacement (g : Gamma) : Vec →ₗ[ℝ] Vec :=
  LinearMap.id - (rotate g).toLinearEquiv.toLinearMap

@[expose] def fixedSpace (g : Gamma) : Submodule ℝ Vec := (displacement g).ker

@[expose] def normalPlane (g : Gamma) : Submodule ℝ Vec := (fixedSpace g)ᗮ

private theorem displacement_apply (g : Gamma) (x : Vec) : displacement g x = x - rotate g x := rfl

private theorem mem_fixedSpace {g : Gamma} {x : Vec} : x ∈ fixedSpace g ↔ rotate g x = x := by
  rw [fixedSpace, LinearMap.mem_ker, displacement_apply, sub_eq_zero, eq_comm]

/-! In dimension three, det(I − O) equals its own negative. -/
private theorem det_displacement (g : Gamma) : LinearMap.det (displacement g) = 0 := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ Axis), displacement, map_sub,
    LinearMap.toMatrix_id, toMatrix_rotate]
  have h : 1 - matrix g = -((1 - matrix g).transpose * matrix g) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      transpose_mul_matrix, neg_sub]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_transpose, det_matrix, Fintype.card_fin] at hd
  linarith

private theorem fixedSpace_ne_bot (g : Gamma) : fixedSpace g ≠ ⊥ :=
  LinearMap.det_eq_zero_iff_ker_ne_bot.mp (det_displacement g)

private theorem rotate_ne_one {g : Gamma} (hg : g ≠ 1) : rotate g ≠ 1 := by
  intro he
  apply hg
  apply rotate_injective
  ext x i
  rw [he, rotate_one]
  rfl

/-- A nontrivial orthogonal transformation of codimension at most 1 is a reflection and has negative determinant. -/
private theorem two_le_finrank_normalPlane {g : Gamma} (hg : g ≠ 1) :
    2 ≤ finrank ℝ (normalPlane g) := by
  by_contra! h
  obtain ⟨l, hl, he⟩ := (rotate g).reflections_generate_dim_aux
    (n := 1) (show finrank ℝ (normalPlane g) ≤ 1 by omega)
  cases l with
  | nil => exact rotate_ne_one hg (by simpa using he)
  | cons v l =>
    have hl' : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst l
    have hv : rotate g = (ℝ ∙ v)ᗮ.reflection := by simpa using he
    by_cases hv0 : v = 0
    · apply rotate_ne_one hg
      rw [hv]
      apply LinearIsometryEquiv.ext
      intro x
      exact reflection_mem_subspace_eq_self (by simp [hv0])
    · have hd := det_rotate g
      rw [hv, det_reflection, orthogonal_orthogonal, finrank_span_singleton hv0] at hd
      norm_num at hd

private theorem finrank_normalPlane {g : Gamma} (hg : g ≠ 1) : finrank ℝ (normalPlane g) = 2 := by
  have hpos : finrank ℝ (fixedSpace g) ≠ 0 :=
    mt Submodule.finrank_eq_zero.mp (fixedSpace_ne_bot g)
  have hdim : finrank ℝ (fixedSpace g) + finrank ℝ (normalPlane g) = 3 :=
    (fixedSpace g).finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
  have h := two_le_finrank_normalPlane hg
  omega

theorem finrank_fixedSpace {g : Gamma} (hg : g ≠ 1) : finrank ℝ (fixedSpace g) = 1 := by
  have hdim : finrank ℝ (fixedSpace g) + finrank ℝ (normalPlane g) = 3 :=
    (fixedSpace g).finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
  rw [finrank_normalPlane hg] at hdim
  omega

theorem displacement_mem_normalPlane (g : Gamma) (x : Vec) : displacement g x ∈ normalPlane g := by
  intro u hu
  have h := rotate_inner g u x
  rw [mem_fixedSpace.mp hu] at h
  rw [displacement_apply, inner_sub_right, h, sub_self]

private theorem range_displacement (g : Gamma) : LinearMap.range (displacement g) = normalPlane g := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact displacement_mem_normalPlane g x
  · have hd := (displacement g).finrank_range_add_finrank_ker
    rw [← (fixedSpace g).finrank_add_finrank_orthogonal, add_comm] at hd
    exact Nat.add_left_cancel hd

private theorem rank_displacement {g : Gamma} (hg : g ≠ 1) :
    finrank ℝ (LinearMap.range (displacement g)) = 2 := by
  rw [range_displacement, finrank_normalPlane hg]


/-- Defined uniformly even at the identity element, where the orthogonal complement is trivial. -/
@[expose] def planeMap (g : Gamma) : normalPlane g →ₗ[ℝ] normalPlane g :=
  (displacement g).restrict (fun x _ => displacement_mem_normalPlane g x)

theorem planeMap_injective (g : Gamma) : Function.Injective (planeMap g) := by
  intro x y h
  have hz : (↑(x - y) : Vec) ∈ fixedSpace g := by
    rw [fixedSpace, LinearMap.mem_ker, Submodule.coe_sub, map_sub]
    exact sub_eq_zero.mpr (congrArg (fun v : normalPlane g => (v : Vec)) h)
  exact sub_eq_zero.mp ((mem_left_iff_eq_zero_of_disjoint
    (fixedSpace g).orthogonal_disjoint).mp hz)

@[expose] def planeEquiv (g : Gamma) : normalPlane g ≃L[ℝ] normalPlane g :=
  (LinearEquiv.ofBijective (planeMap g) ⟨planeMap_injective g,
    LinearMap.injective_iff_surjective.mp (planeMap_injective g)⟩).toContinuousLinearEquiv

private theorem planeEquiv_apply (g : Gamma) (x : normalPlane g) :
    (planeEquiv g x : Vec) = displacement g x := rfl

private theorem displacement_projection (g : Gamma) (x : Vec) :
    displacement g ((normalPlane g).starProjection x) = displacement g x := by
  rw [normalPlane, starProjection_orthogonal_val, map_sub]
  have h : (fixedSpace g).starProjection x ∈ fixedSpace g :=
    (fixedSpace g).starProjection_apply_mem x
  rw [show displacement g ((fixedSpace g).starProjection x) = 0 from h, sub_zero]

private theorem norm_projection_le_inverse (g : Gamma) (x : Vec) :
    ‖(normalPlane g).starProjection x‖ ≤
      ‖(planeEquiv g).symm.toContinuousLinearMap‖ * ‖displacement g x‖ := by
  let y : normalPlane g := (normalPlane g).orthogonalProjectionOnto x
  have h := (planeEquiv g).symm.toContinuousLinearMap.le_opNorm (planeEquiv g y)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  change ‖(normalPlane g).starProjection x‖ ≤
    ‖(planeEquiv g).symm.toContinuousLinearMap‖ *
      ‖displacement g ((normalPlane g).starProjection x)‖ at h
  rwa [displacement_projection] at h

theorem exists_uniform_inverse :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Gamma) (x : Vec),
      ‖(normalPlane g).starProjection x‖ ≤ C * ‖x - rotate g x‖ := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun g => ‖(planeEquiv g).symm.toContinuousLinearMap‖)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun g x => ?_⟩
  exact (norm_projection_le_inverse g x).trans
    (mul_le_mul_of_nonneg_right ((hC g).trans (le_max_right _ _)) (norm_nonneg _))

/-- The distance between two distinct copies reduces to a displacement under the relative rotation. -/
theorem dist_rotate_rotate (g h : Gamma) (x : Vec) :
    dist (rotate g x) (rotate h x) = ‖displacement (g⁻¹ * h) x‖ := by
  rw [← (rotate g).symm.isometry.dist_eq, LinearIsometryEquiv.symm_apply_apply,
    displacement_apply, rotate_mul, rotate_inv, dist_eq_norm]

private theorem separated_iff (x : Vec) (d : ℝ) :
    (∀ g h : Gamma, g ≠ h → d ≤ dist (rotate g x) (rotate h x)) ↔
      ∀ g : Gamma, g ≠ 1 → d ≤ ‖displacement g x‖ := by
  constructor
  · intro H g hg
    simpa only [dist_rotate_rotate, inv_one, one_mul] using H 1 g (Ne.symm hg)
  · intro H g h hgh
    rw [dist_rotate_rotate]
    exact H _ (mt inv_mul_eq_one.mp hgh)

/-- If two paths in the same orbit come close, the orthogonal projection of the displacement must lie in a narrow neighborhood of the projected curve. -/
private theorem collision_projection_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Gamma) (x y : Vec) (d : ℝ),
      ‖displacement g (x + y)‖ < d →
      dist ((normalPlane g).starProjection y) ((normalPlane g).starProjection (-x)) < C * d := by
  obtain ⟨C, hC, h⟩ := exists_uniform_inverse
  refine ⟨C, hC, fun g x y d hd => ?_⟩
  rw [dist_eq_norm, ← map_sub, sub_neg_eq_add, add_comm]
  exact (h g (x + y)).trans_lt (mul_lt_mul_of_pos_left hd hC)

end CriticalNS.Rotations

end Shard_RotationAxis

section Shard_OtherCopies

/-! Subtracts the central term from the period sum; contributions of all other lattice points to the L¹ error are controlled by the mass outside the Euclidean fundamental domain. -/

namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open scoped Real

variable {F : Type*} [NormedAddCommGroup F] {f : Vec → F}

private theorem ae_period_summable (hf : Integrable f) :
    ∀ᵐ x ∂volume.restrict cube, Summable (fun k : Index => ‖f (x + lattice k)‖) := by
  have hm (k : Index) :
      AEMeasurable (fun x => ‖f (x + lattice k)‖ₑ) (volume.restrict cube) :=
    (hf.comp_add_right (lattice k)).restrict.aestronglyMeasurable.eNorm
  have hi : (∫⁻ x in cube, ∑' k : Index, ‖f (x + lattice k)‖ₑ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    exact period_lintegral_norm hf
  exact (ae_lt_top' (AEMeasurable.tsum hm) hi).mono
    fun _ h => tsum_eNorm_ne_top_iff_summable_norm.mp h.ne

variable [CompleteSpace F]

private theorem norm_tsum_sub_term {ι : Type*} [DecidableEq ι] {g : ι → F}
    (hs : Summable fun i => ‖g i‖) (j : ι) :
    ‖(∑' i, g i) - g j‖ ≤ (∑' i, ‖g i‖) - ‖g j‖ := by
  have ht : Summable (fun i => ‖if i = j then 0 else g i‖) := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    by_cases hi : i = j <;> simp [hi]
  rw [hs.of_norm.tsum_eq_add_tsum_ite j, hs.tsum_eq_add_tsum_ite j,
    add_sub_cancel_left, add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm ht).trans_eq
  exact tsum_congr fun i => by by_cases hi : i = j <;> simp [hi]

private theorem other_copies_le (hf : Integrable f) :
    (∫ x in cube, ‖periodSum f x - f x‖) ≤ ∫ x in cubeᶜ, ‖f x‖ := by
  have hi : IntegrableOn (periodSum f) cube := integrable_rep.mp (integrable_period hf)
  have hj : IntegrableOn (periodSum (fun x => ‖f x‖)) cube :=
    integrable_rep.mp (integrable_period hf.norm)
  have hsum : (∫ x in cube, periodSum (fun y => ‖f y‖) x) = ∫ x, ‖f x‖ := by
    rw [← integral_rep]
    exact integral_period hf.norm
  rw [setIntegral_compl cube_measurable hf.norm, ← hsum, ← integral_sub hj hf.norm.restrict]
  refine integral_mono_ae (hi.sub hf.restrict).norm (hj.sub hf.norm.restrict) ?_
  filter_upwards [ae_period_summable hf] with x hx
  simpa only [map_zero, add_zero, Pi.sub_apply, periodSum] using
    norm_tsum_sub_term (g := fun k => f (x + lattice k)) hx 0


private theorem cube_compl_ae : cubeᶜ ≤ᵐ[volume] (Metric.closedBall (0 : Vec) (1/2))ᶜ := by
  have hn : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : Vec) (1/2) :=
    ae_iff.mpr (by
      simp only [not_not, ofPred_mem_eq]
      exact Measure.addHaar_sphere volume (0 : Vec) (1/2))
  filter_upwards [hn] with x hx
  intro hy hz
  rw [Metric.mem_sphere, dist_zero_right] at hx
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  exact hy (cube_of_norm_lt (lt_of_le_of_ne hz hx))

private theorem other_copies_decay {C : ℝ} (hf : Integrable f) (n : ℕ)
    (hd : ∀ x : Vec, 1/2 < ‖x‖ → ‖f x‖ ≤ C / ‖x‖^(n+4)) :
    (∫ x in cube, ‖periodSum f x - f x‖) ≤
      C * (4*π / (((n:ℝ)+1)*(1/2:ℝ)^(n+1))) := by
  refine (other_copies_le hf).trans ((setIntegral_mono_set hf.norm.integrableOn
    (ae_of_all _ fun x => norm_nonneg _) cube_compl_ae).trans ?_)
  rw [← exterior_mass (by norm_num : (0:ℝ) < 1/2) n, ← integral_const_mul]
  refine setIntegral_mono_on hf.norm.integrableOn
    ((exterior_integrable (by norm_num : (0:ℝ) < 1/2) n).const_mul C)
    Metric.isClosed_closedBall.measurableSet.compl (fun x hx => ?_)
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simpa only [← mul_div_assoc, mul_one] using hd x hx

theorem other_scaled_decay {C a : ℝ} (ha : 0 < a) (hf : Integrable f)
    (n : ℕ) (hc : 0 ≤ C) (hd : ∀ x, ‖f x‖ ≤ C / Hill.R x^(n+4)) :
    (∫ x in cube, ‖periodSum (scaled a f) x - scaled a f x‖) ≤
      C * a^(n+4) * (4*π / (((n:ℝ)+1)*(1/2:ℝ)^(n+1))) := by
  have hfi : Integrable (scaled a f) volume := by
    unfold scaled
    exact hf.comp_smul (inv_ne_zero ha.ne')
  apply other_copies_decay hfi n
  intro x hx
  have hp : 0 < ‖x‖ := by linarith
  have h0 : 0 < ‖a⁻¹ • x‖ := by rw [norm_smul, Real.norm_eq_abs]; positivity
  refine (hd _).trans ((div_le_div_of_nonneg_left hc (pow_pos h0 _)
    (pow_le_pow_left₀ h0.le (Hill.norm_le_R _) _)).trans_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow]
  field_simp


end CriticalNS.Chart

end Shard_OtherCopies

section Shard_HillCommutator

/-! Unit-scale convolution commutator, keeping derivatives on one factor and estimating only the oscillation of the other. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {ξ x : Vec} {K : Kernel}

private theorem average_mul_error {f g : Vec → ℝ} {A B : ℝ}
    (hf : Continuous f) (hg : LocallyIntegrable g)
    (ha : ∀ y, ‖y - x‖ < K.rOut → |average K f x - f y| ≤ A)
    (hb : ∀ y, ‖y - x‖ < K.rOut → |g y| ≤ B) :
    |average K f x * average K g x - average K (fun y => f y * g y) x| ≤ A * B := by
  let c := average K f x
  have hi : LocallyIntegrable (fun y => (c - f y) * g y) :=
    hg.continuous_mul (continuous_const.sub hf)
  have he : average K (fun y => (c - f y) * g y) x =
      c * average K g x - average K (fun y => f y * g y) x := by
    rw [average_eq, average_eq, average_eq, ← integral_const_mul,
      ← integral_sub ((average_integrable K hg x).const_mul _)
        (average_integrable K (hg.continuous_mul hf) x)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [smul_eq_mul]
    ring
  change |c * _ - _| ≤ _
  rw [← he, ← Real.norm_eq_abs]
  apply average_bound hi
  intro y hy
  have hs : ‖x - y - x‖ < K.rOut := by simpa using hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (ha _ hs) (hb _ hs) (abs_nonneg _) ((abs_nonneg _).trans (ha _ hs))

private theorem near_decay {n : ℕ} {C d : ℝ} {y : Vec} (hy : ‖y - x‖ ≤ 1)
    (hc : 0 ≤ C) (hd : d ≤ C / R y ^ n) : d ≤ C * 2 ^ n / R x ^ n := by
  have hr := R_shift x (y - x) hy
  rw [add_sub_cancel] at hr
  refine hd.trans ?_
  rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (pow_pos (R_pos _) _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R_pos x).le hr _) hc

@[expose] def component (ξ : Vec) (i : Axis) (x : Vec) : ℝ := V ξ x i
@[expose] def partialV (ξ : Vec) (j i : Axis) (x : Vec) : ℝ := dV ξ x (axis j) i

theorem component_continuous (ξ : Vec) (i : Axis) : Continuous (component ξ i) :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp (V_continuous ξ)

theorem partial_integrable (hξ : ‖ξ‖ = 1) (j i : Axis) : Integrable (partialV ξ j i) :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp (dV_integrable hξ (axis_norm j))

theorem component_average (K : Kernel) (ξ : Vec) (i : Axis) (x : Vec) :
    average K (component ξ i) x = average K (V ξ) x i :=
  (congrFun (average_coord K (V_continuous ξ).locallyIntegrable i) x).symm

private theorem component_oscillation (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i : Axis)
    {y : Vec} (hy : ‖y - x‖ < K.rOut) :
    |average K (component ξ i) x - component ξ i y| ≤ 704 / R x ^ 4 * K.rOut := by
  rw [component_average]
  have hp := R_pos x
  have h1 := average_V_error hξ hK x
  have h2 := (V_translate hξ (hy.le.trans hK)).trans
    (mul_le_mul_of_nonneg_left hy.le (by positivity))
  refine (coord_le (average K (V ξ) x - V ξ y) i).trans ?_
  have h3 := norm_sub_le_norm_sub_add_norm_sub (average K (V ξ) x) (V ξ x) (V ξ y)
  rw [norm_sub_rev (V ξ x)] at h3
  rw [show (704 : ℝ) / R x ^ 4 = 352 / R x ^ 4 + 352 / R x ^ 4 by ring]
  linarith

@[expose] def covariance (K : Kernel) (f g : Vec → ℝ) (x : Vec) : ℝ :=
  average K f x * average K g x - average K (fun y => f y * g y) x

private theorem covariance_V (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j : Axis) (x : Vec) :
    |covariance K (component ξ i) (component ξ j) x| ≤ 33792 * K.rOut / R x ^ 7 := by
  have hb (y : Vec) (hy : ‖y - x‖ < K.rOut) : |component ξ j y| ≤ 6 * 2 ^ 3 / R x ^ 3 :=
    (coord_le _ _).trans (near_decay (hy.le.trans hK) (by norm_num) (V_decay hξ y))
  refine (average_mul_error (component_continuous ξ i)
    (component_continuous ξ j).locallyIntegrable (fun y => component_oscillation hξ hK i) hb).trans ?_
  have := R_pos x
  exact le_of_eq (by field_simp; ring)

private theorem covariance_dV (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) (x : Vec) :
    |covariance K (component ξ i) (partialV ξ l j) x| ≤ 247808 * K.rOut / R x ^ 8 := by
  have hb (y : Vec) (hy : ‖y - x‖ < K.rOut) : |partialV ξ l j y| ≤ 22 * 2 ^ 4 / R x ^ 4 :=
    (coord_le _ _).trans (near_decay (hy.le.trans hK) (by norm_num) (dV_decay hξ y (axis_norm l)))
  refine (average_mul_error (component_continuous ξ i)
    (partial_integrable hξ l j).locallyIntegrable (fun y => component_oscillation hξ hK i) hb).trans ?_
  have := R_pos x
  exact le_of_eq (by field_simp; ring)

theorem component_top (hξ : ‖ξ‖ = 1) (i : Axis) : MemLp (component ξ i) ∞ volume := by
  refine memLp_top_of_bound (component_continuous ξ i).aestronglyMeasurable 6 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (coord_le _ _).trans ((V_decay hξ x).trans
    (div_le_self (by norm_num) (one_le_pow₀ (R_one _))))

private theorem partial_measurable (ξ : Vec) (l i : Axis) : Measurable (partialV ξ l i) :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.measurable.comp (dV_measurable ξ (axis l))

theorem tensor_weak_partial (hξ : ‖ξ‖ = 1) (i j l : Axis)
    (ψ : Vec → ℝ) (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, (component ξ i x * component ξ j x) * fderiv ℝ ψ x (axis l)) =
      -(∫ x, (component ξ i x * partialV ξ l j x + component ξ j x * partialV ξ l i x) *
        ψ x) := by
  have hi := (partial_integrable hξ l j).mul_of_top_right (component_top hξ i)
  have hj := (partial_integrable hξ l i).mul_of_top_right (component_top hξ j)
  have hm := (component_continuous ξ i).measurable.mul (partial_measurable ξ l j)
  have hn := (component_continuous ξ j).measurable.mul (partial_measurable ξ l i)
  refine weak_axis l ((component_continuous ξ i).mul (component_continuous ξ j))
    (hi.add hj) (hm.add hn) ?_ hψ hs
  intro u t hu hx
  have h := deriv_V hu hx ξ
  convert (deriv_coord h i).mul (deriv_coord h j) using 1
  · rfl
  unfold component partialV
  ring

theorem average_add (K : Kernel) {f g : Vec → ℝ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (x : Vec) :
    average K (fun y => f y + g y) x = average K f x + average K g x := by
  simp only [average_eq, smul_add]
  exact integral_add (average_integrable K hf x) (average_integrable K hg x)

theorem covariance_deriv (hξ : ‖ξ‖ = 1) (K : Kernel) (i j l : Axis) (x : Vec) :
    fderiv ℝ (covariance K (component ξ i) (component ξ j)) x (axis l) =
      covariance K (component ξ i) (partialV ξ l j) x +
        covariance K (component ξ j) (partialV ξ l i) x := by
  have hi := (component_continuous ξ i).locallyIntegrable (μ := volume)
  have hj := (component_continuous ξ j).locallyIntegrable (μ := volume)
  have hij : LocallyIntegrable (fun y => component ξ i y * component ξ j y) :=
    ((component_continuous ξ i).mul (component_continuous ξ j)).locallyIntegrable
  have ha := (average_smooth K hi).differentiable (by simp) x
  have hb := (average_smooth K hj).differentiable (by simp) x
  have hc := (average_smooth K hij).differentiable (by simp) x
  have hd := ((ha.hasFDerivAt.mul hb.hasFDerivAt).sub hc.hasFDerivAt).fderiv
  change fderiv ℝ (average K (component ξ i) * average K (component ξ j) -
    average K (fun y => component ξ i y * component ξ j y)) x (axis l) = _
  rw [hd]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  have h1 : LocallyIntegrable (fun y => component ξ i y * partialV ξ l j y) :=
    ((partial_integrable hξ l j).mul_of_top_right (component_top hξ i)).locallyIntegrable
  have h2 : LocallyIntegrable (fun y => component ξ j y * partialV ξ l i y) :=
    ((partial_integrable hξ l i).mul_of_top_right (component_top hξ j)).locallyIntegrable
  rw [average_weak_partial K hi (g := partialV ξ l i) (j := l)
        (fun _ => V_weak_partial hξ i l),
      average_weak_partial K hj (g := partialV ξ l j) (j := l)
        (fun _ => V_weak_partial hξ j l),
      average_weak_partial K hij (tensor_weak_partial hξ i j l), average_add K h1 h2]
  unfold covariance
  ring

private theorem covariance_deriv_decay (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) (x : Vec) :
    |fderiv ℝ (covariance K (component ξ i) (component ξ j)) x (axis l)| ≤
      495616 * K.rOut / R x ^ 8 := by
  rw [covariance_deriv hξ]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (covariance_dV hξ hK i j l x)
    (covariance_dV hξ hK j i l x)).trans (le_of_eq ?_)
  ring


@[expose] def decayMass (n : ℕ) : ℝ := ∫ x : Vec, 1 / R x ^ n

private theorem decay_integrable {n : ℕ} (hn : 3 < n) :
    Integrable (fun x : Vec => 1 / R x ^ n) := by
  have hc : Continuous (fun x : Vec => (1 : ℝ) / R x ^ n) :=
    continuous_const.div (R_continuous.pow n) (fun x => (pow_pos (R_pos x) _).ne')
  refine integrable_decay hn (by norm_num : (0 : ℝ) ≤ 1) hc.aestronglyMeasurable ?_
  intro x
  exact (Real.norm_of_nonneg (one_div_nonneg.mpr (pow_nonneg (R_pos x).le _))).le

private theorem integral_norm_decay {F : Type*} [NormedAddCommGroup F] {f : Vec → F} {C : ℝ} {n : ℕ}
    (hn : 3 < n) (hc : 0 ≤ C) (hm : AEStronglyMeasurable f)
    (hf : ∀ x, ‖f x‖ ≤ C / R x ^ n) :
    Integrable f ∧ (∫ x, ‖f x‖) ≤ C * decayMass n := by
  have hi := integrable_decay hn hc hm hf
  refine ⟨hi, ?_⟩
  rw [decayMass, ← integral_const_mul]
  refine integral_mono hi.norm ((decay_integrable hn).const_mul C) (fun x => ?_)
  simpa only [← mul_div_assoc, mul_one] using (show ‖f x‖ ≤ C / R x ^ n from hf x)

private theorem smooth_covariance (K : Kernel) {f g : Vec → ℝ} (hf : Continuous f)
    (hg : Continuous g) : ContDiff ℝ ∞ (covariance K f g) :=
  ((average_smooth K hf.locallyIntegrable).mul (average_smooth K hg.locallyIntegrable)).sub
    (average_smooth K (hf.mul hg).locallyIntegrable)

/-! Zeroth- and first-order components of N at unit scale are controlled simultaneously, with constants independent of the axis and kernel shape. -/
private theorem covariance_L1 (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) :
    let Q := covariance K (component ξ i) (component ξ j)
    Integrable Q ∧ Integrable (fun x => fderiv ℝ Q x (axis l)) ∧
      (∫ x, ‖Q x‖) + (∫ x, ‖fderiv ℝ Q x (axis l)‖) ≤
      (33792 * decayMass 7 + 495616 * decayMass 8) * K.rOut := by
  have hs := smooth_covariance K (component_continuous ξ i) (component_continuous ξ j)
  have hd := (hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis l))
  have hk := K.rOut_pos
  have h := integral_norm_decay (by decide : 3 < 7) (by positivity : 0 ≤ 33792 * K.rOut)
    hs.continuous.aestronglyMeasurable
    (fun x => by rw [Real.norm_eq_abs]; exact covariance_V hξ hK i j x)
  have h' := integral_norm_decay (by decide : 3 < 8) (by positivity : 0 ≤ 495616 * K.rOut)
    hd.aestronglyMeasurable
    (fun x => by rw [Real.norm_eq_abs]; exact covariance_deriv_decay hξ hK i j l x)
  exact ⟨h.1, h'.1, (add_le_add h.2 h'.2).trans (le_of_eq (by ring))⟩

private theorem average_V_L1_error (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) :
    Integrable (fun x => average K (V ξ) x - V ξ x) ∧
    (∫ x, ‖average K (V ξ) x - V ξ x‖) ≤ 352 * K.rOut * decayMass 4 := by
  have hk := K.rOut_pos
  refine integral_norm_decay (by decide : 3 < 4) (by positivity)
    ((smooth_V K ξ).continuous.sub (V_continuous ξ)).aestronglyMeasurable ?_
  intro x
  simpa only [div_mul_eq_mul_div] using average_V_error hξ hK x


end CriticalNS.Hill

end Shard_HillCommutator

section Shard_HillShell

/-! Spherical shell possibly crossed by the translation segment and its exact volume. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Metric
open scoped Real NNReal

private theorem unit_shell_volume {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    volume.real (closedBall (0 : Vec) (1+h) \ ball 0 (1-h)) =
      8*π*h*(1+h^2/3) := by
  have hsub : ball (0 : Vec) (1 - h) ⊆ closedBall (0 : Vec) (1 + h) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  rw [measureReal_sdiff (μ := volume) hsub measurableSet_ball measure_closedBall_lt_top.ne]
  rw [Measure.real, Measure.real,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
  repeat rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem unit_shell_volume_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    volume.real (closedBall (0 : Vec) (1+h) \ ball 0 (1-h)) ≤
      (32/3)*π*h := by
  rw [unit_shell_volume h0 h1]
  have hsq : h ^ 2 ≤ 1 := by nlinarith
  have hpi : 0 ≤ π * h := by positivity
  nlinarith

@[expose] def crossing (h : ℝ) := closedBall (0 : Vec) (1+h) \ ball 0 (1-h)

private theorem crossing_measurable (h : ℝ) : MeasurableSet (crossing h) :=
  isClosed_closedBall.measurableSet.diff measurableSet_ball

private theorem no_crossing {x y : Vec} {h : ℝ} (hd : ‖y - x‖ ≤ h) (hx : x ∉ crossing h) :
    (‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1) ∨ (1 < ‖x‖ ∧ 1 < ‖y‖) := by
  have h0 := (norm_nonneg _).trans hd
  simp only [crossing, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_and,
    not_not] at hx
  rcases le_or_gt ‖x‖ (1+h) with h1 | h1
  · have h2 := hx h1
    exact Or.inl ⟨by linarith, by linarith [norm_sub_norm_le y x]⟩
  · have h2 := norm_sub_norm_le x y
    rw [norm_sub_rev x y] at h2
    exact Or.inr ⟨by linarith, by linarith⟩


/-! Outside the sphere, the gradient equals a cubic angular polynomial times r⁻⁴, avoiding direct construction of surface measures. -/
@[expose] def angular (ξ h u : Vec) : Vec :=
  ((3/2 : ℝ) * ⟪u,h⟫) • ξ +
  (((3/2 : ℝ) * z ξ u) • h +
    ((-(15/2 : ℝ) * ⟪u,h⟫ * z ξ u + (3/2) * ⟪h,ξ⟫) • u))

private theorem angular_smooth :
    ContDiff ℝ ∞ (fun p : Vec × Vec × Vec => angular p.1 p.2.1 p.2.2) := by
  have h₁ : ContDiff ℝ ∞ (fun p : Vec × Vec × Vec => ⟪p.2.2, p.2.1⟫) :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have h₂ : ContDiff ℝ ∞ (fun p : Vec × Vec × Vec => ⟪p.2.2, p.1⟫) :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have h₃ : ContDiff ℝ ∞ (fun p : Vec × Vec × Vec => ⟪p.2.1, p.1⟫) :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  unfold angular z
  exact ((contDiff_const.mul h₁).smul contDiff_fst).add
    (((contDiff_const.mul h₂).smul (contDiff_fst.comp contDiff_snd)).add
      ((((contDiff_const.mul h₁).mul h₂).add (contDiff_const.mul h₃)).smul
        (contDiff_snd.comp contDiff_snd)))

private theorem angular_lip :
    ∃ K : ℝ≥0, ∀ ξ h x y : Vec, ‖ξ‖ = 1 → ‖h‖ = 1 → ‖x‖ = 1 → ‖y‖ = 1 →
      ‖angular ξ h y - angular ξ h x‖ ≤ K * ‖y - x‖ := by
  obtain ⟨K, hK⟩ := angular_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Vec × Vec × Vec) 1) (isCompact_closedBall _ _)
  refine ⟨K, fun ξ h x y hξ hh hx hy => ?_⟩
  have hm (u : Vec) (hu : ‖u‖ = 1) : (ξ,h,u) ∈ closedBall (0 : Vec × Vec × Vec) 1 := by
    simp [Prod.norm_def, hξ, hh, hu]
  have hl := hK.dist_le_mul (ξ,h,y) (hm y hy) (ξ,h,x) (hm x hx)
  simpa [Prod.dist_eq, dist_eq_norm] using hl

private theorem dV_angular (ξ h : Vec) {x : Vec} (hx : 1 < ‖x‖) :
    dV ξ x h = (‖x‖^4)⁻¹ • angular ξ h (‖x‖⁻¹ • x) := by
  have hp : 0 < ‖x‖ := by linarith
  ext i
  simp only [dV, angular, dk, db, b, R_outside hx.le, ite_eq_right (not_le.mpr hx), z,
    real_inner_smul_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem dV_inside_diff {x y : Vec} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (ξ h : Vec) :
    dV ξ y h - dV ξ x h = ((-6:ℝ) * ⟪y-x,h⟫) • ξ +
    ((3/2 * z ξ (y-x)) • h + ((3/2 : ℝ) * ⟪h,ξ⟫) • (y-x)) := by
  ext i
  simp only [dV, dk, db, b_inside hx, b_inside hy, ite_eq_left hx, ite_eq_left hy, z, inner_sub_left,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring


end CriticalNS.Hill

end Shard_HillShell

section Shard_HillSecond

/-! Linear L¹ modulus of translation for the gradient: affine inside the ball, homogeneous of degree −4 outside, with interface crossings incurring only a single shell. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open scoped Real NNReal

private theorem radial_direction_dist {x y : Vec} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ ≤ 2 * ‖y - x‖ / ‖x‖ := by
  rw [le_div_iff₀ hx]
  have hx0 : ‖x‖ ≠ 0 := hx.ne'
  have hy0 : ‖y‖ ≠ 0 := hy.ne'
  have hmul : ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ * ‖x‖ = ‖‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hx.le, mul_comm]
  have hsplit : ‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x) = (y - x) + (‖x‖ - ‖y‖) • (‖y‖⁻¹ • y) := by
    have h1 : ‖x‖ * ‖y‖⁻¹ = 1 + (‖x‖ - ‖y‖) * ‖y‖⁻¹ := by
      field_simp
      ring
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hx0, one_smul, smul_smul, h1,
      add_smul, one_smul]
    abel
  rw [hmul, hsplit]
  have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hy.le, inv_mul_cancel₀ hy0]
  have htri : ‖(y - x) + (‖x‖ - ‖y‖) • (‖y‖⁻¹ • y)‖ ≤ ‖y - x‖ + |‖x‖ - ‖y‖| := by
    calc
      ‖(y - x) + (‖x‖ - ‖y‖) • (‖y‖⁻¹ • y)‖
          ≤ ‖y - x‖ + ‖(‖x‖ - ‖y‖) • (‖y‖⁻¹ • y)‖ := norm_add_le _ _
      _ = ‖y - x‖ + |‖x‖ - ‖y‖| := by
          rw [norm_smul, Real.norm_eq_abs, hunit, mul_one]
  have hrev : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
    simpa [norm_sub_rev] using abs_norm_sub_norm_le x y
  linarith

private theorem radial_power_dist {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≤ 2*s) :
    |(s^4)⁻¹ - (r^4)⁻¹| ≤ 30 * |s-r| / r^5 := by
  have hu : 0 ≤ 2 * s - r := by linarith
  have hfac : (s^4)⁻¹ - (r^4)⁻¹ = -(s - r) * (s^3 + s^2 * r + s * r^2 + r^3) / (s^4 * r^4) := by
    field_simp
    ring
  have hpos_sum : 0 ≤ s^3 + s^2 * r + s * r^2 + r^3 := by positivity
  have hpos_den : 0 < s^4 * r^4 := by positivity
  have habs : |(s^4)⁻¹ - (r^4)⁻¹| = |s - r| * (s^3 + s^2 * r + s * r^2 + r^3) / (s^4 * r^4) := by
    rw [hfac, abs_div, abs_mul, abs_neg, abs_of_nonneg hpos_sum, abs_of_pos hpos_den]
  rw [habs, div_le_div_iff₀ hpos_den (by positivity)]
  have hpoly : 0 ≤ 30 * s^4 - (s^3 + s^2 * r + s * r^2 + r^3) * r := by
    have hid : 30 * s^4 - (s^3 + s^2 * r + s * r^2 + r^3) * r =
        s^3 * (2 * s - r) + s^2 * (2 * s - r) * (2 * s + r) +
        s * (2 * s - r) * (4 * s^2 + 2 * s * r + r^2) +
        (2 * s - r) * (2 * s + r) * (4 * s^2 + r^2) := by ring
    rw [hid]
    positivity
  have hdiff : 0 ≤ 30 * |s - r| * (s^4 * r^4) -
      |s - r| * (s^3 + s^2 * r + s * r^2 + r^3) * r^5 := by
    have hid2 : 30 * |s - r| * (s^4 * r^4) -
        |s - r| * (s^3 + s^2 * r + s * r^2 + r^3) * r^5 =
        |s - r| * r^4 * (30 * s^4 - (s^3 + s^2 * r + s * r^2 + r^3) * r) := by ring
    rw [hid2]
    positivity
  linarith

variable {x y ξ h : Vec}

private theorem dV_inside_bound (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖dV ξ y h - dV ξ x h‖ ≤ 9 * ‖y-x‖ := by
  rw [dV_inside_diff hx hy]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, hξ, hh, mul_one,
    abs_of_pos (by norm_num : (0:ℝ) < 6), abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have hs : |⟪h, ξ⟫| ≤ 1 := (z_bound hξ h).trans hh.le
  have ht := mul_le_mul_of_nonneg_right hs (norm_nonneg (y-x))
  have hp : |⟪y-x,h⟫| ≤ ‖y-x‖ := z_bound hh (y-x)
  linarith [z_bound hξ (y-x)]

private theorem angular_bound (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (hx : 1 < ‖x‖) :
    ‖angular ξ h (‖x‖⁻¹ • x)‖ ≤ 22 := by
  have hp : 0 < ‖x‖ := by linarith
  have hz := dV_decay hξ x hh
  rw [dV_angular _ _ hx, norm_smul, Real.norm_of_nonneg (by positivity), R_outside hx.le,
    inv_mul_eq_div, div_le_div_iff_of_pos_right (by positivity)] at hz
  exact hz


/-! Non-crossing translations: the radial difference quotient contributes 30 and the angular part contributes 2K. -/
private theorem exists_dV_no_crossing :
    ∃ C : ℝ, 0 < C ∧ ∀ {ξ h x y : Vec}, ‖ξ‖ = 1 → ‖h‖ = 1 → ‖y-x‖ ≤ 1 →
      x ∉ crossing ‖y-x‖ → ‖dV ξ y h - dV ξ x h‖ ≤ C * ‖y-x‖ / R x ^ 5 := by
  obtain ⟨K, hk⟩ := angular_lip
  refine ⟨30*22 + 2*K, by positivity, ?_⟩
  intro ξ h x y hξ hh hd hnc
  rcases no_crossing le_rfl hnc with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [R_inside hx, one_pow, div_one]
    exact (dV_inside_bound hξ hh hx hy).trans (mul_le_mul_of_nonneg_right
      (by linarith [K.coe_nonneg]) (norm_nonneg _))
  have hx' : 0 < ‖x‖ := by linarith
  have hy' : 0 < ‖y‖ := by linarith
  have hxy := R_shift x (y-x) hd
  rw [add_sub_cancel, R_outside hx.le, R_outside hy.le] at hxy
  have hunit (u : Vec) (hu : 0 < ‖u‖) : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hu.ne']
  let w (u : Vec) := angular ξ h (‖u‖⁻¹ • u)
  have hl : ‖w y - w x‖ ≤ K * (2 * ‖y-x‖ / ‖x‖) :=
    (hk _ _ _ _ hξ hh (hunit _ hx') (hunit _ hy')).trans
      (mul_le_mul_of_nonneg_left (radial_direction_dist hx' hy') K.coe_nonneg)
  have hp : |(‖y‖^4)⁻¹ - (‖x‖^4)⁻¹| ≤ 30 * ‖y-x‖ / ‖x‖^5 :=
    (radial_power_dist hx' hy' hxy).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y x) (by norm_num)) (by positivity))
  rw [dV_angular _ _ hy, dV_angular _ _ hx, R_outside hx.le]
  change ‖(‖y‖^4)⁻¹ • w y - (‖x‖^4)⁻¹ • w x‖ ≤ _
  rw [show (‖y‖^4)⁻¹ • w y - (‖x‖^4)⁻¹ • w x =
      ((‖y‖^4)⁻¹ - (‖x‖^4)⁻¹) • w y + (‖x‖^4)⁻¹ • (w y - w x) by
        rw [sub_smul, smul_sub, sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (add_le_add (mul_le_mul hp (angular_bound hξ hh hy) (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hl (by positivity))).trans_eq ?_
  field_simp


end CriticalNS.Hill

end Shard_HillSecond

section Shard_GradientL1

/-! Bounds the total mass of the gradient jump across the interface, with constants uniform in the direction and displacement. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open scoped Real
open Metric

private theorem dV_bound {ξ h : Vec} (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (x : Vec) :
    ‖dV ξ x h‖ ≤ 22 :=
  (dV_decay hξ x hh).trans (div_le_self (by norm_num) (one_le_pow₀ (R_one _)))

theorem dV_translation_L1 :
    ∃ A : ℝ, 0 < A ∧ ∀ {ξ h y : Vec}, ‖ξ‖ = 1 → ‖h‖ = 1 → ‖y‖ ≤ 1 →
      (∫ x, ‖dV ξ (x-y) h - dV ξ x h‖) ≤ A * ‖y‖ := by
  obtain ⟨C, hC, hb⟩ := exists_dV_no_crossing
  have hD : 0 ≤ decayMass 5 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  refine ⟨C * decayMass 5 + 44 * (32/3) * π, by positivity, ?_⟩
  intro ξ h y hξ hh hy
  have hi := dV_integrable hξ hh
  have hm := crossing_measurable ‖y‖
  have hfin : volume (crossing ‖y‖) ≠ ⊤ :=
    ((measure_mono (show crossing ‖y‖ ⊆ closedBall 0 (1+‖y‖) from Set.sdiff_subset)).trans_lt
      measure_closedBall_lt_top).ne
  have hs : Integrable ((crossing ‖y‖).indicator (fun _ => (44:ℝ))) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hfin)
  have ht := (decay_integrable (by decide : 3 < 5)).const_mul (C * ‖y‖)
  refine (integral_mono ((hi.comp_sub_right y).sub hi).norm (ht.add hs) ?_).trans ?_
  · intro x
    simp only [Pi.add_apply, Pi.sub_apply]
    have hR := R_pos x
    by_cases hx : x ∈ crossing ‖y‖
    · rw [indicator_of_mem hx]
      have he := (norm_sub_le (dV ξ (x-y) h) (dV ξ x h)).trans
        (add_le_add (dV_bound hξ hh _) (dV_bound hξ hh _))
      exact he.trans (by simpa only [show (22:ℝ)+22 = 44 by norm_num] using
        (le_add_of_nonneg_left (by positivity : 0 ≤ C*‖y‖*(1/R x^5)) (a := (44:ℝ))))
    · rw [indicator_of_notMem hx, add_zero, ← mul_div_assoc, mul_one]
      have hd : ‖x-y-x‖ = ‖y‖ := by rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      simpa only [hd] using hb hξ hh (y := x-y) (x := x) (hd.le.trans hy) (hd.symm ▸ hx)
  · simp only [Pi.add_apply]
    rw [integral_add ht hs, integral_indicator_const _ hm, integral_const_mul, smul_eq_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (unit_shell_volume_le (norm_nonneg y) hy) (by norm_num : (0:ℝ) ≤ 44))).trans_eq ?_
    unfold decayMass
    ring


end CriticalNS.Hill

end Shard_GradientL1

section Shard_QuadraticCovariance

/-!
Quadratic error of the convolution commutator in Section 2.4. First using an
identity that cancels constants, we multiply the oscillation of one factor by
the L¹ translation modulus of the other; since only differences appear, the
velocity itself need not be globally integrable.
-/

namespace CriticalNS.Hill
open MeasureTheory
open scoped Real ContDiff

variable {K : Kernel} {f g : Vec → ℝ} {ξ : Vec}

private theorem covariance_increment (K : Kernel) (hf : Continuous f)
    (hg : LocallyIntegrable g) (x : Vec) :
    covariance K f g x = ∫ y, K.normed volume y *
      (average K f x - f (x-y)) * (g (x-y) - g x) := by
  let u := average K f x
  let k := K.normed volume
  have hi := (average_integrable K hg x).const_mul u
  have hj := average_integrable K (hg.continuous_mul hf) x
  have hk := (K.integrable_normed (μ := volume)).const_mul u
  have hl := average_integrable K hf.locallyIntegrable x
  have h₁ : (∫ y, u * (k y • g (x-y)) - k y • (f (x-y) * g (x-y))) =
      covariance K f g x := by
    rw [integral_sub hi hj, integral_const_mul]
    rfl
  have h₂ : (∫ y, u * k y - k y • f (x-y)) = 0 := by
    rw [integral_sub hk hl, integral_const_mul, show (∫ y, k y) = 1 from K.integral_normed,
      mul_one, sub_eq_zero]
    rfl
  rw [← h₁, ← sub_zero (∫ y, u * (k y • g (x-y)) - k y • (f (x-y) * g (x-y))),
    ← zero_mul (g x), ← h₂, ← integral_mul_const]
  have hi' : Integrable (fun y => u * (k y • g (x-y)) - k y • (f (x-y) * g (x-y))) :=
    hi.sub hj
  have hj' : Integrable (fun y => (u * k y - k y • f (x-y)) * g x) :=
    (hk.sub hl).mul_const _
  rw [← integral_sub hi' hj']
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [u, k, smul_eq_mul]; ring)

theorem covariance_integral_increment {A B : ℝ}
    (hf : Continuous f) (hg : LocallyIntegrable g) (hm : Measurable g)
    (ha : 0 ≤ A)
    (hosc : ∀ x y, ‖y‖ < K.rOut → |average K f x - f (x-y)| ≤ A)
    (htr : ∀ y, ‖y‖ < K.rOut → Integrable (fun x => g (x-y)-g x) ∧
      (∫ x, |g (x-y)-g x|) ≤ B) :
    Integrable (covariance K f g) ∧ (∫ x, ‖covariance K f g x‖) ≤ A*B := by
  let F : Vec × Vec → ℝ := fun z => K.normed volume z.1 *
    (average K f z.2 - f (z.2-z.1)) * (g (z.2-z.1) - g z.2)
  have hc := (average_smooth K hf.locallyIntegrable).continuous
  have hmeas : Measurable F :=
    ((K.continuous_normed.measurable.comp measurable_fst).mul
      ((hc.measurable.comp measurable_snd).sub
        (hf.measurable.comp (measurable_snd.sub measurable_fst)))).mul
      ((hm.comp (measurable_snd.sub measurable_fst)).sub (hm.comp measurable_snd))
  have hinner (y : Vec) : Integrable (fun x => F (y,x)) ∧
      (∫ x, ‖F (y,x)‖) ≤ K.normed volume y * (A*B) := by
    by_cases hy : K.normed volume y = 0
    · simp [F, hy]
    have h : y ∈ Function.support (K.normed volume) := hy
    rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
    obtain ⟨hi, hL⟩ := htr y h
    have hdom := hi.abs.const_mul (K.normed volume y * A)
    have hpt (x : Vec) : ‖F (y,x)‖ ≤ K.normed volume y * A * |g (x-y)-g x| := by
      simp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (K.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hosc x y h)
        (K.nonneg_normed y)) (abs_nonneg _)
    have hm' : Measurable (fun x => F (y,x)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    have hint := hdom.mono' hm'.aestronglyMeasurable (ae_of_all _ hpt)
    refine ⟨hint, (integral_mono hint.norm hdom hpt).trans ?_⟩
    rw [integral_const_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (mul_nonneg (K.nonneg_normed y) ha)
  have hdom := (K.integrable_normed (μ := volume)).mul_const (A*B)
  have hi : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun y => (hinner y).1), hdom.mono' ?_ ?_⟩
    · exact hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine ae_of_all _ fun y => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hinner y).2
  have he : covariance K f g = fun x => ∫ y, F (y,x) := funext (covariance_increment K hf hg)
  rw [he]
  refine ⟨hi.integral_prod_right, (integral_mono hi.integral_prod_right.norm
    hi.norm.integral_prod_right (fun x => norm_integral_le_integral_norm _)).trans ?_⟩
  rw [integral_integral_swap]
  refine (integral_mono hi.norm.integral_prod_left hdom (fun y => (hinner y).2)).trans_eq ?_
  rw [integral_mul_const, K.integral_normed, one_mul]
  exact hi.norm.swap

theorem V_translation_L1 (hξ : ‖ξ‖ = 1) (y : Vec) :
    Integrable (fun x => V ξ (x-y) - V ξ x) ∧
      (∫ x, ‖V ξ (x-y) - V ξ x‖) ≤ 22 * decayMass 4 * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨v, hv, he⟩ := segment_direction (show (0:Vec) ≠ -y by simpa)
  rw [sub_zero, norm_neg, zero_add] at he
  let μ := volume.restrict (Set.Ioc 0 ‖y‖)
  let F : ℝ × Vec → Vec := fun z => dV ξ (z.2 + z.1 • v) v
  have hmeas : Measurable F := (dV_measurable ξ v).comp
    (measurable_snd.add (measurable_fst.smul measurable_const))
  have hL := integral_norm_decay (by decide : 3 < 4) (by norm_num : (0:ℝ) ≤ 22)
    (dV_measurable ξ v).aestronglyMeasurable (fun x => dV_decay hξ x hv)
  have hi (r : ℝ) : (∫ x, ‖F (r,x)‖) = ∫ x, ‖dV ξ x v‖ :=
    integral_add_right_eq_self (fun x => ‖dV ξ x v‖) (r • v)
  have hint : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun r => hL.1.comp_add_right (r • v)), ?_⟩
    simp_rw [hi]
    exact integrable_const _
  have heq (x : Vec) : V ξ (x-y) - V ξ x = ∫ r, F (r,x) ∂μ := by
    rw [sub_eq_add_neg x y, he, ← line_formula hξ hv x (norm_nonneg _),
      intervalIntegral.integral_of_le (norm_nonneg _)]
  simp_rw [heq]
  refine ⟨hint.integral_prod_right, (integral_mono hint.integral_prod_right.norm
    hint.norm.integral_prod_right (fun x => norm_integral_le_integral_norm _)).trans ?_⟩
  rw [integral_integral_swap]
  swap
  · exact hint.norm.swap
  simp_rw [hi]
  rw [integral_const, smul_eq_mul, mul_comm]
  simpa [μ, measureReal_def, Real.volume_Ioc] using
    mul_le_mul_of_nonneg_right hL.2 (norm_nonneg y)

private theorem component_oscillation_uniform (hξ : ‖ξ‖ = 1) (i : Axis)
    (x y : Vec) (hy : ‖y‖ < K.rOut) :
    |average K (component ξ i) x - component ξ i (x-y)| ≤ 44 * K.rOut := by
  rw [component_average]
  refine (coord_le (average K (V ξ) x - V ξ (x-y)) i).trans ?_
  have hk := K.rOut_pos
  rw [← dist_eq_norm]
  refine dist_convolution_le (by positivity) K.support_normed_eq.subset
    K.nonneg_normed K.integral_normed (V_continuous ξ).aestronglyMeasurable ?_
  intro z hz
  rw [Metric.mem_ball] at hz
  refine ((V_lipschitz hξ).dist_le_mul z (x-y)).trans ?_
  have hd := dist_triangle z x (x-y)
  rw [dist_eq_norm x (x-y), sub_sub_cancel] at hd
  change (22:ℝ) * dist z (x-y) ≤ 44 * K.rOut
  linarith

@[expose] def covarianceValueCost : ℝ := 44 * (22 * decayMass 4)
@[expose] def covarianceFirstCost : ℝ := 2 * (44 * dV_translation_L1.choose)

theorem covarianceValueCost_nonneg : 0 ≤ covarianceValueCost := by
  have h : 0 ≤ decayMass 4 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  unfold covarianceValueCost
  positivity

theorem covarianceFirstCost_pos : 0 < covarianceFirstCost := by
  have h := dV_translation_L1.choose_spec.1
  unfold covarianceFirstCost
  positivity

theorem covariance_V_quadratic (hξ : ‖ξ‖ = 1) (K : Kernel) (i j : Axis) :
    let Q := covariance K (component ξ i) (component ξ j)
    Integrable Q ∧ (∫ x, ‖Q x‖) ≤ covarianceValueCost * K.rOut^2 := by
  have hk := K.rOut_pos
  have hD : 0 ≤ decayMass 4 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  have he : covarianceValueCost * K.rOut^2 =
      (44 * K.rOut) * (22 * decayMass 4 * K.rOut) := by unfold covarianceValueCost; ring
  rw [he]
  refine covariance_integral_increment (component_continuous ξ i)
    (component_continuous ξ j).locallyIntegrable (component_continuous ξ j).measurable
    (by positivity) (component_oscillation_uniform hξ i) ?_
  intro y hy
  obtain ⟨hi, hb⟩ := V_translation_L1 hξ y
  have hj : Integrable (fun x => component ξ j (x-y) - component ξ j x) :=
    (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp hi
  refine ⟨hj, (integral_mono hj.abs hi.norm fun x => coord_le (V ξ (x-y) - V ξ x) j).trans
    (hb.trans (mul_le_mul_of_nonneg_left hy.le (by positivity)))⟩

private theorem covariance_dV_quadratic (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) :
    let Q := covariance K (component ξ i) (partialV ξ l j)
    Integrable Q ∧ (∫ x, ‖Q x‖) ≤ (44 * dV_translation_L1.choose) * K.rOut^2 := by
  have hk := K.rOut_pos
  have hd := dV_translation_L1.choose_spec
  have he : (44 * dV_translation_L1.choose) * K.rOut^2 =
      (44 * K.rOut) * (dV_translation_L1.choose * K.rOut) := by ring
  rw [he]
  refine covariance_integral_increment (component_continuous ξ i)
    (partial_integrable hξ l j).locallyIntegrable (partial_measurable ξ l j)
    (by positivity) (component_oscillation_uniform hξ i) ?_
  intro y hy
  have hf := dV_integrable hξ (axis_norm l)
  have hi : Integrable (fun x => dV ξ (x-y) (axis l) - dV ξ x (axis l)) :=
    (hf.comp_sub_right y).sub hf
  have hj : Integrable (fun x => partialV ξ l j (x-y) - partialV ξ l j x) :=
    (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp hi
  refine ⟨hj, (integral_mono hj.abs hi.norm fun x => coord_le (dV ξ (x-y) (axis l) - dV ξ x (axis l)) j).trans
    ((hd.2 hξ (axis_norm l) (hy.le.trans hK)).trans (mul_le_mul_of_nonneg_left hy.le hd.1.le))⟩

theorem covariance_deriv_quadratic (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) :
    let Q := fun x => fderiv ℝ (covariance K (component ξ i) (component ξ j)) x (axis l)
    Integrable Q ∧ (∫ x, ‖Q x‖) ≤ covarianceFirstCost * K.rOut^2 := by
  dsimp only
  simp_rw [covariance_deriv hξ]
  obtain ⟨hi, h₁⟩ := covariance_dV_quadratic hξ hK i j l
  obtain ⟨hj, h₂⟩ := covariance_dV_quadratic hξ hK j i l
  have he := (hi.add hj).norm
  refine ⟨hi.add hj, (integral_mono he (hi.norm.add hj.norm) fun _ => norm_add_le _ _).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi.norm hj.norm]
  exact (add_le_add h₁ h₂).trans_eq (by unfold covarianceFirstCost; ring)

end CriticalNS.Hill

end Shard_QuadraticCovariance
