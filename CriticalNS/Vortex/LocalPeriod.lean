module

public import CriticalNS.Transport.ScaledAverage

/-! 支撑远离基本胞边界时，格点和的每个局部表示都只需一个固定的平移。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {F : Type*} [NormedAddCommGroup F] {f : Vec → F} {r : ℝ}

/-- 在基本胞内，紧支撑输入的周期化不叠加其他格点。 -/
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

/-- 选定 x 的格移后，在 x 的整个邻域中沿用它。
若选取代表元在胞边界发生跳跃，则两侧均在支撑外。 -/
theorem periodSum_uniform_germ (F : Type*) [NormedAddCommGroup F]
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

theorem periodSum_germ (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (x : Vec) (k : Index) (hk : rep (wrap x) = x + lattice k) :
    periodSum f =ᶠ[𝓝 x] fun y => f (y + lattice k) :=
  (periodSum_uniform_germ F hr x k hk).mono fun _ h => h f hs

variable [NormedSpace ℝ F]

/-- 只在参数点附近要求同一支撑界，也允许一般阶数。 -/
theorem contDiffAt_periodSum_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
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


theorem contDiff_periodSum (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (periodSum f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨k, hk⟩ := (wrap_eq_iff _ _).mp (wrap_rep (wrap x))
  exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (periodSum_germ hr hs x k hk)

/-- 对全部导数精确保留欧氏代表值，允许输入仅在给定点光滑。 -/
theorem iteratedFDeriv_periodSum (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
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
/-- L∞ 的任意非负逐点界双向保持。 -/
theorem norm_period_le_iff (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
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

theorem integral_norm_iterated_period (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (n : ℕ) (hn : Integrable (iteratedFDeriv ℝ n f)) :
    (∫ x, ‖iteratedFDeriv ℝ n (periodSum f) (rep x)‖ ∂dx) =
      ∫ y, ‖iteratedFDeriv ℝ n f y‖ := by
  have hj : tsupport (iteratedFDeriv ℝ n f) ⊆ closedBall 0 r :=
    (tsupport_iteratedFDeriv_subset n).trans hs
  rw [← integral_norm_period hr hj hn]
  simp only [period_eq_rep hr hj, iteratedFDeriv_periodSum hr hs, wrap_rep]

end CriticalNS.Chart
