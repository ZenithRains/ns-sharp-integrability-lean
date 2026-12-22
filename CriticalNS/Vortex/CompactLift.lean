module

public import CriticalNS.Vortex.CompactSymmetry
public import CriticalNS.Vortex.LocalPeriod
public import CriticalNS.Transport.DampedPeriodic
public import CriticalNS.Vortex.BogovskiiDerivative

/-!
把单位环面局部球内的函数提升到欧氏空间，反向使用局域周期化。
提升在半径 1/2 的球外取零，闭支撑与该球边界有正间隔。
各阶有序坐标偏导的 L¹ 质量严格保持。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric Filter
open scoped Real ContDiff Topology

variable {b : ℝ} {f : Torus → ℝ} {u : Vec → Vec}

def compactLift (f : Torus → ℝ) (x : Vec) : ℝ :=
  if ‖x‖ < 1/2 then f (wrap x) else 0

theorem compactLift_neg (f : Torus → ℝ) : compactLift (-f) = -compactLift f := by
  funext x
  simp only [compactLift, Pi.neg_apply]
  split <;> simp

theorem compactLift_zero (hs : ∀ x, b < flatDist x 0 → f x = 0)
    {x : Vec} (hx : b < ‖x‖) : compactLift f x = 0 := by
  rw [compactLift]
  split
  · next h => exact hs (wrap x) (by rw [wrap_flatDist (cube_of_norm_lt h)]; exact hx)
  · rfl

theorem compactLift_support (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    tsupport (compactLift f) ⊆ closedBall 0 b := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (compactLift_zero hs h)

theorem compactLift_compact (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    HasCompactSupport (compactLift f) :=
  (isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) (compactLift_support hs)

theorem compactLift_inside {x : Vec} (hx : ‖x‖ < 1/2) :
    compactLift f =ᶠ[𝓝 x] f ∘ wrap := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact ite_eq_left hy

theorem compactLift_outside (hs : ∀ x, b < flatDist x 0 → f x = 0)
    {x : Vec} (hx : b < ‖x‖) : compactLift f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact compactLift_zero hs hy

theorem compactLift_smooth (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) : ContDiff ℝ ∞ (compactLift f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_or_ge ‖x‖ (1/2) with hx | hx
  · exact (Damped.smooth_wrap hf).contDiffAt.congr_of_eventuallyEq (compactLift_inside hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (compactLift_outside hs (hb.trans_le hx))

theorem compactLift_rep (hb : b < 1/2) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (x : Torus) : compactLift f (rep x) = f x := by
  rw [compactLift, rep_norm, wrap_rep]
  split
  · rfl
  · next h => exact (hs x (hb.trans_le (le_of_not_gt h))).symm

theorem compactLift_period (hb : b < 1/2) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    period (compactLift f) = f := by
  funext x
  rw [period_eq_rep hb (compactLift_support hs), compactLift_rep hb hs]

theorem compactLift_integral (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, compactLift f x) = ∫ x, f x ∂dx := by
  have hi := (compactLift_smooth hb hf hs).continuous.integrable_of_hasCompactSupport
    (μ := volume) (compactLift_compact hs)
  rw [← integral_period hi, compactLift_period hb hs]

theorem compactLift_mass (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, ‖compactLift f x‖) = ∫ x, ‖f x‖ ∂dx := by
  have hi := (compactLift_smooth hb hf hs).continuous.integrable_of_hasCompactSupport
    (μ := volume) (compactLift_compact hs)
  rw [← integral_norm_period hb (compactLift_support hs) hi, compactLift_period hb hs]

theorem dir_compactLift (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (j : Axis) :
    dir (Hill.axis j) (compactLift f) = compactLift (partialX j f) := by
  funext x
  rw [dir]
  rcases lt_or_ge ‖x‖ (1/2) with hx | hx
  · rw [(compactLift_inside (f := f) hx).fderiv_eq, compactLift, ite_eq_left hx]
    exact (partialX_lift (v := f ∘ wrap) (fun _ => rfl)
      ((Damped.smooth_wrap hf).differentiable (by simp)) x j).symm
  · rw [(compactLift_outside hs (hb.trans_le hx)).fderiv_eq, compactLift, ite_eq_right hx.not_gt]
    simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Vec → E}

def coordDerivs : List Axis → (Vec → E) → Vec → E
  | [] => id
  | i :: js => fun v => dir (Hill.axis i) (coordDerivs js v)

theorem contDiff_coordDerivs (hv : ContDiff ℝ ∞ v) (js : List Axis) :
    ContDiff ℝ ∞ (coordDerivs js v) := by
  induction js with
  | nil => exact hv
  | cons i js ih => exact contDiff_dir _ ih

theorem support_coordDerivs (v : Vec → E) (js : List Axis) :
    tsupport (coordDerivs js v) ⊆ tsupport v := by
  induction js with
  | nil => exact Subset.rfl
  | cons i js ih => exact (tsupport_dir _ _).trans ih

theorem partials_outside (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    ∀ x, b < flatDist x 0 → partials js f x = 0 := by
  induction js with
  | nil => exact hs
  | cons j js ih => exact fun _ hx => partialX_outside ih hx j

theorem coordDerivs_compactLift (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    coordDerivs js (compactLift f) = compactLift (partials js f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change dir (Hill.axis j) (coordDerivs js (compactLift f)) = _
    rw [ih, dir_compactLift hb (hf.partials js) (partials_outside hs js), partials_cons]

theorem compactLift_deriv_mass (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    (∫ x, ‖coordDerivs js (compactLift f) x‖) = ∫ x, ‖partials js f x‖ ∂dx := by
  rw [coordDerivs_compactLift hb hf hs, compactLift_mass hb (hf.partials js) (partials_outside hs js)]

theorem smooth_period_slice (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) : SmoothSlice (period u) :=
  (contDiff_piLp 2).mp (contDiff_local_period hb hs hu)

theorem divergence_period_slice (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (x : Torus) :
    divergenceX (period u) x = LinearMap.trace ℝ Vec (fderiv ℝ u (rep x)).toLinearMap := by
  have he := Damped.trace_wrap (smooth_period_slice hb hs hu) (rep x)
  rw [show period u ∘ wrap = periodSum u from funext (period_wrap u), fderiv_periodSum hb hs,
    wrap_rep] at he
  exact he.symm

theorem partialSlice_period (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (j : Axis) :
    partialSlice j (period u) = period (dir (Hill.axis j) u) := by
  funext x
  have he := fderiv_wrap_axis (smooth_period_slice hb hs hu) (rep x) j
  rw [show period u ∘ wrap = periodSum u from funext (period_wrap u), fderiv_periodSum hb hs,
    wrap_rep] at he
  rw [period_eq_rep hb ((tsupport_dir _ _).trans hs)]
  exact he.symm

theorem partialsSlice_period (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (js : List Axis) :
    partialsSlice js (period u) = period (coordDerivs js u) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, partialSlice_period hb ((support_coordDerivs u js).trans hs)
      (contDiff_coordDerivs hu js), coordDerivs]

theorem partialsSlice_period_mass (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (js : List Axis) :
    (∫ x, ‖partialsSlice js (period u) x‖ ∂dx) = ∫ x, ‖coordDerivs js u x‖ := by
  have ht := (support_coordDerivs u js).trans hs
  rw [partialsSlice_period hb hs hu, integral_norm_period hb ht
    ((contDiff_coordDerivs hu js).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) ht))]

end CriticalNS.Fourier
