module

public import CriticalNS.Iteration.RadialMotion
public import CriticalNS.Iteration.DampedMoving
public import CriticalNS.Vortex.CompactBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 把任意光滑单位球剖面搬到随时间伸缩的小球。先保留全阶时间差商，
在半径可导的任意时刻同时得到所有有序偏导的导数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Chart Bogovskii Damped CriticalNS.Fourier
open scoped NNReal
variable {f : Vec → ℝ} {r a b σ d t : ℝ} {R : ℝ → ℝ} {K : ℝ≥0}

def placed (f : Vec → ℝ) (r : ℝ) := period (resize f r)

theorem resize_tsupport (hs : tsupport f ⊆ closedBall 0 1) (hr : 0 < r) :
    tsupport (resize f r) ⊆ closedBall 0 r := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have he := hs (subset_tsupport f (show f (r⁻¹ • x) ≠ 0 from hx))
  rw [mem_closedBall,dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_eq_div, div_le_one hr] at he
  rwa [mem_closedBall,dist_zero_right]

theorem placed_smooth (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < r) (hr' : r < 1/2) : SmoothScalar (placed f r) :=
  contDiff_local_period hr' (resize_tsupport hs hr) (smooth_resize hf r)

theorem placed_partials (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < r) (hr' : r < 1/2) (l : List Axis) (x : Torus) :
    partials l (placed f r) x = dirs (l.map Hill.axis) (resize f r) (rep x) := by
  have h := resize_tsupport hs hr
  rw [placed, partials_period hr' h (smooth_resize hf r),
    period_eq_rep hr' ((tsupport_dirs _ _).trans h)]

theorem placed_outside (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < r) (hr' : r < 1/2) {x : Torus} (hx : r < flatDist x 0) : placed f r x = 0 := by
  have h := resize_tsupport hs hr
  rw [placed, period_eq_rep hr' h]
  exact image_eq_zero_of_notMem_tsupport fun hh =>
    hx.not_ge (by simpa [mem_closedBall,rep_norm] using h hh)

theorem placed_hasDerivAt (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s < 1/2)
    (ht : HasDerivAt R d t) (l : List Axis) (x : Torus) :
    HasDerivAt (fun s => partials l (placed f (R s)) x)
      (d / R t * partials l (placed (motion f) (R t)) x) t := by
  simp only [placed_partials hf hs (hr _) (hr' _),
    placed_partials (smooth_motion hf) ((tsupport_motion f).trans hs) (hr t) (hr' t)]
  exact dirs_resize_hasDerivAt hf (hr t) ht _ _

theorem placed_control (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s < 1/2) (h : LipschitzOnWith K R (Icc a b))
    (l : List Axis) : TimeControl (Icc a b) (fun s => partials l (placed f (R s))) := by
  obtain ⟨C,hC⟩ := radius_log_lipschitz hr h
  let F (s : ℝ) := resize f (Real.exp s)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    change ContDiff ℝ ∞ (fun p : ℝ × Vec => f ((Real.exp p.1)⁻¹ • p.2))
    exact hf.comp (((Real.contDiff_exp.comp contDiff_fst).inv
      (fun p => (Real.exp_pos _).ne')).smul contDiff_snd)
  have he (s) : F (Real.log (R s)) = resize f (R s) := by
    unfold F
    rw [Real.exp_log (hr s)]
  have hc := TimeControl.of_path (r := 1/2) (smooth_path_dirs hF (l.map Hill.axis)) hC
  have hh : ∀ s ∈ Icc a b,
      tsupport (dirs (l.map Hill.axis) (F (Real.log (R s)))) ⊆ closedBall 0 (1/2) := by
    intro s _
    rw [he]
    exact (tsupport_dirs _ _).trans ((resize_tsupport hs (hr s)).trans
      (closedBall_subset_closedBall (hr' s).le))
  refine ((hc hh).comp rep).congr fun s _ x => ?_
  rw [he,placed_partials hf hs (hr s) (hr' s)]


variable {G : ℝ → ℝ} {C : ℝ≥0}

def gated (f : Vec → ℝ) (R G : ℝ → ℝ) (t : ℝ) (x : Torus) :=
  G t * placed f (R t) x

def gatedSlope (f : Vec → ℝ) (R G : ℝ → ℝ) (t : ℝ) :=
  (fun x => deriv G t * placed f (R t) x) +
  (fun x => (G t * (deriv R t / R t)) * placed (motion f) (R t) x)

theorem gatedSlope_smooth (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < R t) (hr' : R t < 1/2) (G : ℝ → ℝ) : SmoothScalar (gatedSlope f R G t) :=
  ContDiff.add (ContDiff.mul contDiff_const (placed_smooth hf hs hr hr'))
    (ContDiff.mul contDiff_const
      (placed_smooth (smooth_motion hf) ((tsupport_motion f).trans hs) hr hr'))

theorem gatedSlope_partials (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < R t) (hr' : R t < 1/2) (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    partials l (gatedSlope f R G t) x =
      deriv G t * partials l (placed f (R t)) x +
      (G t * (deriv R t / R t)) * partials l (placed (motion f) (R t)) x := by
  have h₁ := placed_smooth hf hs hr hr'
  have h₂ := placed_smooth (smooth_motion hf) ((tsupport_motion f).trans hs) hr hr'
  unfold gatedSlope
  have hu : SmoothScalar (fun x => deriv G t * placed f (R t) x) :=
    ContDiff.mul contDiff_const h₁
  have hv : SmoothScalar (fun x => (G t * (deriv R t / R t)) * placed (motion f) (R t) x) :=
    ContDiff.mul contDiff_const h₂
  rw [partials_add hu hv,
    partials_const_mul h₁,partials_const_mul h₂]
  rfl

theorem gated_hasDerivAt (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s < 1/2)
    (hR : DifferentiableAt ℝ R t) (hG : DifferentiableAt ℝ G t)
    (l : List Axis) (x : Torus) :
    HasDerivAt (fun s => partials l (gated f R G s) x)
      (partials l (gatedSlope f R G t) x) t := by
  unfold gated
  simp only [partials_const_mul (placed_smooth hf hs (hr _) (hr' _))]
  refine (hG.hasDerivAt.mul (placed_hasDerivAt hf hs hr hr' hR.hasDerivAt l x)).congr_deriv ?_
  rw [gatedSlope_partials hf hs (hr t) (hr' t)]
  ring

theorem gated_moving (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s ≤ σ) (hσ : σ < 1/2)
    (hg : ∀ s, |G s| ≤ 1) (hR : LipschitzWith K R) (hG : LipschitzWith C G) (a b : ℝ) :
    MovingCut a b σ R (deriv R) (gated f R G) (gatedSlope f R G) := by
  have hlt (s) := (hr' s).trans_lt hσ
  refine ⟨hσ,hr,⟨_,hR.lipschitzOnWith⟩,fun s _ => by linarith [hr' s,hr s],
    fun s _ => ContDiff.mul contDiff_const (placed_smooth hf hs (hr s) (hlt s)), ?_,?_,?_⟩
  · intro s _ x hx
    exact mul_eq_zero_of_right _ (placed_outside hs (hr s) (hlt s) ((hr' s).trans_lt hx))
  · intro l
    have hw : TimeControl (Icc a b) (fun s (_ : Torus) => G s) := by
      refine TimeControl.of_bounds (A := 1) (C := (C:ℝ)) ?_ ?_
      · exact fun t _ _ => (Real.norm_eq_abs _).trans_le (hg t)
      exact fun s _ t _ _ => (dist_eq_norm_sub _ _).symm.trans_le (hG.dist_le_mul s t)
    have hu := placed_control hf hs hr hlt (hR.lipschitzOnWith (s := Icc a b)) l
    refine (hw.mul hu).congr fun s _ x => ?_
    unfold gated
    rw [partials_const_mul (placed_smooth hf hs (hr s) (hlt s))]
  · filter_upwards [ae_restrict_of_ae hR.ae_differentiableAt_real,
      ae_restrict_of_ae hG.ae_differentiableAt_real] with t h₁ h₂
    exact ⟨h₁.hasDerivAt, gatedSlope_smooth hf hs (hr t) (hlt t) G,
      gated_hasDerivAt hf hs hr hlt h₁ h₂ [], fun j => gated_hasDerivAt hf hs hr hlt h₁ h₂ [j]⟩


end CriticalNS.Radial
