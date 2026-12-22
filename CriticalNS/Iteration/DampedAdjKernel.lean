module

public import CriticalNS.Iteration.DampedCurlTime
public import CriticalNS.Correction.BogovskiiCurlJet
public import CriticalNS.Correction.UnitCurlGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 移动截断和扩散共用的中心核

原密度、半径导数核和任意阶空间导数核均支撑在半径 r/16 的球中。
保留支撑半径 b 的实际值，线段的质量增益为 (r/16+b)/2。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric
open scoped ContDiff

variable {D r b : ℝ} {ρ : Vec → ℝ} {u v : Slice}

def unitAdj (ρ : Vec → ℝ) (u : Slice) : Slice :=
  period (curlAdj ρ (compactVectorLift u))

structure AdjKernel (r : ℝ) (ρ : Vec → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  support : tsupport ρ ⊆ closedBall 0 (r/16)

namespace AdjKernel

theorem center (hr : 0 < r) : AdjKernel r (density hr) :=
  ⟨density_smooth hr,(density_tsupport hr).subset⟩

theorem rate (hr : 0 < r) : AdjKernel r (densityRate hr) :=
  ⟨densityRate_smooth hr,densityRate_tsupport hr⟩

theorem deriv (h : AdjKernel r ρ) (j : Axis) : AdjKernel r (dir (Hill.axis j) ρ) :=
  ⟨contDiff_dir _ h.smooth,(tsupport_dir _ _).trans h.support⟩

theorem compact (h : AdjKernel r ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.support

theorem lifted_support (h : AdjKernel r ρ) (h₀ : r/16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    tsupport (curlAdj ρ (compactVectorLift u)) ⊆ closedBall 0 b := by
  have hu := compactVectorLift_support hs
  have hc := (isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) hu
  exact (tsupport_curlAdj h.compact hc).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      (h.support.trans (closedBall_subset_closedBall h₀)) hu)

theorem value (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) :
    unitAdj ρ u x = curlAdj ρ (compactVectorLift u) (rep x) :=
  period_eq_rep hb (h.lifted_support h₀ hs) x

theorem outside (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) (hx : b < flatDist x 0) :
    unitAdj ρ u x = 0 :=
  period_zero_of_dist_gt hb (h.lifted_support h₀ hs) hx

theorem output (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothSlice (unitAdj ρ u) :=
  smooth_period_slice hb (h.lifted_support h₀ hs)
    (contDiff_curlAdj h.smooth (compactVectorLift_smooth hb hu hs) h.support
      (compactVectorLift_support hs))

theorem mass_bound (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    physicalL1 D (unitAdj ρ u) ≤ 1/2 * (r/16+b) * mass ρ * physicalL1 D u := by
  have hp := compactVectorLift_smooth hb hu hs
  have hq := compactVectorLift_support hs
  have hr₀ : 0 < b := lt_of_lt_of_le (by positivity) h₀
  have hi : Integrable (curlAdj ρ (compactVectorLift u)) :=
    integrable_dirs_curlAdj h.smooth hp h.support hq []
  rw [physicalL1,unitAdj,integral_norm_period hb (h.lifted_support h₀ hs) hi,
    physicalL1,← compactVectorLift_mass hb hs,mul_left_comm (1/2 * _ * _) (D^3)]
  exact mul_le_mul_of_nonneg_left (mass_curlAdj h.smooth hp h.support hq
    (by positivity)) (by positivity)

theorem mass_le (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (hb : r < 1/2) (hu : SmoothSlice u) (hs : ∀ x, r < flatDist x 0 → u x = 0) :
    physicalL1 D (unitAdj ρ u) ≤ 17/32 * r * mass ρ * physicalL1 D u := by
  refine (h.mass_bound hD hr (div_le_self hr.le (by norm_num)) hb hu hs).trans_eq ?_
  ring

end AdjKernel

theorem unitCurlAdj_eq_adj (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    unitCurlAdj hr u = unitAdj (density hr) u :=
  unitCurlAdj_eq_period hr h₀ hb hs

theorem unitCurlAdjRate_eq_adj (hr : 0 < r) (u : Slice) :
    unitCurlAdjRate hr u = unitAdj (densityRate hr) u := rfl

theorem dir_compactVectorLift (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (j : Axis) :
    dir (Hill.axis j) (compactVectorLift u) = compactVectorLift (partialSlice j u) := by
  ext x i
  have he := congrFun (dirs_coord (compactVectorLift_smooth hb hu hs) [Hill.axis j] i) x
  rw [dirs_cons,dirs_nil,dirs_cons,dirs_nil] at he
  rw [← he]
  exact congrFun (dir_compactLift hb (hu i) (component_outside hs i) j) x

theorem AdjKernel.partial (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (j : Axis) :
    partialSlice j (unitAdj ρ u) =
      unitAdj ρ (partialSlice j u) + unitAdj (dir (Hill.axis j) ρ) u := by
  have hp := compactVectorLift_smooth hb hu hs
  have hq := compactVectorLift_support hs
  have he : dir (Hill.axis j) (curlAdj ρ (compactVectorLift u)) =
      curlAdj ρ (dir (Hill.axis j) (compactVectorLift u)) +
      curlAdj (dir (Hill.axis j) ρ) (compactVectorLift u) :=
    dirs_dir_curlAdj h.smooth hp h.support hq _ []
  have ht := h.lifted_support h₀ hs
  funext x
  rw [unitAdj,partialSlice_period hb ht (contDiff_curlAdj h.smooth hp h.support hq),
    period_eq_rep hb ((tsupport_dir _ _).trans ht),he,dir_compactVectorLift hb hu hs,
    Pi.add_apply,Pi.add_apply,h.value h₀ hb (partialSlice_outside hs j),
    (h.deriv j).value h₀ hb hs]

theorem weighted_id_add {f g : Vec → ℝ} (hρ : Continuous ρ)
    (hf : Continuous f) (hg : Continuous g)
    (hsρ : tsupport ρ ⊆ closedBall 0 (1/2))
    (hsf : tsupport f ⊆ closedBall 0 (1/2))
    (hsg : tsupport g ⊆ closedBall 0 (1/2)) (x : Vec) :
    weighted id ρ (f+g) id x = weighted id ρ f id x + weighted id ρ g id x := by
  have he : tsupport (f+g) ⊆ closedBall 0 (1/2) :=
    (tsupport_add f g).trans (union_subset hsf hsg)
  rw [weighted_time_eq hρ (hf.add hg) hsρ he,weighted_time_eq hρ hf hsρ hsf,
    weighted_time_eq hρ hg hsρ hsg,
    ← integral_add (timeFiber_integrable hρ hf x) (timeFiber_integrable hρ hg x)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [timeFiber,fiber,Pi.add_apply,mul_add,add_smul,smul_add]

theorem AdjKernel.add (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (ht : ∀ x, b < flatDist x 0 → v x = 0) :
    unitAdj ρ (u+v) = unitAdj ρ u + unitAdj ρ v := by
  have hm x (hx : b < flatDist x 0) : (u+v) x = 0 := by
    rw [Pi.add_apply,hs x hx,ht x hx,add_zero]
  have he (i : Axis) (y : Vec) :
      weighted id ρ (fun z => compactVectorLift (u+v) z i) id y =
        weighted id ρ (fun z => compactVectorLift u z i) id y +
        weighted id ρ (fun z => compactVectorLift v z i) id y := by
    have hh : (fun z => compactVectorLift (u+v) z i) =
        (fun z => compactVectorLift u z i) + (fun z => compactVectorLift v z i) := by
      funext z
      simp only [Pi.add_apply,compactVectorLift_apply]
      split <;> simp
    rw [hh]
    exact weighted_id_add h.smooth.continuous
      ((contDiff_piLp 2).mp (compactVectorLift_smooth hb hu hs) i).continuous
      ((contDiff_piLp 2).mp (compactVectorLift_smooth hb hv ht) i).continuous
      (h.support.trans (closedBall_subset_closedBall (h₀.trans hb.le)))
      ((tsupport_coord _ i).trans ((compactVectorLift_support hs).trans
        (closedBall_subset_closedBall hb.le)))
      ((tsupport_coord _ i).trans ((compactVectorLift_support ht).trans
        (closedBall_subset_closedBall hb.le))) y
  ext x i
  rw [h.value h₀ hb hm,Pi.add_apply,h.value h₀ hb hs,h.value h₀ hb ht]
  simp only [curlAdj_apply,he,PiLp.add_apply]
  ring

end CriticalNS.Fourier
