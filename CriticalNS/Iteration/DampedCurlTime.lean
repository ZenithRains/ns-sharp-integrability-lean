module

public import CriticalNS.Iteration.DampedSegmentTime
public import CriticalNS.Vortex.BogovskiiLinear
import Mathlib.Tactic.Positivity

/-!
# 时间微分通过旋度伴随算子

保持半径对数导数 R'/R 与输入导数分离。导数核的质量及支撑可单独使用。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Bogovskii

open CriticalNS.Damped CriticalNS.Fourier Chart MeasureTheory Set Metric Filter
open scoped Topology NNReal

variable {I : Set ℝ} {ρ : Vec → ℝ} {f : Vec → Vec} {F : ℝ → Vec → ℝ} {G : ℝ → Vec → Vec}
  {t : ℝ}

theorem weighted_smul_density (c : ℝ) (ρ f : Vec → ℝ) (x : Vec) :
    weighted id (c • ρ) f id x = c • weighted id ρ f id x := by
  simp only [weighted,slab,fiber,Pi.smul_apply,smul_eq_mul,mul_assoc,← smul_smul,
    integral_smul,smul_comm _ c,intervalIntegral.integral_smul]

theorem curlAdj_smul_density (c : ℝ) (ρ : Vec → ℝ) (f : Vec → Vec) (x : Vec) :
    curlAdj (c • ρ) f x = c • curlAdj ρ f x := by
  ext i
  simp only [curlAdj_apply,weighted_smul_density,PiLp.smul_apply,smul_sub]

theorem curlAdj_time_control (hF : TimeControl I F) (hG : TimeControl I G)
    (hf : ∀ s ∈ I, Continuous (F s)) (hg : ∀ s ∈ I, Continuous (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2)) :
    TimeControl I (fun s => curlAdj (F s) (G s)) := by
  have he (i : Axis) := weighted_time_control hF (hG.coord i) hf
    (fun s hs => (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp (hg s hs))
    h₀ (fun s hs => (tsupport_coord _ _).trans (h₁ s hs))
  exact TimeControl.of_coords fun i => ((he (i+1)).coord (i+2)).sub ((he (i+2)).coord (i+1))

theorem curlAdj_time_deriv (hI : I ∈ 𝓝 t) (hF : TimeControl I F) (hG : TimeControl I G)
    (hf : ∀ s ∈ I, Continuous (F s)) (hg : ∀ s ∈ I, Continuous (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2))
    (hρ : Continuous ρ) (hu : Continuous f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (1/2)) (hsu : tsupport f ⊆ closedBall 0 (1/2))
    (hF' : ∀ x, HasDerivAt (fun s => F s x) (ρ x) t)
    (hG' : ∀ x, HasDerivAt (fun s => G s x) (f x) t) (x : Vec) :
    HasDerivAt (fun s => curlAdj (F s) (G s) x)
      (curlAdj ρ (G t) x + curlAdj (F t) f x) t := by
  let e (i : Axis) := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  have he (i j : Axis) := (e j).hasFDerivAt.comp_hasDerivAt t
    (weighted_time_deriv (f := fun y => f y i) hI hF (hG.coord i) hf
      (fun s hs => (e i).continuous.comp (hg s hs))
      h₀ (fun s hs => (tsupport_coord _ _).trans (h₁ s hs))
      hρ ((e i).continuous.comp hu) hsρ ((tsupport_coord _ i).trans hsu) hF'
      (fun y => (e i).hasFDerivAt.comp_hasDerivAt t (hG' y)) x)
  apply hasDerivAt_vec
  intro i
  refine ((he (i+1) (i+2)).fun_sub (he (i+2) (i+1))).congr_deriv ?_
  rw [map_add,map_add,add_sub_add_comm,PiLp.add_apply]
  rfl

end CriticalNS.Bogovskii


namespace CriticalNS.Fourier

open CriticalNS.Damped Bogovskii Chart MeasureTheory Set Filter Metric
open scoped Topology NNReal

variable {I : Set ℝ} {r b c t : ℝ} {R : ℝ → ℝ} {u : Slice} {V : Velocity}

def unitCurlAdjRate (hr : 0 < r) (u : Slice) : Slice :=
  period (curlAdj (densityRate hr) (compactVectorLift u))

theorem curlAdjRate_support (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    tsupport (curlAdj (densityRate hr) (compactVectorLift u)) ⊆ closedBall 0 b := by
  have hV := compactVectorLift_support hs
  have hc := (isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) hV
  exact (tsupport_curlAdj (densityRate_compact hr) hc).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      ((densityRate_tsupport hr).trans (closedBall_subset_closedBall h₀)) hV)

theorem unitCurlAdjRate_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothSlice (unitCurlAdjRate hr u) :=
  smooth_period_slice hb (curlAdjRate_support hr h₀ hs)
    (contDiff_curlAdj (densityRate_smooth hr) (compactVectorLift_smooth hb hu hs)
      (densityRate_tsupport hr) (compactVectorLift_support hs))

theorem unitCurlAdjRate_rep (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) :
    unitCurlAdjRate hr u x = curlAdj (densityRate hr) (compactVectorLift u) (rep x) :=
  period_eq_rep hb (curlAdjRate_support hr h₀ hs) x

theorem compactVectorLift_control (h : TimeControl I V) :
    TimeControl I (fun s => compactVectorLift (V s)) := by
  obtain ⟨C,hC,hL⟩ := h
  refine ⟨C,fun s hs x => ?_,fun x => ?_⟩
  · simp only [compactVectorLift_apply]
    split
    · exact hC s hs _
    simp
  simp only [compactVectorLift_apply]
  split
  · exact hL _
  exact (LipschitzWith.const _).lipschitzOnWith.weaken zero_le

theorem compactVectorLift_deriv (h : ∀ x, HasDerivAt (fun s => V s x) (u x) t) (x : Vec) :
    HasDerivAt (fun s => compactVectorLift (V s) x) (compactVectorLift u x) t := by
  simp only [compactVectorLift_apply]
  split
  · exact h _
  exact hasDerivAt_const _ _

theorem unitCurlAdj_time_control (hR : ∀ s, 0 < R s)
    (hr : TimeControl I (fun s => density (hR s)))
    (h₀ : ∀ s ∈ I, R s/16 ≤ b) (hb : b < 1/2)
    (hv : TimeControl I V)
    (hs : ∀ s ∈ I, SmoothSlice (V s))
    (hm : ∀ s ∈ I, ∀ x, b < flatDist x 0 → V s x = 0) :
    TimeControl I (fun s => unitCurlAdj (hR s) (V s)) := by
  have he := curlAdj_time_control hr (compactVectorLift_control hv)
    (fun s _ => (density_smooth (hR s)).continuous)
    (fun s h => (compactVectorLift_smooth hb (hs s h) (hm s h)).continuous)
    (fun s h => (density_tsupport (hR s)).subset.trans
      (closedBall_subset_closedBall ((h₀ s h).trans hb.le)))
    (fun s h => (compactVectorLift_support (hm s h)).trans (closedBall_subset_closedBall hb.le))
  exact (he.comp rep).congr fun s h x => (unitCurlAdj_eq_rep (hR s) (h₀ s h) hb (hm s h) x).symm

theorem unitCurlAdj_time_deriv (hI : I ∈ 𝓝 t) (hR : ∀ s, 0 < R s)
    (hr : TimeControl I (fun s => density (hR s)))
    (h₀ : ∀ s ∈ I, R s/16 ≤ b) (hb : b < 1/2)
    (hv : TimeControl I V)
    (hs : ∀ s ∈ I, SmoothSlice (V s))
    (hm : ∀ s ∈ I, ∀ x, b < flatDist x 0 → V s x = 0)
    (hu : SmoothSlice u) (hmu : ∀ x, b < flatDist x 0 → u x = 0)
    (hR' : HasDerivAt R c t) (hV' : ∀ x, HasDerivAt (fun s => V s x) (u x) t) (x : Torus) :
    HasDerivAt (fun s => unitCurlAdj (hR s) (V s) x)
      ((c / R t) • unitCurlAdjRate (hR t) (V t) x + unitCurlAdj (hR t) u x) t := by
  have ht := mem_of_mem_nhds hI
  let ρ := (c / R t) • densityRate (hR t)
  have hρ : Continuous ρ := continuous_const.smul (densityRate_smooth _).continuous
  have hρ₀ : tsupport ρ ⊆ closedBall 0 (1/2) :=
    (tsupport_comp_subset (g := fun y : ℝ => (c / R t) • y) (smul_zero _) _).trans
      ((densityRate_tsupport (hR t)).trans (closedBall_subset_closedBall ((h₀ t ht).trans hb.le)))
  have he := curlAdj_time_deriv hI hr (compactVectorLift_control hv)
    (fun s _ => (density_smooth (hR s)).continuous)
    (fun s h => (compactVectorLift_smooth hb (hs s h) (hm s h)).continuous)
    (fun s h => (density_tsupport (hR s)).subset.trans
      (closedBall_subset_closedBall ((h₀ s h).trans hb.le)))
    (fun s h => (compactVectorLift_support (hm s h)).trans (closedBall_subset_closedBall hb.le))
    hρ (compactVectorLift_smooth hb hu hmu).continuous hρ₀
    ((compactVectorLift_support hmu).trans (closedBall_subset_closedBall hb.le))
    (density_hasDerivAt hR hR') (compactVectorLift_deriv hV') (rep x)
  rw [unitCurlAdjRate_rep (hR t) (h₀ t ht) hb (hm t ht),
    unitCurlAdj_eq_rep (hR t) (h₀ t ht) hb hmu,← curlAdj_smul_density]
  exact he.congr_of_eventuallyEq (by
    filter_upwards [hI] with s h
    exact unitCurlAdj_eq_rep (hR s) (h₀ s h) hb (hm s h) x)

end CriticalNS.Fourier
