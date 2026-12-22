module

public import CriticalNS.Correction.DampedSelection
import Mathlib.Tactic.Linarith

/-!
# 更换输运的环境窗口

选取只用到所有真实格点所在的一个紧区间。之后每个子区间都可换到
包含其起点和新输运终点的任意窗口，选项与常数均不变。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Chart Flow PDE.Analysis.ODE Set
open scoped NNReal

variable {a b a' b' t s L r₀ d C rate : ℝ} {K K' : ℝ≥0}
  {u : ℝ → Vec → Vec} {v : Velocity}

theorem TransportOn.restrict (hv : TransportOn v a b) (h : Icc a' b' ⊆ Icc a b) :
    TransportOn v a' b' :=
  ⟨hv.continuous.mono (Set.prod_mono_left h), fun _ hr => hv.smooth _ (h hr),
    fun _ hr => hv.div _ (h hr)⟩

theorem transportOn_of_global (hv : Continuous (Function.uncurry v))
    (hs : ∀ t, SmoothSlice (v t)) (hd : ∀ t, divergenceX (v t) = 0) (a b : ℝ) :
    TransportOn v a b :=
  ⟨hv.continuousOn, fun t _ => hs t, fun t _ => hd t⟩

theorem flowOn_window (hu : IsLipschitzFieldOn u a b K)
    (hu' : IsLipschitzFieldOn u a' b' K')
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hs' : s ∈ Icc a' b') (ht' : t ∈ Icc a' b')
    (x : Vec) :
    flowOn u a b t s x = flowOn u a' b' t s x := by
  have h := uIcc_subset_Icc hs ht
  exact hu'.eq_flowOn_of_hasDerivWithinAt
    (γ := fun r => flowOn u a b r s x) (uIcc_subset_Icc hs' ht') left_mem_uIcc
    (hu.flowOn_self hs x)
    (fun r hr => (hu.hasDerivWithinAt_flowOn (h hr) hs x).mono h) t right_mem_uIcc

theorem advect_window (hu : IsLipschitzFieldOn u a b K)
    (hu' : IsLipschitzFieldOn u a' b' K')
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hs' : s ∈ Icc a' b') (ht' : t ∈ Icc a' b')
    (κ : ℝ → Vec → ℝ) (f : Slice) :
    advect u κ a b t s f = advect u κ a' b' t s f := by
  have he : torusFlow u a b s t = torusFlow u a' b' s t := by
    funext x
    exact congrArg wrap (flowOn_window hu hu' ht hs ht' hs' (rep x))
  have ha : attenuation u κ a b t s = attenuation u κ a' b' t s := by
    funext x
    unfold attenuation
    refine congrArg (fun r : ℝ => Real.exp (-r)) (intervalIntegral.integral_congr ?_)
    intro r hr
    exact congrArg (κ r) (flowOn_window hu hu' hs (uIcc_subset_Icc hs ht hr)
      hs' (uIcc_subset_Icc hs' ht' hr) x)
  funext x
  simp only [advect_apply, weight, he, ha]

theorem solution_window (hL : 0 < L) (hr : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hv' : ContinuousOn (Function.uncurry v) (Icc a' b' ×ˢ univ))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hs' : s ∈ Icc a' b') (ht' : t ∈ Icc a' b')
    (f : Slice) :
    solution L (retained L r₀) (wavelength L) v a b t s f =
      solution L (retained L r₀) (wavelength L) v a' b' t s f := by
  obtain ⟨_,_,_,_,_,hu⟩ := dyadic_coefficients hL hr hv
  obtain ⟨_,_,_,_,_,hu'⟩ := dyadic_coefficients hL hr hv'
  exact advect_window hu.isLipschitzFieldOn hu'.isLipschitzFieldOn hs ht hs' ht' _ _

variable {I J : Finset ℤ} {o : ℤ} {h k : ℕ} {times : ℤ → ℝ} {Y : ℤ → ℝ → Slice}

theorem SelectedBlocks.window
    (hsel : SelectedBlocks o h I L d r₀ k v a b times Y C rate)
    (hL : 0 < L) (hr : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hv' : ContinuousOn (Function.uncurry v) (Icc a' b' ×ˢ univ))
    (hJ : J ⊆ I)
    (hs : ∀ j ∈ J, times j ∈ Icc a b) (hs' : ∀ j ∈ J, times j ∈ Icc a' b') :
    SelectedBlocks o h J L d r₀ k v a' b' times Y C rate := by
  intro z hz hsub w hw
  refine (le_of_eq (congrArg (sliceNorm L d k ⊤) (Finset.sum_congr rfl ?_))).trans
    (hsel z hz (hsub.trans hJ) w hw)
  intro j hj
  exact solution_window hL hr hv' hv (hs' j (hsub hj)) (lastTime_mem hs' hsub)
    (hs j (hsub hj)) (lastTime_mem hs hsub) _

theorem SelectedBlocks.mono
    (hsel : SelectedBlocks o h I L d r₀ k v a b times Y C rate)
    {D : ℝ} (hCD : C ≤ D) :
    SelectedBlocks o h I L d r₀ k v a b times Y D rate :=
  fun z hz hsub w hw => (hsel z hz hsub w hw).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le))

end CriticalNS.Damped
