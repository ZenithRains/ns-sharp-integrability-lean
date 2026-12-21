module

public import Hexagon.SmoothEnergyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 任意内区间的精确能量等式

弱方程只需在时间开集上成立。先对局部时间权重检验，再从连续函数的测试
积分恢复每个内点的能量导数。未用压力、平均值条件或预设的能量不等式。
-/

@[expose] public section
noncomputable section
namespace Hexagon.SmoothEnergy

open MeasureTheory Set Filter Hexagon.Fourier
open scoped Topology ContDiff Interval

variable {I J : Set ℝ} {u v : Velocity} {f : ℝ → ℝ} {s t : ℝ}

theorem weight_solenoidal (hv : Test I v) (hd : ∀ t ∈ J, divergenceX (v t) = 0)
    (hs : tsupport f ⊆ J) : SolenoidalTest (weight f v) := by
  intro r x
  change divergenceX (f r • v r) x = 0
  rw [divergenceX_smul (hv.smoothSlice r)]
  by_cases hr : r ∈ J
  · simp [hd r hr]
  simp [show f r = 0 from image_eq_zero_of_notMem_tsupport (fun h => hr (hs h))]

theorem weighted_momentum (h : SolvesOn I u) (hj : IsOpen J) (hji : J ⊆ I)
    (hv : Test I v) (he : EqOn v u J)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ J) :
    let g := fun r => deriv f r * energy v r + f r * (rate v r - dissipation v r)
    Integrable g ∧ (∫ r, g r) = 0 := by
  intro g
  have h₀ (r : ℝ) (hr : r ∉ J) : f r = 0 ∧ deriv f r = 0 := by
    have hh : f =ᶠ[𝓝 r] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hr (hs h))
    exact ⟨hh.eq_of_nhds,hh.deriv_eq.trans (deriv_const _ _)⟩
  have hg₀ (r : ℝ) (hr : r ∉ J) : g r = 0 := by simp [g,(h₀ r hr).1,(h₀ r hr).2]
  have hi : Integrable g :=
    (((hf.continuous_deriv (by simp)).mul (energy_c1 hv).continuous).integrable_of_hasCompactSupport
      hc.deriv.mul_right).add
    ((hf.continuous.mul ((continuous_rate hv).sub
      (continuous_dissipation hv))).integrable_of_hasCompactSupport hc.mul_right)
  have hd (r) (hr : r ∈ J) := solenoidal h hj hji hv he hr
  obtain ⟨hi',hz⟩ := h.2.2 _ (test_weight hv hf) (weight_solenoidal hv hd hs)
  rw [timeSpace,integral_prod _ hi'] at hz
  refine ⟨hi,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := I) (f := g) (fun r hr => hg₀ r (fun ha => hr (hji ha)))]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun r => ?_)) hz
  by_cases hr : r ∈ J
  · exact (momentum_integral hv hf (hd r hr)).symm.trans
      (integral_congr_ae (ae_of_all _ fun x => by simp only [momentumPair,he hr]))
  rw [hg₀ r hr]
  symm
  apply integral_eq_zero_of_ae
  have he' : f =ᶠ[𝓝 r] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hr (hs h))
  refine ae_of_all _ fun x => ?_
  have hf₀ (i) : deriv (fun a => weight f v a x i) r = 0 := by
    have he₀ : (fun a => weight f v a x i) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [he'] with p hp
      simp [weight,hp]
    rw [he₀.deriv_eq,deriv_const]
  simp only [momentumPair,hf₀]
  simp [weight,(h₀ r hr).1,laplacianX,partialX]

theorem rate_eq (h : SolvesOn I u) (hj : IsOpen J) (hji : J ⊆ I)
    (hv : Test I v) (he : EqOn v u J) (ht : t ∈ J) :
    rate v t = -dissipation v t := by
  apply eq_neg_of_add_eq_zero_left
  refine detect (g := fun r => rate v r + dissipation v r) hj
    ((continuous_rate hv).add (continuous_dissipation hv)) ?_ ht
  intro f hf hc hs
  obtain ⟨hi,hz⟩ := weighted_rate hv hf hc
  obtain ⟨hi',hz'⟩ := weighted_momentum h hj hji hv he hf hc hs
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun r => ?_))
    ((integral_sub hi hi').trans (by rw [hz,hz',sub_self]))
  dsimp only
  ring

theorem SmoothOn.hasDerivAt (hs : SmoothOn I u) (ho : IsOpen I)
    (h : SolvesOn I u) (ht : t ∈ I) :
    HasDerivAt (energy u) (-2 * dissipation u t) t := by
  obtain ⟨_,hj,ht',hji,v,hv,he⟩ := hs.test_at ho ht
  have h₀ := energy_deriv hv t
  rw [rate_eq h hj hji hv he ht',mul_neg,← neg_mul,
    show dissipation v t = dissipation u t by rw [dissipation,dissipation,he ht'] ] at h₀
  apply h₀.congr_of_eventuallyEq
  filter_upwards [hj.mem_nhds ht'] with r hr
  rw [energy,energy,he hr]

theorem SmoothOn.continuous_dissipation (hs : SmoothOn I u) (ho : IsOpen I) :
    ContinuousOn (dissipation u) I := by
  intro r hr
  obtain ⟨_,hj,hr',_,v,hv,he⟩ := hs.test_at ho hr
  apply ContinuousAt.continuousWithinAt
  refine (SmoothEnergy.continuous_dissipation hv).continuousAt.congr ?_
  filter_upwards [hj.mem_nhds hr'] with y hy
  rw [dissipation,dissipation,he hy]

theorem SmoothOn.balance (hs : SmoothOn I u) (ho : IsOpen I) (h : SolvesOn I u)
    (hsub : uIcc s t ⊆ I) :
    energy u t + 2 * (∫ r in s..t, dissipation u r) = energy u s := by
  have hc : ContinuousOn (fun r => -2 * dissipation u r) (uIcc s t) :=
    continuousOn_const.mul ((hs.continuous_dissipation ho).mono hsub)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hs.hasDerivAt ho h (hsub hr)) hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at he
  linarith

theorem SmoothOn.energy_identity (hs : SmoothOn I u) (ho : IsOpen I) (h : SolvesOn I u)
    (hsub : uIcc s t ⊆ I) :
    energy u t + 2 * (∫ r in s..t, (eLpNorm (spatialGradient 1 (u r)) 2 dx).toReal^2) =
      energy u s := by
  have he := hs.balance ho h hsub
  rw [intervalIntegral.integral_congr
    (show EqOn (dissipation u) (fun r => (eLpNorm (spatialGradient 1 (u r)) 2 dx).toReal^2)
      (uIcc s t) from fun _ hr => dissipation_eq (hs.slice ho (hsub hr)))] at he
  exact he

theorem SmoothOn.energy_antitone (hs : SmoothOn I u) (ho : IsOpen I) (h : SolvesOn I u)
    (hc : I.OrdConnected) : AntitoneOn (energy u) I := by
  intro a ha b hb hab
  have hi := intervalIntegral.integral_nonneg (μ := volume) hab
    (fun r _ => dissipation_nonneg u r)
  linarith [hs.balance ho h (hc.uIcc_subset ha hb)]

end Hexagon.SmoothEnergy
