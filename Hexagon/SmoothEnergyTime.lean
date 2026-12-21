module

public import Hexagon.SmoothEnergyLocal
public import Hexagon.SmoothEnergySpatial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 局部化速度的能量导数

先对任意光滑紧支撑向量场建立时间乘积法则。测试时间因子的导数可在整条
实线上积分，端点项由紧支撑消去。
-/

@[expose] public section
noncomputable section
namespace Hexagon.SmoothEnergy

open MeasureTheory Set Filter Hexagon.Fourier
open scoped Topology ContDiff

variable {I : Set ℝ} {v : Velocity} {f : ℝ → ℝ}

def rateValue (v : Velocity) (t : ℝ) (x : Torus) : ℝ :=
  ∑ i, v t x i * deriv (fun s => v s x i) t

def rate (v : Velocity) (t : ℝ) := ∫ x, rateValue v t x ∂dx

theorem continuous_rateValue (hv : Test I v) : Continuous (Function.uncurry (rateValue v)) :=
  continuous_finsetSum Finset.univ fun i _ => (hv.component i).continuous.mul
    (hv.component i).timeDeriv.continuous

theorem continuous_rate (hv : Test I v) : Continuous (rate v) :=
  continuous_spatialIntegral (continuous_rateValue hv)

theorem continuous_dissipation (hv : Test I v) : Continuous (dissipation v) :=
  continuous_spatialIntegral ((hv.gradient 1).continuous.norm.pow 2)

theorem norm_sq_deriv (hv : Test I v) (t : ℝ) (x : Torus) :
    HasDerivAt (fun s => ‖v s x‖^2) (2 * rateValue v t x) t := by
  simp only [EuclideanSpace.real_norm_sq_eq,rateValue,Finset.mul_sum]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_assoc] using!
    (((hv.component i).timeDifferentiable x t).hasDerivAt.pow 2)

theorem energy_deriv (hv : Test I v) (t : ℝ) : HasDerivAt (energy v) (2 * rate v t) t := by
  let F' := fun r x => 2 * rateValue v r x
  have hc : Continuous (Function.uncurry F') := continuous_const.mul (continuous_rateValue hv)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t-1) (b := t+1) |>.prod
    (isCompact_univ (X := Torus))).exists_bound_of_continuousOn hc.continuousOn
  have hh (r) := ((hv.smoothSlice r).continuous.norm.pow 2)
  have h₀ : Continuous (F' t) := hc.comp (continuous_const.prodMk continuous_id)
  rw [rate,← integral_const_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
    (F := fun r x => ‖v r x‖^2) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1))
    (Eventually.of_forall fun r => (hh r).aestronglyMeasurable)
    ((hh t).integrable_of_hasCompactSupport (.of_compactSpace _)) h₀.aestronglyMeasurable
    (ae_of_all dx fun x r hr => hC (r,x) ⟨hr,trivial⟩) (integrable_const C)
    (ae_of_all dx fun x r _ => norm_sq_deriv hv r x)).2

theorem energy_c1 (hv : Test I v) : ContDiff ℝ 1 (energy v) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (energy_deriv hv t).differentiableAt,?_⟩
  rw [show deriv (energy v) = fun t => 2 * rate v t from funext fun t => (energy_deriv hv t).deriv]
  exact continuous_const.mul (continuous_rate hv)

theorem weighted_rate (hv : Test I v) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    let g := fun t => deriv f t * energy v t + f t * (2 * rate v t)
    Integrable g ∧ (∫ t, g t) = 0 := by
  intro g
  have hd (t : ℝ) : HasDerivAt (f * energy v) (g t) t :=
    ((hf.differentiable (by simp)) t).hasDerivAt.mul (energy_deriv hv t)
  have hc : ContDiff ℝ 1 (f * energy v) := (hf.of_le (by simp)).mul (energy_c1 hv)
  have hi : Integrable g := by
    rw [show g = deriv (f * energy v) from funext fun t => (hd t).deriv.symm]
    exact (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.mul_right.deriv
  obtain ⟨a,ha⟩ := hs.isCompact.bddBelow
  obtain ⟨b,hb⟩ := hs.isCompact.bddAbove
  have h₀ : Tendsto (f * energy v) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot a] with t ht
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport (fun h => ht.not_ge (ha h)),zero_mul]
  have h₁ : Tendsto (f * energy v) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop b] with t ht
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport (fun h => ht.not_ge (hb h)),zero_mul]
  exact ⟨hi,(integral_of_hasDerivAt_of_tendsto hd hi h₀ h₁).trans (sub_self _)⟩

def weight (f : ℝ → ℝ) (v : Velocity) : Velocity := fun r x => f r • v r x

theorem test_weight (hv : Test I v) (hf : ContDiff ℝ ∞ f) :
    Test I (weight f v) := by
  obtain ⟨A,ha,hI,hz⟩ := hv.2
  refine ⟨(hf.comp contDiff_fst).smul hv.1,A,ha,hI,?_⟩
  intro t ht x
  simp [weight,hz t ht]

theorem momentum_weight (hv : Test I v) (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x : Torus) :
    momentumPair v (weight f v) (t,x) =
      deriv f t * ‖v t x‖^2 + f t * (rateValue v t x + spatialValue (v t) x) := by
  have hs := hv.smoothSlice t
  have hd (i) : deriv (fun r => f r * v r x i) t =
      deriv f t * v t x i + f t * deriv (fun r => v r x i) t :=
    (((hf.differentiable (by simp)) t).hasDerivAt.mul
      ((hv.component i).timeDifferentiable x t).hasDerivAt).deriv
  simp only [momentumPair,weight,PiLp.smul_apply,smul_eq_mul,hd,laplacianX,
    partialX_const_mul (hs _),partialX_const_mul ((hs _).partialX _),
    EuclideanSpace.real_norm_sq_eq,rateValue,spatialValue,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show (∑ j, v t x i * v t x j * (f t * partialX j (fun y => v t y i) x)) =
    f t * ∑ j, v t x i * v t x j * partialX j (fun y => v t y i) x by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)]
  ring

theorem momentum_integral (hv : Test I v) (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (hd : divergenceX (v t) = 0) :
    (∫ x, momentumPair v (weight f v) (t,x) ∂dx) =
      deriv f t * energy v t + f t * (rate v t - dissipation v t) := by
  have hs := hv.smoothSlice t
  have hr : Integrable (rateValue v t) dx :=
    (show Continuous (rateValue v t) from
      (continuous_rateValue hv).comp (continuous_const.prodMk continuous_id)
    ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hI : Integrable (spatialValue (v t)) dx := Positive.spatial_test_integrable hs hs
  have hi : Integrable (fun x => rateValue v t x + spatialValue (v t) x) dx := hr.add hI
  simp_rw [momentum_weight hv hf]
  rw [integral_add ((integrable_norm_sq_slice hs).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_add hr hI,spatial_energy hs hd,sub_eq_add_neg]
  rfl

end Hexagon.SmoothEnergy
