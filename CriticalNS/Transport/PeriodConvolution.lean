module

public import CriticalNS.Transport.Period
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 周期化与卷积交换。核紧支撑在半个周期内，被平滑的量只要在全空间可积。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open ContinuousLinearMap Metric
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Vec → F} {K : Vec → ℝ}

omit [NormedSpace ℝ F] in
theorem local_periodSum (hf : Integrable f) : LocallyIntegrable (periodSum f) := by
  intro x
  refine ⟨ball x (1/2), ball_mem_nhds x (by norm_num), ?_⟩
  apply ((measurePreserving_add_left volume x).integrableOn_comp_preimage
    (Homeomorph.addLeft x).measurableEmbedding).mp
  have hi : IntegrableOn (periodSum (fun y => f (x+y))) cube :=
    integrable_rep.mp (integrable_period (hf.comp_add_left x))
  have he : periodSum f ∘ (fun y => x+y) = periodSum (fun y => f (x+y)) := by
    funext y
    simp only [Function.comp_apply, periodSum, add_assoc]
  rw [he]
  apply hi.mono_set
  intro y hy
  apply cube_of_norm_lt
  simpa [mem_ball, dist_eq_norm] using (show x+y ∈ ball x (1/2) from hy)

omit [CompleteSpace F] in
theorem kernel_sum_bound (hf : Integrable f) (hc : Continuous K)
    (hs : HasCompactSupport K) (hv : ∀ y, 1/2 ≤ ‖y‖ → K y = 0) (x : Vec) :
    (∑' k : Index, ∫⁻ y, ‖K y • f (x + lattice k - y)‖ₑ) ≠ ⊤ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  have hi := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (period_lintegral_norm (hf.comp_add_left x))
  rw [← ENNReal.tsum_mul_left] at hi
  refine ne_top_of_le_ne_top hi (tsum_le_tsum fun k => ?_)
  rw [← lintegral_neg_eq_self, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_of_eq (setLIntegral_eq_of_support_subset
    (s := cube) (f := fun y => ‖K (-y) • f (x + lattice k - -y)‖ₑ) ?_).symm) ?_
  · intro y hy
    apply cube_of_norm_lt
    by_contra! hh
    exact hy (by dsimp only; rw [hv (-y) (by rwa [norm_neg]), zero_smul, eNorm_zero])
  · apply lintegral_mono
    intro y
    dsimp only
    rw [sub_neg_eq_add, add_assoc, add_comm (lattice k), eNorm_smul]
    exact mul_le_mul_left (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC _)) _

omit [CompleteSpace F] in
theorem convolution_periodSum (hf : Integrable f) (hc : Continuous K)
    (hs : HasCompactSupport K) (hv : ∀ y, 1/2 ≤ ‖y‖ → K y = 0) (x : Vec) :
    (K ⋆[lsmul ℝ ℝ, volume] (periodSum f)) x =
      periodSum (K ⋆[lsmul ℝ ℝ, volume] f) x := by
  let G (k : Index) (y : Vec) := K y • f (x + lattice k - y)
  have hm (k : Index) : AEStronglyMeasurable (G k) volume := by
    have hi := (hf.comp_add_left (x+lattice k)).comp_neg
    exact hc.aestronglyMeasurable.smul (by simpa only [sub_eq_add_neg] using hi.aestronglyMeasurable)
  refine Eq.trans (b := ∫ y, ∑' k, G k y) (integral_congr_ae (ae_of_all _ fun y => ?_))
    (integral_tsum hm (kernel_sum_bound hf hc hs hv x))
  change K y • ∑' k : Index, f (x - y + lattice k) = _
  rw [← tsum_const_smul'']
  exact tsum_congr fun k => by rw [sub_add_eq_add_sub]

theorem smooth_period_convolution (hf : Integrable f) (hc : ContDiff ℝ ∞ K)
    (hs : HasCompactSupport K) (hv : ∀ y, 1/2 ≤ ‖y‖ → K y = 0) :
    ContDiff ℝ ∞ (periodSum (K ⋆[lsmul ℝ ℝ, volume] f)) := by
  rw [← funext (convolution_periodSum hf hc.continuous hs hv)]
  exact hs.contDiff_convolution_left (lsmul ℝ ℝ) hc (local_periodSum hf)

omit [CompleteSpace F] in
theorem convolution_kernel_deriv (hf : LocallyIntegrable f) (hc : ContDiff ℝ 1 K)
    (hs : HasCompactSupport K) (x h : Vec) :
    fderiv ℝ (K ⋆[lsmul ℝ ℝ, volume] f) x h =
      ((fun y => fderiv ℝ K y h) ⋆[lsmul ℝ ℝ, volume] f) x := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := lsmul ℝ ℝ
  have hd := hs.hasFDerivAt_convolution_left L hc hf x
  have hi := ((hs.fderiv ℝ).convolutionExists_left (L.precompL Vec)
    (hc.continuous_fderiv one_ne_zero) hf x).integrable_swap
  rw [hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hi, convolution_eq_swap]
  rfl

theorem exterior_kernel_deriv {r : ℝ} (hr : r < 1/2) (hv : ∀ y, r ≤ ‖y‖ → K y = 0)
    (h y : Vec) (hy : 1/2 ≤ ‖y‖) : fderiv ℝ K y h = 0 := by
  have hloc : K =ᶠ[𝓝 y] (0 : Vec → ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (hr.trans_le hy))]
      with z hz
    exact hv z (le_of_lt hz)
  rw [hloc.fderiv_eq]
  simp

theorem period_convolution_deriv {r : ℝ} (hf : Integrable f) (hc : ContDiff ℝ 1 K)
    (hs : HasCompactSupport K) (hr : r < 1/2) (hv : ∀ y, r ≤ ‖y‖ → K y = 0) (x h : Vec) :
    fderiv ℝ (periodSum (K ⋆[lsmul ℝ ℝ, volume] f)) x h =
      periodSum (fun y => fderiv ℝ (K ⋆[lsmul ℝ ℝ, volume] f) y h) x := by
  have h₀ (y : Vec) (hy : 1/2 ≤ ‖y‖) : K y = 0 := hv y (hr.le.trans hy)
  have h₁ := exterior_kernel_deriv hr hv h
  have hcs : HasCompactSupport (fun y => fderiv ℝ K y h) :=
    (hs.fderiv ℝ).comp_left (g := fun A : Vec →L[ℝ] ℝ => A h) rfl
  have hcc : Continuous (fun y => fderiv ℝ K y h) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [← funext (convolution_periodSum hf hc.continuous hs h₀),
    convolution_kernel_deriv (local_periodSum hf) hc hs, convolution_periodSum hf hcc hcs h₁]
  exact congrArg (fun g : Vec → F => periodSum g x)
    (funext fun y => (convolution_kernel_deriv hf.locallyIntegrable hc hs y h).symm)

theorem summable_period_convolution (hf : Integrable f) (hc : Continuous K)
    (hs : HasCompactSupport K) (hv : ∀ y, 1/2 ≤ ‖y‖ → K y = 0) (x : Vec) :
    Summable (fun k : Index => (K ⋆[lsmul ℝ ℝ, volume] f) (x + lattice k)) := by
  apply (ENNReal.summable_toReal (kernel_sum_bound hf hc hs hv x)).of_norm_bounded
  intro k
  simpa only [ofReal_norm] using! (norm_integral_le_lintegral_norm
    (fun y => K y • f (x + lattice k - y)))

theorem summable_period_convolution_deriv {r : ℝ} (hf : Integrable f) (hc : ContDiff ℝ 1 K)
    (hs : HasCompactSupport K) (hr : r < 1/2) (hv : ∀ y, r ≤ ‖y‖ → K y = 0) (x h : Vec) :
    Summable (fun k : Index => fderiv ℝ (K ⋆[lsmul ℝ ℝ, volume] f) (x + lattice k) h) := by
  have h₁ := exterior_kernel_deriv hr hv h
  simp_rw [convolution_kernel_deriv hf.locallyIntegrable hc hs]
  exact summable_period_convolution hf
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    ((hs.fderiv ℝ).comp_left (g := fun A : Vec →L[ℝ] ℝ => A h) rfl) h₁ x


end CriticalNS.Chart
