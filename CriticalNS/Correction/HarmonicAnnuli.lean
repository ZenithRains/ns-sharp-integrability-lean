module

public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Scales.Exponents
public import CriticalNS.Transport.AnnularHeat
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Transport.PulseInteraction
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.DirectionEnvelope
public import CriticalNS.Vortex.GreenTails
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.ResidualRotation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Vortex.CompactInverse

/-!
# Harmonic Primitives, Spherical Means, Leray Annular Profiles, and Exterior Decay

Monograph chapter `CriticalNS.Correction.HarmonicAnnuli` consolidating 16 topological layer sections.
-/

public section
noncomputable section

section Shard_HarmonicPrimitive

/-! Given a fixed smooth spherical kernel K, construct a compactly supported potential Q with ∇Q(y) = −y K(y),
using the squared radius as the lower limit of integration to avoid differentiating the radius at the origin. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii
open scoped RealInnerProductSpace ContDiff Topology

@[expose] def weight := unitKernel.normed (volume : Measure Vec)

theorem weight_smooth : ContDiff ℝ ∞ weight := unitKernel.contDiff_normed

private theorem weight_integral : (∫ y, weight y) = 1 := unitKernel.integral_normed

private theorem weight_nonneg (y : Vec) : 0 ≤ weight y := unitKernel.nonneg_normed y

private theorem weight_support : Function.support weight = ball 0 1 := unitKernel.support_normed_eq

private theorem weight_compact : HasCompactSupport weight := unitKernel.hasCompactSupport_normed

private theorem weight_radial {x y : Vec} (h : ‖x‖ = ‖y‖) : weight x = weight y := by
  unfold weight Kernel.normed
  congr 1
  simp only [unitKernel,bump,radialShape,ContDiffBumpBase.ofInnerProductSpace,norm_smul,h]

@[expose] def radialValue (s : ℝ) := weight (Real.sqrt s • axis 0) / 2

private theorem radialValue_continuous : Continuous radialValue :=
  (weight_smooth.continuous.comp (Real.continuous_sqrt.smul continuous_const)).div_const _

private theorem radialValue_norm_sq (y : Vec) : radialValue (‖y‖^2) = weight y / 2 := by
  unfold radialValue
  congr 1
  apply weight_radial
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_sq (norm_nonneg _),
    axis_norm,mul_one]

@[expose] def potential (y : Vec) := ∫ s in ‖y‖^2..1, radialValue s

private theorem potential_deriv (y : Vec) :
    HasFDerivAt potential ((-weight y) • innerSL ℝ y) y := by
  have h := intervalIntegral.integral_hasDerivAt_left
    (radialValue_continuous.intervalIntegrable (‖y‖^2) 1)
    radialValue_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    radialValue_continuous.continuousAt
  have hd := h.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext1 v
  simp only [smul_apply,radialValue_norm_sq,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  ring

private theorem potential_smooth : ContDiff ℝ ∞ potential := by
  rw [contDiff_infty_iff_fderiv]
  refine ⟨fun y => (potential_deriv _).differentiableAt,?_⟩
  rw [show fderiv ℝ potential = (fun y => (-weight y) • innerSL ℝ y)
    from funext fun y => (potential_deriv y).fderiv]
  exact weight_smooth.neg.smul (innerSL ℝ).contDiff

private theorem dir_potential (v y : Vec) : dir v potential y = -weight y * ⟪y,v⟫ := by
  rw [dir,(potential_deriv _).fderiv,smul_apply,innerSL_apply_apply,smul_eq_mul]

private theorem radialValue_zero {s : ℝ} (hs : 1 ≤ s) : radialValue s = 0 := by
  have h : Real.sqrt s • axis 0 ∉ Function.support weight := by
    rw [weight_support,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      axis_norm,mul_one,not_lt]
    exact Real.one_le_sqrt.mpr hs
  rw [radialValue,Function.notMem_support.mp h,zero_div]

private theorem potential_zero {y : Vec} (hy : 1 ≤ ‖y‖) : potential y = 0 := by
  have hs := one_le_pow₀ hy (n := 2)
  unfold potential
  have h : (∫ s in ‖y‖^2..1, radialValue s) = ∫ _ in ‖y‖^2..1, (0:ℝ) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_ge hs]
    exact fun _ hh => radialValue_zero hh.1
  rw [h]
  simp

private theorem potential_compact : HasCompactSupport potential :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vec) 1)
    (fun y hy => by
      rw [mem_closedBall,dist_zero_right]
      exact le_of_not_gt fun h => hy (potential_zero h.le))

private theorem radialValue_nonneg (s : ℝ) : 0 ≤ radialValue s :=
  div_nonneg (weight_nonneg _) (by norm_num)

private theorem potential_nonneg (y : Vec) : 0 ≤ potential y := by
  rcases le_or_gt ‖y‖ 1 with h | h
  · exact intervalIntegral.integral_nonneg
      (pow_le_one₀ (norm_nonneg _) h) (fun s _ => radialValue_nonneg s)
  rw [potential_zero h.le]

private theorem potential_support : tsupport potential ⊆ closedBall 0 1 := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hy (potential_zero h.le)

theorem weight_tsupport : tsupport weight = closedBall 0 1 := by
  rw [tsupport,weight_support,closure_ball _ one_ne_zero]

private theorem zero_outside {K : Vec → ℝ} (hs : tsupport K ⊆ closedBall 0 1)
    {y : Vec} (hy : 1 < ‖y‖) : K y = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hy.not_ge
    (by simpa only [mem_closedBall,dist_zero_right] using hs h))
end CriticalNS.HarmonicMean

end Shard_HarmonicPrimitive

section Shard_Hessian

/-! Obtain a uniform mass bound for smoothed second derivatives via gradient translations and Fatou's lemma, incurring no derivative loss on the mollifier. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open ContinuousLinearMap
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec → F}

private theorem derivative_L1_of_translation {A : ℝ} (hA : 0 ≤ A) (hf : Integrable f)
    (hc : ContDiff ℝ 1 f) {h : Vec} (hh : ‖h‖ = 1)
    (htr : ∀ y : Vec, ‖y‖ ≤ 1 → (∫ x, ‖f (x-y) - f x‖) ≤ A * ‖y‖) :
    Integrable (fun x => fderiv ℝ f x h) ∧ (∫ x, ‖fderiv ℝ f x h‖) ≤ A := by
  let g (t : ℝ) (x : Vec) := t⁻¹ • (f (x+t • h) - f x)
  have hi (t : ℝ) : Integrable (g t) :=
    ((hf.comp_add_right (t • h)).sub hf).smul t⁻¹
  have hlim (x : Vec) : Tendsto (fun t => g t x) (𝓝[≠] 0) (𝓝 (fderiv ℝ f x h)) :=
    (((hc.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt h).tendsto_slope_zero
  have hg : ∀ᶠ t in 𝓝[≠] (0:ℝ), (∫⁻ x, ‖g t x‖ₑ) ≤ ENNReal.ofReal A := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one),
      self_mem_nhdsWithin] with t ht ht'
    have ht0 : t ≠ 0 := ht'
    have hnorm : ‖-(t • h)‖ = ‖t‖ := by rw [norm_neg, norm_smul, hh, mul_one]
    have hb := htr (-(t • h)) (by
      rw [hnorm]
      simpa only [Metric.mem_ball, dist_zero_right] using (show dist t 0 ≤ 1 from
        (Metric.mem_ball.mp ht).le))
    simp only [sub_neg_eq_add, hnorm] at hb
    have hu : (∫ x, ‖g t x‖) ≤ A := by
      simp only [g, norm_smul, norm_inv, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖t‖⁻¹)).trans_eq
        (by rw [mul_comm A, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ht0)])
    rw [integral_norm_eq_lintegral_eNorm (hi t).aestronglyMeasurable] at hu
    have hn := ENNReal.ofReal_le_ofReal hu
    rw [ENNReal.ofReal_toReal (hi t).hasFiniteIntegral.ne] at hn
    exact hn
  have hd : (∫⁻ x, ‖fderiv ℝ f x h‖ₑ) ≤ ENNReal.ofReal A := by
    have he (x : Vec) :
        liminf (fun t => ‖g t x‖ₑ) (𝓝[≠] (0 : ℝ)) = ‖fderiv ℝ f x h‖ₑ :=
      (hlim x).eNorm.liminf_eq
    simp_rw [← he]
    exact (lintegral_liminf_le' (fun t => (hi t).aestronglyMeasurable.eNorm)).trans
      ((liminf_le_liminf (u := fun _ => ENNReal.ofReal A) hg).trans_eq (liminf_const _))
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ f x h) volume :=
    ((hc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := h))).aestronglyMeasurable
  refine ⟨⟨hm, hd.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq (ENNReal.toReal_ofReal hA)



private theorem average_L1 (K : Kernel) (hf : Integrable f) :
    (∫ x, ‖average K f x‖) ≤ ∫ x, ‖f x‖ := by
  have hi := ((K.integrable_normed (μ := volume)).convolution_integrand (lsmul ℝ ℝ) hf)
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm _)).trans_eq ?_
  rw [integral_integral_swap hi.norm]
  simp only [lsmul_apply, norm_smul, Real.norm_of_nonneg (K.nonneg_normed _), integral_const_mul,
    integral_sub_right_eq_self (fun z => ‖f z‖), integral_mul_const,
    K.integral_normed, one_mul]

private theorem average_translation_L1 (K : Kernel) (hf : Integrable f) (y : Vec) :
    (∫ x, ‖average K f (x-y) - average K f x‖) ≤ ∫ x, ‖f (x-y) - f x‖ := by
  have he (x : Vec) : average K f (x-y) - average K f x =
      average K (fun z => f (z-y) - f z) x := by
    rw [average_eq, average_eq, ← integral_sub (average_integrable K hf.locallyIntegrable _)
      (average_integrable K hf.locallyIntegrable _), average_eq]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [sub_right_comm x y z, smul_sub]
  simp_rw [he]
  exact average_L1 K ((hf.comp_sub_right y).sub hf)

theorem hessian_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {ξ : Vec}, ‖ξ‖ = 1 → ∀ (K : Kernel) (i j : Axis),
      let W := fun x => fderiv ℝ (average K (V ξ)) x (axis i)
      Integrable (fun x => fderiv ℝ W x (axis j)) ∧
      (∫ x, ‖fderiv ℝ W x (axis j)‖) ≤ C := by
  obtain ⟨C,hC,hL⟩ := dV_translation_L1
  refine ⟨C,hC,?_⟩
  intro ξ hξ K i j
  dsimp only
  simp_rw [average_V_deriv hξ]
  have hi := dV_integrable hξ (axis_norm i)
  exact derivative_L1_of_translation hC.le (average_isIntegrable K hi)
    ((average_smooth K hi.locallyIntegrable).of_le (by simp)) (axis_norm j)
    (fun y hy => (average_translation_L1 K hi y).trans (hL hξ (axis_norm i) hy))


end CriticalNS.Hill

end Shard_Hessian

section Shard_HarmonicMean

/-! Smooth averages and directional integration by parts on the unit torus; the scaling parameter may be any real number. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Torus → ℝ}
  {u : Slice} {K : Vec → ℝ}

@[expose] def mean (K : Vec → ℝ) (t : ℝ) (f : Torus → E) (x : Torus) :=
  ∫ y : Vec, K y • f (x + wrap (t • y))

theorem mean_zero [CompleteSpace E] (f : Torus → E) (x : Torus) : mean weight 0 f x = f x := by
  simp only [mean,zero_smul,wrap_zero,add_zero,integral_smul_const,weight_integral,one_smul]

private theorem mean_eq_zero_of (hs : tsupport K ⊆ closedBall 0 1)
    {t : ℝ} {x : Torus} {g : Torus → E}
    (h : ∀ y : Vec, ‖y‖ ≤ 1 → g (x + wrap (t • y)) = 0) : mean K t g x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  change K y • g (x + wrap (t • y)) = 0
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · rw [h _ hy,smul_zero]
  · rw [zero_outside hs hy,zero_smul]

private theorem mean_integrable (hK : Continuous K) (hs : HasCompactSupport K)
    {g : Torus → E} (hg : Continuous g) (t : ℝ) (x : Torus) :
    Integrable (fun y : Vec => K y • g (x + wrap (t • y))) := by
  have h : Continuous (fun y : Vec => g (x + wrap (t • y))) :=
    hg.comp (continuous_const.add (wrap_continuous.comp (f := fun y : Vec => t • y) (by fun_prop)))
  exact (hK.smul h).integrable_of_hasCompactSupport
    (hs.smul_right (f' := fun y : Vec => g (x + wrap (t • y))))

theorem mean_apply (hK : Continuous K) (hs : HasCompactSupport K) (hu : SmoothSlice u)
    (t : ℝ) (x : Torus) (i : Axis) : mean K t u x i = mean K t (fun y => u y i) x := by
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change P (∫ y : Vec, K y • u (x + wrap (t • y))) = _
  rw [← P.integral_comp_comm (mean_integrable hK hs hu.continuous t x)]
  simp only [map_smul]
  rfl

theorem smooth_wrap (hf : SmoothScalar f) : ContDiff ℝ ∞ (f ∘ wrap) :=
  ContDiff.comp (g := fun y => f (project y)) hf PiLp.contDiff_ofLp

private theorem dir_wrap (hf : SmoothScalar f) (j : Axis) (z : Vec) :
    dir (axis j) (f ∘ wrap) z = partialX j f (wrap z) :=
  (partialX_lift (v := f ∘ wrap) (fun _ => rfl) ((smooth_wrap hf).differentiable (by simp)) z j).symm

private theorem smooth_translate_wrap (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    ContDiff ℝ ∞ (fun y : Vec => f (x + wrap (t • y))) := by
  have he (y : Vec) : f (x + wrap (t • y)) = (f ∘ wrap) (rep x + t • y) := by
    rw [Function.comp_apply,wrap_add,wrap_rep]
  rw [funext he]
  exact (smooth_wrap hf).comp (contDiff_const.add (contDiff_id.const_smul _))

private theorem dir_translate_wrap (hf : SmoothScalar f) (j : Axis) (t : ℝ) (x : Torus) (y : Vec) :
    dir (axis j) (fun z => f (x + wrap (t • z))) y =
      t * partialX j f (x + wrap (t • y)) := by
  have he (z : Vec) : f (x + wrap (t • z)) = (f ∘ wrap) (rep x + t • z) := by
    rw [Function.comp_apply,wrap_add,wrap_rep]
  rw [funext he,dir_shift (smooth_wrap hf),dir_wrap hf,wrap_add,wrap_rep]

private theorem dir_integrable (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    {g : Vec → ℝ} (hg : Continuous g) (v : Vec) :
    Integrable (fun z => dir v K z * g z) := by
  have hc : HasCompactSupport (dir v K) := HasCompactSupport.of_support_subset_isCompact
    hs.isCompact ((subset_tsupport _).trans (tsupport_dir _ _))
  exact ((contDiff_dir _ hK).continuous.mul hg).integrable_of_hasCompactSupport
    (hc.mul_right (f' := g))

private theorem integrate_dir (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (v : Vec) :
    (∫ y, K y * dir v g y) = -(∫ y, dir v K y * g y) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact dir_integrable hK hs hg.continuous v
  · exact (hK.continuous.mul (contDiff_dir v hg).continuous).integrable_of_hasCompactSupport
      (hs.mul_right (f' := dir v g))
  · exact (hK.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hs.mul_right (f' := g))
  · exact fun _ _ => hK.differentiable (by simp) _
  · exact fun _ _ => hg.differentiable (by simp) _

private theorem mean_partial (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    (hf : SmoothScalar f) (j : Axis) (t : ℝ) (x : Torus) :
    t * mean K t (partialX j f) x = -mean (dir (axis j) K) t f x := by
  have he := integrate_dir hK hs (smooth_translate_wrap hf t x) (axis j)
  simp_rw [dir_translate_wrap hf,mul_left_comm _ t,integral_const_mul] at he
  exact he

private theorem dir_compact (hs : HasCompactSupport K) (v : Vec) : HasCompactSupport (dir v K) :=
  HasCompactSupport.of_support_subset_isCompact hs.isCompact
    ((subset_tsupport _).trans (tsupport_dir _ _))

private theorem mean_partial_slice (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    (hu : SmoothSlice u) (j : Axis) (t : ℝ) (x : Torus) :
    t • mean K t (partialSlice j u) x = -mean (dir (axis j) K) t u x := by
  ext i
  rw [PiLp.smul_apply,PiLp.neg_apply,
    mean_apply hK.continuous hs (smooth_partialSlice hu j),
    mean_apply (contDiff_dir _ hK).continuous (dir_compact hs _) hu]
  exact mean_partial hK hs (hu i) j t x

private theorem mean_partial_weight (hf : SmoothScalar f) (j : Axis) (t : ℝ) (x : Torus) :
    t * mean potential t (partialX j f) x =
      mean (fun y => weight y * y j) t f x := by
  rw [mean_partial potential_smooth potential_compact hf,mean,mean,← integral_neg]
  simp only [dir_potential,inner_axis,smul_eq_mul,neg_mul,neg_neg]

private theorem mean_laplacian (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    t * mean potential t (laplacianX f) x =
      ∑ j, mean (fun y => weight y * y j) t (partialX j f) x := by
  have h (j : Axis) := mean_integrable potential_smooth.continuous potential_compact
    ((hf.partialX j).partialX j).continuous t x
  simp_rw [← fun j => mean_partial_weight (hf.partialX j) j t x,← Finset.mul_sum]
  simp only [mean,laplacianX,Finset.smul_sum]
  rw [integral_finsetSum _ (fun j _ => h j)]
end CriticalNS.HarmonicMean

end Shard_HarmonicMean

section Shard_GreenHessian

/-!
Physical Hessian of a periodic velocity. The central term uses only the second-order mass from translations, with constants independent of the mollification width;
the constant-mode error is integrated after taking the pointwise Frobenius norm of the full third-order tensor.
-/

namespace CriticalNS.Hill
open MeasureTheory Chart Bogovskii CriticalNS.Fourier
open scoped Real ContDiff

variable {a r D : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

/-! Ordered partial derivatives, with the outermost index acting last. -/
@[expose] def velocityHessian (D : ℝ) (u : Slice) (x : Torus) : TensorGradientSpace :=
  D⁻¹^2 • WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun i => partialsSlice [j,i] u x))

private theorem velocityHessian_apply (D : ℝ) (u : Slice) (x : Torus) (j i : Axis) :
    velocityHessian D u x j i = D⁻¹^2 • partialSlice j (partialSlice i u) x := rfl

private theorem norm_velocityHessian {D : ℝ} (u : Slice) (x : Torus) :
    ‖velocityHessian D u x‖ = D⁻¹^2 * ‖velocityHessian 1 u x‖ := by
  rw [velocityHessian, velocityHessian, inv_one, one_pow, one_smul, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]

@[expose] def centerSecond (a : ℝ) (K : Kernel) (ξ : Vec) (j i : Axis) (x : Vec) : Vec :=
  (a^2)⁻¹ • dirs [axis j, axis i] (average K (V ξ)) (a⁻¹ • x)

private theorem integral_scaled_cube_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec → E} (ha : 0 < a) (hf : Integrable f) (k : ℕ) :
    (∫ x in cube, ‖(a^k)⁻¹ • f (a⁻¹ • x)‖) ≤
      (a^k)⁻¹ * a^3 * (∫ x, ‖f x‖) := by
  simp only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (a^k)⁻¹)]
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi := (hf.comp_smul (inv_ne_zero ha.ne')).norm
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans_eq ?_
  exact integral_scaled ha (fun x => ‖f x‖)

@[expose] def hessianConstant : ℝ := hessian_mass.choose

theorem hessianConstant_pos : 0 < hessianConstant := hessian_mass.choose_spec.1

theorem centerSecond_integrable (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (j i : Axis) :
    Integrable (centerSecond a K ξ j i) := by
  have hi := (hessian_mass.choose_spec.2 hξ K i j).1
  exact (hi.comp_smul (inv_ne_zero ha.ne')).smul ((a^2)⁻¹)

theorem centerSecond_mass (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (j i : Axis) :
    (∫ x in cube, ‖centerSecond a K ξ j i x‖) ≤ a * hessianConstant := by
  have hi := hessian_mass.choose_spec.2 hξ K i j
  refine (integral_scaled_cube_le ha hi.1 2).trans ?_
  rw [show (a^2)⁻¹ * a^3 = a by field_simp]
  exact mul_le_mul_of_nonneg_left hi.2 ha.le

private theorem GreenComparison.hessian_le (h : GreenComparison a K ξ H)
    {x : Vec} (hx : x ∈ cube) :
    ‖velocityHessian 1 (periodVelocity a K ξ) (wrap x)‖ ≤
      (∑ j, ∑ i, ‖centerSecond a K ξ j i x‖) + 3 * √3 * (H 2 * a^3) := by
  let U : TensorGradientSpace :=
    WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun i => centerSecond a K ξ j i x))
  rw [add_comm]
  refine (norm_le_norm_sub_add _ U).trans (add_le_add ?_ ?_)
  · rw [show 3 * √3 * (H 2 * a^3) = √3 * (√3 * (√3 * (H 2 * a^3))) by
      rw [← mul_assoc √3 √3, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring]
    refine norm_columns_le _ fun j => norm_columns_le _ fun i => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, velocityHessian_apply, inv_one, one_pow, one_smul]
    exact h.vector [j,i] hx
  · exact (norm_three_le_sum U).trans (Finset.sum_le_sum fun j _ => norm_three_le_sum (U j))

private theorem GreenComparison.hessian_mass_unit (h : GreenComparison a K ξ H)
    (ha : 0 < a) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖velocityHessian 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      9 * (a * hessianConstant) + 3 * √3 * (H 2 * a^3) := by
  have hi (j i : Axis) : IntegrableOn (fun x => ‖centerSecond a K ξ j i x‖) cube :=
    (centerSecond_integrable ha hξ K j i).norm.integrableOn
  have hj (j : Axis) : IntegrableOn (fun x => ∑ i, ‖centerSecond a K ξ j i x‖) cube :=
    integrable_finsetSum _ (fun i _ => hi j i)
  have hs : IntegrableOn (fun x => ∑ j, ∑ i, ‖centerSecond a K ξ j i x‖) cube :=
    integrable_finsetSum _ (fun j _ => hj j)
  have hc : IntegrableOn (fun _ : Vec => 3 * √3 * (H 2 * a^3)) cube :=
    integrableOn_const (by rw [cube_volume]; simp)
  rw [integral_wrap]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hs.add hc) ((ae_restrict_mem cube_measurable).mono fun _ hx => h.hessian_le hx)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hs hc, setIntegral_const, measureReal_def, cube_volume, ENNReal.toReal_one,
    one_smul, integral_finsetSum _ (fun j _ => hj j)]
  simp_rw [integral_finsetSum _ (fun i _ => hi _ i)]
  refine add_le_add ?_ le_rfl
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    centerSecond_mass ha hξ K j i).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

private theorem GreenComparison.hessian_mass_physical (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖velocityHessian D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      9 * hessianConstant * r + 3 * √3 * H 2 * (r^3 / D^2) := by
  simp_rw [norm_velocityHessian (D := D)]
  rw [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, integral_const_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.hessian_mass_unit (div_pos hr hD) hξ)
    (by positivity)).trans_eq ?_
  field_simp

private theorem GreenComparison.gradw_sharp (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) +
      r * (∫ x, ‖velocityHessian D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      (4*π/3 * gradientTailCost H * (1/(r/D+1))^3 +
        9 * hessianConstant + 3 * √3 * H 2 * (r/D)^2) * r^2 := by
  refine (add_le_add (h.gradient_mass hD hr hr' hK hξ)
    (mul_le_mul_of_nonneg_left (h.hessian_mass_physical hD hr hξ) hr.le)).trans_eq ?_
  ring

@[expose] def gradientMassCost (H : ℕ → ℝ) :=
  4*π/3 * gradientTailCost H + 9 * hessianConstant + 3 * √3 * H 2 * (1/100)^2

theorem GreenComparison.gradw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) +
      r * (∫ x, ‖velocityHessian D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      gradientMassCost H * r^2 := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have h₂ := h.nonneg ha 2
  have hg := h.gradient_cost_nonneg ha
  refine (h.gradw_sharp hD hr hr' hK hξ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  unfold gradientMassCost
  refine add_le_add (add_le_add (mul_le_of_le_one_right (by positivity) ?_) le_rfl)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ha' 2) (by positivity))
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))

end CriticalNS.Hill

end Shard_GreenHessian

section Shard_HarmonicScale

/-! Derive both the harmonic mean identity and the local nonharmonic remainder from derivatives of rescaled averages. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → ℝ} {u : Slice} {K : Vec → ℝ} {t : ℝ}

theorem scale_deriv_compact [CompleteSpace E] {A : ℝ → Vec → E} {B : Vec → E}
    (hA : ContDiff ℝ ∞ A.uncurry) (hs : ∀ s y, 1 < ‖y‖ → A s y = 0)
    (hB : ∀ y, HasDerivAt (fun s => A s y) (B y) t) :
    HasDerivAt (fun s => ∫ y, A s y) (∫ y, B y) t := by
  let C := closedBall (0:Vec) 1
  have hC : IsCompact C := isCompact_closedBall _ _
  have h₁ (s : ℝ) : (∫ y in C, A s y) = ∫ y, A s y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact hs _ _ (by simpa only [C,mem_closedBall,dist_zero_right,not_le] using hy)
  have h₂ : (∫ y in C, B y) = ∫ y, B y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have he : 1 < ‖y‖ := by simpa only [C,mem_closedBall,dist_zero_right,not_le] using hy
    have h := hB y
    simp_rw [fun s => hs s y he] at h
    exact h.unique (hasDerivAt_const _ _)
  have hd := hasFDerivAt_integral_of_contDiffOn (x₀ := t) (μ := volume) (f := A)
    Filter.univ_mem hC hC.measure_lt_top.ne Subset.rfl (hA.of_le (by simp)).contDiffOn
  have hc : Continuous (fun p : Vec => fderiv ℝ (fun s => A s p) t) :=
    continuous_partial_fderiv hA t
  rw [← funext h₁,← h₂]
  refine hd.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact hC)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hy : DifferentiableAt ℝ (fun s => A s y) t :=
    ((hA.comp (f := fun s : ℝ => (s,y)) (by fun_prop)).differentiable (by simp)) _
  exact hy.hasFDerivAt.hasDerivAt.unique (hB y)

private theorem smooth_scale_weight (hf : SmoothScalar f) (hK : ContDiff ℝ ∞ K) (x : Torus) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec => K p.2 * f (x + wrap (p.1 • p.2))) := by
  have he (p : ℝ × Vec) : f (x + wrap (p.1 • p.2)) =
      (f ∘ wrap) (rep x + p.1 • p.2) := by
    rw [Function.comp_apply,wrap_add,wrap_rep]
  simp_rw [he]
  exact (hK.comp contDiff_snd).mul ((smooth_wrap hf).comp
    (f := fun p : ℝ × Vec => rep x + p.1 • p.2) (by fun_prop))

private theorem hasDerivAt_scale_point (hf : SmoothScalar f) (x : Torus) (y : Vec) (t : ℝ) :
    HasDerivAt (fun s => f (x + wrap (s • y)))
      (∑ j, y j * partialX j f (x + wrap (t • y))) t := by
  have he (s : ℝ) : f (x + wrap (s • y)) = (f ∘ wrap) (rep x + s • y) := by
    rw [Function.comp_apply,wrap_add,wrap_rep]
  rw [funext he]
  have h : HasDerivAt (fun s => rep x + s • y) y t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add (rep x)
  let T := fderiv ℝ (f ∘ wrap) (rep x + t • y)
  refine (((smooth_wrap hf).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  have hc := congrArg T (axis_decomposition y)
  rw [map_sum] at hc
  change T y = _
  rw [← hc]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul]
  change y j * dir (axis j) (f ∘ wrap) _ = _
  rw [dir_wrap hf,wrap_add,wrap_rep]

private theorem mean_deriv (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    HasDerivAt (fun s => mean weight s f x) (t * mean potential t (laplacianX f) x) t := by
  rw [mean_laplacian hf]
  have hj (j : Axis) : Integrable (fun y => (weight y * y j) • partialX j f
      (x + wrap (t • y))) :=
    mean_integrable (weight_smooth.continuous.mul (EuclideanSpace.proj j).continuous)
      (weight_compact.mul_right (f' := fun y => y j)) (hf.partialX j).continuous t x
  rw [show (∑ j, mean (fun y => weight y * y j) t (partialX j f) x) =
      ∫ y, ∑ j, (weight y * y j) • partialX j f (x + wrap (t • y)) from
    (integral_finsetSum _ (fun j _ => hj j)).symm]
  refine scale_deriv_compact (A := fun s y => weight y * f (x + wrap (s • y)))
    (smooth_scale_weight hf weight_smooth x) (fun _ y hy => ?_) (fun y => ?_)
  · rw [zero_outside weight_tsupport.subset hy,zero_mul]
  refine ((hasDerivAt_scale_point hf x y t).const_mul (weight y)).congr_deriv ?_
  simp only [Finset.mul_sum,smul_eq_mul,mul_assoc]

private theorem mean_deriv_slice (hu : SmoothSlice u) (t : ℝ) (x : Torus) :
    HasDerivAt (fun s => mean weight s u x) (t • mean potential t (laplacianSlice u) x) t := by
  apply hasDerivAt_vec
  intro i
  simp only [PiLp.smul_apply,mean_apply weight_smooth.continuous weight_compact hu,
    mean_apply potential_smooth.continuous potential_compact (smooth_laplacianSlice hu),
    laplacianSlice_apply]
  exact mean_deriv (hu i) t x

private theorem smooth_mean (hf : SmoothScalar f) (hK : ContDiff ℝ ∞ K)
    (hs : HasCompactSupport K) (x : Torus) : ContDiff ℝ ∞ (fun t => mean K t f x) := by
  have he (t : ℝ) : mean K t f x = ∫ y in tsupport K, K y * f (x + wrap (t • y)) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun y => K y * f (x + wrap (t • y)))
      (fun y hy => ?_)
    rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  rw [funext he]
  exact ContDiff.parametric_integral (μ := volume) (f := fun t y => K y * f (x + wrap (t • y)))
    hs.isCompact Subset.rfl hs.isCompact.measure_lt_top.ne (smooth_scale_weight hf hK x)

private theorem smooth_mean_slice (hu : SmoothSlice u) (hK : ContDiff ℝ ∞ K)
    (hs : HasCompactSupport K) (x : Torus) : ContDiff ℝ ∞ (fun t => mean K t u x) := by
  refine (contDiff_piLp 2).mpr (fun i => ?_)
  simp only [mean_apply hK.continuous hs hu]
  exact smooth_mean (hu i) hK hs x

private theorem mean_sub (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    mean weight t f x - f x = ∫ a in (0:ℝ)..t, a * mean potential a (laplacianX f) x := by
  have hc := (smooth_mean (smooth_laplacianX hf) potential_smooth potential_compact x).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => mean_deriv hf a x)
    ((continuous_id'.mul hc).intervalIntegrable _ _),mean_zero]

private theorem mean_sub_slice (hu : SmoothSlice u) (t : ℝ) (x : Torus) :
    mean weight t u x - u x = ∫ a in (0:ℝ)..t, a • mean potential a (laplacianSlice u) x := by
  have hc := (smooth_mean_slice (smooth_laplacianSlice hu) potential_smooth potential_compact x).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => mean_deriv_slice hu a x)
    ((continuous_id'.smul hc).intervalIntegrable _ _),mean_zero]

private theorem flatDist_scale (x : Torus) (y : Vec) {a : ℝ} (ha : 0 ≤ a) :
    flatDist (x + wrap (a • y)) x ≤ a * ‖y‖ := by
  rw [← flatDist_sub _ _ x,add_sub_cancel_left,sub_self]
  have h := Rotations.flatDist_wrap_le (a • y) 0
  rwa [wrap_zero,dist_zero_right,norm_smul,Real.norm_of_nonneg ha] at h

private theorem mean_potential_zero {x : Torus} {g : Torus → E} (ht : 0 < t)
    (hz : ∀ z, flatDist z x < t → g z = 0) {a : ℝ} (ha : a ∈ Icc 0 t) :
    mean potential a g x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  change potential y • g (x + wrap (a • y)) = 0
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · have hx := (flatDist_scale x y ha.1).trans
      (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _))
    rw [hz _ (hx.trans_lt (mul_lt_of_lt_one_right ht hy)),smul_zero]
  rw [potential_zero hy,zero_smul]

private theorem harmonic_mean (hf : SmoothScalar f) {x : Torus} (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) : mean weight t f x = f x := by
  rw [← sub_eq_zero,mean_sub hf]
  have he : (∫ a in (0:ℝ)..t, a * mean potential a (laplacianX f) x) =
      ∫ _ in (0:ℝ)..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.le]
    intro a ha
    dsimp only
    rw [mean_potential_zero ht h ha,mul_zero]
  rw [he]
  simp

private theorem harmonic_mean_slice (hu : SmoothSlice u) {x : Torus} (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) : mean weight t u x = u x := by
  ext i
  rw [mean_apply weight_smooth.continuous weight_compact hu]
  exact harmonic_mean (hu i) ht fun z hz => by
    rw [← laplacianSlice_apply,h z hz,PiLp.zero_apply]
end CriticalNS.HarmonicMean

end Shard_HarmonicScale

section Shard_HarmonicDirection

/-! Arbitrary directional derivatives of a function harmonic on a ball transfer directly onto the fixed smooth kernel. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → ℝ} {u : Slice} {K : Vec → ℝ} {t : ℝ} {x : Torus}

theorem laplacian_partial (hf : SmoothScalar f) (i : Axis) :
    laplacianX (partialX i f) = partialX i (laplacianX f) := by
  unfold laplacianX
  rw [partialX_sum Finset.univ (g := fun j => partialX j (partialX j f))
    (fun j _=> (hf.partialX j).partialX j)]
  funext z
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialX_comm (hf.partialX j) i j,partialX_comm hf i j]

private theorem laplacian_partial_slice (hu : SmoothSlice u) (i : Axis) :
    laplacianSlice (partialSlice i u) = partialSlice i (laplacianSlice u) := by
  ext z j
  simp only [laplacianSlice_apply,partialSlice_apply,laplacian_partial (hu j)]

private theorem partial_vanish (h : ∀ z, flatDist z x < t → f z = 0) (i : Axis)
    {z : Torus} (hz : flatDist z x < t) : partialX i f z = 0 := by
  have hs : tsupport f ⊆ {y | t ≤ flatDist y x} := closure_minimal
    (fun y hy => le_of_not_gt fun he => hy (h y he))
    (isClosed_le continuous_const (continuous_flatDist x))
  exact partialX_of_notMem_tsupport (fun hm => hz.not_ge (hs hm)) i

private theorem partial_slice_vanish (h : ∀ z, flatDist z x < t → u z = 0) (i : Axis)
    {z : Torus} (hz : flatDist z x < t) : partialSlice i u z = 0 := by
  ext j
  rw [partialSlice_apply, PiLp.zero_apply]
  exact partial_vanish (fun z hz => by rw [h z hz,PiLp.zero_apply]) i hz

private theorem harmonic_partial (hf : SmoothScalar f) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) (i : Axis) :
    t * partialX i f x = -mean (dir (axis i) weight) t f x := by
  have hh : ∀ z, flatDist z x < t → laplacianX (partialX i f) z = 0 := by
    rw [laplacian_partial hf]
    exact fun _ hz => partial_vanish h i hz
  rw [← mean_partial weight_smooth weight_compact hf,harmonic_mean (hf.partialX i) ht hh]

private theorem harmonic_partial_slice (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) (i : Axis) :
    t • partialSlice i u x = -mean (dir (axis i) weight) t u x := by
  have hh : ∀ z, flatDist z x < t → laplacianSlice (partialSlice i u) z = 0 := by
    rw [laplacian_partial_slice hu]
    exact fun _ hz => partial_slice_vanish h i hz
  rw [← mean_partial_slice weight_smooth weight_compact hu,
    harmonic_mean_slice (smooth_partialSlice hu i) ht hh]

private theorem dir_axis_sum (K : Vec → ℝ) (v y : Vec) :
    dir v K y = ∑ j, v j * dir (axis j) K y := by
  have h := congrArg (fderiv ℝ K y) (axis_decomposition v)
  rw [map_sum] at h
  simpa only [dir,map_smul,smul_eq_mul] using h.symm

private theorem mean_dir_axis_sum [CompleteSpace E] (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    {g : Torus → E} (hg : Continuous g) (v : Vec) (t : ℝ) (x : Torus) :
    mean (dir v K) t g x = ∑ j, v j • mean (dir (axis j) K) t g x := by
  simp only [mean,dir_axis_sum K v,Finset.sum_smul,mul_smul]
  rw [integral_finsetSum _ (fun j _ => show Integrable (fun y => v j • dir (axis j) K y • g (x + wrap (t • y))) from
    (mean_integrable (contDiff_dir (axis j) hK).continuous
    (dir_compact hs _) hg t x).smul (v j))]
  simp only [integral_smul]

private theorem harmonic_direction (hf : SmoothScalar f) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) (v : Vec) :
    t * fderiv ℝ (f ∘ wrap) (rep x) v = -mean (dir v weight) t f x := by
  have hv := congrArg (fderiv ℝ (f ∘ wrap) (rep x)) (axis_decomposition v)
  rw [map_sum] at hv
  rw [mean_dir_axis_sum weight_smooth weight_compact hf.continuous,← hv,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,← mul_neg,← harmonic_partial hf ht h]
  change v j * (t * dir (axis j) (f ∘ wrap) (rep x)) = _
  rw [dir_wrap hf,wrap_rep]

private theorem harmonic_direction_slice (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) (v : Vec) :
    t • fderiv ℝ (u ∘ wrap) (rep x) v = -mean (dir v weight) t u x := by
  have hv := congrArg (fderiv ℝ (u ∘ wrap) (rep x)) (axis_decomposition v)
  rw [map_sum] at hv
  rw [mean_dir_axis_sum weight_smooth weight_compact hu.continuous,← hv,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_comm t,← smul_neg,← harmonic_partial_slice hu ht h,
    fderiv_wrap_axis hu,wrap_rep]
end CriticalNS.HarmonicMean

end Shard_HarmonicDirection

section Shard_HarmonicJets

/-! Transfer all coordinate derivatives onto the fixed kernel by integrating by parts in reverse order, using only the integral of the k-th derivative of the fixed kernel. -/

namespace CriticalNS.HarmonicMean

open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier Filter
open scoped RealInnerProductSpace ContDiff Topology


variable {f : Torus → ℝ} {K : Vec → ℝ} {x : Torus} {t M : ℝ}

private theorem laplacian_partials_vanish (hf : SmoothScalar f)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) (js : List Axis) :
    ∀ z, flatDist z x < t → laplacianX (partials js f) z = 0 := by
  induction js with
  | nil => exact h
  | cons j js ih =>
    rw [partials_cons,laplacian_partial (hf.partials js)]
    exact fun z hz => partial_vanish ih j hz

private theorem dirs_last (K : Vec → ℝ) (l : List Vec) (v : Vec) :
    dirs (l ++ [v]) K = dirs l (dir v K) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.cons_append,dirs_cons,ih,dirs_cons]

private theorem mean_partials (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    (hf : SmoothScalar f) (js : List Axis) (t : ℝ) (x : Torus) :
    (-t)^js.length * mean K t (partials js f) x =
      mean (dirs (js.reverse.map axis) K) t f x := by
  induction js generalizing K with
  | nil => simp [dirs_nil]
  | cons j js ih =>
    rw [List.length_cons,pow_succ,mul_assoc,partials_cons,neg_mul,
      mean_partial hK hs (hf.partials js),neg_neg,
      List.reverse_cons,List.map_append,List.map_singleton,dirs_last]
    exact ih (contDiff_dir _ hK) (dir_compact hs _)

@[expose] def jetMass (k : ℕ) := mass (iteratedFDeriv ℝ k weight)

theorem jetMass_nonneg (k : ℕ) : 0 ≤ jetMass k := integral_nonneg fun _ => norm_nonneg _

private theorem mean_dirs_bound {l : List Vec} (hu : ∀ v ∈ l, ‖v‖ ≤ 1) (ht : 0 < t)
    (hb : ∀ z, flatDist z x ≤ t → ‖f z‖ ≤ M) :
    ‖mean (dirs l weight) t f x‖ ≤ jetMass l.length * M := by
  have hc : 0 ≤ M :=
    (norm_nonneg _).trans (hb x (by rw [flatDist_self]; exact ht.le))
  have hi : Integrable (iteratedFDeriv ℝ l.length weight) :=
    integrable_supported (weight_smooth.continuous_iteratedFDeriv (by simp)) ((tsupport_iteratedFDeriv_subset _).trans weight_tsupport.subset)
  rw [mean,jetMass,mass,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · exact mul_le_mul (norm_dirs_unit weight_smooth hu y)
      (hb _ ((flatDist_scale x y ht.le).trans (mul_le_of_le_one_right ht.le hy)))
      (norm_nonneg _) (norm_nonneg _)
  · rw [zero_outside ((tsupport_dirs _ _).trans weight_tsupport.subset) hy,norm_zero,zero_mul]
    exact mul_nonneg (norm_nonneg _) hc

private theorem harmonic_jets (hf : SmoothScalar f) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0)
    (hb : ∀ z, flatDist z x ≤ t → ‖f z‖ ≤ M) (js : List Axis) :
    t^js.length * ‖partials js f x‖ ≤ jetMass js.length * M := by
  have he := mean_partials weight_smooth weight_compact hf js t x
  rw [harmonic_mean (hf.partials js) ht (laplacian_partials_vanish hf h js)] at he
  have hu (v) (hv : v ∈ js.reverse.map axis) := axes_norm_le v (map_axes_mem _ v hv)
  have h' := mean_dirs_bound hu ht hb
  rw [← he,norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg ht.le,
    List.length_map,List.length_reverse] at h'
  exact h'


end CriticalNS.HarmonicMean

end Shard_HarmonicJets

section Shard_HarmonicRemainder

/-! Local Poisson remainder: the gradient acts only on the fixed kernel, and the source need only be pointwise bounded on the open ball. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Slice} {K : Vec → ℝ} {t a M : ℝ} {x : Torus}

private theorem mean_direction_coordinate (hu : SmoothSlice u) (j : Axis) (t : ℝ) (x : Torus) :
    t • partialSlice j u x = -mean (dir (axis j) weight) t u x +
      t • ∫ a in (0:ℝ)..t, mean (dir (axis j) potential) a (laplacianSlice u) x := by
  have he := mean_sub_slice (smooth_partialSlice hu j) t x
  simp only [laplacian_partial_slice hu,mean_partial_slice potential_smooth potential_compact
    (smooth_laplacianSlice hu),intervalIntegral.integral_neg] at he
  rw [← mean_partial_slice weight_smooth weight_compact hu,← smul_add]
  exact congrArg (t • ·) (by rw [sub_eq_iff_eq_add.mp he]; abel)

private theorem mean_direction (hu : SmoothSlice u) (v : Vec) (t : ℝ) (x : Torus) :
    t • fderiv ℝ (u ∘ wrap) (rep x) v = -mean (dir v weight) t u x +
      t • ∫ a in (0:ℝ)..t, mean (dir v potential) a (laplacianSlice u) x := by
  have hv := congrArg (fderiv ℝ (u ∘ wrap) (rep x)) (axis_decomposition v)
  rw [map_sum] at hv
  have hi (j : Axis) : Continuous (fun a => v j •
      mean (dir (axis j) potential) a (laplacianSlice u) x) :=
    (continuous_const (y := v j)).smul (smooth_mean_slice (smooth_laplacianSlice hu)
      (contDiff_dir (axis j) potential_smooth) (dir_compact potential_compact _) x).continuous
  simp only [mean_dir_axis_sum weight_smooth weight_compact hu.continuous v,
    mean_dir_axis_sum potential_smooth potential_compact (smooth_laplacianSlice hu).continuous v]
  rw [intervalIntegral.integral_finsetSum (f := fun j a =>
      v j • mean (dir (axis j) potential) a (laplacianSlice u) x)
      (fun j _ => (hi j).intervalIntegrable _ _),
    ← hv,Finset.smul_sum,← Finset.sum_neg_distrib,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_comm t,fderiv_wrap_axis hu,wrap_rep,mean_direction_coordinate hu,
    smul_add,smul_neg,intervalIntegral.integral_smul,smul_comm t]

private theorem norm_mean_local (hK : Continuous K) (hc : HasCompactSupport K)
    (hs : ∀ y, 1 ≤ ‖y‖ → K y = 0) {f : Torus → E} (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖f z‖ ≤ M) (ha : a ∈ Icc 0 t) :
    ‖mean K a f x‖ ≤ mass K * M := by
  rw [mean,mass,← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hK.integrable_of_hasCompactSupport hc).norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · have hx := (flatDist_scale x y ha.1).trans
      (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (h _ (hx.trans_lt (mul_lt_of_lt_one_right ht hy))) (norm_nonneg _)
  rw [hs y hy,norm_zero,zero_mul,zero_mul]

private theorem dir_potential_zero (v y : Vec) (hy : 1 ≤ ‖y‖) : dir v potential y = 0 := by
  have hs : y ∉ Function.support weight := by
    rw [weight_support,mem_ball_zero_iff]
    exact not_lt.mpr hy
  rw [dir_potential,Function.notMem_support.mp hs,neg_zero,zero_mul]

private theorem norm_mean_sub_slice (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M) :
    ‖mean weight t u x - u x‖ ≤ t^2/2 * (mass potential * M) := by
  rw [mean_sub_slice hu]
  have hc : Continuous (fun a : ℝ => a * (mass potential * M)) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.le
    (g := fun a => a * (mass potential * M)) (ae_of_all _ fun a ha => ?_)
    (hc.intervalIntegrable _ _)).trans_eq ?_
  · rw [norm_smul,Real.norm_of_nonneg ha.1.le]
    exact mul_le_mul_of_nonneg_left
      (norm_mean_local potential_smooth.continuous potential_compact
        (fun _ hy => potential_zero hy) ht h (Ioc_subset_Icc_self ha)) ha.1.le
  · rw [intervalIntegral.integral_mul_const,integral_id]
    ring

theorem norm_slice_le_mean (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M) :
    ‖u x‖ ≤ ‖mean weight t u x‖ + t^2/2 * (mass potential * M) := by
  have he := norm_mean_sub_slice hu ht h
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add (u x) (mean weight t u x)).trans
    ((add_le_add_left he _).trans_eq (add_comm _ _))

theorem norm_direction_le_mean (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M) (v : Vec) :
    t * ‖fderiv ℝ (u ∘ wrap) (rep x) v‖ ≤
      ‖mean (dir v weight) t u x‖ + t^2 * (mass (dir v potential) * M) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun a => mean (dir v potential) a (laplacianSlice u) x)
    (fun a ha => norm_mean_local (contDiff_dir _ potential_smooth).continuous
      (dir_compact potential_compact _) (dir_potential_zero _) ht h
      (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht.le] at ha)))
  rw [sub_zero,abs_of_nonneg ht.le] at he
  rw [← Real.norm_of_nonneg ht.le,← norm_smul,mean_direction hu,Real.norm_of_nonneg ht.le]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_smul,Real.norm_of_nonneg ht.le]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left he ht.le).trans_eq (by ring))
end CriticalNS.HarmonicMean

end Shard_HarmonicRemainder

section Shard_HarmonicProfile

/-! Annular integral representation of rescaled kernels and local averages, retaining the exact scaling before normalizing by volume. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → E} {K : Vec → ℝ} {t : ℝ}

@[expose] def profile (K : Vec → ℝ) (t : ℝ) (x z : Torus) : ℝ :=
  period (scaled t K) (z + -x)

private theorem scaled_support (ht : 0 < t) (hs : tsupport K ⊆ closedBall 0 1) :
    tsupport (scaled t K) ⊆ closedBall 0 t := by
  simpa only [mul_one] using tsupport_scaled_subset ht hs

private theorem scaled_zero (ht : 0 < t) (hs : tsupport K ⊆ closedBall 0 1)
    {y : Vec} (hy : t < ‖y‖) : K (t⁻¹ • y) = 0 := by
  change scaled t K y = 0
  exact image_eq_zero_of_notMem_tsupport (fun h =>
    hy.not_ge (by simpa only [mem_closedBall,dist_zero_right] using (scaled_support ht hs h)))

private theorem scaled_smooth (t : ℝ) (hK : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (scaled t K) :=
  hK.comp (contDiff_id.const_smul _)

private theorem profile_eq (ht : 0 < t) (ht' : t < 1/2) (hs : tsupport K ⊆ closedBall 0 1)
    (x z : Torus) : profile K t x z = K (t⁻¹ • rep (z - x)) := by
  rw [profile,period_eq_rep ht' (scaled_support ht hs),sub_eq_add_neg]
  rfl

private theorem profile_smooth (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) : SmoothScalar (profile K t x) :=
  smooth_translate (contDiff_local_period ht' (scaled_support ht hs) (scaled_smooth _ hK)) (-x)

private theorem profile_partial (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (i : Axis) :
    partialX i (profile K t x) = fun z => t⁻¹ * profile (dir (axis i) K) t x z := by
  unfold profile
  rw [partialX_translate]
  funext z
  rw [partialX_local_period ht' (scaled_support ht hs) (scaled_smooth _ hK),
    scaled_deriv (hK.differentiable (by simp)),smul_eq_mul,
    period_eq_rep ht' (scaled_support ht ((tsupport_dir _ _).trans hs))]
  rfl

private theorem integral_profile_smul (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (f : Torus → E) (x : Torus) :
    (∫ z, profile K t x z • f z ∂dx) = t^3 • mean K t f x := by
  have he := integral_scaled ht (fun y : Vec => K y • f (x + wrap (t • y)))
  have hc := integral_local_rep (g := scaled t (fun y : Vec => K y • f (x + wrap (t • y))))
    ht' (by
      intro y hy
      have hm := scaled_zero ht hs hy
      simp only [scaled,hm,zero_smul])
  let _ : Measure.IsAddLeftInvariant dx := by unfold dx; infer_instance
  rw [← integral_add_left_eq_self (fun z => profile K t x z • f z) x]
  refine Eq.trans ?_ (hc.trans he)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [profile_eq ht ht' hs,add_sub_cancel_left,scaled,smul_inv_smul₀ ht.ne',wrap_rep]

private theorem integral_profile_sq (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) :
    (∫ z, ‖profile K t x z‖^2 ∂dx) = t^3 * ∫ y, ‖K y‖^2 := by
  have he := integral_scaled ht (fun y : Vec => ‖K y‖^2)
  have hc := integral_local_rep (g := scaled t (fun y : Vec => ‖K y‖^2)) ht' (by
    intro y hy
    have hm := scaled_zero ht hs hy
    simp [scaled,hm])
  let _ : Measure.IsAddLeftInvariant dx := by unfold dx; infer_instance
  rw [← integral_add_left_eq_self (fun z => ‖profile K t x z‖^2) x,← smul_eq_mul,← he,← hc]
  simp only [profile_eq ht ht' hs,add_sub_cancel_left,scaled]

private theorem norm_integral_smul_le_sq (hg : Continuous f) {g : Torus → ℝ} (hk : Continuous g) :
    ‖∫ z, g z • f z ∂dx‖ ≤ Real.sqrt (∫ z, ‖g z‖^2 ∂dx) * Real.sqrt (∫ z, ‖f z‖^2 ∂dx) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul]
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := dx) hp
    (f := fun z => ‖g z‖) (g := fun z => ‖f z‖)
    (ae_of_all _ fun z => norm_nonneg _) (ae_of_all _ fun z => norm_nonneg _)
    (hk.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h

@[expose] def profileL2 (K : Vec → ℝ) := Real.sqrt (∫ y, ‖K y‖^2)

@[expose] def localScale (t : ℝ) (f : Torus → E) :=
  Real.sqrt (∫ z, ‖f z‖^2 ∂dx) / Real.sqrt (t^3)

theorem profileL2_nonneg (K : Vec → ℝ) : 0 ≤ profileL2 K := Real.sqrt_nonneg _

omit [NormedSpace ℝ E] in
private theorem localScale_nonneg (t : ℝ) (f : Torus → E) : 0 ≤ localScale t f :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem norm_mean_le_sq (ht : 0 < t) (ht' : t < 1/2)
    (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) (hf : Continuous f) (x : Torus) :
    ‖mean K t f x‖ ≤ profileL2 K * localScale t f := by
  have h := norm_integral_smul_le_sq hf (profile_smooth ht ht' hK hs x).continuous
  have ht3 := pow_pos ht 3
  rw [integral_profile_smul ht ht' hs,integral_profile_sq ht ht' hs,
    norm_smul,Real.norm_of_nonneg ht3.le,Real.sqrt_mul ht3.le] at h
  refine (mul_le_mul_iff_right₀ ht3).mp (h.trans_eq ?_)
  unfold profileL2 localScale
  have hs0 := Real.sqrt_pos.mpr ht3
  field_simp
  rw [Real.sq_sqrt ht3.le]
end CriticalNS.HarmonicMean

end Shard_HarmonicProfile

section Shard_HarmonicPatch

/-! Embed a Euclidean locally harmonic field into a fixed small ball on the unit torus; after translation, take Euclidean derivatives directly inside the ball so the coordinate cutoff never meets the evaluation point. -/

namespace CriticalNS.HarmonicMean

open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier Filter
open scoped RealInnerProductSpace ContDiff Topology


open Radial
variable {f : Vec → ℝ} {x y : Vec} {t M : ℝ}

@[expose] def cutPatch (f : Vec → ℝ) (x : Vec) (y : Vec) := shell (1/3) (1/12) y * f (x+y)
@[expose] def patch (f : Vec → ℝ) (x : Vec) := period (cutPatch f x)

private theorem cutPatch_support (f : Vec → ℝ) (x : Vec) :
    tsupport (cutPatch f x) ⊆ closedBall 0 (1/3+1/12:ℝ) :=
  (tsupport_mul_subset_left (f := shell (1/3) (1/12)) (g := fun y => f (x+y))).trans
    (shell_support (by norm_num))

private theorem patch_smooth (hf : ContDiff ℝ ∞ f) (x : Vec) : SmoothScalar (patch f x) :=
  contDiff_local_period (by norm_num : (1/3+1/12:ℝ) < 1/2) (cutPatch_support _ _)
    ((shell_smooth (by norm_num) (by norm_num)).mul
      (hf.comp (contDiff_const.add contDiff_id)))

private theorem patch_eq (f : Vec → ℝ) (x : Vec) (hy : ‖y‖ < 1/3) :
    patch f x (wrap y) = f (x+y) := by
  rw [patch,period_eq_rep (by norm_num : (1/3+1/12:ℝ) < 1/2) (cutPatch_support _ _),
    rep_wrap (cube_of_norm_lt (by linarith)),cutPatch,shell_one (by norm_num) hy.le,one_mul]

private theorem patch_partials (hf : ContDiff ℝ ∞ f) (x : Vec) (js : List Axis) (hy : ‖y‖ < 1/3) :
    partials js (patch f x) (wrap y) = dirs (js.map axis) f (x+y) := by
  induction js generalizing y with
  | nil => exact patch_eq f x hy
  | cons i js ih =>
    have h : partials js (patch f x) ∘ wrap =ᶠ[𝓝 y]
        fun z => dirs (js.map axis) f (x + (1:ℝ) • z) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy)] with z hz
      rw [one_smul]
      exact ih hz
    rw [partials_cons,← dir_wrap ((patch_smooth hf x).partials js),dir,h.fderiv_eq,
      ← dir,dir_shift (contDiff_dirs hf _),one_smul,one_mul,List.map_cons,dirs_cons]

@[expose] def euclideanLaplace (f : Vec → ℝ) (x : Vec) :=
  ∑ i, dir (axis i) (dir (axis i) f) x

private theorem patch_laplacian (hf : ContDiff ℝ ∞ f) (x : Vec) {z : Torus}
    (hz : flatDist z 0 < 1/3) :
    laplacianX (patch f x) z = euclideanLaplace f (x + rep z) := by
  have hy : ‖rep z‖ < 1/3 := by rwa [rep_norm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [wrap_rep,partials_cons,partials_nil,List.map_cons,List.map_nil,
    dirs_cons,dirs_nil] using patch_partials hf x [i,i] hy

theorem euclidean_jets (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (ht' : t < 1/3)
    (h : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0)
    (hb : ∀ y : Vec, ‖y‖ ≤ t → ‖f (x+y)‖ ≤ M) (js : List Axis) :
    t^js.length * ‖dirs (js.map axis) f x‖ ≤ jetMass js.length * M := by
  have hh (z : Torus) (hz : flatDist z 0 < t) : laplacianX (patch f x) z = 0 := by
    rw [patch_laplacian hf x (hz.trans ht')]
    exact h _ (by rwa [rep_norm])
  have hu (z : Torus) (hz : flatDist z 0 ≤ t) : ‖patch f x z‖ ≤ M := by
    have hi : ‖rep z‖ ≤ t := by rwa [rep_norm]
    have he := patch_eq f x (hi.trans_lt ht')
    rw [wrap_rep] at he
    rw [he]
    exact hb _ hi
  have he := patch_partials hf x js (show ‖(0:Vec)‖ < 1/3 by norm_num)
  rw [wrap_zero,add_zero] at he
  rw [← he]
  exact harmonic_jets (patch_smooth hf x) ht hh hu js


private theorem euclidean_mean (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (ht' : t < 1/3)
    (h : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0) :
    (∫ y, weight y * f (x + t • y)) = f x := by
  have hh (z : Torus) (hz : flatDist z 0 < t) : laplacianX (patch f x) z = 0 := by
    rw [patch_laplacian hf x (hz.trans ht')]
    exact h _ (by rwa [rep_norm])
  have he := harmonic_mean (patch_smooth hf x) ht hh
  have hx := patch_eq f x (show ‖(0:Vec)‖ < 1/3 by norm_num)
  rw [wrap_zero,add_zero] at hx
  refine Eq.trans ?_ (he.trans hx)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [zero_add,smul_eq_mul]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · have hty : ‖t • y‖ < 1/3 := by
      rw [norm_smul,Real.norm_of_nonneg ht.le]
      exact (mul_le_of_le_one_right ht.le hy).trans_lt ht'
    rw [patch_eq f x hty]
  rw [zero_outside weight_tsupport.subset hy,zero_mul,zero_mul]


private theorem dir_symm_of_gradient {F : Axis → Vec → ℝ} {G : Vec → ℝ} {c : Axis → ℝ}
    (hG : ContDiff ℝ ∞ G)
    (h : ∀ i, F i =ᶠ[𝓝 x] fun y => dir (axis i) G y - c i) (i j : Axis) :
    dir (axis j) (F i) =ᶠ[𝓝 x] dir (axis i) (F j) := by
  filter_upwards [(h i).eventuallyEq_nhds,(h j).eventuallyEq_nhds] with y hi hj
  change fderiv ℝ (F i) y (axis j) = fderiv ℝ (F j) y (axis i)
  rw [hi.fderiv_eq,hj.fderiv_eq,fderiv_sub_const,fderiv_sub_const]
  exact congrFun (dir_comm hG (axis j) (axis i)) y

private theorem harmonic_of_symm_div {F : Axis → Vec → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (hs : ∀ i j, dir (axis j) (F i) =ᶠ[𝓝 x] dir (axis i) (F j))
    (hd : ∀ y, ∑ j, dir (axis j) (F j) y = 0) (i : Axis) :
    euclideanLaplace (F i) x = 0 := by
  have hz : ∑ j, dir (axis j) (F j) = 0 := by
    funext y
    rw [Finset.sum_apply]
    exact hd y
  have h : dir (axis i) (∑ j, dir (axis j) (F j)) x = 0 := by
    rw [hz]
    simp [dir]
  have h' : ∑ j, dir (axis i) (dir (axis j) (F j)) x = 0 := by
    simpa only [dir,fderiv_sum (fun j _ =>
      (contDiff_dir (axis j) (hf j)).differentiable (by simp) x),
      sum_apply] using h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h'
  rw [dir_comm (hf j)]
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (axis j)) (hs i j).fderiv_eq


end CriticalNS.HarmonicMean

end Shard_HarmonicPatch

section Shard_HarmonicOuter

/-! Deduce velocity and physical gradient bounds on the outer ball from local harmonicity. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier Radial
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {t D R ρ : ℝ} {x : Torus}

@[expose] def gradL2 (K : Vec → ℝ) := √(∑ j, profileL2 (dir (axis j) K)^2)

theorem gradL2_nonneg (K : Vec → ℝ) : 0 ≤ gradL2 K := Real.sqrt_nonneg _

private theorem harmonic_norm (hu : SmoothSlice u) (ht : 0 < t) (ht' : t < 1/2)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) :
    ‖u x‖ ≤ profileL2 weight * localScale t u := by
  rw [← harmonic_mean_slice hu ht h]
  exact norm_mean_le_sq ht ht' weight_smooth weight_tsupport.subset hu.continuous x

private theorem harmonic_norm_direction (hu : SmoothSlice u) (ht : 0 < t) (ht' : t < 1/2)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) (v : Vec) :
    t * ‖fderiv ℝ (u ∘ wrap) (rep x) v‖ ≤ profileL2 (dir v weight) * localScale t u := by
  rw [← Real.norm_of_nonneg ht.le,← norm_smul,harmonic_direction_slice hu ht h,norm_neg,
    Real.norm_of_nonneg ht.le]
  exact norm_mean_le_sq ht ht' (contDiff_dir v weight_smooth)
    ((tsupport_dir _ _).trans weight_tsupport.subset) hu.continuous x

theorem gradient_of_coordinate (hD : 0 < D) (ht : 0 < t) (C : Axis → ℝ)
    (h : ∀ i, t * ‖partialSlice i u x‖ ≤ C i) :
    D * t * ‖spatialGradient D u x‖ ≤ √(∑ i, (C i)^2) := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [mul_pow,spatialGradient_norm_sq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← mul_assoc,mul_pow, mul_right_comm (D^2), ← mul_pow, mul_inv_cancel₀ hD.ne',one_pow,one_mul,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h i) _

private theorem harmonic_gradient (hD : 0 < D) (hu : SmoothSlice u) (ht : 0 < t) (ht' : t < 1/2)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) :
    D * t * ‖spatialGradient D u x‖ ≤ gradL2 weight * localScale t u := by
  refine (gradient_of_coordinate hD ht (fun i => profileL2 (dir (axis i) weight) * localScale t u)
    (fun i => by
      have hi := harmonic_norm_direction hu ht ht' h (axis i)
      rwa [fderiv_wrap_axis hu,wrap_rep] at hi)).trans_eq ?_
  simp only [mul_pow,← Finset.sum_mul,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq
    (localScale_nonneg _ _),gradL2]

private theorem localScale_physical (hD : 0 < D) (hρ : 0 < ρ) (u : Slice) :
    localScale (ρ/D) u = √(D^3 * ∫ z, ‖u z‖^2 ∂dx) / √(ρ^3) := by
  rw [localScale,div_pow,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
  field_simp

private theorem harmonic_scaled (hD : 0 < D) (hR : 0 < R) (hρ : 0 < ρ) (hρ' : ρ/D < 1/2)
    (hu : SmoothSlice u) (h : ∀ z, flatDist z x < ρ/D → laplacianSlice u z = 0) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤
      (profileL2 weight + (R/ρ)*gradL2 weight) * (√(D^3 * ∫ z, ‖u z‖^2 ∂dx) / √(ρ^3)) := by
  rw [← localScale_physical hD hρ,add_mul,mul_assoc (R/ρ)]
  refine add_le_add (harmonic_norm hu (div_pos hρ hD) hρ' h) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (harmonic_gradient hD hu (div_pos hρ hD) hρ' h) (by positivity : 0 ≤ R/ρ))
  apply le_of_eq
  field_simp

private theorem harmonic_of_separation (hD : 0 < D) (hu : SmoothSlice u)
    (hd : divergenceX u = 0) {b : ℝ} (hs : ∀ z, b < flatDist z 0 → curlX u z = 0)
    (hx : D*b + ρ ≤ D * flatDist x 0) :
    ∀ z, flatDist z x < ρ/D → laplacianSlice u z = 0 := by
  intro z hz
  apply laplacianSlice_outside hu hd hs
  rw [flatDist_comm,lt_div_iff₀' hD] at hz
  apply (mul_lt_mul_iff_right₀ hD).mp
  linarith [mul_le_mul_of_nonneg_left (flatDist_triangle x z 0) hD.le]

variable [CriticalNS.Scale.Exponents]

private theorem vouter (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hu : SmoothSlice u)
    (hd : divergenceX u = 0)
    (hs : ∀ z, layer n R 1 / D < flatDist z 0 → curlX u z = 0)
    (hx : layer n R 2 ≤ D * flatDist x 0) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤
      (profileL2 weight + (zeta n)⁻¹ * gradL2 weight) *
        (√(D^3 * ∫ z, ‖u z‖^2 ∂dx) / √((zeta n * R)^3)) := by
  have hD0 : 0 < D := by linarith
  have hz := zeta_pos n
  have hρ := mul_pos hz hR
  have hb : zeta n * R / D < 1/2 := by
    refine lt_of_le_of_lt ?_ (layer_small n hR hD (i := 1) (by norm_num) (by norm_num))
    apply div_le_div_of_nonneg_right _ hD0.le
    simpa only [sub_zero,one_mul] using
      (layer_width n hR (i := 0) (j := 1) le_rfl (by norm_num) (by norm_num)).2.trans
        ((layer_strict n hR).monotone (by norm_num : (0:ℝ) ≤ 1))
  have hx' : D * (layer n R 1 / D) + zeta n * R ≤ D * flatDist x 0 := by
    rw [mul_div_cancel₀ _ hD0.ne']
    linarith [layer_gap n R 1 2]
  have h := harmonic_scaled hD0 hR hρ hb hu (harmonic_of_separation hD0 hu hd hs hx')
  rwa [show R / (zeta n * R) = (zeta n)⁻¹ by field_simp] at h

@[expose] def outerConstant (n : ℕ) :=
  (profileL2 weight + (zeta n)⁻¹ * gradL2 weight) / √((zeta n)^3)

theorem outerConstant_nonneg (n : ℕ) : 0 ≤ outerConstant n :=
  div_nonneg (add_nonneg (profileL2_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (zeta_pos n).le) (gradL2_nonneg _))) (Real.sqrt_nonneg _)

theorem vouter_energy (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hu : SmoothSlice u)
    (hd : divergenceX u = 0)
    (hs : ∀ z, layer n R 1 / D < flatDist z 0 → curlX u z = 0)
    (hx : layer n R 2 ≤ D * flatDist x 0) {A : ℝ}
    (hA : D^3 * (∫ z, ‖u z‖^2 ∂dx) ≤ A * R) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤ outerConstant n * √A / R := by
  have hz := zeta_pos n
  refine (vouter n hR hD hu hd hs hx).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hA)
    (Real.sqrt_nonneg _)) (add_nonneg (profileL2_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hz.le) (gradL2_nonneg _)))) ?_
  apply le_of_eq
  rw [outerConstant,mul_pow,Real.sqrt_mul' A hR.le,Real.sqrt_mul (by positivity),
    show R^3 = R^2 * R from pow_succ _ 2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le]
  field_simp
end CriticalNS.HarmonicMean

end Shard_HarmonicOuter

section Shard_HarmonicAnnulus

/-! Two-scale mean: since the fixed kernel is constant on the half-ball, subtracting the dilated kernel yields a nonnegative annular weight of mass 7/8, transmitting upper bounds inward without constant loss. -/

namespace CriticalNS.HarmonicMean

open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier Filter
open scoped RealInnerProductSpace ContDiff Topology


private theorem weight_top (x : Vec) : weight x ≤ 1 / ∫ y, unitKernel.raw y := by
  apply div_le_div_of_nonneg_right _ (integral_nonneg unitKernel.nonneg)
  exact ((ContDiffBumpBase.ofInnerProductSpace Vec).mem_Icc 2 _).2

private theorem weight_plateau {x : Vec} (hx : ‖x‖ ≤ 1/2) : weight x = 1 / ∫ y, unitKernel.raw y := by
  unfold weight Kernel.normed
  congr 1
  change radialShape ((1 : ℝ)⁻¹ • x) = 1
  rw [inv_one,one_smul,radialShape]
  apply (ContDiffBumpBase.ofInnerProductSpace Vec).eq_one 2 (by norm_num)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

private theorem weight_zero {x : Vec} (hx : 1 ≤ ‖x‖) : weight x = 0 := by
  by_contra h
  have hi : x ∈ Function.support weight := h
  rw [weight_support,mem_ball_zero_iff] at hi
  exact not_lt_of_ge hx hi

@[expose] def annulus (x : Vec) := weight x - weight ((2:ℝ) • x)

private theorem annulus_nonneg (x : Vec) : 0 ≤ annulus x := by
  apply sub_nonneg.mpr
  rcases le_or_gt ‖x‖ (1/2) with hx | hx
  · rw [weight_plateau hx]
    exact weight_top _
  rw [weight_zero (x := (2:ℝ) • x) (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith)]
  exact weight_nonneg x

private theorem annulus_region {x : Vec} (h : annulus x ≠ 0) : 1/4 < ‖x‖ ∧ ‖x‖ < 1 := by
  have hi : ‖(2:ℝ) • x‖ = 2 * ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · by_contra! hx
    apply h
    rw [annulus,weight_plateau (by linarith),weight_plateau (by linarith),sub_self]
  by_contra! hx
  apply h
  rw [annulus,weight_zero hx,weight_zero (by linarith),sub_self]

private theorem integral_double (g : Vec → ℝ) : (∫ x, g ((2:ℝ) • x)) = (1/8:ℝ) * ∫ y, g y := by
  convert integral_scaled (show (0:ℝ) < 1/2 by norm_num) g using 1 <;>
    norm_num [scaled,smul_eq_mul]

private theorem annulus_integrable : Integrable annulus :=
  (unitKernel.integrable_normed (μ := volume)).sub
    (unitKernel.integrable_normed.comp_smul (by norm_num : (2:ℝ) ≠ 0))

private theorem annulus_integral : (∫ x, annulus x) = 7/8 := by
  have hi : Integrable weight := unitKernel.integrable_normed
  unfold annulus
  rw [integral_sub hi (hi.comp_smul (by norm_num : (2:ℝ) ≠ 0)),
    integral_double weight,weight_integral]
  norm_num

private theorem annulus_bound {f : Vec → ℝ} {m C : ℝ} (hf : Continuous f)
    (h₁ : (∫ x, weight x * f x) = m)
    (h₂ : (∫ x, weight x * f ((2:ℝ)⁻¹ • x)) = m)
    (hb : ∀ x, 1/4 < ‖x‖ → ‖x‖ < 1 → ‖f x‖ ≤ C) : ‖m‖ ≤ C := by
  have hi : Integrable (fun x => weight x * f x) := (weight_smooth.continuous.mul hf).integrable_of_hasCompactSupport
    (μ := volume) (weight_compact.mul_right)
  have hj : Integrable (fun x => weight x * f ((2:ℝ)⁻¹ • x)) := (weight_smooth.continuous.mul (hf.comp (continuous_id.const_smul ((2:ℝ)⁻¹) :
    Continuous (fun y : Vec => (2:ℝ)⁻¹ • y)))).integrable_of_hasCompactSupport
    (μ := volume) weight_compact.mul_right
  have hk : Integrable (fun x => weight ((2:ℝ) • x) * f x) := by
    simpa only [Function.comp_def, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
      using hj.comp_smul (by norm_num : (2:ℝ) ≠ 0)
  have he := integral_double (fun y => weight y * f ((2:ℝ)⁻¹ • y))
  simp only [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),h₂] at he
  have hd : (∫ x, annulus x * f x) = (7/8:ℝ) * m := by
    simp_rw [annulus,sub_mul]
    rw [integral_sub hi hk,h₁,he]
    ring
  have h : ‖∫ x, annulus x * f x‖ ≤ ∫ x, annulus x * C := by
    refine norm_integral_le_of_norm_le (annulus_integrable.mul_const C) (ae_of_all _ fun x => ?_)
    rw [norm_mul,Real.norm_of_nonneg (annulus_nonneg x)]
    by_cases hx : annulus x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hb x (annulus_region hx).1 (annulus_region hx).2)
      (annulus_nonneg x)
  rw [hd,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7/8),
    integral_mul_const,annulus_integral] at h
  linarith


theorem euclidean_annulus {f : Vec → ℝ} {x : Vec} {C t : ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : 0 < t) (ht' : t < 1/3) (hh : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0)
    (hb : ∀ y : Vec, t/4 < ‖y‖ → ‖y‖ < t → ‖f (x+y)‖ ≤ C) : ‖f x‖ ≤ C := by
  refine annulus_bound (f := fun y => f (x + t • y))
    (hf.continuous.comp (continuous_const.add (continuous_id.const_smul t)))
    (euclidean_mean hf ht ht' hh) ?_ ?_
  · have ht₂ : 0 < t/2 := by positivity
    have hh₂ := euclidean_mean hf ht₂ (by linarith) (x := x)
      (fun y hy => hh y (by linarith))
    simpa only [smul_smul, ← div_eq_mul_inv] using hh₂
  intro y hy hy'
  apply hb
  · rw [norm_smul,Real.norm_of_nonneg ht.le]
    linarith [mul_lt_mul_of_pos_left hy ht]
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_lt_of_lt_one_right ht hy'


end CriticalNS.HarmonicMean

end Shard_HarmonicAnnulus

section Shard_HarmonicBump

/-! Mean-zero Leray projection of the rescaled test kernel, controlled via L² contraction and the local Laplacian. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {K : Vec → ℝ} {t M : ℝ} {x : Torus}

/-! Second-derivative bounds retained componentwise; the double curl has only four terms. -/
theorem norm_laplacian_leray (hu : SmoothSlice u)
    (h : ∀ i j k, |partialX i (partialX j (fun y => u y k)) x| ≤ M) :
    ‖laplacianSlice (leray u) x‖ ≤ 4*√3 * M := by
  have hM := (abs_nonneg _).trans (h 0 0 0)
  rw [← neg_curlX_curlX hu,Pi.neg_apply,norm_neg]
  refine (Damped.norm_le_sqrt_three (by positivity : 0 ≤ (M+M)+(M+M)) ?_).trans_eq (by ring)
  intro i
  rw [curlX_apply,partialX_curlX_apply hu,partialX_curlX_apply hu]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sub _ _).trans (add_le_add (h _ _ _) (h _ _ _))
  · exact (abs_sub _ _).trans (add_le_add (h _ _ _) (h _ _ _))

private theorem norm_laplacian_leray_vec (hu : SmoothSlice u)
    (h : ∀ i j, ‖partialSlice i (partialSlice j u) x‖ ≤ M) :
    ‖laplacianSlice (leray u) x‖ ≤ 4*√3 * M :=
  norm_laplacian_leray hu fun i j k =>
    (coord_le (partialSlice i (partialSlice j u) x) k).trans (h i j)

@[expose] def profileTop (K : Vec → ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (fun y => ‖iteratedFDeriv ℝ n K y‖))

private theorem le_profileTop (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (n : ℕ) (y : Vec) : ‖iteratedFDeriv ℝ n K y‖ ≤ profileTop K n := by
  have hc : HasCompactSupport (iteratedFDeriv ℝ n K) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans ((tsupport_iteratedFDeriv_subset n).trans hs))
  have h := (hc.comp_left (g := fun z => ‖z‖) norm_zero).isCompact_range
    (hK.continuous_iteratedFDeriv (by simp : (n : WithTop ℕ∞) ≤ ∞)).norm
  exact le_csSup h.bddAbove ⟨y,rfl⟩

private theorem profileTop_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (n : ℕ) : 0 ≤ profileTop K n :=
  (norm_nonneg _).trans (le_profileTop hK hs n 0)

private theorem profile_partial_two (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x z : Torus) (i j : Axis) :
    partialX i (partialX j (profile K t x)) z =
      (t^2)⁻¹ * profile (dir (axis i) (dir (axis j) K)) t x z := by
  have hd := contDiff_dir (axis j) hK
  have hs' := (tsupport_dir (axis j) K).trans hs
  rw [profile_partial ht ht' hK hs,
    partialX_const_mul (profile_smooth ht ht' hd hs' x),
    profile_partial ht ht' hd hs']
  dsimp only
  rw [← mul_assoc,← sq,inv_pow]

private theorem profile_partial_two_le (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x z : Torus) (i j : Axis) :
    |partialX i (partialX j (profile K t x)) z| ≤ (t^2)⁻¹ * profileTop K 2 := by
  have hs' := (tsupport_dir (axis i) (dir (axis j) K)).trans ((tsupport_dir _ _).trans hs)
  rw [profile_partial_two ht ht' hK hs,profile_eq ht ht' hs',abs_mul,
    abs_of_pos (by positivity : 0 < (t^2)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    ((norm_dirs_unit hK (l := [axis i,axis j]) (by simp) _).trans (le_profileTop hK hs 2 _))
    (by positivity)

@[expose] def bump (K : Vec → ℝ) (t : ℝ) (x : Torus) (v : Vec) : Slice :=
  fun z => profile K t x z • v

theorem bump_smooth (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    SmoothSlice (bump K t x v) := by
  intro i
  exact ContDiff.mul (profile_smooth ht ht' hK hs x) contDiff_const

private theorem bump_bound (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) (z : Torus) :
    ‖laplacianSlice (leray (bump K t x v)) z‖ ≤
      4*√3 * ((t^2)⁻¹ * profileTop K 2 * ‖v‖) := by
  have hp := profile_smooth ht ht' hK hs x
  apply norm_laplacian_leray (bump_smooth ht ht' hK hs x v)
  intro i j k
  have he : (fun y => bump K t x v y k) = fun y => v k * profile K t x y := by
    funext y
    simp only [bump,PiLp.smul_apply,smul_eq_mul,mul_comm]
  rw [he,partialX_const_mul hp,partialX_const_mul (hp.partialX j),abs_mul,mul_comm]
  exact mul_le_mul (profile_partial_two_le ht ht' hK hs x z i j) (coord_le v k)
    (abs_nonneg _) (mul_nonneg (by positivity) (profileTop_nonneg hK hs _))

private theorem integral_bump_sq (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    (∫ z, ‖bump K t x v z‖^2 ∂dx) = t^3 * (∫ y, ‖K y‖^2) * ‖v‖^2 := by
  simp only [bump,norm_smul,mul_pow,integral_mul_const,integral_profile_sq ht ht' hs]

private theorem localScale_leray_bump (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    localScale t (leray (bump K t x v)) ≤ profileL2 K * ‖v‖ := by
  unfold localScale
  refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (integral_norm_sq_leray_le (bump_smooth ht ht' hK hs x v))) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [integral_bump_sq ht ht' hs,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (by positivity), profileL2]
  field_simp

@[expose] def projectedCost (K : Vec → ℝ) :=
  profileL2 weight * profileL2 K + 2*√3 * mass potential * profileTop K 2

theorem projectedCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    0 ≤ projectedCost K :=
  add_nonneg (mul_nonneg (profileL2_nonneg _) (profileL2_nonneg _))
    (mul_nonneg (mul_nonneg (by positivity) (mass_nonneg _)) (profileTop_nonneg hK hs _))

theorem norm_leray_bump (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) (z : Torus) :
    ‖leray (bump K t x v) z‖ ≤ projectedCost K * ‖v‖ := by
  have hu := smooth_leray (bump_smooth ht ht' hK hs x v)
  refine (norm_slice_le_mean hu ht (fun y _ => bump_bound ht ht' hK hs x v y)).trans ?_
  have h₁ := norm_mean_le_sq ht ht' weight_smooth weight_tsupport.subset hu.continuous z
  have h₂ := mul_le_mul_of_nonneg_left (localScale_leray_bump ht ht' hK hs x v)
    (profileL2_nonneg weight)
  refine (add_le_add (h₁.trans h₂) le_rfl).trans_eq ?_
  unfold projectedCost
  field_simp
  ring
end CriticalNS.HarmonicMean

end Shard_HarmonicBump

section Shard_HarmonicLeray

/-! Local velocity and arbitrary directional derivatives for general inputs via projected test kernels, separating global L¹ from the double curl on the open ball. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {K : Vec → ℝ} {t D M : ℝ} {x : Torus}

theorem mean_leray_pairing (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hu : SmoothSlice u) (x : Torus) (v : Vec) :
    ⟪v,t^3 • mean K t (leray u) x⟫ = ∫ z, ⟪leray (bump K t x v) z, u z⟫ ∂dx := by
  have hi : Integrable (fun z => profile K t x z • leray u z) dx :=
    ((profile_smooth ht ht' hK hs x).continuous.smul
      (smooth_leray hu).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_profile_smul ht ht' hs,← integral_inner hi,
    integral_inner_leray_self_adjoint (bump_smooth ht ht' hK hs x v) hu]
  simp only [bump,real_inner_smul_left,real_inner_smul_right]

private theorem mean_leray_pairing_bound (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hu : SmoothSlice u) (x : Torus) (v : Vec) :
    ‖⟪v,t^3 • mean K t (leray u) x⟫‖ ≤
      projectedCost K * ‖v‖ * ∫ z, ‖u z‖ ∂dx := by
  rw [mean_leray_pairing ht ht' hK hs hu,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hu.integrable.norm.const_mul _) (ae_of_all _ fun z =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_leray_bump ht ht' hK hs x v z) (norm_nonneg _)))

private theorem norm_mean_leray (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hu : SmoothSlice u) (x : Torus) :
    ‖mean K t (leray u) x‖ ≤ projectedCost K * ((∫ z, ‖u z‖ ∂dx) / t^3) := by
  have ht3 := pow_pos ht 3
  let v := t^3 • mean K t (leray u) x
  have hb : ‖v‖ ≤ projectedCost K * ∫ z, ‖u z‖ ∂dx := by
    rcases (norm_nonneg v).eq_or_lt with he | hv
    · rw [← he]
      exact mul_nonneg (projectedCost_nonneg hK hs) (integral_nonneg fun _ => norm_nonneg _)
    have h := mean_leray_pairing_bound ht ht' hK hs hu x v
    change ‖⟪v,v⟫‖ ≤ _ at h
    rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq,mul_comm (projectedCost K),
      mul_assoc] at h
    exact (mul_le_mul_iff_right₀ hv).mp h
  rw [← mul_div_assoc,le_div_iff₀ ht3,mul_comm]
  simpa only [v,norm_smul,Real.norm_of_nonneg ht3.le] using hb

theorem norm_leray_local (ht : 0 < t) (ht' : t < 1/2) (hu : SmoothSlice u)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    ‖leray u x‖ ≤ projectedCost weight * ((∫ z, ‖u z‖ ∂dx) / t^3) +
      mass potential / 2 * (t^2 * M) := by
  refine (norm_slice_le_mean (smooth_leray hu) ht h).trans (add_le_add
    (norm_mean_leray ht ht' weight_smooth weight_tsupport.subset hu x) ?_)
  exact le_of_eq (by ring)

private theorem direction_leray_local (ht : 0 < t) (ht' : t < 1/2) (hu : SmoothSlice u)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) (v : Vec) :
    t * ‖fderiv ℝ (leray u ∘ wrap) (rep x) v‖ ≤
      projectedCost (dir v weight) * ((∫ z, ‖u z‖ ∂dx) / t^3) +
      mass (dir v potential) * (t^2 * M) := by
  refine (norm_direction_le_mean (smooth_leray hu) ht h v).trans (add_le_add
    (norm_mean_leray ht ht' (contDiff_dir v weight_smooth)
      ((tsupport_dir _ _).trans weight_tsupport.subset) hu x) ?_)
  exact le_of_eq (by ring)

@[expose] def projectionColumn : Vec := WithLp.toLp 2 (fun j => projectedCost (dir (axis j) weight))

@[expose] def remainderColumn : Vec := WithLp.toLp 2 (fun j => mass (dir (axis j) potential))

private theorem gradient_leray_local_raw (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/2)
    (hu : SmoothSlice u) (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    D * t * ‖spatialGradient D (leray u) x‖ ≤
      ‖((∫ z, ‖u z‖ ∂dx) / t^3) • projectionColumn + (t^2 * M) • remainderColumn‖ := by
  let C := ((∫ z, ‖u z‖ ∂dx) / t^3) • projectionColumn + (t^2 * M) • remainderColumn
  refine (gradient_of_coordinate hD ht (fun j => C j) ?_).trans_eq ?_
  · intro j
    have hj := direction_leray_local ht ht' hu h (axis j)
    rw [fderiv_wrap_axis (smooth_leray hu),wrap_rep] at hj
    exact hj.trans_eq (by
      simp only [C,projectionColumn,remainderColumn,PiLp.add_apply,PiLp.smul_apply,
        smul_eq_mul]
      ring)
  · change √(∑ i, (C i)^2) = ‖C‖
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]

private theorem gradient_leray_local (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/2)
    (hu : SmoothSlice u) (hM : 0 ≤ M)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    D * t * ‖spatialGradient D (leray u) x‖ ≤
      ‖projectionColumn‖ * ((∫ z, ‖u z‖ ∂dx) / t^3) + ‖remainderColumn‖ * (t^2 * M) := by
  refine ((gradient_leray_local_raw hD ht ht' hu h).trans (norm_add_le _ _)).trans_eq ?_
  have hi : 0 ≤ ∫ z, ‖u z‖ ∂dx := integral_nonneg fun _ => norm_nonneg _
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ _ / t^3),
    Real.norm_of_nonneg (by positivity : 0 ≤ t^2 * M)]
  ring

@[expose] def projectionScale (b : ℝ) := projectedCost weight + b * ‖projectionColumn‖

@[expose] def remainderScale (b : ℝ) := mass potential / 2 + b * ‖remainderColumn‖

theorem projectionScale_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ projectionScale b :=
  add_nonneg (projectedCost_nonneg weight_smooth weight_tsupport.subset)
    (mul_nonneg hb (norm_nonneg _))

theorem remainderScale_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ remainderScale b :=
  add_nonneg (div_nonneg (mass_nonneg _) (by norm_num)) (mul_nonneg hb (norm_nonneg _))

private theorem leray_local_scaled {R : ℝ} (hD : 0 < D) (hR : 0 ≤ R)
    (ht : 0 < t) (ht' : t < 1/2) (hu : SmoothSlice u) (hM : 0 ≤ M)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    ‖leray u x‖ + R * ‖spatialGradient D (leray u) x‖ ≤
      projectionScale (R/(D*t)) * ((∫ z, ‖u z‖ ∂dx) / t^3) +
      remainderScale (R/(D*t)) * (t^2 * M) := by
  have h₁ := norm_leray_local ht ht' hu h
  have h₂ := mul_le_mul_of_nonneg_left (gradient_leray_local hD ht ht' hu hM h)
    (by positivity : 0 ≤ R/(D*t))
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at h₂
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold projectionScale remainderScale
  ring

theorem leray_local_physical {R ρ : ℝ} (hD : 0 < D) (hR : 0 ≤ R)
    (hρ : 0 < ρ) (hρ' : ρ/D < 1/2) (hu : SmoothSlice u) (hM : 0 ≤ M)
    (h : ∀ z, D * flatDist z x < ρ → ‖laplacianSlice (leray u) z‖ ≤ D^2 * M) :
    ‖leray u x‖ + R * ‖spatialGradient D (leray u) x‖ ≤
      projectionScale (R/ρ) * (physicalL1 D u / ρ^3) + remainderScale (R/ρ) * (ρ^2 * M) := by
  have he := leray_local_scaled hD hR (div_pos hρ hD) hρ' hu
    (mul_nonneg (sq_nonneg D) hM) (fun z hz => h z ((lt_div_iff₀' hD).mp hz))
  rw [mul_div_cancel₀ _ hD.ne'] at he
  refine he.trans_eq ?_
  unfold physicalL1
  rw [div_pow,div_pow]
  field_simp
end CriticalNS.HarmonicMean

end Shard_HarmonicLeray

section Shard_GreenField

/-! Lift the central-copy error to Euclidean space; since the enlarged cube contains no other copies of the input, the error is a divergence-free gradient plus a constant. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart Bogovskii CriticalNS.Fourier HarmonicMean
open scoped Real

variable {a : ℝ} {K : Kernel} {ξ x : Vec}

@[expose] def inside (x : Vec) := ∀ i : Axis, |x i| < 3/4

private theorem inside_nhds (hx : inside x) : ∀ᶠ z in 𝓝 x, inside z := by
  apply eventually_all.mpr
  intro i
  exact ((EuclideanSpace.proj i).continuous.abs.continuousAt).eventually (gt_mem_nhds (hx i))

theorem inside_cube_add (hx : x ∈ cube) {y : Vec} (hy : ‖y‖ ≤ 1/8) : inside (x+y) := by
  intro i
  have hi := PiLp.norm_apply_le y i
  rw [Real.norm_eq_abs] at hi
  rw [PiLp.add_apply]
  exact (abs_add_le _ _).trans_lt (by linarith [cube_coord hx i])

theorem inside_of_small (hx : ‖x‖ ≤ 1/2) : inside x := by
  intro i
  have hi := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at hi
  linarith

theorem near_wrap (hx : inside x) {s : ℝ} (hs : s ≤ 1/4)
    (h : flatDist (wrap x) 0 < s) : ‖x‖ < s := by
  rw [← rep_norm] at h
  obtain ⟨k,hk⟩ := (wrap_eq_iff (rep (wrap x)) x).mp (wrap_rep _)
  by_cases he : k = 0
  · simpa [hk,he] using h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hi' : (1:ℝ) ≤ |(k i:ℝ)| := by exact_mod_cast Int.one_le_abs (show k i ≠ 0 from hi)
  have hw := (PiLp.norm_apply_le (rep (wrap x)) i).trans_lt (h.trans_le hs)
  rw [hk,PiLp.add_apply,lattice_apply,Real.norm_eq_abs] at hw
  have hh := abs_sub (x i + (k i:ℝ)) (x i)
  rw [add_sub_cancel_left] at hh
  linarith [hx i]

private theorem periodInput_inside (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (ξ : Vec)
    (hx : inside x) : periodInput a K ξ (wrap x) = average K (input ξ) (a⁻¹ • x) := by
  by_cases h : flatDist (wrap x) 0 < a*(1+K.rOut)
  · exact periodInput_on_cube ha (by linarith) ξ (cube_of_norm_lt
      ((near_wrap hx hk h).trans (by linarith)))
  rw [periodInput_zero ha K ξ (le_of_not_gt h), average_input_support ξ K]
  have h' := Rotations.flatDist_wrap_le x 0
  rw [wrap_zero,dist_zero_right] at h'
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
  exact (le_of_not_gt h).trans h'

@[expose] def defect (a : ℝ) (K : Kernel) (ξ : Vec) (i : Axis) : Vec → ℝ :=
  ((fun z => periodVelocity a K ξ z i) ∘ wrap) - scaled a (average K (component ξ i))

theorem defect_smooth (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) (i : Axis) :
    ContDiff ℝ ∞ (defect a K ξ i) :=
  (smooth_wrap (smooth_periodVelocity ha hk ξ i)).sub
    (scaled_smooth a (average_smooth K (component_continuous ξ i).locallyIntegrable))

private theorem dirs_wrap {f : Torus → ℝ} (hf : SmoothScalar f) (js : List Axis) :
    dirs (js.map axis) (f ∘ wrap) = partials js f ∘ wrap := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.map_cons,dirs_cons,ih,partials_cons]
    exact funext (dir_wrap (hf.partials js) i)

theorem defect_dirs (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) (i : Axis)
    (js : List Axis) (x : Vec) :
    dirs (js.map axis) (defect a K ξ i) x =
      partials js (fun z => periodVelocity a K ξ z i) (wrap x) -
      dirs (js.map axis) (scaled a (average K (component ξ i))) x := by
  have hp := smooth_periodVelocity ha hk ξ i
  rw [defect,dirs_sub (smooth_wrap hp) (scaled_smooth a
    (average_smooth K (component_continuous ξ i).locallyIntegrable)),dirs_wrap hp]
  rfl

private theorem defect_div (ha : 0 < a) (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (x : Vec) :
    ∑ j, dir (axis j) (defect a K ξ j) x = 0 := by
  have he (j : Axis) : dir (axis j) (defect a K ξ j) x =
      partialX j (fun z => periodVelocity a K ξ z j) (wrap x) -
      a⁻¹ * fderiv ℝ (average K (V ξ)) (a⁻¹ • x) (axis j) j := by
    refine (defect_dirs ha hk ξ j [j] x).trans (congrArg (partialX j (fun z => periodVelocity a K ξ z j) (wrap x) - ·) ?_)
    change fderiv ℝ (scaled a (average K (component ξ j))) x (axis j) = _
    rw [scaled_deriv ((average_smooth K (component_continuous ξ j).locallyIntegrable).differentiable
      (by simp)), smul_eq_mul, funext (component_average K ξ j)]
    exact congrArg (a⁻¹ * ·) (congrFun (dirs_coord (smooth_V K ξ) [axis j] j) (a⁻¹ • x))
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,average_V_div hξ,mul_zero,sub_zero]
  exact congrFun (periodVelocity_div ha hk ξ) (wrap x)


private theorem average_potential_dir (ξ : Vec) (K : Kernel) (i : Axis) (x : Vec) :
    fderiv ℝ (average K (pot ξ)) x (axis i) =
    average K (input ξ) x i - average K (component ξ i) x := by
  have hi : Continuous (fun z => input ξ z i) :=
    (EuclideanSpace.proj i).continuous.comp (input_continuous ξ)
  rw [average_weak_partial K (pot_continuous ξ).locallyIntegrable
    (fun _ => pot_weak_gradient ξ i),congrFun (average_coord K
      (input_continuous ξ).locallyIntegrable i) x,average_eq, average_eq, average_eq,
    ← integral_sub (average_integrable K hi.locallyIntegrable x)
      (average_integrable K (component_continuous ξ i).locallyIntegrable x)]
  simp only [component,smul_sub]

@[expose] def pressureGap (a : ℝ) (K : Kernel) (ξ : Vec) : Vec → ℝ :=
  (fun y => a • scaled a (average K (pot ξ)) y) -
  (solvePoisson (divergenceX (periodInput a K ξ)) ∘ wrap)

private theorem pressureGap_smooth (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) :
    ContDiff ℝ ∞ (pressureGap a K ξ) :=
  ((scaled_smooth a (average_smooth K (pot_continuous ξ).locallyIntegrable)).const_smul a).sub
    (smooth_wrap (smooth_solvePoisson (smooth_divergenceX (smooth_periodInput ha hk ξ))))

private theorem defect_gradient (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (ξ : Vec)
    (hx : inside x) (i : Axis) : defect a K ξ i x = dir (axis i) (pressureGap a K ξ) x -
      (∫ y, periodInput a K ξ y ∂dx) i := by
  have hk' : a*K.rOut < 1/2 := by linarith
  have hp := smooth_solvePoisson (smooth_divergenceX (smooth_periodInput ha hk' ξ))
  have hq := average_smooth K (pot_continuous ξ).locallyIntegrable
  have hs := scaled_smooth a hq
  have hd := congrFun (dirs_sub (hs.const_smul a) (smooth_wrap hp) [axis i]) x
  simp only [dirs_cons,dirs_nil,Pi.sub_apply] at hd
  rw [pressureGap,hd,dir_wrap hp,dir,show (fun y => a • scaled a (average K (pot ξ)) y) =
    a • scaled a (average K (pot ξ)) from rfl,((hs.differentiable (by simp) x).hasFDerivAt.const_smul
    a).fderiv,smul_apply,scaled_deriv (hq.differentiable (by simp)),smul_smul,
    mul_inv_cancel₀ ha.ne',one_smul,average_potential_dir]
  change (periodInput a K ξ (wrap x) i - (∫ y, periodInput a K ξ y ∂dx) i -
    partialX i (solvePoisson (divergenceX (periodInput a K ξ))) (wrap x)) -
    average K (component ξ i) (a⁻¹ • x) = _
  rw [periodInput_inside ha hk ξ hx]
  ring

theorem defect_harmonic (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1)
    (hx : inside x) (i : Axis) : euclideanLaplace (defect a K ξ i) x = 0 := by
  have hk' : a*K.rOut < 1/2 := by linarith
  apply harmonic_of_symm_div (defect_smooth ha hk' ξ) _ (defect_div ha hk' hξ)
  apply dir_symm_of_gradient (c := fun j => (∫ y, periodInput a K ξ y ∂dx) j)
    (pressureGap_smooth ha hk' ξ)
  intro j
  filter_upwards [inside_nhds hx] with z hz
  exact defect_gradient ha hk ξ hz j


end CriticalNS.Hill

end Shard_GreenField

section Shard_HarmonicDecay

/-! Far-field decay of the projected compactly supported test kernel, retaining an optional averaging radius and cubic decay. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {K : Vec → ℝ} {t a : ℝ} {x z : Torus}

private theorem integral_norm_profile (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) :
    (∫ z, ‖profile K t x z‖ ∂dx) = t^3 * mass K := by
  have hn := (tsupport_comp_subset (g := fun c : ℝ => ‖c‖) norm_zero K).trans hs
  have h := integral_profile_smul ht ht' hn (fun _ => (1:ℝ)) x
  simp only [profile_eq ht ht' hn,mean,smul_eq_mul,mul_one] at h
  simpa only [profile_eq ht ht' hs,mass,Function.comp_apply] using h

private theorem integral_norm_bump (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    (∫ z, ‖bump K t x v z‖ ∂dx) = t^3 * mass K * ‖v‖ := by
  simp only [bump,norm_smul,integral_mul_const,integral_norm_profile ht ht' hs]

theorem laplacian_leray_vanish (hu : SmoothSlice u) (h : ∀ y, flatDist y x < a → u y = 0) :
    ∀ y, flatDist y x < a → laplacianSlice (leray u) y = 0 := by
  intro y hy
  apply norm_le_zero_iff.mp
  refine (norm_laplacian_leray_vec hu (M := 0) (fun i j => ?_)).trans_eq (mul_zero _)
  rw [partial_slice_vanish (fun _ hz => partial_slice_vanish h j hz) i hy,norm_zero]

private theorem bump_vanish (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (v : Vec) (h : t < flatDist z x) :
    bump K t x v z = 0 := by
  rw [bump,profile_eq ht ht' hs,scaled_zero ht hs (by rwa [rep_dist]),zero_smul]

private theorem norm_leray_bump_far (ht : 0 < t) (ht' : t < 1/2)
    (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (ha : 0 < a) (ha' : a < 1/2) (hz : t+a ≤ flatDist z x) (v : Vec) :
    ‖leray (bump K t x v) z‖ ≤ projectedCost weight * mass K * ‖v‖ * (t/a)^3 := by
  have hu := bump_smooth ht ht' hK hs x v
  have hv : ∀ y, flatDist y z < a → bump K t x v y = 0 := by
    intro y hy
    apply bump_vanish ht ht' hs
    rw [flatDist_comm] at hy
    linarith [flatDist_triangle z y x]
  have he := laplacian_leray_vanish hu hv
  refine (norm_leray_local (x := z) ha ha' hu (M := 0)
    (fun y hy => by rw [he y hy,norm_zero])).trans_eq ?_
  rw [integral_norm_bump ht ht' hs,mul_zero,mul_zero,add_zero,div_pow]
  ring

@[expose] def decayCost (K : Vec → ℝ) :=
  5 * max (projectedCost K) (projectedCost weight * mass K)

theorem decayCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    0 ≤ decayCost K :=
  mul_nonneg (by norm_num) ((projectedCost_nonneg hK hs).trans (le_max_left _ _))

theorem norm_leray_bump_decay (ht : 0 < t) (ht' : t < 1/2)
    (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (hz : flatDist z x < 1) (v : Vec) :
    (1 + (flatDist z x / t)^2) * ‖leray (bump K t x v) z‖ ≤ decayCost K * ‖v‖ := by
  let d := flatDist z x
  have hd : 0 ≤ d := by rw [show d = flatDist z x from rfl,← rep_dist]; exact norm_nonneg _
  unfold decayCost
  rcases le_or_gt d (2*t) with h | h
  · have he : 1 + (d/t)^2 ≤ 5 := by
      have h' := (div_le_iff₀ ht).mpr h
      nlinarith [div_nonneg hd ht.le]
    refine (mul_le_mul he (norm_leray_bump ht ht' hK hs x v z) (norm_nonneg _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      (norm_nonneg _)
  have hd0 : 0 < d := by linarith
  have ha : d/2 < 1/2 := by dsimp [d]; linarith
  have he := norm_leray_bump_far ht ht' hK hs (half_pos hd0) ha
    (x := x) (z := z) (by change t + d/2 ≤ d; linarith) v
  have he' : (1+(d/t)^2) * (t/(d/2))^3 ≤ 5 := by
    have h₁ : (1+(d/t)^2) * (t/(d/2))^3 = (2*t/d)^3 + 4*(2*t/d) := by
      field_simp
      ring
    have h₂ : 2*t/d ≤ 1 := (div_le_one hd0).mpr h.le
    rw [h₁]
    linarith [pow_le_pow_left₀ (by positivity) h₂ 3]
  have hw := projectedCost_nonneg weight_smooth weight_tsupport.subset
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+(d/t)^2)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he' (mul_nonneg (mul_nonneg hw (mass_nonneg _))
    (norm_nonneg _))).trans ?_
  rw [mul_comm _ (5:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    (norm_nonneg _)
end CriticalNS.HarmonicMean

end Shard_HarmonicDecay
