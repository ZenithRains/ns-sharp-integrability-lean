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
import Mathlib.Tactic.GCongr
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

open Set Metric MeasureTheory Filter CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology Real

namespace CriticalNS.HarmonicMean

/-!
## Harmonic Primitive

Given a fixed smooth spherical kernel K, construct a compactly supported potential Q with ∇Q(y) = −y K(y),
using the squared radius as the lower limit of integration to avoid differentiating the radius at the origin.
-/

open Hill Bogovskii

@[expose] def weight := unitKernel.normed (volume : Measure Vec)

theorem weight_smooth : ContDiff ℝ ∞ weight := unitKernel.contDiff_normed

private theorem weight_compact : HasCompactSupport weight := unitKernel.hasCompactSupport_normed

private theorem weight_zero {x : Vec} (hx : 1 ≤ ‖x‖) : weight x = 0 :=
  Function.notMem_support.mp <| by
    rw [weight, unitKernel.support_normed_eq, mem_ball_zero_iff]
    exact not_lt.mpr hx

@[expose] def radialValue (s : ℝ) := weight (Real.sqrt s • axis 0) / 2

@[expose] def potential (y : Vec) := ∫ s in ‖y‖^2..1, radialValue s

private theorem potential_deriv (y : Vec) :
    HasFDerivAt potential ((-weight y) • innerSL ℝ y) y := by
  have hc : Continuous radialValue :=
    (weight_smooth.continuous.comp (Real.continuous_sqrt.smul continuous_const)).div_const _
  have hrad : radialValue (‖y‖ ^ 2) = weight y / 2 := by
    unfold radialValue weight Kernel.normed
    congr 2
    simp [unitKernel, bump, radialShape, ContDiffBumpBase.ofInnerProductSpace, norm_smul,
      Real.sqrt_sq (norm_nonneg _), axis_norm]
  have h := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable (‖y‖ ^ 2) 1)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (h.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt).congr_fderiv ?_
  ext1 v; simp only [smul_apply, hrad, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

private theorem potential_smooth : ContDiff ℝ ∞ potential :=
  contDiff_infty_iff_fderiv.mpr ⟨fun y => (potential_deriv y).differentiableAt, by
    rw [show fderiv ℝ potential = fun y => (-weight y) • innerSL ℝ y from
      funext fun y => (potential_deriv y).fderiv]
    exact weight_smooth.neg.smul (innerSL ℝ).contDiff⟩

private theorem dir_potential (v y : Vec) : dir v potential y = -weight y * ⟪y,v⟫ := by
  rw [dir, (potential_deriv _).fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]

private theorem potential_zero {y : Vec} (hy : 1 ≤ ‖y‖) : potential y = 0 := by
  refine (intervalIntegral.integral_congr fun s hs' => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_ge (one_le_pow₀ hy (n := 2))] at hs'
  rw [radialValue, weight_zero (by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), axis_norm, mul_one]
    exact Real.one_le_sqrt.mpr hs'.1), zero_div]

private theorem potential_compact : HasCompactSupport potential :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec) 1) fun _ hy =>
    mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hy (potential_zero h.le))

theorem weight_tsupport : tsupport weight = closedBall 0 1 := by
  rw [tsupport, show Function.support weight = ball 0 1 from unitKernel.support_normed_eq,
    closure_ball _ one_ne_zero]

private theorem zero_outside {K : Vec → ℝ} {r : ℝ} (hs : tsupport K ⊆ closedBall 0 r)
    {y : Vec} (hy : r < ‖y‖) : K y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy.not_ge (mem_closedBall_zero_iff.mp (hs h))

end CriticalNS.HarmonicMean

namespace CriticalNS.Hill

/-!
## Hessian

Obtain a uniform mass bound for smoothed second derivatives via gradient translations and Fatou's lemma, incurring no derivative loss on the mollifier.
-/

open scoped ENNReal

open ContinuousLinearMap
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec → F}

private theorem derivative_L1_of_translation {A : ℝ} (hA : 0 ≤ A) (hf : Integrable f)
    (hc : ContDiff ℝ 1 f) {h : Vec} (hh : ‖h‖ = 1)
    (htr : ∀ y : Vec, ‖y‖ ≤ 1 → (∫ x, ‖f (x-y) - f x‖) ≤ A * ‖y‖) :
    Integrable (fun x => fderiv ℝ f x h) ∧ (∫ x, ‖fderiv ℝ f x h‖) ≤ A := by
  let g (t : ℝ) (x : Vec) := t⁻¹ • (f (x + t • h) - f x)
  have hi (t : ℝ) : Integrable (g t) := ((hf.comp_add_right (t • h)).sub hf).smul t⁻¹
  have hg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (∫⁻ x, ‖g t x‖ₑ) ≤ ENNReal.ofReal A := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one),
      self_mem_nhdsWithin] with t ht ht'
    have hnorm : ‖-(t • h)‖ = ‖t‖ := by rw [norm_neg, norm_smul, hh, mul_one]
    have hb := htr (-(t • h)) (by rw [hnorm]; exact (mem_ball_zero_iff.mp ht).le)
    simp only [sub_neg_eq_add, hnorm] at hb
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi t)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [g, norm_smul, norm_inv, integral_const_mul]
    calc ‖t‖⁻¹ * ∫ x, ‖f (x + t • h) - f x‖ ≤ ‖t‖⁻¹ * (A * ‖t‖) := by gcongr
      _ = A := by rw [mul_comm A, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ht')]
  have hd : (∫⁻ x, ‖fderiv ℝ f x h‖ₑ) ≤ ENNReal.ofReal A := by
    simp_rw [← fun x => (((hc.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt
      h).tendsto_slope_zero).eNorm.liminf_eq]
    exact (lintegral_liminf_le' fun t => (hi t).aestronglyMeasurable.eNorm).trans
      ((liminf_le_liminf (u := fun _ => ENNReal.ofReal A) hg).trans_eq (liminf_const _))
  have hint : Integrable (fun x => fderiv ℝ f x h) :=
    ⟨((hc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := h))).aestronglyMeasurable,
      hd.trans_lt ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint, ENNReal.ofReal_le_ofReal_iff hA] at hd
  exact ⟨hint, hd⟩

private theorem average_translation_L1 (K : Kernel) (hf : Integrable f) (y : Vec) :
    (∫ x, ‖average K f (x-y) - average K f x‖) ≤ ∫ x, ‖f (x-y) - f x‖ := by
  let g (z : Vec) := f (z - y) - f z
  have hg : Integrable g := (hf.comp_sub_right y).sub hf
  have he (x : Vec) : average K f (x - y) - average K f x = average K g x := by
    rw [average_eq, average_eq, ← integral_sub (average_integrable K hf.locallyIntegrable _)
      (average_integrable K hf.locallyIntegrable _), average_eq]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [g]; rw [sub_right_comm x y z, smul_sub])
  simp_rw [he]
  have hi := (K.integrable_normed (μ := volume)).convolution_integrand (lsmul ℝ ℝ) hg
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    fun x => norm_integral_le_integral_norm _).trans_eq ?_
  rw [integral_integral_swap hi.norm]
  simp only [lsmul_apply, norm_smul, Real.norm_of_nonneg (K.nonneg_normed _), integral_const_mul,
    integral_sub_right_eq_self fun z => ‖g z‖, integral_mul_const, K.integral_normed, one_mul, g]

theorem hessian_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {ξ : Vec}, ‖ξ‖ = 1 → ∀ (K : Kernel) (i j : Axis),
      let W := fun x => fderiv ℝ (average K (V ξ)) x (axis i)
      Integrable (fun x => fderiv ℝ W x (axis j)) ∧
      (∫ x, ‖fderiv ℝ W x (axis j)‖) ≤ C := by
  obtain ⟨C, hC, hL⟩ := dV_translation_L1
  refine ⟨C, hC, fun {ξ} hξ K i j => ?_⟩
  dsimp only; simp_rw [average_V_deriv hξ]
  have hi := dV_integrable hξ (axis_norm i)
  exact derivative_L1_of_translation hC.le (average_isIntegrable K hi)
    ((average_smooth K hi.locallyIntegrable).of_le (by simp)) (axis_norm j)
    fun y hy => (average_translation_L1 K hi y).trans (hL hξ (axis_norm i) hy)

end CriticalNS.Hill

namespace CriticalNS.HarmonicMean

/-!
## Harmonic Mean

Smooth averages and directional integration by parts on the unit torus; the scaling parameter may be any real number.
-/

open Hill Bogovskii Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Torus → ℝ}
  {u : Slice} {K : Vec → ℝ}

@[expose] def mean (K : Vec → ℝ) (t : ℝ) (f : Torus → E) (x : Torus) :=
  ∫ y : Vec, K y • f (x + wrap (t • y))

theorem mean_zero [CompleteSpace E] (f : Torus → E) (x : Torus) : mean weight 0 f x = f x := by
  simp only [mean, zero_smul, wrap_zero, add_zero, integral_smul_const, weight,
    unitKernel.integral_normed, one_smul]

private theorem mean_integrable (hK : Continuous K) (hs : HasCompactSupport K)
    {g : Torus → E} (hg : Continuous g) (t : ℝ) (x : Torus) :
    Integrable (fun y : Vec => K y • g (x + wrap (t • y))) :=
  (hK.smul (hg.comp (continuous_const.add
    (wrap_continuous.comp (continuous_id.const_smul t))))).integrable_of_hasCompactSupport
    hs.smul_right

theorem mean_apply (hK : Continuous K) (hs : HasCompactSupport K) (hu : SmoothSlice u)
    (t : ℝ) (x : Torus) (i : Axis) : mean K t u x i = mean K t (fun y => u y i) x := by
  change (EuclideanSpace.proj i) (∫ y : Vec, K y • u (x + wrap (t • y))) = _
  rw [← (EuclideanSpace.proj i).integral_comp_comm (mean_integrable hK hs hu.continuous t x)]
  simp only [map_smul]; rfl

theorem smooth_wrap (hf : SmoothScalar f) : ContDiff ℝ ∞ (f ∘ wrap) :=
  ContDiff.comp (g := fun y => f (project y)) hf PiLp.contDiff_ofLp

private theorem dir_wrap (hf : SmoothScalar f) (j : Axis) (z : Vec) :
    dir (axis j) (f ∘ wrap) z = partialX j f (wrap z) :=
  (partialX_lift (v := f ∘ wrap) (fun _ => rfl) ((smooth_wrap hf).differentiable (by simp)) z j).symm

private theorem dir_compact (hs : HasCompactSupport K) (v : Vec) : HasCompactSupport (dir v K) :=
  HasCompactSupport.of_support_subset_isCompact hs.isCompact
    ((subset_tsupport _).trans (tsupport_dir _ _))

private theorem translate_wrap_eq (f : Torus → ℝ) (x : Torus) (y : Vec) :
    f (x + wrap y) = (f ∘ wrap) (rep x + y) := by
  rw [Function.comp_apply, wrap_add, wrap_rep]

private theorem clm_apply_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec →L[ℝ] F) (v : Vec) : L v = ∑ j, v j • L (axis j) := by
  simpa only [map_sum, map_smul] using congrArg L (axis_decomposition v).symm

private theorem mean_partial (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    (hf : SmoothScalar f) (j : Axis) (t : ℝ) (x : Torus) :
    t * mean K t (partialX j f) x = -mean (dir (axis j) K) t f x := by
  let g (y : Vec) := f (x + wrap (t • y))
  have hg_eq : g = fun z => (f ∘ wrap) (rep x + t • z) := funext fun _ => translate_wrap_eq ..
  have hg : ContDiff ℝ ∞ g :=
    hg_eq ▸ (smooth_wrap hf).comp (contDiff_const.add (contDiff_id.const_smul t))
  have hdir (y : Vec) : dir (axis j) g y = t * partialX j f (x + wrap (t • y)) := by
    rw [hg_eq, dir_shift (smooth_wrap hf), dir_wrap hf, wrap_add, wrap_rep]
  have he : (∫ y, K y * dir (axis j) g y) = -(∫ y, dir (axis j) K y * g y) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((contDiff_dir _ hK).continuous.mul hg.continuous).integrable_of_hasCompactSupport
        (dir_compact hs _).mul_right)
      ((hK.continuous.mul (contDiff_dir _ hg).continuous).integrable_of_hasCompactSupport hs.mul_right)
      ((hK.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right)
      (fun _ _ => hK.differentiable (by simp) _) (fun _ _ => hg.differentiable (by simp) _)
  simpa only [hdir, mul_left_comm _ t, integral_const_mul, mean, smul_eq_mul] using he

private theorem mean_partial_slice (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    (hu : SmoothSlice u) (j : Axis) (t : ℝ) (x : Torus) :
    t • mean K t (partialSlice j u) x = -mean (dir (axis j) K) t u x := by
  ext i
  rw [PiLp.smul_apply, PiLp.neg_apply, mean_apply hK.continuous hs (smooth_partialSlice hu j),
    mean_apply (contDiff_dir _ hK).continuous (dir_compact hs _) hu]
  exact mean_partial hK hs (hu i) j t x

end CriticalNS.HarmonicMean

namespace CriticalNS.Hill

/-!
## Green Hessian

Physical Hessian of a periodic velocity. The central term uses only the second-order mass from translations, with constants independent of the mollification width;
the constant-mode error is integrated after taking the pointwise Frobenius norm of the full third-order tensor.
-/

open Chart Bogovskii

variable {a r D : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

/-! Ordered partial derivatives, with the outermost index acting last. -/
def velocityHessian (D : ℝ) (u : Slice) (x : Torus) : TensorGradientSpace :=
  D⁻¹^2 • WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun i => partialsSlice [j,i] u x))

@[expose] def centerSecond (a : ℝ) (K : Kernel) (ξ : Vec) (j i : Axis) (x : Vec) : Vec :=
  (a^2)⁻¹ • dirs [axis j, axis i] (average K (V ξ)) (a⁻¹ • x)

@[expose] def hessianConstant : ℝ := hessian_mass.choose

theorem hessianConstant_pos : 0 < hessianConstant := hessian_mass.choose_spec.1

theorem centerSecond_integrable (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (j i : Axis) :
    Integrable (centerSecond a K ξ j i) :=
  ((hessian_mass.choose_spec.2 hξ K i j).1.comp_smul (inv_ne_zero ha.ne')).smul ((a ^ 2)⁻¹)

theorem centerSecond_mass (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (j i : Axis) :
    (∫ x in cube, ‖centerSecond a K ξ j i x‖) ≤ a * hessianConstant := by
  have hi := hessian_mass.choose_spec.2 hξ K i j
  simp only [centerSecond, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (a ^ 2)⁻¹),
    integral_const_mul]
  calc (a ^ 2)⁻¹ * ∫ x in cube, ‖dirs [axis j, axis i] (average K (V ξ)) (a⁻¹ • x)‖
      ≤ (a ^ 2)⁻¹ * ∫ x, ‖dirs [axis j, axis i] (average K (V ξ)) (a⁻¹ • x)‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (hi.1.comp_smul (inv_ne_zero ha.ne')).norm
            (ae_of_all _ fun _ => norm_nonneg _)) (by positivity)
    _ = a * ∫ x, ‖dirs [axis j, axis i] (average K (V ξ)) x‖ := by
        rw [show (∫ x, ‖dirs [axis j, axis i] (average K (V ξ)) (a⁻¹ • x)‖) =
          a ^ 3 * ∫ x, ‖dirs [axis j, axis i] (average K (V ξ)) x‖ from
          integral_scaled ha fun x => ‖dirs [axis j, axis i] (average K (V ξ)) x‖]
        field_simp
    _ ≤ a * hessianConstant := by gcongr; exact hi.2

def gradientMassCost (H : ℕ → ℝ) :=
  4*π/3 * gradientTailCost H + 9 * hessianConstant + 3 * √3 * H 2 * (1/100)^2

theorem GreenComparison.gradw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) +
      r * (∫ x, ‖velocityHessian D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      gradientMassCost H * r^2 := by
  have ha : 0 < r / D := by positivity
  have ha' : r / D ≤ 1 / 100 := (div_le_iff₀ hD).mpr (by linarith)
  have h₂ := h.nonneg ha 2; have hg := h.gradient_cost_nonneg ha
  have hunit : (∫ x, ‖velocityHessian 1 (periodVelocity (r / D) K ξ) x‖ ∂dx) ≤
      9 * (r / D * hessianConstant) + 3 * √3 * (H 2 * (r / D) ^ 3) := by
    have hi (j i : Axis) : IntegrableOn (fun x => ‖centerSecond (r / D) K ξ j i x‖) cube :=
      (centerSecond_integrable ha hξ K j i).norm.integrableOn
    have hs : IntegrableOn (fun x => ∑ j, ∑ i, ‖centerSecond (r / D) K ξ j i x‖) cube :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi j i
    have hc : IntegrableOn (fun _ : Vec => 3 * √3 * (H 2 * (r / D) ^ 3)) cube :=
      integrableOn_const (by rw [cube_volume]; simp)
    rw [integral_wrap]
    calc (∫ x in cube, ‖velocityHessian 1 (periodVelocity (r / D) K ξ) (wrap x)‖)
        ≤ ∫ x in cube, ((∑ j, ∑ i, ‖centerSecond (r / D) K ξ j i x‖) + 3 * √3 * (H 2 * (r / D) ^ 3)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (Integrable.add hs hc)
            ((ae_restrict_mem cube_measurable).mono fun x hx => by
              dsimp only
              let U : TensorGradientSpace :=
                WithLp.toLp 2 fun j => WithLp.toLp 2 fun i => centerSecond (r / D) K ξ j i x
              rw [add_comm]
              refine (norm_le_norm_sub_add _ U).trans (add_le_add ?_
                ((norm_three_le_sum U).trans (Finset.sum_le_sum fun j _ => norm_three_le_sum (U j))))
              rw [show 3 * √3 * (H 2 * (r / D) ^ 3) = √3 * (√3 * (√3 * (H 2 * (r / D) ^ 3))) by
                rw [← mul_assoc √3 √3, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring]
              refine norm_columns_le _ fun j => norm_columns_le _ fun i => ?_
              rw [PiLp.sub_apply, PiLp.sub_apply, velocityHessian, inv_one, one_pow, one_smul]
              exact h.vector [j, i] hx)
      _ = (∑ j, ∑ i, ∫ x in cube, ‖centerSecond (r / D) K ξ j i x‖) + 3 * √3 * (H 2 * (r / D) ^ 3) := by
          rw [integral_add hs hc, setIntegral_const, measureReal_def, cube_volume, ENNReal.toReal_one,
            one_smul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi j i]
          simp_rw [integral_finsetSum _ fun i _ => hi _ i]
      _ ≤ (∑ _ : Axis, ∑ _ : Axis, (r / D * hessianConstant)) + 3 * √3 * (H 2 * (r / D) ^ 3) := by
          gcongr with j _ i _; exact centerSecond_mass ha hξ K j i
      _ = 9 * (r / D * hessianConstant) + 3 * √3 * (H 2 * (r / D) ^ 3) := by simp; ring
  have hhess : (∫ x, ‖velocityHessian D (periodVelocity (r / D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      9 * hessianConstant * r + 3 * √3 * H 2 * (r ^ 3 / D ^ 2) := by
    simp_rw [show ∀ x, ‖velocityHessian D (periodVelocity (r / D) K ξ) x‖ =
      D⁻¹ ^ 2 * ‖velocityHessian 1 (periodVelocity (r / D) K ξ) x‖ from fun x => by
        rw [velocityHessian, velocityHessian, inv_one, one_pow, one_smul, norm_smul,
          Real.norm_of_nonneg (sq_nonneg _)]]
    rw [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, integral_const_mul, ← mul_assoc]
    calc D ^ 3 * D⁻¹ ^ 2 * ∫ x, ‖velocityHessian 1 (periodVelocity (r / D) K ξ) x‖ ∂dx
        ≤ D ^ 3 * D⁻¹ ^ 2 * (9 * (r / D * hessianConstant) + 3 * √3 * (H 2 * (r / D) ^ 3)) := by gcongr
      _ = 9 * hessianConstant * r + 3 * √3 * H 2 * (r ^ 3 / D ^ 2) := by field_simp
  have hfrac : (1 / (r / D + 1)) ^ 3 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  calc _ ≤ 4 * π / 3 * gradientTailCost H * r ^ 2 * (1 / (r / D + 1)) ^ 3 +
            r * (9 * hessianConstant * r + 3 * √3 * H 2 * (r ^ 3 / D ^ 2)) := by
          gcongr; exact h.gradient_mass hD hr hr' hK hξ
    _ = (4 * π / 3 * gradientTailCost H * (1 / (r / D + 1)) ^ 3 +
            9 * hessianConstant + 3 * √3 * H 2 * (r / D) ^ 2) * r ^ 2 := by ring
    _ ≤ (4 * π / 3 * gradientTailCost H * 1 +
            9 * hessianConstant + 3 * √3 * H 2 * (1 / 100) ^ 2) * r ^ 2 := by gcongr
    _ = gradientMassCost H * r ^ 2 := by unfold gradientMassCost; ring

end CriticalNS.Hill

namespace CriticalNS.HarmonicMean

open Hill Bogovskii Chart Radial

/-!
## Harmonic Scale

Derive both the harmonic mean identity and the local nonharmonic remainder from derivatives of rescaled averages.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → ℝ} {u : Slice} {K : Vec → ℝ} {t : ℝ}

theorem scale_deriv_compact [CompleteSpace E] {A : ℝ → Vec → E} {B : Vec → E}
    (hA : ContDiff ℝ ∞ A.uncurry) (hs : ∀ s y, 1 < ‖y‖ → A s y = 0)
    (hB : ∀ y, HasDerivAt (fun s => A s y) (B y) t) :
    HasDerivAt (fun s => ∫ y, A s y) (∫ y, B y) t := by
  let C := closedBall (0 : Vec) 1
  have hC : IsCompact C := isCompact_closedBall _ _
  have h₁ (s : ℝ) : (∫ y in C, A s y) = ∫ y, A s y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      hs _ _ (by simpa only [C, mem_closedBall_zero_iff, not_le] using hy)
  have h₂ : (∫ y in C, B y) = ∫ y, B y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have he : 1 < ‖y‖ := by simpa only [C, mem_closedBall_zero_iff, not_le] using hy
      have h := hB y; simp_rw [fun s => hs s y he] at h
      exact h.unique (hasDerivAt_const _ _)
  have hc : Continuous (fun p : Vec => fderiv ℝ (fun s => A s p) t) := continuous_partial_fderiv hA t
  rw [← funext h₁, ← h₂]
  refine (hasFDerivAt_integral_of_contDiffOn (x₀ := t) (μ := volume) (f := A)
    Filter.univ_mem hC hC.measure_lt_top.ne Subset.rfl (hA.of_le (by simp)).contDiffOn).hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact hC)]
  exact integral_congr_ae (ae_of_all _ fun y =>
    ((hA.comp (f := fun s : ℝ => (s, y)) (by fun_prop)).differentiable (by simp)
      t).hasFDerivAt.hasDerivAt.unique (hB y))

private theorem smooth_scale_weight (hf : SmoothScalar f) (hK : ContDiff ℝ ∞ K) (x : Torus) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec => K p.2 * f (x + wrap (p.1 • p.2))) := by
  simp_rw [translate_wrap_eq]
  exact (hK.comp contDiff_snd).mul
    ((smooth_wrap hf).comp (f := fun p : ℝ × Vec => rep x + p.1 • p.2) (by fun_prop))

private theorem smooth_mean (hf : SmoothScalar f) (hK : ContDiff ℝ ∞ K)
    (hs : HasCompactSupport K) (x : Torus) : ContDiff ℝ ∞ (fun t => mean K t f x) := by
  rw [show (fun t => mean K t f x) = fun t => ∫ y in tsupport K, K y * f (x + wrap (t • y)) from
    funext fun t => (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]).symm]
  exact ContDiff.parametric_integral (μ := volume) hs.isCompact Subset.rfl
    hs.isCompact.measure_lt_top.ne (smooth_scale_weight hf hK x)

private theorem smooth_mean_slice (hu : SmoothSlice u) (hK : ContDiff ℝ ∞ K)
    (hs : HasCompactSupport K) (x : Torus) : ContDiff ℝ ∞ (fun t => mean K t u x) :=
  (contDiff_piLp 2).mpr fun i => by
    simp only [mean_apply hK.continuous hs hu]; exact smooth_mean (hu i) hK hs x

private theorem mean_sub (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    mean weight t f x - f x = ∫ a in (0:ℝ)..t, a * mean potential a (laplacianX f) x := by
  have hderiv (a : ℝ) :
      HasDerivAt (fun s => mean weight s f x) (a * mean potential a (laplacianX f) x) a := by
    have hlap : a * mean potential a (laplacianX f) x =
        ∫ y, ∑ j, (weight y * y j) • partialX j f (x + wrap (a • y)) := by
      have hj (j : Axis) : Integrable (fun y => (weight y * y j) • partialX j f (x + wrap (a • y))) :=
        mean_integrable (weight_smooth.continuous.mul (EuclideanSpace.proj j).continuous)
          weight_compact.mul_right (hf.partialX j).continuous a x
      rw [integral_finsetSum _ fun j _ => hj j]
      simp only [mean, laplacianX, Finset.smul_sum]
      rw [integral_finsetSum _ fun j _ => mean_integrable potential_smooth.continuous
        potential_compact ((hf.partialX j).partialX j).continuous a x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change a * mean potential a (partialX j (partialX j f)) x = _
      rw [mean_partial potential_smooth potential_compact (hf.partialX j), mean, ← integral_neg]
      simp only [dir_potential, inner_axis, smul_eq_mul, neg_mul, neg_neg]
    rw [hlap]
    refine scale_deriv_compact (A := fun s y => weight y * f (x + wrap (s • y)))
      (smooth_scale_weight hf weight_smooth x)
      (fun _ y hy => by rw [zero_outside weight_tsupport.subset hy, zero_mul]) fun y => ?_
    have hpt : HasDerivAt (fun s => f (x + wrap (s • y)))
        (∑ j, y j * partialX j f (x + wrap (a • y))) a := by
      rw [show (fun s : ℝ => f (x + wrap (s • y))) = fun s => (f ∘ wrap) (rep x + s • y) from
        funext fun s => translate_wrap_eq f x (s • y)]
      refine (((smooth_wrap hf).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
        (by simpa only [one_smul] using ((hasDerivAt_id' a).smul_const y).const_add (rep x))).congr_deriv ?_
      change fderiv ℝ (f ∘ wrap) (rep x + a • y) y = _
      rw [clm_apply_eq_sum]
      exact Finset.sum_congr rfl fun j _ => by
        change y j * dir (axis j) (f ∘ wrap) _ = _; rw [dir_wrap hf, wrap_add, wrap_rep]
    refine (hpt.const_mul (weight y)).congr_deriv ?_
    simp only [Finset.mul_sum, smul_eq_mul, mul_assoc]
  have hc := (smooth_mean (smooth_laplacianX hf) potential_smooth potential_compact x).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hderiv a)
    ((continuous_id'.mul hc).intervalIntegrable _ _), mean_zero]

private theorem mean_sub_slice (hu : SmoothSlice u) (t : ℝ) (x : Torus) :
    mean weight t u x - u x = ∫ a in (0:ℝ)..t, a • mean potential a (laplacianSlice u) x := by
  ext i
  have hc := (smooth_mean_slice (smooth_laplacianSlice hu) potential_smooth potential_compact x).continuous
  have hi : IntervalIntegrable (fun a => a • mean potential a (laplacianSlice u) x) volume 0 t :=
    (continuous_id'.smul hc).intervalIntegrable _ _
  rw [PiLp.sub_apply, mean_apply weight_smooth.continuous weight_compact hu, mean_sub (hu i)]
  change _ = (EuclideanSpace.proj i) (∫ a in (0:ℝ)..t, a • mean potential a (laplacianSlice u) x)
  rw [← (EuclideanSpace.proj i).intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun a _ => ?_
  change a * _ = a * mean potential a (laplacianSlice u) x i
  rw [mean_apply potential_smooth.continuous potential_compact (smooth_laplacianSlice hu)]; rfl

private theorem flatDist_scale (x : Torus) (y : Vec) {a : ℝ} (ha : 0 ≤ a) :
    flatDist (x + wrap (a • y)) x ≤ a * ‖y‖ := by
  rw [← flatDist_sub _ _ x, add_sub_cancel_left, sub_self]
  simpa only [wrap_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg ha] using
    Rotations.flatDist_wrap_le (a • y) 0

private theorem norm_mean_local (hK : Continuous K) (hc : HasCompactSupport K)
    (hs : ∀ y, 1 ≤ ‖y‖ → K y = 0) {g : Torus → E} {x : Torus} {a M : ℝ} (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖g z‖ ≤ M) (ha : a ∈ Icc 0 t) :
    ‖mean K a g x‖ ≤ mass K * M := by
  rw [mean, mass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hK.integrable_of_hasCompactSupport hc).norm.mul_const M)
    (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · gcongr
    exact h _ ((flatDist_scale x y ha.1).trans_lt
      (calc a * ‖y‖ ≤ t * ‖y‖ := by gcongr; exact ha.2
        _ < t := mul_lt_of_lt_one_right ht hy))
  · rw [hs y hy, norm_zero, zero_mul, zero_mul]

private theorem harmonic_mean (hf : SmoothScalar f) {x : Torus} (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) : mean weight t f x = f x := by
  rw [← sub_eq_zero, mean_sub hf]
  refine (intervalIntegral.integral_congr fun a ha => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le ht.le] at ha
  have h0 : mean potential a (laplacianX f) x = 0 := norm_le_zero_iff.mp <|
    (norm_mean_local potential_smooth.continuous potential_compact (fun _ => potential_zero)
      ht (M := 0) (fun z hz => by simp [h z hz]) ha).trans_eq (mul_zero _)
  simp [h0]

end

/-!
## Harmonic Direction

Arbitrary directional derivatives of a function harmonic on a ball transfer directly onto the fixed smooth kernel.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → ℝ} {u : Slice} {K : Vec → ℝ} {t : ℝ} {x : Torus}

theorem laplacian_partial (hf : SmoothScalar f) (i : Axis) :
    laplacianX (partialX i f) = partialX i (laplacianX f) := by
  unfold laplacianX
  rw [partialX_sum Finset.univ (g := fun j => partialX j (partialX j f))
    fun j _ => (hf.partialX j).partialX j]
  funext z
  exact Finset.sum_congr rfl fun j _ => by
    rw [partialX_comm (hf.partialX j) i j, partialX_comm hf i j]

private theorem partial_vanish (h : ∀ z, flatDist z x < t → f z = 0) (i : Axis)
    {z : Torus} (hz : flatDist z x < t) : partialX i f z = 0 := by
  have hs : tsupport f ⊆ {y | t ≤ flatDist y x} := closure_minimal
    (fun y hy => le_of_not_gt fun he => hy (h y he))
    (isClosed_le continuous_const (continuous_flatDist x))
  exact partialX_of_notMem_tsupport (fun hm => hz.not_ge (hs hm)) i

private theorem partial_slice_vanish (h : ∀ z, flatDist z x < t → u z = 0) (i : Axis)
    {z : Torus} (hz : flatDist z x < t) : partialSlice i u z = 0 := by
  ext j; rw [partialSlice_apply, PiLp.zero_apply]
  exact partial_vanish (fun z hz => by rw [h z hz, PiLp.zero_apply]) i hz

private theorem mean_dir_axis_sum [CompleteSpace E] (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    {g : Torus → E} (hg : Continuous g) (v : Vec) (t : ℝ) (x : Torus) :
    mean (dir v K) t g x = ∑ j, v j • mean (dir (axis j) K) t g x := by
  have hd (y : Vec) : dir v K y = ∑ j, v j * dir (axis j) K y := by
    simpa only [dir, smul_eq_mul] using clm_apply_eq_sum (fderiv ℝ K y) v
  simp only [mean, hd, Finset.sum_smul, mul_smul]
  rw [integral_finsetSum _ fun j _ =>
    show Integrable (fun y => v j • dir (axis j) K y • g (x + wrap (t • y))) from
      (mean_integrable (contDiff_dir (axis j) hK).continuous (dir_compact hs _) hg t x).smul (v j)]
  simp only [integral_smul]

end

/-!
## Harmonic Jets

Transfer all coordinate derivatives onto the fixed kernel by integrating by parts in reverse order, using only the integral of the k-th derivative of the fixed kernel.
-/

section

variable {f : Torus → ℝ} {K : Vec → ℝ} {x : Torus} {t M : ℝ}

@[expose] def jetMass (k : ℕ) := mass (iteratedFDeriv ℝ k weight)

theorem jetMass_nonneg (k : ℕ) : 0 ≤ jetMass k := integral_nonneg fun _ => norm_nonneg _

private theorem harmonic_jets (hf : SmoothScalar f) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0)
    (hb : ∀ z, flatDist z x ≤ t → ‖f z‖ ≤ M) (js : List Axis) :
    t^js.length * ‖partials js f x‖ ≤ jetMass js.length * M := by
  have hlap : ∀ z, flatDist z x < t → laplacianX (partials js f) z = 0 := by
    induction js with
    | nil => exact h
    | cons j js ih =>
      rw [partials_cons, laplacian_partial (hf.partials js)]
      exact fun z hz => partial_vanish ih j hz
  have hmp : ∀ {K : Vec → ℝ}, ContDiff ℝ ∞ K → HasCompactSupport K →
      (-t) ^ js.length * mean K t (partials js f) x = mean (dirs (js.reverse.map axis) K) t f x := by
    have dirs_last (K : Vec → ℝ) (l : List Vec) (v : Vec) : dirs (l ++ [v]) K = dirs l (dir v K) := by
      induction l with
      | nil => rfl
      | cons w l ih => simp [dirs_cons, ih]
    clear hlap
    induction js with
    | nil => intro K _ _; simp [dirs_nil]
    | cons j js ih =>
      intro K hK hs
      rw [List.length_cons, pow_succ, mul_assoc, partials_cons, neg_mul,
        mean_partial hK hs (hf.partials js), neg_neg,
        List.reverse_cons, List.map_append, List.map_singleton, dirs_last]
      exact ih (contDiff_dir _ hK) (dir_compact hs _)
  have he := hmp weight_smooth weight_compact
  rw [harmonic_mean (hf.partials js) ht hlap] at he
  let l := js.reverse.map axis
  have hc : 0 ≤ M := (norm_nonneg _).trans (hb x (by rw [flatDist_self]; exact ht.le))
  have hi : Integrable (iteratedFDeriv ℝ l.length weight) :=
    integrable_supported (weight_smooth.continuous_iteratedFDeriv (by simp))
      ((tsupport_iteratedFDeriv_subset _).trans weight_tsupport.subset)
  rw [← Real.norm_of_nonneg ht.le, ← norm_neg, ← norm_pow, ← norm_mul, he, mean,
    show js.length = l.length by simp [l], jetMass, mass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · gcongr
    · exact norm_dirs_unit weight_smooth (fun v hv => axes_norm_le v (map_axes_mem _ v hv)) y
    · exact hb _ ((flatDist_scale x y ht.le).trans (mul_le_of_le_one_right ht.le hy))
  · rw [zero_outside ((tsupport_dirs _ _).trans weight_tsupport.subset) hy, norm_zero, zero_mul]
    positivity

end

/-!
## Harmonic Remainder

Local Poisson remainder: the gradient acts only on the fixed kernel, and the source need only be pointwise bounded on the open ball.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Slice} {K : Vec → ℝ} {t a M : ℝ} {x : Torus}

theorem norm_slice_le_mean (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M) :
    ‖u x‖ ≤ ‖mean weight t u x‖ + t^2/2 * (mass potential * M) := by
  calc ‖u x‖ ≤ ‖mean weight t u x‖ + ‖mean weight t u x - u x‖ :=
        (norm_le_norm_sub_add _ _).trans_eq (by rw [norm_sub_rev, add_comm])
    _ ≤ ‖mean weight t u x‖ + t ^ 2 / 2 * (mass potential * M) := by
        gcongr
        rw [mean_sub_slice hu]
        refine (intervalIntegral.norm_integral_le_of_norm_le ht.le
          (g := fun a => a * (mass potential * M)) (ae_of_all _ fun a ha => ?_)
          ((by fun_prop : Continuous fun a : ℝ => a * (mass potential * M)).intervalIntegrable _ _)).trans_eq ?_
        · rw [norm_smul, Real.norm_of_nonneg ha.1.le]
          have ha0 : 0 ≤ a := ha.1.le
          gcongr
          exact norm_mean_local potential_smooth.continuous potential_compact
            (fun _ => potential_zero) ht h (Ioc_subset_Icc_self ha)
        · rw [intervalIntegral.integral_mul_const, integral_id]; ring

theorem norm_direction_le_mean (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M) (v : Vec) :
    t * ‖fderiv ℝ (u ∘ wrap) (rep x) v‖ ≤
      ‖mean (dir v weight) t u x‖ + t^2 * (mass (dir v potential) * M) := by
  have hdir : t • fderiv ℝ (u ∘ wrap) (rep x) v = -mean (dir v weight) t u x +
      t • ∫ a in (0:ℝ)..t, mean (dir v potential) a (laplacianSlice u) x := by
    have hcoord (j : Axis) : t • partialSlice j u x = -mean (dir (axis j) weight) t u x +
        t • ∫ a in (0:ℝ)..t, mean (dir (axis j) potential) a (laplacianSlice u) x := by
      have hlap : laplacianSlice (partialSlice j u) = partialSlice j (laplacianSlice u) := by
        ext z k; simp only [laplacianSlice_apply, partialSlice_apply, laplacian_partial (hu k)]
      have he := mean_sub_slice (smooth_partialSlice hu j) t x
      simp only [hlap, mean_partial_slice potential_smooth potential_compact (smooth_laplacianSlice hu),
        intervalIntegral.integral_neg] at he
      rw [← mean_partial_slice weight_smooth weight_compact hu, ← smul_add]
      exact congrArg (t • ·) (by rw [sub_eq_iff_eq_add.mp he]; abel)
    have hi (j : Axis) : Continuous fun a =>
        v j • mean (dir (axis j) potential) a (laplacianSlice u) x :=
      (smooth_mean_slice (smooth_laplacianSlice hu) (contDiff_dir (axis j) potential_smooth)
        (dir_compact potential_compact _) x).continuous.const_smul (v j)
    simp only [mean_dir_axis_sum weight_smooth weight_compact hu.continuous v,
      mean_dir_axis_sum potential_smooth potential_compact (smooth_laplacianSlice hu).continuous v]
    rw [clm_apply_eq_sum, intervalIntegral.integral_finsetSum (f := fun j a =>
        v j • mean (dir (axis j) potential) a (laplacianSlice u) x)
        (fun j _ => (hi j).intervalIntegrable _ _),
      Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_comm t, fderiv_wrap_axis hu, wrap_rep, hcoord,
        smul_add, smul_neg, intervalIntegral.integral_smul, smul_comm t]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun a => mean (dir v potential) a (laplacianSlice u) x) fun a ha =>
      norm_mean_local (contDiff_dir _ potential_smooth).continuous (dir_compact potential_compact _)
        (fun _ hy => by rw [dir_potential, weight_zero hy, neg_zero, zero_mul]) ht h
        (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht.le] at ha))
  rw [sub_zero, abs_of_nonneg ht.le] at he
  calc t * ‖fderiv ℝ (u ∘ wrap) (rep x) v‖
      = ‖t • fderiv ℝ (u ∘ wrap) (rep x) v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    _ ≤ ‖-mean (dir v weight) t u x‖ +
        ‖t • ∫ a in (0:ℝ)..t, mean (dir v potential) a (laplacianSlice u) x‖ := by
      rw [hdir]; exact norm_add_le _ _
    _ = ‖mean (dir v weight) t u x‖ +
        t * ‖∫ a in (0:ℝ)..t, mean (dir v potential) a (laplacianSlice u) x‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    _ ≤ ‖mean (dir v weight) t u x‖ + t * (mass (dir v potential) * M * t) := by gcongr
    _ = ‖mean (dir v weight) t u x‖ + t ^ 2 * (mass (dir v potential) * M) := by ring

end

/-!
## Harmonic Profile

Annular integral representation of rescaled kernels and local averages, retaining the exact scaling before normalizing by volume.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → E} {K : Vec → ℝ} {t : ℝ}

@[expose] def profile (K : Vec → ℝ) (t : ℝ) (x z : Torus) : ℝ :=
  period (scaled t K) (z + -x)

private theorem scaled_support (ht : 0 < t) (hs : tsupport K ⊆ closedBall 0 1) :
    tsupport (scaled t K) ⊆ closedBall 0 t := by
  simpa only [mul_one] using tsupport_scaled_subset ht hs

private theorem scaled_smooth (t : ℝ) (hK : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (scaled t K) :=
  hK.comp (contDiff_id.const_smul _)

private theorem profile_eq (ht : 0 < t) (ht' : t < 1/2) (hs : tsupport K ⊆ closedBall 0 1)
    (x z : Torus) : profile K t x z = K (t⁻¹ • rep (z - x)) := by
  rw [profile, period_eq_rep ht' (scaled_support ht hs), sub_eq_add_neg]; rfl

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
    scaled_deriv (hK.differentiable (by simp)), smul_eq_mul,
    period_eq_rep ht' (scaled_support ht ((tsupport_dir _ _).trans hs))]
  rfl

private theorem integral_profile_smul (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (f : Torus → E) (x : Torus) :
    (∫ z, profile K t x z • f z ∂dx) = t^3 • mean K t f x := by
  have he := integral_scaled ht (fun y : Vec => K y • f (x + wrap (t • y)))
  have hc := integral_local_rep (g := scaled t (fun y : Vec => K y • f (x + wrap (t • y))))
    ht' fun y hy => by
      have hm : K (t⁻¹ • y) = 0 := zero_outside (scaled_support ht hs) hy
      simp only [scaled, hm, zero_smul]
  rw [← integral_add_left_eq_self (fun z => profile K t x z • f z) x]
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (hc.trans he)
  simp only [profile_eq ht ht' hs, add_sub_cancel_left, scaled, smul_inv_smul₀ ht.ne', wrap_rep]

private theorem integral_profile_comp {φ : ℝ → ℝ} (hφ : φ 0 = 0)
    (ht : 0 < t) (ht' : t < 1/2) (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) :
    (∫ z, φ (profile K t x z) ∂dx) = t^3 * ∫ y, φ (K y) := by
  have hn := (tsupport_comp_subset hφ K).trans hs
  simpa only [profile_eq ht ht' hn, profile_eq ht ht' hs, mean, smul_eq_mul, mul_one,
    Function.comp_apply] using integral_profile_smul ht ht' hn (fun _ => (1 : ℝ)) x

@[expose] def profileL2 (K : Vec → ℝ) := Real.sqrt (∫ y, ‖K y‖^2)

def localScale (t : ℝ) (f : Torus → E) :=
  Real.sqrt (∫ z, ‖f z‖^2 ∂dx) / Real.sqrt (t^3)

theorem profileL2_nonneg (K : Vec → ℝ) : 0 ≤ profileL2 K := Real.sqrt_nonneg _

private theorem norm_mean_le_sq (ht : 0 < t) (ht' : t < 1/2)
    (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) (hf : Continuous f) (x : Torus) :
    ‖mean K t f x‖ ≤ profileL2 K * localScale t f := by
  have hp : MemLp (profile K t x) 2 dx :=
    (profile_smooth ht ht' hK hs x).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfm : MemLp f 2 dx := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht3 : 0 < t ^ 3 := by positivity
  have hcs : ‖t ^ 3 • mean K t f x‖ ≤
      √(∫ z, ‖profile K t x z‖ ^ 2 ∂dx) * √(∫ z, ‖f z‖ ^ 2 ∂dx) := by
    rw [← integral_profile_smul ht ht' hs,
      ← eLpNorm_two_toReal_sq_eq_integral hp, Real.sqrt_sq eLpNorm_toReal_nonneg,
      ← eLpNorm_two_toReal_sq_eq_integral hfm, Real.sqrt_sq eLpNorm_toReal_nonneg]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_smul] using integral_norm_mul_le_eLpNorm_two hp hfm
  rw [integral_profile_comp (φ := fun c => ‖c‖ ^ 2) (by simp) ht ht' hs,
    norm_smul, Real.norm_of_nonneg ht3.le, Real.sqrt_mul ht3.le] at hcs
  refine (mul_le_mul_iff_right₀ ht3).mp (hcs.trans_eq ?_)
  unfold profileL2 localScale
  have hs0 : 0 < √(t ^ 3) := by positivity
  field_simp
  rw [Real.sq_sqrt ht3.le]

end

/-!
## Harmonic Patch

Embed a Euclidean locally harmonic field into a fixed small ball on the unit torus; after translation, take Euclidean derivatives directly inside the ball so the coordinate cutoff never meets the evaluation point.
-/

section

variable {f : Vec → ℝ} {x y : Vec} {t M : ℝ}

def cutPatch (f : Vec → ℝ) (x : Vec) (y : Vec) := shell (1/3) (1/12) y * f (x+y)
def patch (f : Vec → ℝ) (x : Vec) := period (cutPatch f x)

private theorem cutPatch_support (f : Vec → ℝ) (x : Vec) :
    tsupport (cutPatch f x) ⊆ closedBall 0 (1/3+1/12:ℝ) :=
  (tsupport_mul_subset_left (f := shell (1/3) (1/12))).trans (shell_support (by norm_num))

private theorem patch_smooth (hf : ContDiff ℝ ∞ f) (x : Vec) : SmoothScalar (patch f x) :=
  contDiff_local_period (by norm_num : (1/3+1/12:ℝ) < 1/2) (cutPatch_support _ _)
    ((shell_smooth (by norm_num) (by norm_num)).mul (hf.comp (contDiff_const.add contDiff_id)))

private theorem patch_eq (f : Vec → ℝ) (x : Vec) (hy : ‖y‖ < 1/3) :
    patch f x (wrap y) = f (x+y) := by
  rw [patch, period_eq_rep (by norm_num : (1/3+1/12:ℝ) < 1/2) (cutPatch_support _ _),
    rep_wrap (cube_of_norm_lt (by linarith)), cutPatch, shell_one (by norm_num) hy.le, one_mul]

private theorem patch_partials (hf : ContDiff ℝ ∞ f) (x : Vec) (js : List Axis) (hy : ‖y‖ < 1/3) :
    partials js (patch f x) (wrap y) = dirs (js.map axis) f (x+y) := by
  induction js generalizing y with
  | nil => exact patch_eq f x hy
  | cons i js ih =>
    have h : partials js (patch f x) ∘ wrap =ᶠ[𝓝 y]
        fun z => dirs (js.map axis) f (x + (1 : ℝ) • z) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy)] with z hz
      rw [one_smul]; exact ih hz
    rw [partials_cons, ← dir_wrap ((patch_smooth hf x).partials js), dir, h.fderiv_eq,
      ← dir, dir_shift (contDiff_dirs hf _), one_smul, one_mul, List.map_cons, dirs_cons]

@[expose] def euclideanLaplace (f : Vec → ℝ) (x : Vec) :=
  ∑ i, dir (axis i) (dir (axis i) f) x

private theorem patch_harmonic (hf : ContDiff ℝ ∞ f) (ht' : t < 1/3)
    (h : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0)
    {z : Torus} (hz : flatDist z 0 < t) : laplacianX (patch f x) z = 0 := by
  have hy : ‖rep z‖ < 1 / 3 := by rw [rep_norm]; exact hz.trans ht'
  rw [← h (rep z) (by rwa [rep_norm])]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [wrap_rep, partials_cons, partials_nil, List.map_cons, List.map_nil,
      dirs_cons, dirs_nil] using patch_partials hf x [i, i] hy

theorem euclidean_jets (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (ht' : t < 1/3)
    (h : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0)
    (hb : ∀ y : Vec, ‖y‖ ≤ t → ‖f (x+y)‖ ≤ M) (js : List Axis) :
    t^js.length * ‖dirs (js.map axis) f x‖ ≤ jetMass js.length * M := by
  have he := patch_partials hf x js (show ‖(0 : Vec)‖ < 1 / 3 by norm_num)
  rw [wrap_zero, add_zero] at he; rw [← he]
  refine harmonic_jets (patch_smooth hf x) ht (fun _ => patch_harmonic hf ht' h) (fun z hz => ?_) js
  have hi : ‖rep z‖ ≤ t := by rwa [rep_norm]
  have hp := patch_eq f x (hi.trans_lt ht'); rw [wrap_rep] at hp; rw [hp]; exact hb _ hi

private theorem euclidean_mean (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (ht' : t < 1/3)
    (h : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0) :
    (∫ y, weight y * f (x + t • y)) = f x := by
  have he := harmonic_mean (patch_smooth hf x) ht fun _ => patch_harmonic hf ht' h
  have hx := patch_eq f x (show ‖(0 : Vec)‖ < 1 / 3 by norm_num)
  rw [wrap_zero, add_zero] at hx
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (he.trans hx)
  rw [zero_add, smul_eq_mul]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · rw [patch_eq f x (by rw [norm_smul, Real.norm_of_nonneg ht.le]; exact (mul_le_of_le_one_right ht.le hy).trans_lt ht')]
  · rw [zero_outside weight_tsupport.subset hy, zero_mul, zero_mul]

private theorem harmonic_of_gradient_div {F : Axis → Vec → ℝ} {G : Vec → ℝ} {c : Axis → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) (hG : ContDiff ℝ ∞ G)
    (hg : ∀ i, F i =ᶠ[𝓝 x] fun y => dir (axis i) G y - c i)
    (hd : ∀ y, ∑ j, dir (axis j) (F j) y = 0) (i : Axis) :
    euclideanLaplace (F i) x = 0 := by
  have hsum : ∑ j, dir (axis i) (dir (axis j) (F j)) x = 0 := by
    have h0 : dir (axis i) (∑ j, dir (axis j) (F j)) x = 0 := by
      rw [show (∑ j, dir (axis j) (F j)) = 0 from funext fun y => by simpa using hd y]; simp [dir]
    simpa only [dir, fderiv_sum fun j _ => (contDiff_dir (axis j) (hf j)).differentiable (by simp) x,
      sum_apply] using h0
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum
  have hs : dir (axis j) (F i) =ᶠ[𝓝 x] dir (axis i) (F j) :=
    ((hg i).eventuallyEq_nhds.and (hg j).eventuallyEq_nhds).mono fun y ⟨hi, hj⟩ => by
      change fderiv ℝ (F i) y (axis j) = fderiv ℝ (F j) y (axis i)
      rw [hi.fderiv_eq, hj.fderiv_eq, fderiv_sub_const, fderiv_sub_const]
      exact congrFun (dir_comm hG (axis j) (axis i)) y
  rw [dir_comm (hf j)]
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (axis j)) hs.fderiv_eq

end

/-!
## Harmonic Outer

Deduce velocity and physical gradient bounds on the outer ball from local harmonicity.
-/

section

variable {u : Slice} {t D R ρ : ℝ} {x : Torus}

@[expose] def gradL2 (K : Vec → ℝ) := √(∑ j, profileL2 (dir (axis j) K)^2)

theorem gradL2_nonneg (K : Vec → ℝ) : 0 ≤ gradL2 K := Real.sqrt_nonneg _

theorem gradient_of_coordinate (hD : 0 < D) (ht : 0 < t) (C : Axis → ℝ)
    (h : ∀ i, t * ‖partialSlice i u x‖ ≤ C i) :
    D * t * ‖spatialGradient D u x‖ ≤ √(∑ i, (C i)^2) := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [mul_pow, spatialGradient_norm_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← mul_assoc, mul_pow, mul_right_comm (D ^ 2), ← mul_pow, mul_inv_cancel₀ hD.ne', one_pow,
    one_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (h i) _

variable [CriticalNS.Scale.Exponents]

@[expose] def outerConstant (n : ℕ) :=
  (profileL2 weight + (zeta n)⁻¹ * gradL2 weight) / √((zeta n)^3)

theorem outerConstant_nonneg (n : ℕ) : 0 ≤ outerConstant n := by
  have := profileL2_nonneg weight; have := gradL2_nonneg weight
  unfold outerConstant; positivity

theorem vouter_energy (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hu : SmoothSlice u)
    (hd : divergenceX u = 0)
    (hs : ∀ z, layer n R 1 / D < flatDist z 0 → curlX u z = 0)
    (hx : layer n R 2 ≤ D * flatDist x 0) {A : ℝ}
    (hA : D^3 * (∫ z, ‖u z‖^2 ∂dx) ≤ A * R) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤ outerConstant n * √A / R := by
  have hD0 : 0 < D := by linarith
  have hz : 0 < zeta n := by positivity
  set s := zeta n * R / D
  have hs0 : 0 < s := by positivity
  have hb : s < 1 / 2 := (div_le_div_of_nonneg_right (by
    simpa only [sub_zero, one_mul] using
      (layer_width n hR (i := 0) (j := 1) le_rfl (by norm_num) (by norm_num)).2.trans
        ((layer_strict n hR).monotone (by norm_num : (0 : ℝ) ≤ 1))) hD0.le).trans_lt
    (layer_small n hR hD (i := 1) (by norm_num) (by norm_num))
  have h0 : ∀ z, flatDist z x < s → ‖laplacianSlice u z‖ ≤ 0 := fun z hz' => by
    suffices laplacianSlice u z = 0 by simp [this]
    apply laplacianSlice_outside hu hd hs
    rw [flatDist_comm, lt_div_iff₀' hD0] at hz'; rw [div_lt_iff₀ hD0]
    linarith [mul_le_mul_of_nonneg_left (flatDist_triangle x z 0) hD0.le, layer_gap n R 1 2]
  have hu0 : ‖u x‖ ≤ profileL2 weight * localScale s u :=
    ((norm_slice_le_mean hu hs0 h0).trans_eq (by ring)).trans
      (norm_mean_le_sq hs0 hb weight_smooth weight_tsupport.subset hu.continuous x)
  have hg : D * s * ‖spatialGradient D u x‖ ≤ gradL2 weight * localScale s u := by
    refine (gradient_of_coordinate hD0 hs0
      (fun i => profileL2 (dir (axis i) weight) * localScale s u) fun i => ?_).trans_eq ?_
    · rw [← wrap_rep x, ← fderiv_wrap_axis hu]
      exact ((norm_direction_le_mean hu hs0 h0 (axis i)).trans_eq (by ring)).trans
        (norm_mean_le_sq hs0 hb (contDiff_dir _ weight_smooth)
          ((tsupport_dir _ _).trans weight_tsupport.subset) hu.continuous x)
    · simp only [mul_pow, ← Finset.sum_mul, Real.sqrt_mul' _ (sq_nonneg _),
        Real.sqrt_sq (by unfold localScale; positivity : 0 ≤ localScale s u), gradL2]
  have hloc : localScale s u ≤ √A / (R * √((zeta n) ^ 3)) := by
    calc localScale s u
        = √(D ^ 3 * ∫ z, ‖u z‖ ^ 2 ∂dx) / √((zeta n * R) ^ 3) := by
          rw [localScale, div_pow, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
          field_simp
      _ ≤ √(A * R) / √((zeta n * R) ^ 3) := by gcongr
      _ = √A / (R * √((zeta n) ^ 3)) := by
          rw [mul_pow, Real.sqrt_mul' A hR.le, Real.sqrt_mul (by positivity),
            show R ^ 3 = R ^ 2 * R from pow_succ _ 2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]
          field_simp
  have hpl := profileL2_nonneg weight; have hgl := gradL2_nonneg weight
  calc ‖u x‖ + R * ‖spatialGradient D u x‖
      = ‖u x‖ + (zeta n)⁻¹ * (D * s * ‖spatialGradient D u x‖) := by simp only [s]; field_simp
    _ ≤ (profileL2 weight + (zeta n)⁻¹ * gradL2 weight) * localScale s u := by
        rw [add_mul, mul_assoc (zeta n)⁻¹]; gcongr
    _ ≤ (profileL2 weight + (zeta n)⁻¹ * gradL2 weight) * (√A / (R * √((zeta n) ^ 3))) := by gcongr
    _ = outerConstant n * √A / R := by unfold outerConstant; ring

end

/-!
## Harmonic Annulus

Two-scale mean: since the fixed kernel is constant on the half-ball, subtracting the dilated kernel yields a nonnegative annular weight of mass 7/8, transmitting upper bounds inward without constant loss.
-/

section

private theorem weight_plateau {x : Vec} (hx : ‖x‖ ≤ 1/2) : weight x = 1 / ∫ y, unitKernel.raw y := by
  unfold weight Kernel.normed; congr 1
  change radialShape ((1 : ℝ)⁻¹ • x) = 1
  rw [inv_one, one_smul, radialShape]
  apply (ContDiffBumpBase.ofInnerProductSpace Vec).eq_one 2 (by norm_num)
  simp [norm_smul]; linarith

def annulus (x : Vec) := weight x - weight ((2:ℝ) • x)

private theorem annulus_nonneg (x : Vec) : 0 ≤ annulus x := by
  apply sub_nonneg.mpr
  rcases le_or_gt ‖x‖ (1 / 2) with hx | hx
  · rw [weight_plateau hx]
    exact div_le_div_of_nonneg_right ((ContDiffBumpBase.ofInnerProductSpace Vec).mem_Icc 2 _).2
      (integral_nonneg unitKernel.nonneg)
  · rw [weight_zero (x := (2 : ℝ) • x) (by simp [norm_smul]; linarith)]
    exact unitKernel.nonneg_normed x

private theorem annulus_region {x : Vec} (h : annulus x ≠ 0) : 1/4 < ‖x‖ ∧ ‖x‖ < 1 := by
  have hi : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by simp [norm_smul]
  constructor <;> by_contra! hx <;> apply h
  · rw [annulus, weight_plateau (by linarith), weight_plateau (by linarith), sub_self]
  · rw [annulus, weight_zero hx, weight_zero (by linarith), sub_self]

theorem euclidean_annulus {f : Vec → ℝ} {x : Vec} {C t : ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : 0 < t) (ht' : t < 1/3) (hh : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0)
    (hb : ∀ y : Vec, t/4 < ‖y‖ → ‖y‖ < t → ‖f (x+y)‖ ≤ C) : ‖f x‖ ≤ C := by
  let g (y : Vec) := f (x + t • y)
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hdbl (q : Vec → ℝ) : (∫ y, q ((2 : ℝ) • y)) = (1 / 8 : ℝ) * ∫ y, q y := by
    convert integral_scaled (show (0 : ℝ) < 1 / 2 by norm_num) q using 1 <;>
      norm_num [scaled, smul_eq_mul]
  have h₁ : (∫ y, weight y * g y) = f x := euclidean_mean hf ht ht' hh
  have h₂ : (∫ y, weight y * g ((2 : ℝ)⁻¹ • y)) = f x := by
    simpa only [g, smul_smul, ← div_eq_mul_inv] using
      euclidean_mean hf (half_pos ht) (by linarith) fun y hy => hh y (by linarith)
  have hi : Integrable (fun y => weight y * g y) :=
    (weight_smooth.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport weight_compact.mul_right
  have hj : Integrable (fun y => weight y * g ((2 : ℝ)⁻¹ • y)) :=
    (weight_smooth.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport weight_compact.mul_right
  have hk : Integrable (fun y => weight ((2 : ℝ) • y) * g y) := by
    simpa only [Function.comp_def, inv_smul_smul₀ h2ne] using hj.comp_smul h2ne
  have hw : Integrable weight := unitKernel.integrable_normed
  have ha_mass : (∫ y, annulus y) = 7 / 8 := by
    simp_rw [annulus]
    rw [integral_sub hw (hw.comp_smul h2ne), hdbl weight, weight, unitKernel.integral_normed]; norm_num
  have he : (∫ y, weight ((2 : ℝ) • y) * g y) = (1 / 8 : ℝ) * f x := by
    simpa only [inv_smul_smul₀ h2ne, h₂] using hdbl fun y => weight y * g ((2 : ℝ)⁻¹ • y)
  have hd : (∫ y, annulus y * g y) = (7 / 8 : ℝ) * f x := by
    simp_rw [annulus, sub_mul]; rw [integral_sub hi hk, h₁, he]; ring
  have hbound : ‖∫ y, annulus y * g y‖ ≤ ∫ y, annulus y * C := by
    refine norm_integral_le_of_norm_le ((hw.sub (hw.comp_smul h2ne)).mul_const C) (ae_of_all _ fun y => ?_)
    have hnn := annulus_nonneg y
    rw [norm_mul, Real.norm_of_nonneg hnn]
    by_cases hy : annulus y = 0
    · simp [hy]
    have hreg := annulus_region hy
    have hty : ‖t • y‖ = t * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    gcongr
    exact hb (t • y) (by rw [hty]; nlinarith [hreg.1]) (by rw [hty]; exact mul_lt_of_lt_one_right ht hreg.2)
  rw [hd, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8),
    integral_mul_const, ha_mass] at hbound
  linarith

/-!
## Harmonic Bump

Mean-zero Leray projection of the rescaled test kernel, controlled via L² contraction and the local Laplacian.
-/

variable {u : Slice} {K : Vec → ℝ} {t M : ℝ} {x : Torus}

/-! Second-derivative bounds retained componentwise; the double curl has only four terms. -/
theorem norm_laplacian_leray (hu : SmoothSlice u)
    (h : ∀ i j k, |partialX i (partialX j (fun y => u y k)) x| ≤ M) :
    ‖laplacianSlice (leray u) x‖ ≤ 4*√3 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0 0 0)
  rw [← neg_curlX_curlX hu, Pi.neg_apply, norm_neg]
  refine (Damped.norm_le_sqrt_three (by positivity : 0 ≤ (M + M) + (M + M)) fun i => ?_).trans_eq
    (by ring)
  rw [curlX_apply, partialX_curlX_apply hu, partialX_curlX_apply hu]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (h _ _ _) (h _ _ _)))
    ((abs_sub _ _).trans (add_le_add (h _ _ _) (h _ _ _))))

@[expose] def profileTop (K : Vec → ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (fun y => ‖iteratedFDeriv ℝ n K y‖))

private theorem le_profileTop (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (n : ℕ) (y : Vec) : ‖iteratedFDeriv ℝ n K y‖ ≤ profileTop K n := by
  have hc : HasCompactSupport (iteratedFDeriv ℝ n K) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans ((tsupport_iteratedFDeriv_subset n).trans hs))
  exact le_csSup ((hc.comp_left (g := norm) norm_zero).isCompact_range
    (hK.continuous_iteratedFDeriv (by simp : (n : WithTop ℕ∞) ≤ ∞)).norm).bddAbove ⟨y, rfl⟩

private theorem profileTop_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (n : ℕ) : 0 ≤ profileTop K n :=
  (norm_nonneg _).trans (le_profileTop hK hs n 0)

@[expose] def bump (K : Vec → ℝ) (t : ℝ) (x : Torus) (v : Vec) : Slice :=
  fun z => profile K t x z • v

theorem bump_smooth (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    SmoothSlice (bump K t x v) := fun _ =>
  ContDiff.mul (profile_smooth ht ht' hK hs x) contDiff_const

@[expose] def projectedCost (K : Vec → ℝ) :=
  profileL2 weight * profileL2 K + 2*√3 * mass potential * profileTop K 2

theorem projectedCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    0 ≤ projectedCost K := by
  have := profileL2_nonneg weight; have := profileL2_nonneg K
  have := mass_nonneg potential; have := profileTop_nonneg hK hs 2
  unfold projectedCost; positivity

theorem norm_leray_bump (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) (z : Torus) :
    ‖leray (bump K t x v) z‖ ≤ projectedCost K * ‖v‖ := by
  have hp := profile_smooth ht ht' hK hs x
  have hb := bump_smooth ht ht' hK hs x v
  have hu := smooth_leray hb
  have hlap (y : Torus) :
      ‖laplacianSlice (leray (bump K t x v)) y‖ ≤ 4 * √3 * ((t ^ 2)⁻¹ * profileTop K 2 * ‖v‖) := by
    refine norm_laplacian_leray hb fun i j k => ?_
    have he : (fun w => bump K t x v w k) = fun w => v k * profile K t x w :=
      funext fun _ => by simp [bump, mul_comm]
    have hd := contDiff_dir (axis j) hK
    have hs' := (tsupport_dir (axis j) K).trans hs
    have hs'' := (tsupport_dir (axis i) (dir (axis j) K)).trans hs'
    have htop := profileTop_nonneg hK hs 2
    rw [he, partialX_const_mul hp, partialX_const_mul (hp.partialX j),
      profile_partial ht ht' hK hs, partialX_const_mul (profile_smooth ht ht' hd hs' x),
      profile_partial ht ht' hd hs']
    dsimp only
    rw [profile_eq ht ht' hs'', abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    calc |v k| * (t⁻¹ * (t⁻¹ * |dir (axis i) (dir (axis j) K) (t⁻¹ • rep (y - x))|))
        = (t ^ 2)⁻¹ * ‖dirs [axis i, axis j] K (t⁻¹ • rep (y - x))‖ * |v k| := by
          rw [dirs_cons, dirs_cons, dirs_nil, Real.norm_eq_abs]; ring
      _ ≤ (t ^ 2)⁻¹ * profileTop K 2 * ‖v‖ := by
          gcongr
          · exact (norm_dirs_unit hK (l := [axis i, axis j]) (by simp) _).trans
              (le_profileTop hK hs 2 _)
          · exact coord_le v k
  have hloc : localScale t (leray (bump K t x v)) ≤ profileL2 K * ‖v‖ := by
    unfold localScale
    calc √(∫ y, ‖leray (bump K t x v) y‖ ^ 2 ∂dx) / √(t ^ 3)
        ≤ √(∫ y, ‖bump K t x v y‖ ^ 2 ∂dx) / √(t ^ 3) :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (integral_norm_sq_leray_le hb)) (by positivity)
      _ = profileL2 K * ‖v‖ := by
          simp only [bump, norm_smul, mul_pow, integral_mul_const,
            integral_profile_comp (φ := fun c => ‖c‖ ^ 2) (by simp) ht ht' hs,
            Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_mul (by positivity : 0 ≤ t ^ 3), profileL2]
          field_simp
  have hmean : ‖mean weight t (leray (bump K t x v)) z‖ ≤ profileL2 weight * (profileL2 K * ‖v‖) :=
    (norm_mean_le_sq ht ht' weight_smooth weight_tsupport.subset hu.continuous z).trans
      (by have := profileL2_nonneg weight; gcongr)
  calc ‖leray (bump K t x v) z‖
      ≤ ‖mean weight t (leray (bump K t x v)) z‖ +
          t ^ 2 / 2 * (mass potential * (4 * √3 * ((t ^ 2)⁻¹ * profileTop K 2 * ‖v‖))) :=
        norm_slice_le_mean hu ht fun y _ => hlap y
    _ ≤ profileL2 weight * (profileL2 K * ‖v‖) +
          t ^ 2 / 2 * (mass potential * (4 * √3 * ((t ^ 2)⁻¹ * profileTop K 2 * ‖v‖))) := by gcongr
    _ = projectedCost K * ‖v‖ := by unfold projectedCost; field_simp; ring

/-!
## Harmonic Leray

Local velocity and arbitrary directional derivatives for general inputs via projected test kernels, separating global L¹ from the double curl on the open ball.
-/

variable {u : Slice} {K : Vec → ℝ} {t D M : ℝ} {x : Torus}

theorem mean_leray_pairing (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hu : SmoothSlice u) (x : Torus) (v : Vec) :
    ⟪v,t^3 • mean K t (leray u) x⟫ = ∫ z, ⟪leray (bump K t x v) z, u z⟫ ∂dx := by
  have hi : Integrable (fun z => profile K t x z • leray u z) dx :=
    ((profile_smooth ht ht' hK hs x).continuous.smul (smooth_leray hu).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_profile_smul ht ht' hs, ← integral_inner hi,
    integral_inner_leray_self_adjoint (bump_smooth ht ht' hK hs x v) hu]
  simp only [bump, real_inner_smul_left, real_inner_smul_right]

theorem norm_leray_local (ht : 0 < t) (ht' : t < 1/2) (hu : SmoothSlice u)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    ‖leray u x‖ ≤ projectedCost weight * ((∫ z, ‖u z‖ ∂dx) / t^3) +
      mass potential / 2 * (t^2 * M) := by
  have ht3 : 0 < t ^ 3 := by positivity
  let v := t ^ 3 • mean weight t (leray u) x
  have hpc := projectedCost_nonneg weight_smooth weight_tsupport.subset
  have hint : 0 ≤ ∫ z, ‖u z‖ ∂dx := integral_nonneg fun _ => norm_nonneg _
  have hb : ‖v‖ ≤ projectedCost weight * ∫ z, ‖u z‖ ∂dx := by
    rcases (norm_nonneg v).eq_or_lt with he | hv
    · rw [← he]; positivity
    refine (mul_le_mul_iff_right₀ hv).mp ?_
    calc ‖v‖ * ‖v‖
        = ‖∫ z, ⟪leray (bump weight t x v) z, u z⟫ ∂dx‖ := by
          rw [← mean_leray_pairing ht ht' weight_smooth weight_tsupport.subset hu x v,
            real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), sq]
      _ ≤ ∫ z, (projectedCost weight * ‖v‖) * ‖u z‖ ∂dx :=
          norm_integral_le_of_norm_le (hu.integrable.norm.const_mul _) (ae_of_all _ fun z =>
            (norm_inner_le_norm _ _).trans (by
              gcongr; exact norm_leray_bump ht ht' weight_smooth weight_tsupport.subset x v z))
      _ = ‖v‖ * (projectedCost weight * ∫ z, ‖u z‖ ∂dx) := by rw [integral_const_mul]; ring
  have hmean : ‖mean weight t (leray u) x‖ ≤ projectedCost weight * ((∫ z, ‖u z‖ ∂dx) / t ^ 3) := by
    rw [← mul_div_assoc, le_div_iff₀ ht3, mul_comm]
    simpa only [v, norm_smul, Real.norm_of_nonneg ht3.le] using hb
  calc ‖leray u x‖ ≤ ‖mean weight t (leray u) x‖ + t ^ 2 / 2 * (mass potential * M) :=
        norm_slice_le_mean (smooth_leray hu) ht h
    _ ≤ projectedCost weight * ((∫ z, ‖u z‖ ∂dx) / t ^ 3) + t ^ 2 / 2 * (mass potential * M) := by gcongr
    _ = projectedCost weight * ((∫ z, ‖u z‖ ∂dx) / t ^ 3) + mass potential / 2 * (t ^ 2 * M) := by ring

@[expose] def remainderColumn : Vec := WithLp.toLp 2 (fun j => mass (dir (axis j) potential))

end

end CriticalNS.HarmonicMean

namespace CriticalNS.Hill

/-!
## Green Field

Lift the central-copy error to Euclidean space; since the enlarged cube contains no other copies of the input, the error is a divergence-free gradient plus a constant.
-/

open scoped ENNReal

open Chart Bogovskii HarmonicMean

variable {a : ℝ} {K : Kernel} {ξ x : Vec}

@[expose] def inside (x : Vec) := ∀ i : Axis, |x i| < 3/4

theorem inside_cube_add (hx : x ∈ cube) {y : Vec} (hy : ‖y‖ ≤ 1/8) : inside (x+y) := fun i => by
  have hi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  rw [PiLp.add_apply]
  exact (abs_add_le _ _).trans_lt (by linarith [cube_coord hx i])

theorem inside_of_small (hx : ‖x‖ ≤ 1/2) : inside x := fun i => by
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  linarith

theorem near_wrap (hx : inside x) {s : ℝ} (hs : s ≤ 1/4)
    (h : flatDist (wrap x) 0 < s) : ‖x‖ < s := by
  rw [← rep_norm] at h
  obtain ⟨k, hk⟩ := (wrap_eq_iff (rep (wrap x)) x).mp (wrap_rep _)
  by_cases he : k = 0
  · simpa [hk, he] using h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hi' : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hw := (PiLp.norm_apply_le (rep (wrap x)) i).trans_lt (h.trans_le hs)
  rw [hk, PiLp.add_apply, lattice_apply, Real.norm_eq_abs] at hw
  have hh := abs_sub (x i + (k i : ℝ)) (x i)
  rw [add_sub_cancel_left] at hh; linarith [hx i]

@[expose] def defect (a : ℝ) (K : Kernel) (ξ : Vec) (i : Axis) : Vec → ℝ :=
  ((fun z => periodVelocity a K ξ z i) ∘ wrap) - scaled a (average K (component ξ i))

theorem defect_smooth (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) (i : Axis) :
    ContDiff ℝ ∞ (defect a K ξ i) :=
  (smooth_wrap (smooth_periodVelocity ha hk ξ i)).sub
    (scaled_smooth a (average_smooth K (component_continuous ξ i).locallyIntegrable))

theorem defect_dirs (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) (i : Axis)
    (js : List Axis) (x : Vec) :
    dirs (js.map axis) (defect a K ξ i) x =
      partials js (fun z => periodVelocity a K ξ z i) (wrap x) -
      dirs (js.map axis) (scaled a (average K (component ξ i))) x := by
  have hp := smooth_periodVelocity ha hk ξ i
  have hwrap : dirs (js.map axis) ((fun z => periodVelocity a K ξ z i) ∘ wrap) =
      partials js (fun z => periodVelocity a K ξ z i) ∘ wrap := by
    induction js with
    | nil => rfl
    | cons j js ih => rw [List.map_cons, dirs_cons, ih, partials_cons]; exact funext (dir_wrap (hp.partials js) j)
  rw [defect, dirs_sub (smooth_wrap hp) (scaled_smooth a
    (average_smooth K (component_continuous ξ i).locallyIntegrable)), hwrap]
  rfl

private theorem defect_div (ha : 0 < a) (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (x : Vec) :
    ∑ j, dir (axis j) (defect a K ξ j) x = 0 := by
  have he (j : Axis) : dir (axis j) (defect a K ξ j) x =
      partialX j (fun z => periodVelocity a K ξ z j) (wrap x) -
      a⁻¹ * fderiv ℝ (average K (V ξ)) (a⁻¹ • x) (axis j) j := by
    refine (defect_dirs ha hk ξ j [j] x).trans
      (congrArg (partialX j (fun z => periodVelocity a K ξ z j) (wrap x) - ·) ?_)
    change fderiv ℝ (scaled a (average K (component ξ j))) x (axis j) = _
    rw [scaled_deriv ((average_smooth K (component_continuous ξ j).locallyIntegrable).differentiable
      (by simp)), smul_eq_mul, funext (component_average K ξ j)]
    exact congrArg (a⁻¹ * ·) (congrFun (dirs_coord (smooth_V K ξ) [axis j] j) (a⁻¹ • x))
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, average_V_div hξ, mul_zero, sub_zero]
  exact congrFun (periodVelocity_div ha hk ξ) (wrap x)

def pressureGap (a : ℝ) (K : Kernel) (ξ : Vec) : Vec → ℝ :=
  (fun y => a • scaled a (average K (pot ξ)) y) -
  (solvePoisson (divergenceX (periodInput a K ξ)) ∘ wrap)

private theorem defect_gradient (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (ξ : Vec)
    (hx : inside x) (i : Axis) : defect a K ξ i x = dir (axis i) (pressureGap a K ξ) x -
      (∫ y, periodInput a K ξ y ∂dx) i := by
  have hk' : a * K.rOut < 1 / 2 := by linarith
  have hp := smooth_solvePoisson (smooth_divergenceX (smooth_periodInput ha hk' ξ))
  have hq := average_smooth K (pot_continuous ξ).locallyIntegrable
  have hs := scaled_smooth a hq
  have hd := congrFun (dirs_sub (hs.const_smul a) (smooth_wrap hp) [axis i]) x
  simp only [dirs_cons, dirs_nil, Pi.sub_apply] at hd
  have hpot : fderiv ℝ (average K (pot ξ)) (a⁻¹ • x) (axis i) =
      average K (input ξ) (a⁻¹ • x) i - average K (component ξ i) (a⁻¹ • x) := by
    have hi : Continuous (fun z => input ξ z i) :=
      (EuclideanSpace.proj i).continuous.comp (input_continuous ξ)
    rw [average_weak_partial K (pot_continuous ξ).locallyIntegrable
      (fun _ => pot_weak_gradient ξ i), congrFun (average_coord K
        (input_continuous ξ).locallyIntegrable i) _, average_eq, average_eq, average_eq,
      ← integral_sub (average_integrable K hi.locallyIntegrable _)
        (average_integrable K (component_continuous ξ i).locallyIntegrable _)]
    simp only [component, smul_sub]
  have hpin : periodInput a K ξ (wrap x) = average K (input ξ) (a⁻¹ • x) := by
    by_cases h : flatDist (wrap x) 0 < a * (1 + K.rOut)
    · exact periodInput_on_cube ha (by linarith) ξ
        (cube_of_norm_lt ((near_wrap hx hk h).trans (by linarith)))
    rw [periodInput_zero ha K ξ (le_of_not_gt h), average_input_support ξ K]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
    exact (le_of_not_gt h).trans (by
      simpa only [wrap_zero, dist_zero_right] using Rotations.flatDist_wrap_le x 0)
  rw [pressureGap, hd, dir_wrap hp, dir, show (fun y => a • scaled a (average K (pot ξ)) y) =
    a • scaled a (average K (pot ξ)) from rfl, ((hs.differentiable (by simp) x).hasFDerivAt.const_smul
    a).fderiv, smul_apply, scaled_deriv (hq.differentiable (by simp)), smul_smul,
    mul_inv_cancel₀ ha.ne', one_smul, hpot]
  change (periodInput a K ξ (wrap x) i - (∫ y, periodInput a K ξ y ∂dx) i -
    partialX i (solvePoisson (divergenceX (periodInput a K ξ))) (wrap x)) -
    average K (component ξ i) (a⁻¹ • x) = _
  rw [hpin]; ring

theorem defect_harmonic (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1)
    (hx : inside x) (i : Axis) : euclideanLaplace (defect a K ξ i) x = 0 := by
  have hk' : a * K.rOut < 1 / 2 := by linarith
  have hgap : ContDiff ℝ ∞ (pressureGap a K ξ) :=
    ((scaled_smooth a (average_smooth K (pot_continuous ξ).locallyIntegrable)).const_smul a).sub
      (smooth_wrap (smooth_solvePoisson (smooth_divergenceX (smooth_periodInput ha hk' ξ))))
  have hnhds : ∀ᶠ z in 𝓝 x, inside z := eventually_all.mpr fun j =>
    (EuclideanSpace.proj j).continuous.abs.continuousAt.eventually (gt_mem_nhds (hx j))
  exact harmonic_of_gradient_div (defect_smooth ha hk' ξ) hgap
    (fun j => hnhds.mono fun z hz => defect_gradient ha hk ξ hz j) (defect_div ha hk' hξ) i

end CriticalNS.Hill

namespace CriticalNS.HarmonicMean

/-!
## Harmonic Decay

Far-field decay of the projected compactly supported test kernel, retaining an optional averaging radius and cubic decay.
-/

open Hill Bogovskii Chart

variable {u : Slice} {K : Vec → ℝ} {t a : ℝ} {x z : Torus}

theorem laplacian_leray_vanish (hu : SmoothSlice u) (h : ∀ y, flatDist y x < a → u y = 0) :
    ∀ y, flatDist y x < a → laplacianSlice (leray u) y = 0 := fun y hy =>
  norm_le_zero_iff.mp <| (norm_laplacian_leray hu (M := 0) fun i j k => le_of_eq <| by
    have h0 := partial_slice_vanish (fun _ hz => partial_slice_vanish h j hz) i hy
    simpa only [partialSlice_apply, PiLp.zero_apply, abs_zero] using congrArg (fun v : Vec => |v k|) h0).trans_eq
    (mul_zero _)

@[expose] def decayCost (K : Vec → ℝ) :=
  5 * max (projectedCost K) (projectedCost weight * mass K)

theorem decayCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    0 ≤ decayCost K :=
  mul_nonneg (by norm_num) ((projectedCost_nonneg hK hs).trans (le_max_left _ _))

theorem norm_leray_bump_decay (ht : 0 < t) (ht' : t < 1/2)
    (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (hz : flatDist z x < 1) (v : Vec) :
    (1 + (flatDist z x / t)^2) * ‖leray (bump K t x v) z‖ ≤ decayCost K * ‖v‖ := by
  unfold decayCost
  set d := flatDist z x
  set M := max (projectedCost K) (projectedCost weight * mass K)
  have hd : 0 ≤ d := by positivity
  rcases le_or_gt d (2 * t) with h | h
  · have he : 1 + (d / t) ^ 2 ≤ 5 := by
      have h' := (div_le_iff₀ ht).mpr h; nlinarith [div_nonneg hd ht.le]
    have h1 : projectedCost K ≤ M := le_max_left _ _
    calc (1 + (d / t) ^ 2) * ‖leray (bump K t x v) z‖
        ≤ 5 * (projectedCost K * ‖v‖) := by gcongr; exact norm_leray_bump ht ht' hK hs x v z
      _ ≤ 5 * M * ‖v‖ := by rw [mul_assoc]; gcongr
  · have hd0 : 0 < d := by linarith
    have hu := bump_smooth ht ht' hK hs x v
    have hfar : ‖leray (bump K t x v) z‖ ≤ projectedCost weight * mass K * ‖v‖ * (t / (d / 2)) ^ 3 := by
      have hv : ∀ y, flatDist y z < d / 2 → bump K t x v y = 0 := fun y hy => by
        have hlt : t < flatDist y x := by rw [flatDist_comm] at hy; linarith [flatDist_triangle z y x]
        rw [bump, profile_eq ht ht' hs,
          show K (t⁻¹ • rep (y - x)) = 0 from zero_outside (scaled_support ht hs) (by rwa [rep_dist]),
          zero_smul]
      refine (norm_leray_local (x := z) (half_pos hd0) (by linarith) hu (M := 0)
        fun y hy => by rw [laplacian_leray_vanish hu hv y hy, norm_zero]).trans_eq ?_
      simp only [bump, norm_smul, integral_mul_const,
        integral_profile_comp (φ := norm) norm_zero ht ht' hs, mass, mul_zero, add_zero, div_pow]
      ring
    have he' : (1 + (d / t) ^ 2) * (t / (d / 2)) ^ 3 ≤ 5 := by
      rw [show (1 + (d / t) ^ 2) * (t / (d / 2)) ^ 3 = (2 * t / d) ^ 3 + 4 * (2 * t / d) by
        field_simp; ring]
      have h₂ : 2 * t / d ≤ 1 := (div_le_one hd0).mpr h.le
      linarith [pow_le_pow_left₀ (by positivity) h₂ 3]
    have hw := projectedCost_nonneg weight_smooth weight_tsupport.subset
    have hm := mass_nonneg K
    have h2 : projectedCost weight * mass K ≤ M := le_max_right _ _
    calc (1 + (d / t) ^ 2) * ‖leray (bump K t x v) z‖
        ≤ (1 + (d / t) ^ 2) * (projectedCost weight * mass K * ‖v‖ * (t / (d / 2)) ^ 3) := by gcongr
      _ = (1 + (d / t) ^ 2) * (t / (d / 2)) ^ 3 * (projectedCost weight * mass K) * ‖v‖ := by ring
      _ ≤ 5 * M * ‖v‖ := by gcongr

end CriticalNS.HarmonicMean
