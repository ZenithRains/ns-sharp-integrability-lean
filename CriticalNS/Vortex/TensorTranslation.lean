module

public import CriticalNS.Vortex.BandStressMass
public import CriticalNS.Vortex.ResidualCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
单位环面的 L¹ 平移模与一阶矩。先对 Banach 空间值映射逐点应用微积分基本定理，
再用平移不变性积分。张量取 Frobenius 范数，梯度取三阶张量的欧氏范数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Set
open scoped Real ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Torus → E} {g K : Torus → ℝ} {F : TensorField} {D : ℝ}

theorem norm_torus_shift_le (hs : ContDiff ℝ 1 (f ∘ wrap)) (hg : Continuous g)
    (hb : ∀ x, ‖fderiv ℝ (f ∘ wrap) x‖ ≤ g (wrap x)) (x a : Torus) :
    ‖f (x-a) - f x‖ ≤ (∫ t in Ioc (0:ℝ) 1, g (x - wrap (t • rep a))) * flatDist a 0 := by
  let p (t : ℝ) := rep x - t • rep a
  have hp : Continuous p := continuous_const.sub (continuous_id.smul continuous_const)
  have hd (t : ℝ) : HasDerivAt p (-rep a) t := by
    exact ((hasDerivAt_const t (rep x)).sub
      ((hasDerivAt_id' t).smul_const (rep a))).congr_deriv (by simp)
  let q (t : ℝ) := fderiv ℝ (f ∘ wrap) (p t) (-rep a)
  have hq : Continuous q :=
    ((hs.continuous_fderiv one_ne_zero).comp hp).clm_apply continuous_const
  have h (t : ℝ) : HasDerivAt ((f ∘ wrap) ∘ p) (q t) t :=
    ((hs.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hd t))
  have he : (∫ t in Ioc (0:ℝ) 1, q t) = f (x-a) - f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hq.intervalIntegrable _ _)]
    simp only [Function.comp_apply, p, one_smul, zero_smul, sub_zero, wrap_sub, wrap_rep]
  have hc : Continuous (fun t : ℝ => g (x - wrap (t • rep a))) :=
    hg.comp (continuous_const.sub (wrap_continuous.comp (continuous_id.smul continuous_const)))
  rw [← he, ← integral_mul_const]
  refine (norm_integral_le_integral_norm q).trans (integral_mono
    (hq.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hc.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_)
  intro t
  exact ((fderiv ℝ (f ∘ wrap) (p t)).le_opNorm (-rep a)).trans
    ((mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)).trans_eq (by
      simp only [p, wrap_sub, wrap_rep, norm_neg, rep_norm]))

theorem integral_torus_shift_le (hs : ContDiff ℝ 1 (f ∘ wrap)) (hg : Continuous g)
    (hb : ∀ x, ‖fderiv ℝ (f ∘ wrap) x‖ ≤ g (wrap x)) (a : Torus) :
    (∫ x, ‖f (x-a) - f x‖ ∂dx) ≤ flatDist a 0 * ∫ x, g x ∂dx := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  let G : C(Torus, ℝ) := ⟨g, hg⟩
  have hc : Continuous (fun z : Torus × ℝ => g (z.1 - wrap (z.2 • rep a))) :=
    hg.comp (continuous_fst.sub (wrap_continuous.comp (continuous_snd.smul continuous_const)))
  have hi : Integrable (fun z : Torus × ℝ => g (z.1 - wrap (z.2 • rep a)))
      (dx.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine (integrable_const ‖G‖).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact G.norm_coe_le_norm _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.integral_prod_left.mul_const (flatDist a 0))
    (ae_of_all _ fun x => norm_torus_shift_le hs hg hb x a)).trans_eq ?_
  rw [integral_mul_const, integral_integral_swap hi]
  simp_rw [integral_sub_right_eq_self g]
  simp [mul_comm]

theorem torus_convolution_sub (hK : Continuous K) (hf : Continuous f) (x : Torus) :
    (∫ y, K (x-y) • f y ∂dx) - (∫ y, K y ∂dx) • f x =
      ∫ y, K y • (f (x-y) - f x) ∂dx := by
  have hi : Integrable (fun y => K y • f (x-y)) dx :=
    (hK.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (fun y => K y • f x) dx :=
    (hK.smul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_reflect (fun y => K (x-y) • f y) x, ← integral_smul_const]
  simp_rw [sub_sub_cancel, smul_sub, integral_sub hi hj]

theorem integral_torus_convolution_sub_le (hK : Continuous K) (hf : Continuous f)
    {B : ℝ} (hb : ∀ a, (∫ x, ‖f (x-a) - f x‖ ∂dx) ≤ flatDist a 0 * B) :
    (∫ x, ‖(∫ y, K (x-y) • f y ∂dx) - (∫ y, K y ∂dx) • f x‖ ∂dx) ≤
      (∫ y, |K y| * flatDist y 0 ∂dx) * B := by
  have hc : Continuous (fun z : Torus × Torus => K z.2 • (f (z.1-z.2) - f z.1)) :=
    (hK.comp continuous_snd).smul
      ((hf.comp (continuous_fst.sub continuous_snd)).sub (hf.comp continuous_fst))
  have hi : Integrable (fun z : Torus × Torus => K z.2 • (f (z.1-z.2) - f z.1))
      (dx.prod dx) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [torus_convolution_sub hK hf]
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans ?_
  rw [integral_integral_swap hi.norm, ← integral_mul_const]
  refine integral_mono hi.norm.integral_prod_right
    (((hK.abs.mul (continuous_flatDist 0)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_
  intro y
  simp only [norm_smul, Real.norm_eq_abs, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)

abbrev TensorGradientSpace := PiLp 2 (fun _ : Axis => StressSpace)

def tensorGradient (D : ℝ) (F : TensorField) (x : Torus) : TensorGradientSpace :=
  WithLp.toLp 2 fun j => tensorValue (physicalTensorPartial D [j] F) x

def tensorGradientMass (D : ℝ) (F : TensorField) : ℝ :=
  ∫ x, ‖tensorGradient D F x‖ ∂boxVolume D⁻¹

theorem continuous_tensorValue (hF : SmoothTensor F) : Continuous (tensorValue F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => Vec)).symm.continuous.comp
    (continuous_pi fun j => (hF.column j).continuous)

theorem smooth_physicalTensorPartial (hF : SmoothTensor F) (D : ℝ) (js : List Axis) :
    SmoothTensor (physicalTensorPartial D js F) := smoothTensor_smul (smooth_partialsTensor hF js) _

theorem continuous_tensorGradient (hF : SmoothTensor F) (D : ℝ) :
    Continuous (tensorGradient D F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => StressSpace)).symm.continuous.comp
    (continuous_pi fun j => continuous_tensorValue (smooth_physicalTensorPartial hF D [j]))

theorem contDiff_tensor_wrap (hF : SmoothTensor F) : ContDiff ℝ ∞ (tensorValue F ∘ wrap) :=
  (contDiff_piLp 2).mpr fun j =>
    ContDiff.comp (g := fun y => column F j (project y)) (hF.column j).contDiff PiLp.contDiff_ofLp

theorem fderiv_tensor_axis (hF : SmoothTensor F) (x : Vec) (j : Axis) :
    fderiv ℝ (tensorValue F ∘ wrap) x (Hill.axis j) = tensorValue (partialsTensor [j] F) (wrap x) := by
  apply PiLp.ext
  intro l
  let P : StressSpace →L[ℝ] Vec := PiLp.proj 2 (fun _ : Axis => Vec) l
  have h := (P.hasFDerivAt.comp x
    (((contDiff_tensor_wrap hF).differentiable (by simp)) x).hasFDerivAt).fderiv
  change fderiv ℝ (column F l ∘ wrap) x = _ at h
  exact (congrArg (fun T : Vec →L[ℝ] Vec => T (Hill.axis j)) h.symm).trans
    (fderiv_wrap_axis (hF.column l) x j)

omit [CompleteSpace E] in
theorem norm_le_axis_values (T : Vec →L[ℝ] E) :
    ‖T‖ ≤ ‖(WithLp.toLp 2 (fun j => T (Hill.axis j)) : PiLp 2 (fun _ : Axis => E))‖ := by
  refine T.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have he := congrArg T (axis_decomposition v)
  rw [map_sum] at he
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul, norm_smul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖v j‖) (fun j => ‖T (Hill.axis j)‖)

theorem norm_fderiv_tensor_le (hD : 0 < D) (hF : SmoothTensor F) (x : Vec) :
    ‖fderiv ℝ (tensorValue F ∘ wrap) x‖ ≤ D * ‖tensorGradient D F (wrap x)‖ := by
  refine (norm_le_axis_values _).trans_eq ?_
  have he : (WithLp.toLp 2 (fun j => fderiv ℝ (tensorValue F ∘ wrap) x (Hill.axis j)) :
      TensorGradientSpace) = D • tensorGradient D F (wrap x) := by
    apply PiLp.ext
    intro j
    simp only [fderiv_tensor_axis hF, PiLp.smul_apply,
      tensorGradient, physicalTensorPartial, List.length_singleton, pow_one]
    change tensorValue (partialsTensor [j] F) (wrap x) =
      D • D⁻¹ • tensorValue (partialsTensor [j] F) (wrap x)
    rw [smul_inv_smul₀ hD.ne']
  rw [he, norm_smul, Real.norm_of_nonneg hD.le]

theorem integral_tensor_shift_le (hD : 0 < D) (hF : SmoothTensor F) (a : Torus) :
    (∫ x, ‖tensorValue F (x-a) - tensorValue F x‖ ∂dx) ≤
      flatDist a 0 * (D * ∫ x, ‖tensorGradient D F x‖ ∂dx) := by
  rw [← integral_const_mul]
  exact integral_torus_shift_le ((contDiff_tensor_wrap hF).of_le (by simp))
    (continuous_const.mul (continuous_tensorGradient hF D).norm) (norm_fderiv_tensor_le hD hF) a

theorem tensorGradientMass_box (hD : 0 < D) (F : TensorField) :
    tensorGradientMass D F = D^3 * ∫ x, ‖tensorGradient D F x‖ ∂dx := by
  rw [tensorGradientMass, integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv]

theorem tensorGradientMass_nonneg (D : ℝ) (F : TensorField) : 0 ≤ tensorGradientMass D F :=
  integral_nonneg fun _ => norm_nonneg _

theorem tensorMass_nonneg (μ : Measure Torus) (F : TensorField) : 0 ≤ tensorMass μ F :=
  integral_nonneg fun _ => norm_nonneg _

theorem tensorGradientMass_le_sum (hF : SmoothTensor F) (D : ℝ) :
    tensorGradientMass D F ≤ ∑ j, tensorMass (boxVolume D⁻¹) (physicalTensorPartial D [j] F) := by
  have hi (j : Axis) : Integrable (fun x => ‖tensorValue (physicalTensorPartial D [j] F) x‖)
      (boxVolume D⁻¹) :=
    (continuous_tensorValue (smooth_physicalTensorPartial hF D [j])).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [tensorMass, tensorGradientMass]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hi j)) (ae_of_all _ fun x => ?_)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg
    (fun j _ => norm_nonneg (tensorValue (physicalTensorPartial D [j] F) x))

theorem tensorPartial_mass_le (hF : SmoothTensor F) (D : ℝ) (j : Axis) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D [j] F) ≤ tensorGradientMass D F :=
  integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun x => PiLp.norm_apply_le (tensorGradient D F x) j)

end CriticalNS.Fourier
