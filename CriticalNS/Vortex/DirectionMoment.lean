module

public import CriticalNS.Vortex.DirectionLaw
public import CriticalNS.Foundation.KernelTransfer
public import CriticalNS.Foundation.VectorPotential
public import CriticalNS.Transport.Hill
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 沿与频率垂直的方向反射，消去每个无散 Fourier 模的球面平均。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Directions

open MeasureTheory Set Filter Metric CriticalNS.Fourier Chart Rotations
open scoped Real RealInnerProductSpace Topology ContDiff ENNReal


open UnitAddTorus

theorem direction_moment (μ : Measure Vec) (hinv : ∀ (R : Vec ≃ₗᵢ[ℝ] Vec) (g : Vec → ℂ),
      (∫ x, g (R x) ∂μ) = ∫ x, g x ∂μ)
    (k v : Vec) (h : ⟪v,k⟫ = 0) (f : ℝ → ℂ) :
    (∫ x, (⟪x,v⟫ : ℂ) * f ⟪x,k⟫ ∂μ) = 0 := by
  let K : Submodule ℝ Vec := (ℝ ∙ v)ᗮ
  let R : Vec ≃ₗᵢ[ℝ] Vec := K.reflection
  have hRv : R v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have hkK : k ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact h
  have hRk : R k = k := Submodule.reflection_mem_subspace_eq_self hkK
  have hRxv : ∀ x : Vec, ⟪R x, v⟫ = -⟪x, v⟫ := fun x => by
    have hv' : R (-v) = v := by rw [map_neg, hRv, neg_neg]
    calc ⟪R x, v⟫ = ⟪R x, R (-v)⟫ := by rw [hv']
      _ = ⟪x, -v⟫ := R.inner_map_map x (-v)
      _ = -⟪x, v⟫ := inner_neg_right x v
  have hRxk : ∀ x : Vec, ⟪R x, k⟫ = ⟪x, k⟫ := fun x => by
    calc ⟪R x, k⟫ = ⟪R x, R k⟫ := by rw [hRk]
      _ = ⟪x, k⟫ := R.inner_map_map x k
  let g : Vec → ℂ := fun x => (⟪x, v⟫ : ℂ) * f ⟪x, k⟫
  have hg : ∀ x : Vec, g (R x) = -g x := fun x => by
    simp only [g, hRxv, hRxk, Complex.ofReal_neg, neg_mul]
  have h_eq : -(∫ x, g x ∂μ) = ∫ x, g x ∂μ := by
    calc -(∫ x, g x ∂μ) = ∫ x, -g x ∂μ := (integral_neg g).symm
      _ = ∫ x, g (R x) ∂μ := by simp_rw [hg]
      _ = ∫ x, g x ∂μ := hinv R g
  exact neg_eq_self.mp h_eq

theorem complex_moment (μ : Measure Vec) (k : Vec) (f : Vec → ℂ)
    (hz : ∀ v : Vec, ⟪v,k⟫ = 0 → (∫ x, (⟪x,v⟫ : ℂ) * f x ∂μ) = 0)
    (hi : ∀ v : Vec, Integrable (fun x => (⟪x,v⟫ : ℂ) * f x) μ)
    (c : Axis → ℂ) (hc : ∑ i, (k i : ℂ) * c i = 0) :
    (∫ x, (∑ i, (x i : ℂ) * c i) * f x ∂μ) = 0 := by
  let vr : Vec := WithLp.toLp 2 (fun i => (c i).re)
  let vi : Vec := WithLp.toLp 2 (fun i => (c i).im)
  have h_inner : ∀ (u w : Vec), ⟪u, w⟫ = ∑ i, u i * w i := by
    intro u w
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hvr : ⟪vr, k⟫ = 0 := by
    rw [h_inner]
    have hre := congrArg Complex.re hc
    simpa [vr, Complex.add_re, Complex.mul_re, mul_comm] using hre
  have hvi : ⟪vi, k⟫ = 0 := by
    rw [h_inner]
    have him := congrArg Complex.im hc
    simpa [vi, Complex.add_im, Complex.mul_im, mul_comm] using him
  have h_eq : (fun x : Vec => (∑ i, (x i : ℂ) * c i) * f x) =
      fun x : Vec => (⟪x, vr⟫ : ℂ) * f x + Complex.I * ((⟪x, vi⟫ : ℂ) * f x) := by
    funext x
    rw [h_inner x vr, h_inner x vi]
    push_cast
    rw [← mul_assoc, ← add_mul]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [vr, vi]
    conv_lhs => rw [← Complex.re_add_im (c i)]
    ring
  rw [h_eq, integral_add (hi vr) ((hi vi).const_mul Complex.I),
    integral_const_mul, hz vr hvr, hz vi hvi]
  simp

theorem transverse (φ : SpatialTest) (k : Axis → ℤ) :
    ∑ j, ((frequency k j : ℝ) : ℂ) * mFourierCoeff (fun x => (φ.val x j : ℂ)) k = 0 := by
  have hd := mFourierCoeff_divergence φ.property.1 k
  change mFourierCoeff (fun x => (divergenceX φ.val x : ℂ)) k = _ at hd
  rw [test_divergence_zero] at hd
  have hz : mFourierCoeff (fun _ : Torus => (0 : ℂ)) k = 0 := by
    simp [mFourierCoeff]
  simp only [Pi.zero_apply,Complex.ofReal_zero,hz] at hd
  have hn : 2 * (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  simpa [frequency] using (mul_eq_zero.mp hd.symm).resolve_left hn

theorem character (r : ℝ) (x : Vec) (k : Axis → ℤ) :
    mFourier k (wrap (r • x)) =
      Complex.exp ((↑(2*π*(r*⟪x,frequency k⟫)) * Complex.I)) := by
  have hn : frequency (-k) = -frequency k := by ext; simp [frequency]
  have h := mFourier_scaled_wrap r x (-k)
  rw [neg_neg,hn,smul_neg,inner_neg_right,real_inner_smul_right] at h
  rw [h]
  congr 3
  ring


def mode (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) (x : Vec) : ℂ :=
  (∑ i, (x i : ℂ) * sliceCoeff φ.val k i) * mFourier k (wrap (r • x))

theorem mode_continuous (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) :
    Continuous (mode r φ k) := by
  apply Continuous.mul
  · refine continuous_finsetSum _ fun i _ => ?_
    exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous).mul
      continuous_const
  · exact (mFourier k).continuous.comp (wrap_continuous.comp (continuous_id.const_smul r))

theorem mode_zero (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) :
    (∫ x, mode r φ k x ∂law) = 0 := by
  unfold mode
  refine complex_moment law (frequency k) (fun x => mFourier k (wrap (r • x))) ?_ ?_
    (sliceCoeff φ.val k) (transverse φ k)
  · intro v hv
    simp_rw [character]
    exact direction_moment law
      (fun R g => (direction_invariant R).integral_comp R.toHomeomorph.measurableEmbedding g)
      (frequency k) v hv (fun s => Complex.exp ((↑(2*π*(r*s)) * Complex.I)))
  · intro v
    have hc := (mFourier k).continuous.comp (wrap_continuous.comp (continuous_id.const_smul r))
    refine Integrable.of_bound ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul hc).aestronglyMeasurable ‖v‖ ?_
    filter_upwards [sphere_probability.2] with x hx
    simp only [norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real]
    exact (norm_inner_le_norm x v).trans_eq (by rw [hx,one_mul])

theorem mode_sum (r : ℝ) (φ : SpatialTest) (x : Vec) :
    HasSum (fun k => mode r φ k x) (⟪x,φ.val (wrap (r • x))⟫ : ℂ) := by
  rw [Hill.inner_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mode,Finset.sum_mul,mul_assoc]
  exact hasSum_sum (f := fun i k => (x i : ℂ) * (sliceCoeff φ.val k i * mFourier k (wrap (r • x))))
    fun i _ => (hasSum_mFourier_apply (φ.property.1 i) (wrap (r • x))).mul_left (x i : ℂ)

theorem mode_dominated (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) :
    ∀ᵐ x ∂law, ‖mode r φ k x‖ ≤ ∑ i, ‖sliceCoeff φ.val k i‖ := by
  filter_upwards [sphere_probability.2] with x hx
  rw [mode,norm_mul,norm_mFourier_apply,mul_one]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) ((Hill.coord_le x i).trans_eq hx)

theorem dominated_series_zero {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} [IsFiniteMeasure μ] {f : I → X → ℂ} {u : X → ℂ} {M : I → ℝ}
    (hmeas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hs : Summable M) (hb : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ M i)
    (hz : ∀ i, (∫ x, f i x ∂μ) = 0)
    (hu : ∀ᵐ x ∂μ, HasSum (fun i => f i x) (u x)) :
    (∫ x, u x ∂μ) = 0 := by
  have h := hasSum_integral_of_dominated_convergence (fun i _ => M i) hmeas hb
    (ae_of_all _ fun _ => hs) (integrable_const _) hu
  simp only [hz] at h
  exact h.unique hasSum_zero

theorem flux_zero (r : ℝ) (φ : SpatialTest) :
    (∫ x, ⟪x.val, φ.val (wrap (r • x.val))⟫ ∂sphereLaw) = 0 := by
  rw [integral_sphereLaw (fun x => ⟪x, φ.val (wrap (r • x))⟫)]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_zero]
  refine dominated_series_zero (f := mode r φ) (M := fun k => ∑ i, ‖sliceCoeff φ.val k i‖)
    (fun k => (mode_continuous r φ k).aestronglyMeasurable) ?_ (mode_dominated r φ)
    (mode_zero r φ) (ae_of_all _ (mode_sum r φ))
  exact (hasSum_sum (f := fun i k => ‖sliceCoeff φ.val k i‖) (s := Finset.univ)
    (fun i _ => (summable_mFourierCoeff (φ.property.1 i)).norm.hasSum)).summable


end CriticalNS.Directions
