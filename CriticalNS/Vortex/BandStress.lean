module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Scales.Exponents
public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.PulseInteraction
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.DampedHeat
public import CriticalNS.Vortex.DirectionEnvelope
public import CriticalNS.Vortex.HillCommutators
public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.TransportCommutator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Choice Laws, Band Stress Masses, and Higher-Order Damped Operators

Monograph chapter `CriticalNS.Vortex.BandStress` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_DirectionMoment

/-! Reflecting along directions orthogonal to the frequency annihilates the spherical average of every divergence-free Fourier mode. -/

namespace CriticalNS.Directions

open MeasureTheory Set Filter Metric CriticalNS.Fourier Chart Rotations
open scoped Real RealInnerProductSpace Topology ContDiff ENNReal


open UnitAddTorus

private theorem direction_moment (μ : Measure Vec) (hinv : ∀ (R : Vec ≃ₗᵢ[ℝ] Vec) (g : Vec → ℂ),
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

private theorem complex_moment (μ : Measure Vec) (k : Vec) (f : Vec → ℂ)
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

private theorem transverse (φ : SpatialTest) (k : Axis → ℤ) :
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

private theorem character (r : ℝ) (x : Vec) (k : Axis → ℤ) :
    mFourier k (wrap (r • x)) =
      Complex.exp ((↑(2*π*(r*⟪x,frequency k⟫)) * Complex.I)) := by
  have hn : frequency (-k) = -frequency k := by ext; simp [frequency]
  have h := mFourier_scaled_wrap r x (-k)
  rw [neg_neg,hn,smul_neg,inner_neg_right,real_inner_smul_right] at h
  rw [h]
  congr 3
  ring


@[expose] def mode (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) (x : Vec) : ℂ :=
  (∑ i, (x i : ℂ) * sliceCoeff φ.val k i) * mFourier k (wrap (r • x))

private theorem mode_continuous (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) :
    Continuous (mode r φ k) := by
  apply Continuous.mul
  · refine continuous_finsetSum _ fun i _ => ?_
    exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous).mul
      continuous_const
  · exact (mFourier k).continuous.comp (wrap_continuous.comp (continuous_id.const_smul r))

private theorem mode_zero (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) :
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

private theorem mode_sum (r : ℝ) (φ : SpatialTest) (x : Vec) :
    HasSum (fun k => mode r φ k x) (⟪x,φ.val (wrap (r • x))⟫ : ℂ) := by
  rw [Hill.inner_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mode,Finset.sum_mul,mul_assoc]
  exact hasSum_sum (f := fun i k => (x i : ℂ) * (sliceCoeff φ.val k i * mFourier k (wrap (r • x))))
    fun i _ => (hasSum_mFourier_apply (φ.property.1 i) (wrap (r • x))).mul_left (x i : ℂ)

private theorem mode_dominated (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) :
    ∀ᵐ x ∂law, ‖mode r φ k x‖ ≤ ∑ i, ‖sliceCoeff φ.val k i‖ := by
  filter_upwards [sphere_probability.2] with x hx
  rw [mode,norm_mul,norm_mFourier_apply,mul_one]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) ((Hill.coord_le x i).trans_eq hx)

private theorem dominated_series_zero {X I : Type*} [MeasurableSpace X] [Countable I]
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

end Shard_DirectionMoment

section Shard_RadialJets

/-! Higher-order Euclidean differentiation on transition annuli; homogeneous rescaling is used only on the punctured domain, with the origin handled locally as a constant. -/

namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


@[expose] def profile (t : ℝ) := 1 - Real.smoothTransition t

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  contDiff_const.sub Real.smoothTransition.contDiff

private theorem profile_mem (t : ℝ) : profile t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one t), sub_le_self _ (Real.smoothTransition.nonneg t)⟩

private theorem profile_derivatives :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv (k+1) profile t‖ ≤ C := by
  intro k
  have hsmooth := profile_smooth
  have hcont : Continuous (fun t => ‖iteratedDeriv (k + 1) profile t‖) :=
    (hsmooth.continuous_iteratedDeriv (k + 1) (by simp)).norm
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨‖iteratedDeriv (k + 1) profile t₀‖, norm_nonneg _, fun t => ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : profile =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      simp [profile, Real.smoothTransition.zero_of_nonpos (le_of_lt hs)]
    rw [heq.iteratedDeriv_eq]
    simp [iteratedDeriv_const]
  · exact hmax (left_mem_Icc.mpr zero_le_one)
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact hmax ⟨le_of_lt ht, ht1⟩
    · have heq : profile =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht1)] with s hs
        simp [profile, Real.smoothTransition.one_of_one_le (le_of_lt (mem_Ioi.mp hs))]
      rw [heq.iteratedDeriv_eq]
      simp

private theorem local_dilation {f : Vec → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) (k : ℕ) {x : Vec} (hx : x ≠ 0) :
    iteratedFDeriv ℝ k (fun y => f (a • y)) x = a ^ k • iteratedFDeriv ℝ k f (a • x) := by
  let s : Set Vec := {0}ᶜ
  have hs : IsOpen s := isOpen_compl_singleton
  let g : Vec →L[ℝ] Vec := a • ContinuousLinearMap.id ℝ Vec
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hgx : g x ∈ s := smul_ne_zero ha.ne' hx
  have h1 : iteratedFDeriv ℝ k (f ∘ g) x = iteratedFDerivWithin ℝ k (f ∘ g) (g ⁻¹' s) x :=
    (iteratedFDerivWithin_of_isOpen k hgs hgx).symm
  have h2 := g.iteratedFDerivWithin_comp_right (n := ∞)
    (fun y hy => (hf y hy).contDiffWithinAt) hs.uniqueDiffOn hgs.uniqueDiffOn hgx
    (i := k) (by simp)
  have h3 : iteratedFDerivWithin ℝ k f s (g x) = iteratedFDeriv ℝ k f (g x) :=
    iteratedFDerivWithin_of_isOpen k hs hgx
  change iteratedFDeriv ℝ k (f ∘ g) x = a ^ k • iteratedFDeriv ℝ k f (g x)
  rw [h1, h2, h3]
  ext m
  simp [g, ContinuousMultilinearMap.map_smul_univ]
private theorem radial_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec, x ≠ 0 →
      ‖iteratedFDeriv ℝ (n+1) (fun y : Vec => ‖y‖) x‖ * ‖x‖^n ≤ C := by
  let f : Vec → ℝ := fun y => ‖y‖
  have hf : ∀ x : Vec, x ≠ 0 → ContDiffAt ℝ ∞ f x := fun x hx => contDiffAt_norm ℝ hx
  have hcomp : IsCompact (sphere (0 : Vec) 1) := isCompact_sphere (0 : Vec) 1
  have hcont : ContinuousOn (iteratedFDeriv ℝ (n + 1) f) (sphere (0 : Vec) 1) := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu
      norm_num at hu
    exact ((hf u hu0).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right M 0, fun x hx => ?_⟩
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Vec := ‖x‖⁻¹ • x
  have hu_mem : u ∈ sphere (0 : Vec) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [u, norm_smul, ha.ne']
  have hu0 : u ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hx
  have hau : ‖x‖ • u = x := smul_inv_smul₀ ha.ne' x
  have hdil := local_dilation ha hf (n + 1) hu0
  have hfun : (fun y : Vec => f (‖x‖ • y)) = fun y : Vec => ‖x‖ • f y := by
    ext y
    simp [f, norm_smul]
  rw [hfun, hau] at hdil
  have hsmul : iteratedFDeriv ℝ (n + 1) (fun y : Vec => ‖x‖ • f y) u =
      ‖x‖ • iteratedFDeriv ℝ (n + 1) f u :=
    iteratedFDeriv_const_smul_apply (a := ‖x‖) ((hf u hu0).of_le (by simp))
  rw [hsmul] at hdil
  have hnorm : ‖‖x‖ • iteratedFDeriv ℝ (n + 1) f u‖ =
      ‖‖x‖ ^ (n + 1) • iteratedFDeriv ℝ (n + 1) f x‖ := congrArg norm hdil
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (pow_pos ha (n + 1))] at hnorm
  have h_eq : ‖iteratedFDeriv ℝ (n + 1) f x‖ * ‖x‖ ^ n = ‖iteratedFDeriv ℝ (n + 1) f u‖ := by
    apply mul_left_cancel₀ ha.ne'
    calc ‖x‖ * (‖iteratedFDeriv ℝ (n + 1) f x‖ * ‖x‖ ^ n)
        = (‖x‖ ^ n * ‖x‖) * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by ring
      _ = ‖x‖ ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by rw [← pow_succ]
      _ = ‖x‖ * ‖iteratedFDeriv ℝ (n + 1) f u‖ := hnorm.symm
  calc ‖iteratedFDeriv ℝ (n + 1) f x‖ * ‖x‖ ^ n
      = ‖iteratedFDeriv ℝ (n + 1) f u‖ := h_eq
    _ ≤ M := hM u hu_mem
    _ ≤ max M 0 := le_max_left M 0

private theorem affine_norm_jet (n : ℕ) (a b : ℝ) {x : Vec} (hx : x ≠ 0) :
    iteratedFDeriv ℝ (n+1) (fun y : Vec => (‖y‖ - a) / b) x =
      b⁻¹ • iteratedFDeriv ℝ (n+1) (fun y : Vec => ‖y‖) x := by
  have hfn : (fun y : Vec => (‖y‖ - a) / b) = b⁻¹ • fun y : Vec => ‖y‖ - a := by
    ext y
    simp [div_eq_inv_mul]
  have hsub : (fun y : Vec => ‖y‖ - a) = (fun y : Vec => ‖y‖) - fun _ : Vec => a := rfl
  have hnorm : ContDiffAt ℝ ((n + 1 : ℕ)) (fun y : Vec => ‖y‖) x := contDiffAt_norm ℝ hx
  have hconst : ContDiffAt ℝ ((n + 1 : ℕ)) (fun _ : Vec => a) x := contDiffAt_const
  rw [hfn, iteratedFDeriv_const_smul_apply (a := b⁻¹) (hnorm.sub hconst), hsub,
    iteratedFDeriv_sub_apply hnorm hconst,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, sub_zero]


end CriticalNS.Radial

end Shard_RadialJets

section Shard_RotationVolume

/-!
# Bad Translations for Rectilinear Ideal Paths

Here ℓ is the radius of the ball of admissible translations and d is the required
minimal separation. Both classes of ideal paths have the form x + s(t)ξ.
Choosing a unit normal orthogonal to ξ inside the orthogonal complement of the
rotation axis and testing separation along that normal eliminates the entire
parameter s, requiring no length, continuity, or measurability hypotheses on s.
-/

namespace CriticalNS.Rotations

open Module Submodule MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

/-! Ratio of the volume to that of the ball of admissible translations, using outer measure without assuming measurability of the bad set. -/
@[expose] def fraction (ℓ : ℝ) (S : Set Vec) : ℝ :=
  volume.real S / volume.real (closedBall (0 : Vec) ℓ)

private theorem volume_displacementBall_pos {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < volume.real (closedBall (0 : Vec) ℓ) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ hℓ).ne' measure_closedBall_lt_top.ne

@[expose] def slab (n : Vec) (a ℓ w : ℝ) : Set Vec :=
  closedBall (0 : Vec) ℓ ∩ {y | |⟪n, y⟫ + a| < w}

private theorem measurableSet_slab (n : Vec) (a ℓ w : ℝ) : MeasurableSet (slab n a ℓ w) := by
  apply measurableSet_closedBall.inter
  exact (isOpen_lt ((continuous_const.inner continuous_id).add continuous_const).abs
    continuous_const).measurableSet

private def translate (n : Vec) (w : ℝ) (i : ℕ) : Vec := ((i : ℝ) * (2 * w)) • n

private def copy (n : Vec) (a ℓ w : ℝ) (i : ℕ) : Set Vec :=
  (fun y => y - translate n w i) ⁻¹' slab n a ℓ w

private theorem copies_disjoint {n : Vec} (hn : ‖n‖ = 1) (a ℓ : ℝ) {w : ℝ} (hw : 0 < w)
    {i j : ℕ} (hij : i < j) : Disjoint (copy n a ℓ w i) (copy n a ℓ w j) := by
  refine Set.disjoint_left.mpr fun y hi hj => ?_
  have h₁ := (abs_lt.mp (show |⟪n, y - translate n w i⟫ + a| < w from hi.2)).2
  have h₂ := (abs_lt.mp (show |⟪n, y - translate n w j⟫ + a| < w from hj.2)).1
  simp only [translate, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one] at h₁ h₂
  have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  linarith [mul_le_mul_of_nonneg_right hstep hw.le]

private theorem copy_subset {n : Vec} (hn : ‖n‖ = 1) (a : ℝ) {ℓ w : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) {i : ℕ} (hi : i ≤ ⌊ℓ / (2 * w)⌋₊) :
    copy n a ℓ w i ⊆ closedBall (0 : Vec) (2 * ℓ) := by
  intro y hy
  have hy' : ‖y - translate n w i‖ ≤ ℓ := by
    simpa only [mem_closedBall, dist_zero_right] using hy.1
  have ht : ‖translate n w i‖ ≤ ℓ := by
    rw [translate, norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
    exact (le_div_iff₀ (by positivity)).mp
      ((Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity)))
  rw [mem_closedBall, dist_zero_right]
  linarith [norm_le_norm_sub_add y (translate n w i)]

/-- Translates spaced by 2w along the unit normal are pairwise disjoint and contained in the ball of radius 2ℓ. -/
private theorem slab_volume_le {n : Vec} (hn : ‖n‖ = 1) (a : ℝ) {ℓ w : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) :
    ℓ * volume.real (slab n a ℓ w) ≤ 16 * w * volume.real (closedBall (0 : Vec) ℓ) := by
  let N := ⌊ℓ / (2 * w)⌋₊ + 1
  let S := Finset.range N
  let F := copy n a ℓ w
  have hd : (↑S : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact copies_disjoint hn a ℓ hw h
    · exact (copies_disjoint hn a ℓ hw h).symm
  have hm (i : ℕ) (_ : i ∈ S) : MeasurableSet (F i) :=
    (measurableSet_slab n a ℓ w).preimage (measurable_sub_const _)
  have hb (i : ℕ) (hi : i ∈ S) : F i ⊆ closedBall (0 : Vec) (2 * ℓ) :=
    copy_subset hn a hℓ hw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have ht (i : ℕ) : volume.real (F i) = volume.real (slab n a ℓ w) :=
    (measurePreserving_sub_right volume (translate n w i)).measureReal_preimage
      (measurableSet_slab n a ℓ w).nullMeasurableSet
  have hpack : (N : ℝ) * volume.real (slab n a ℓ w) ≤
      8 * volume.real (closedBall (0 : Vec) ℓ) := by
    calc
      _ = ∑ i ∈ S, volume.real (F i) := by simp [ht, S]
      _ = volume.real (⋃ i ∈ S, F i) := (measureReal_biUnion_finset hd hm
        (fun i hi => measure_ne_top_of_subset (hb i hi) measure_closedBall_lt_top.ne)).symm
      _ ≤ volume.real (closedBall (0 : Vec) (2 * ℓ)) :=
        measureReal_mono (iUnion₂_subset hb) measure_closedBall_lt_top.ne
      _ = _ := by
        rw [Measure.addHaar_real_closedBall volume _ (by positivity),
          Measure.addHaar_real_closedBall volume _ hℓ.le, finrank_euclideanSpace_fin]
        ring
  have hN : ℓ ≤ (N : ℝ) * (2 * w) := by
    rw [← div_le_iff₀ (by positivity)]
    simpa [N] using (Nat.lt_floor_add_one (ℓ / (2 * w))).le
  calc
    _ ≤ ((N : ℝ) * (2 * w)) * volume.real (slab n a ℓ w) :=
      mul_le_mul_of_nonneg_right hN measureReal_nonneg
    _ = 2 * w * ((N : ℝ) * volume.real (slab n a ℓ w)) := by ring
    _ ≤ 2 * w * (8 * volume.real (closedBall (0 : Vec) ℓ)) :=
      mul_le_mul_of_nonneg_left hpack (by positivity)
    _ = _ := by ring

private theorem fraction_le_of_subset_slab {n : Vec} (hn : ‖n‖ = 1) {a ℓ w : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) {S : Set Vec} (hS : S ⊆ slab n a ℓ w) :
    fraction ℓ S ≤ 16 * w / ℓ := by
  have hmono : volume.real S ≤ volume.real (slab n a ℓ w) :=
    measureReal_mono hS (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)
  rw [fraction, div_le_div_iff₀ (volume_displacementBall_pos hℓ) hℓ, mul_comm]
  exact (mul_le_mul_of_nonneg_left hmono hℓ.le).trans (slab_volume_le hn a hℓ hw)

theorem fraction_mono {ℓ : ℝ} {S T : Set Vec} (h : S ⊆ T) (hT : T ⊆ closedBall (0 : Vec) ℓ) :
    fraction ℓ S ≤ fraction ℓ T :=
  div_le_div_of_nonneg_right
    (measureReal_mono h (measure_ne_top_of_subset hT measure_closedBall_lt_top.ne)) measureReal_nonneg

theorem fraction_biUnion_le {ι : Type*} {ℓ : ℝ} (I : Finset ι) (F : ι → Set Vec)
    (B : ℝ) (h : ∀ i ∈ I, fraction ℓ (F i) ≤ B) :
    fraction ℓ (⋃ i ∈ I, F i) ≤ I.card * B := by
  calc
    _ ≤ (∑ i ∈ I, volume.real (F i)) / volume.real (closedBall (0 : Vec) ℓ) :=
      div_le_div_of_nonneg_right (measureReal_biUnion_finset_le I F) measureReal_nonneg
    _ = ∑ i ∈ I, fraction ℓ (F i) := by rw [Finset.sum_div]; rfl
    _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum h
    _ = _ := by simp

private theorem finrank_line_le (ξ : Vec) : finrank ℝ (ℝ ∙ ξ) ≤ 1 := by
  by_cases h : ξ = 0
  · rw [h, span_zero_singleton, finrank_bot]
    exact Nat.zero_le _
  · exact (finrank_span_singleton h).le

/-- Orthogonal simultaneously to an at most one-dimensional subspace and an arbitrary direction. -/
private theorem exists_unit_normal (K : Submodule ℝ Vec) (hK : finrank ℝ K ≤ 1) (ξ : Vec) :
    ∃ n : Vec, ‖n‖ = 1 ∧ n ∈ Kᗮ ∧ ⟪n, ξ⟫ = 0 := by
  let W := K ⊔ ℝ ∙ ξ
  have hW : finrank ℝ W ≤ 2 := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq K (ℝ ∙ ξ)
    have hξ := finrank_line_le ξ
    unfold W
    omega
  have hne : Wᗮ ≠ ⊥ := by
    intro he
    have hd : finrank ℝ W + finrank ℝ Wᗮ = 3 :=
      W.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
    rw [he, finrank_bot] at hd
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let n := ‖v‖⁻¹ • v
  have hn : n ∈ Wᗮ := Wᗮ.smul_mem _ hv
  refine ⟨n, ?_, fun u hu => hn u (mem_sup_left hu), ?_⟩
  · simpa using (norm_smul_inv_norm (𝕜 := ℝ) hv0)
  · exact (W.mem_orthogonal' n).mp hn ξ (mem_sup_right (mem_span_singleton_self ξ))

private theorem inner_le_projection {g : Gamma} {n : Vec} (hn : ‖n‖ = 1) (hp : n ∈ normalPlane g)
    (z : Vec) : |⟪n, z⟫| ≤ ‖(normalPlane g).starProjection z‖ := by
  have hproj : ⟪n, (normalPlane g).starProjection z⟫ = ⟪n, z⟫ := by
    rw [normalPlane, starProjection_orthogonal_val, inner_sub_right,
      ((fixedSpace g).mem_orthogonal' n).mp hp _ ((fixedSpace g).starProjection_apply_mem z),
      sub_zero]
  simpa only [hproj, hn, one_mul] using abs_real_inner_le_norm n ((normalPlane g).starProjection z)

/-- Allows arbitrary longitudinal parameters along the two lines without coupling their values. -/
@[expose] def lineBad (x ξ z η : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧
    ∃ s t : ℝ, dist (x + s • ξ + y) (z + t • η) < d}

private theorem lineBad_fraction (x ξ z η : Vec) {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) :
    fraction ℓ (lineBad x ξ z η ℓ d) ≤ 16 * d / ℓ := by
  obtain ⟨n, hn, hnη, hnξ⟩ := exists_unit_normal (ℝ ∙ η) (finrank_line_le η) ξ
  have he := mem_orthogonal_singleton_iff_inner_left.mp hnη
  apply fraction_le_of_subset_slab (a := ⟪n, x⟫ - ⟪n, z⟫) hn hℓ hd
  rintro y ⟨hy, s, t, h⟩
  refine ⟨hy, ?_⟩
  rw [dist_eq_norm] at h
  have hb := abs_real_inner_le_norm n (x + s • ξ + y - (z + t • η))
  rw [hn, one_mul, inner_sub_right, inner_add_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, he, hnξ, mul_zero, mul_zero,
    add_zero, add_zero, add_comm, add_sub_assoc] at hb
  exact hb.trans_lt h

@[expose] def relativeBad (g : Gamma) (x ξ : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ s : ℝ, ‖displacement g (x + s • ξ + y)‖ < d}

private theorem relativeBad_fraction :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Gamma), g ≠ 1 → ∀ (x ξ : Vec) (ℓ d : ℝ),
      0 < ℓ → 0 < d → fraction ℓ (relativeBad g x ξ ℓ d) ≤ C * d / ℓ := by
  obtain ⟨C, hC, hP⟩ := exists_uniform_inverse
  refine ⟨16 * C, by positivity, fun g hg x ξ ℓ d hℓ hd => ?_⟩
  obtain ⟨n, hn, hp, he⟩ := exists_unit_normal (fixedSpace g) (finrank_fixedSpace hg).le ξ
  rw [mul_assoc]
  apply fraction_le_of_subset_slab (a := ⟪n, x⟫) hn hℓ (mul_pos hC hd)
  rintro y ⟨hy, s, h⟩
  refine ⟨hy, ?_⟩
  have hb := (inner_le_projection (g := g) hn hp (x + s • ξ + y)).trans (hP g _)
  rw [inner_add_right, inner_add_right, real_inner_smul_right, he, mul_zero, add_zero,
    add_comm ⟪n, x⟫] at hb
  exact hb.trans_lt (mul_lt_mul_of_pos_left h hC)

/-- The ideal path need only lie on this line; the bad set already takes the union over all times simultaneously. -/
@[expose] def orbitBad (x ξ : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ (s : ℝ) (g h : Gamma), g ≠ h ∧
    dist (rotate g (x + s • ξ + y)) (rotate h (x + s • ξ + y)) < d}

private theorem orbitBad_fraction :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : Vec) (ℓ d : ℝ), 0 < ℓ → 0 < d →
      fraction ℓ (orbitBad x ξ ℓ d) ≤ C * d / ℓ := by
  obtain ⟨C, hC, h⟩ := relativeBad_fraction
  refine ⟨23 * C, by positivity, fun x ξ ℓ d hℓ hd => ?_⟩
  let I := Finset.univ.erase (1 : Gamma)
  let F := fun g => relativeBad g x ξ ℓ d
  have hsub : orbitBad x ξ ℓ d ⊆ ⋃ g ∈ I, F g := by
    rintro y ⟨hy, s, g, k, hgk, hdist⟩
    rw [dist_rotate_rotate] at hdist
    exact mem_iUnion₂.mpr ⟨g⁻¹ * k, Finset.mem_erase.mpr
      ⟨mt inv_mul_eq_one.mp hgk, Finset.mem_univ _⟩, hy, s, hdist⟩
  have hI : I.card = 23 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_gamma]
  calc
    _ ≤ fraction ℓ (⋃ g ∈ I, F g) :=
      fraction_mono hsub (iUnion₂_subset fun _ _ _ hy => hy.1)
    _ ≤ I.card * (C * d / ℓ) := fraction_biUnion_le I F _ fun g hg =>
      h g (Finset.mem_erase.mp hg).1 x ξ ℓ d hℓ hd
    _ = _ := by rw [hI]; push_cast; ring

/-- Two complete orbits require checking only 24 relative orientations. -/
@[expose] def otherOrbitBad (x ξ z η : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ (s t : ℝ) (g h : Gamma),
    dist (rotate g (x + s • ξ + y)) (rotate h (z + t • η)) < d}

private theorem otherOrbitBad_fraction (x ξ z η : Vec) {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) :
    fraction ℓ (otherOrbitBad x ξ z η ℓ d) ≤ 384 * d / ℓ := by
  let F := fun g => lineBad x ξ (rotate g z) (rotate g η) ℓ d
  have hsub : otherOrbitBad x ξ z η ℓ d ⊆ ⋃ g ∈ Finset.univ, F g := by
    rintro y ⟨hy, s, t, g, h, hdist⟩
    refine mem_iUnion₂.mpr ⟨g⁻¹ * h, Finset.mem_univ _, hy, s, t, ?_⟩
    rw [← (rotate g).symm.isometry.dist_eq, LinearIsometryEquiv.symm_apply_apply] at hdist
    rw [← map_smul, ← map_add, rotate_mul, rotate_inv]
    exact hdist
  calc
    _ ≤ fraction ℓ (⋃ g ∈ Finset.univ, F g) :=
      fraction_mono hsub (iUnion₂_subset fun _ _ _ hy => hy.1)
    _ ≤ (Finset.univ : Finset Gamma).card * (16 * d / ℓ) :=
      fraction_biUnion_le _ F _ fun _ _ => lineBad_fraction _ _ _ _ hℓ hd
    _ = _ := by rw [Finset.card_univ, card_gamma]; push_cast; ring

private theorem fraction_union_le (ℓ : ℝ) (S T : Set Vec) :
    fraction ℓ (S ∪ T) ≤ fraction ℓ S + fraction ℓ T := by
  unfold fraction
  rw [← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg

private theorem exists_outside_of_fraction_lt_one {ℓ : ℝ} (hℓ : 0 < ℓ) {S : Set Vec}
    (hS : S ⊆ closedBall (0 : Vec) ℓ) (h : fraction ℓ S < 1) :
    ∃ y ∈ closedBall (0 : Vec) ℓ, y ∉ S := by
  by_contra! hc
  have hb : closedBall (0 : Vec) ℓ ⊆ S := fun y hy => hc y hy
  have he : fraction ℓ (closedBall (0 : Vec) ℓ) = 1 :=
    div_self (volume_displacementBall_pos hℓ).ne'
  exact (not_le_of_gt h) (he ▸ fraction_mono hb hS)

/-- Places new orbits inductively; S may incorporate old orbits and other exclusions without measurability hypotheses. -/
theorem exists_separated_translation :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (I : Finset ι) (x ξ : Vec) (z η : ι → Vec) (ℓ d : ℝ) (S : Set Vec),
      0 < ℓ → 0 < d → S ⊆ closedBall (0 : Vec) ℓ →
      fraction ℓ S + (C + 384 * I.card) * d / ℓ < 1 →
      ∃ y ∈ closedBall (0 : Vec) ℓ, y ∉ S ∧
        (∀ (s : ℝ) (g h : Gamma), g ≠ h →
          d ≤ dist (rotate g (x + s • ξ + y)) (rotate h (x + s • ξ + y))) ∧
        (∀ i ∈ I, ∀ (s t : ℝ) (g h : Gamma),
          d ≤ dist (rotate g (x + s • ξ + y)) (rotate h (z i + t • η i))) := by
  obtain ⟨C, hC, h⟩ := orbitBad_fraction
  refine ⟨C, hC, fun {_} I x ξ z η ℓ d S hℓ hd hS hsum => ?_⟩
  let F := fun i => otherOrbitBad x ξ (z i) (η i) ℓ d
  let T := S ∪ (orbitBad x ξ ℓ d ∪ ⋃ i ∈ I, F i)
  have hT : T ⊆ closedBall (0 : Vec) ℓ :=
    union_subset hS (union_subset (fun _ hy => hy.1)
      (iUnion₂_subset fun _ _ _ hy => hy.1))
  have hf : fraction ℓ T < 1 := by
    calc
      _ ≤ fraction ℓ S + fraction ℓ (orbitBad x ξ ℓ d ∪ ⋃ i ∈ I, F i) :=
        fraction_union_le _ _ _
      _ ≤ fraction ℓ S + (fraction ℓ (orbitBad x ξ ℓ d) + fraction ℓ (⋃ i ∈ I, F i)) :=
        add_le_add le_rfl (fraction_union_le _ _ _)
      _ ≤ fraction ℓ S + (C * d / ℓ + I.card * (384 * d / ℓ)) :=
        add_le_add le_rfl (add_le_add (h x ξ ℓ d hℓ hd)
          (fraction_biUnion_le I F _ fun _ _ => otherOrbitBad_fraction _ _ _ _ hℓ hd))
      _ = fraction ℓ S + (C + 384 * I.card) * d / ℓ := by ring
      _ < 1 := hsum
  obtain ⟨y, hy, he⟩ := exists_outside_of_fraction_lt_one hℓ hT hf
  refine ⟨y, hy, fun hmem => he (Or.inl hmem), ?_, ?_⟩
  · intro s g k hgk
    exact le_of_not_gt fun hlt => he (Or.inr (Or.inl ⟨hy, s, g, k, hgk, hlt⟩))
  · intro i hi s t g k
    exact le_of_not_gt fun hlt => he (Or.inr (Or.inr
      (mem_iUnion₂.mpr ⟨i, hi, hy, s, t, g, k, hlt⟩)))

/-- Drift errors of the two centers are subtracted directly from the ideal separation. -/
private theorem separation_after_drift (g h : Gamma) {x x' y y' : Vec} {d e f : ℝ}
    (hx : dist x x' ≤ e) (hy : dist y y' ≤ f)
    (hd : d + e + f ≤ dist (rotate g x) (rotate h y)) :
    d ≤ dist (rotate g x') (rotate h y') := by
  have h₁ := dist_triangle (rotate g x) (rotate g x') (rotate h y)
  have h₂ := dist_triangle (rotate g x') (rotate h y') (rotate h y)
  rw [(rotate g).isometry.dist_eq] at h₁
  rw [(rotate h).isometry.dist_eq, dist_comm y' y] at h₂
  linarith
end CriticalNS.Rotations

end Shard_RotationVolume

section Shard_RadialShell

/-! Radial cutoff with fixed profile, extracting s⁻ᵏ order by order on a
transition annulus of radius a and width b, where 0 < s ≤ min a b; for narrow
annuli one may take s = b directly. -/

namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


variable {a b : ℝ}

@[expose] def shell (a b : ℝ) (x : Vec) := profile ((‖x‖-a)/b)

private theorem shell_mem (a b : ℝ) (x : Vec) : shell a b x ∈ Icc (0:ℝ) 1 := profile_mem _

theorem shell_one (hb : 0 < b) {x : Vec} (hx : ‖x‖ ≤ a) : shell a b x = 1 := by
  simp [shell,profile,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hb.le)]

private theorem shell_zero (hb : 0 < b) {x : Vec} (hx : a+b ≤ ‖x‖) : shell a b x = 0 := by
  simp [shell,profile,Real.smoothTransition.one_of_one_le ((one_le_div hb).mpr (by linarith : b ≤ ‖x‖-a))]

theorem shell_support (hb : 0 < b) : tsupport (shell a b) ⊆ closedBall 0 (a+b) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun hn => hx (shell_zero hb hn.le)

private theorem shell_germ (hb : 0 < b) {x : Vec} (hx : ‖x‖ < a) :
    shell a b =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact shell_one hb (le_of_lt hy)

theorem shell_smooth (ha : 0 < a) (hb : 0 < b) : ContDiff ℝ ∞ (shell a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (shell_germ hb (by simpa using ha : ‖(0:Vec)‖ < a))
  exact profile_smooth.contDiffAt.comp x (((contDiffAt_norm ℝ hx).sub contDiffAt_const).div_const b)

theorem jet_bounds (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ i ≤ n, ∀ t, ‖iteratedFDeriv ℝ i profile t‖ ≤ C) ∧
      ∀ i < n, ∀ x : Vec, x ≠ 0 →
        ‖iteratedFDeriv ℝ (i+1) (fun y : Vec => ‖y‖) x‖ * ‖x‖^i ≤ C := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,?_,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    intro i hi t
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero, Real.norm_of_nonneg (profile_mem t).1]
    exact (profile_mem t).2
  | succ n ih =>
    obtain ⟨C,hC,hp,hr⟩ := ih
    obtain ⟨U,_,hu⟩ := profile_derivatives n
    obtain ⟨V,_,hv⟩ := radial_bound n
    refine ⟨max C (max U V),hC.trans (le_max_left _ _),?_,?_⟩
    · intro i hi t
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (hu t).trans ((le_max_left U V).trans (le_max_right _ _))
      exact (hp i (Nat.le_of_lt_succ hi) t).trans (le_max_left _ _)
    · intro i hi x hx
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
      · exact (hv x hx).trans ((le_max_right U V).trans (le_max_right _ _))
      exact (hr i hi x hx).trans (le_max_left _ _)

@[expose] def jetCost (n : ℕ) := (jet_bounds n).choose

private theorem jetCost_ge (n : ℕ) : 1 ≤ jetCost n := (jet_bounds n).choose_spec.1

@[expose] def cost (n : ℕ) := (n.factorial : ℝ) * jetCost n * jetCost n ^ n

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by
  have h := jetCost_ge n
  unfold cost
  positivity

private theorem argument_bound_scaled {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) {x : Vec} (hx : s ≤ ‖x‖)
    {i n : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (a : ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : Vec => (‖y‖-a)/b) x‖ ≤ (s/b) * (jetCost n / s)^i := by
  cases i with
  | zero => omega
  | succ i =>
    have hb := hs.trans_le hsb
    have hx' := norm_pos_iff.mp (hs.trans_le hx)
    have hb' : ‖iteratedFDeriv ℝ (i+1) (fun y : Vec => ‖y‖) x‖ * s^i ≤ jetCost n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hx _) (norm_nonneg _)).trans
        ((jet_bounds n).choose_spec.2.2 i hn x hx')
    rw [affine_norm_jet _ _ _ hx',norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le,
      show b⁻¹ = s / b * s⁻¹ by field_simp,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hs hb).le
    rw [div_pow,le_div_iff₀ (by positivity)]
    refine le_trans ?_ (le_self_pow₀ (jetCost_ge n) (Nat.succ_ne_zero i))
    rw [pow_succ]
    convert hb' using 1
    field_simp


private theorem argument_bound_of_le {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) {x : Vec} (hx : s ≤ ‖x‖)
    {i n : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (a : ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : Vec => (‖y‖-a)/b) x‖ ≤ (jetCost n / s)^i := by
  have h := jetCost_ge n
  exact (argument_bound_scaled hs hsb hx hi hn a).trans
    (mul_le_of_le_one_left (by positivity) ((div_le_one (hs.trans_le hsb)).mpr hsb))

private theorem argument_bound (hb : 0 < b) {x : Vec} (hx : b ≤ ‖x‖)
    {i n : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (a : ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : Vec => (‖y‖-a)/b) x‖ ≤ (jetCost n / b)^i :=
  argument_bound_of_le hb le_rfl hx hi hn a

/-! Setting t^n = s/b ensures that each lower-order derivative of the inner function retains at least one factor of s/b. -/
theorem shell_bound_scaled {s : ℝ} (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (x : Vec) {n : ℕ} (hn₀ : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ (s/b) * (cost n / s^n) := by
  have hb := hs₀.trans_le hsb
  rcases lt_or_ge ‖x‖ a with hx | hx
  · rw [((shell_germ hb hx).iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds,
      iteratedFDeriv_const_of_ne hn₀,Pi.zero_apply,norm_zero]
    exact mul_nonneg (div_pos hs₀ hb).le (div_nonneg (cost_nonneg _) (by positivity))
  have hq : s/b ∈ Icc ((0:ℝ)^n) (1^n) := by
    rw [zero_pow hn₀,one_pow]
    exact ⟨(div_pos hs₀ hb).le,(div_le_one hb).mpr hsb⟩
  obtain ⟨t,ht,hp⟩ := intermediate_value_Icc zero_le_one
    ((continuous_id'.pow n).continuousOn (s := Icc (0:ℝ) 1)) hq
  change t^n = s/b at hp
  let S : Set Vec := {0}ᶜ
  let f := fun y : Vec => (‖y‖-a)/b
  have hs : IsOpen S := isOpen_compl_singleton
  have hx' : x ∈ S := norm_pos_iff.mp ((hs₀.trans_le hsa).trans_le hx)
  have hf : ContDiffOn ℝ ∞ f S := fun y hy =>
    (((contDiffAt_norm ℝ (show y ≠ 0 from hy)).sub contDiffAt_const).div_const b).contDiffWithinAt
  have hg (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i profile univ (f x)‖ ≤ jetCost n := by
    rw [iteratedFDerivWithin_univ]
    exact (jet_bounds n).choose_spec.2.1 i hi _
  have hd (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f S x‖ ≤ (t*(jetCost n / s))^i := by
    rw [iteratedFDerivWithin_of_isOpen i hs hx']
    rw [mul_pow]
    have h := jetCost_ge n
    refine (argument_bound_scaled hs₀ hsb (hsa.trans hx) hi hn a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← hp]
    exact pow_le_pow_of_le_one ht.1 ht.2 hn
  have h := norm_iteratedFDerivWithin_comp_le profile_smooth.contDiffOn hf
    (by simp : (n : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ _ _) hx' hg hd
  rw [iteratedFDerivWithin_of_isOpen n hs hx',mul_pow,hp,div_pow] at h
  refine h.trans_eq ?_
  unfold cost
  ring

private theorem shell_bound_of_le {s : ℝ} (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (x : Vec) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ cost n / s^n := by
  by_cases hn : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (shell_mem a b x).1,
      pow_zero,div_one,cost,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,mul_one]
    exact (shell_mem a b x).2.trans (jetCost_ge _)
  exact (shell_bound_scaled hs₀ hsa hsb x hn).trans
    (mul_le_of_le_one_left (div_nonneg (cost_nonneg _) (by positivity))
      ((div_le_one (hs₀.trans_le hsb)).mpr hsb))

theorem shell_bound (hb : 0 < b) (hba : b ≤ a) (x : Vec) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ cost n / b^n :=
  shell_bound_of_le hb hba le_rfl x n
end CriticalNS.Radial

end Shard_RadialShell

section Shard_BandTests

/-! All frequency bands share a single finite-dimensional projected test space; point selection preserves only linear functionals on this space. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open UnitAddTorus

@[expose] def bandTests (S : Finset Freq) : Submodule ℝ SpatialTest where
  carrier := {φ | ∀ i, (fun x => φ.val x i) ∈ band S}
  add_mem' := by
    intro φ ψ hφ hψ i
    exact (band S).add_mem (hφ i) (hψ i)
  zero_mem' := fun _ => (band S).zero_mem
  smul_mem' := fun c φ hφ i => (band S).smul_mem c (hφ i)

@[expose] def testEmbedding (S : Finset Freq) : bandTests S →ₗ[ℝ] (Axis → band S) where
  toFun φ i := ⟨fun x => φ.val.val x i, φ.property i⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem testEmbedding_injective (S : Finset Freq) : Function.Injective (testEmbedding S) := by
  intro φ ψ he
  apply Subtype.ext
  apply Subtype.ext
  funext x
  ext i
  exact congrFun (congrArg Subtype.val (congrFun he i)) x

instance tests_finite (S : Finset Freq) : FiniteDimensional ℝ (bandTests S) :=
  FiniteDimensional.of_injective (testEmbedding S) (testEmbedding_injective S)

theorem kernelTest_band {m : Freq → ℂ} (hm : FiniteSymbol m) {S : Finset Freq}
    (hs : ∀ k ∉ S, m (-k) = 0) (x : Torus) (i : Axis) :
    projectTest (kernelTest m x i) (hm.smooth_kernelTest x i) ∈ bandTests S := by
  intro j
  refine ⟨test_smooth _ j, fun k hk => ?_⟩
  have hu : Integrable (fun _ => EuclideanSpace.single i (1:ℝ)) (Measure.dirac x) :=
    integrable_const _
  have hc : sliceCoeff (kernelTest m x i) k = 0 := by
    rw [kernelTest_eq, hm.reflect.coeff_vectorDensity hu, reflectedSymbol, hs k hk, zero_smul]
  have hz (j : Axis) : mFourierCoeff (fun y => (kernelTest m x i y j : ℂ)) k = 0 := congrFun hc j
  change mFourierCoeff (fun y => (leray (kernelTest m x i) y j : ℂ)) k = 0
  simp [mFourierCoeff_leray (hm.smooth_kernelTest x i), hz]

theorem symbol_centered {G : Residual} {m : Freq → ℂ} (hm : FiniteSymbol m) {S : Finset Freq}
    (hs : ∀ k ∉ S, m (-k) = 0) (hg : ∀ φ ∈ bandTests S, G φ = 0) :
    hm.residual G = 0 := by
  ext x i
  rw [hm.residual_apply]
  exact hg _ (kernelTest_band hm hs x i)

theorem band_outside {D d r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (h : r ≤ d) (k : Freq) (hk : k ∉ freqBall (r/D) 2) : bandSymbol (d/D) (-k) = 0 := by
    have hd := hr.trans_le h
    by_contra hn
    have hm := ((bandSymbol_ne_zero_iff _ _).mp hn).2
    rw [norm_scaledFrequency (div_pos hd hD).le,frequency_neg,norm_neg] at hm
    apply hk
    rw [mem_freqBall (div_pos hr hD), norm_scaledFrequency (div_pos hr hD).le]
    exact le_trans (by gcongr) hm.le

theorem band_centered {G : Residual} {D d r : ℝ} (hd : 0 < d) (hD : 0 < D) (hr : 0 < r)
    (h : r ≤ d) (hg : ∀ φ ∈ bandTests (freqBall (r/D) 2), G φ = 0) :
    residualBand hd hD G = 0 := by
  rw [residualBand,FiniteSymbol.physicalResidual,symbol_centered _ (band_outside hD hr h) hg,smul_zero]

end CriticalNS.Scheme

end Shard_BandTests

section Shard_RadialCutoff

/-! Toroidal cutoff of physical radius a and width b, separating unit-torus derivatives from physical derivatives order by order. -/

namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Bogovskii Chart Rotations
variable {D a b : ℝ}

theorem partials_period {f : Vec → ℝ} {r : ℝ}
    (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r) (hf : ContDiff ℝ ∞ f)
    (js : List Axis) : partials js (period f) = period (dirs (js.map Hill.axis) f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons,ih,List.map_cons]
    ext x
    rw [partialX_local_period hr ((tsupport_dirs f _).trans hs) (contDiff_dirs hf _),
      period_eq_rep hr ((tsupport_dirs f _).trans hs)]
    rfl

@[expose] def cutoff (D a b : ℝ) (x : Torus) := profile ((D * flatDist x 0 - a) / b)

theorem cutoff_mem (D a b : ℝ) (x : Torus) : cutoff D a b x ∈ Icc (0:ℝ) 1 :=
  profile_mem _

theorem cutoff_abs (D a b : ℝ) (x : Torus) : |cutoff D a b x| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_mem D a b x).1]
  exact (cutoff_mem D a b x).2

theorem cutoff_one (hb : 0 < b) {x : Torus} (hx : D * flatDist x 0 ≤ a) :
    cutoff D a b x = 1 := by
  simp [cutoff,profile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hb.le)]

theorem cutoff_zero (hb : 0 < b) {x : Torus} (hx : a + b ≤ D * flatDist x 0) :
    cutoff D a b x = 0 := by
  simp [cutoff,profile,Real.smoothTransition.one_of_one_le
    ((one_le_div hb).mpr (by linarith : b ≤ D * flatDist x 0 - a))]

private theorem cutoff_outside (hD : 0 < D) (hb : 0 < b) (x : Torus) (hx : (a+b)/D < flatDist x 0) :
    cutoff D a b x = 0 :=
  cutoff_zero hb ((div_lt_iff₀' hD).mp hx).le

theorem cutoff_act (D a b : ℝ) (g : Gamma) (x : Torus) :
    cutoff D a b (act g x) = cutoff D a b x := by
  have h := flatDist_act g x 0
  rw [act_zero] at h
  rw [cutoff,cutoff,h]

theorem cutoff_period (hD : 0 < D) (hb : 0 < b) (hr : (a+b)/D < 1/2) :
    cutoff D a b = period (shell (a/D) (b/D)) := by
  ext x
  rw [period_eq_rep (show a/D+b/D < 1/2 by rw [← add_div]; exact hr)
    (shell_support (div_pos hb hD)),shell,rep_norm,cutoff]
  congr 1
  field_simp

theorem cutoff_smooth (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) (hr : (a+b)/D < 1/2) :
    SmoothScalar (cutoff D a b) := by
  rw [cutoff_period hD hb hr]
  rw [add_div] at hr
  exact contDiff_local_period hr (shell_support (div_pos hb hD))
    (shell_smooth (div_pos ha hD) (div_pos hb hD))

private theorem cutoff_partials_scaled {s : ℝ} (hD : 0 < D) (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2)
    (js : List Axis) (hj : js.length ≠ 0) (x : Torus) :
    |partials js (cutoff D a b) x| ≤ s/b * (cost js.length * (D/s)^js.length) := by
  have hb := hs₀.trans_le hsb
  have h := div_pos hb hD
  have hf := shell_smooth (div_pos (hs₀.trans_le hsa) hD) h
  have hs := shell_support (a := a/D) h
  rw [cutoff_period hD hb hr]
  rw [add_div] at hr
  rw [partials_period hr hs hf,period_eq_rep hr ((tsupport_dirs _ _).trans hs),← Real.norm_eq_abs]
  have hm : ∀ v ∈ js.map Hill.axis, ‖v‖ ≤ 1 := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact (Hill.axis_norm i).le
  refine (norm_dirs_unit hf hm (rep x)).trans ?_
  rw [List.length_map]
  refine (shell_bound_scaled (div_pos hs₀ hD) (div_le_div_of_nonneg_right hsa hD.le)
    (div_le_div_of_nonneg_right hsb hD.le) _ hj).trans_eq ?_
  rw [div_eq_mul_inv _ ((s/D)^js.length),← inv_pow,inv_div,
    show s/D / (b/D) = s/b by field_simp]

private theorem cutoff_partials_of_le {s : ℝ} (hD : 0 < D) (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2) (js : List Axis) (x : Torus) :
    |partials js (cutoff D a b) x| ≤ cost js.length * (D/s)^js.length := by
  by_cases hj : js.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hj
    rw [List.length_nil,pow_zero,mul_one,cost,Nat.factorial_zero,Nat.cast_one,one_mul,
      pow_zero,mul_one]
    exact (cutoff_abs D a b x).trans (jetCost_ge _)
  exact (cutoff_partials_scaled hD hs₀ hsa hsb hr js hj x).trans
    (mul_le_of_le_one_left (mul_nonneg (cost_nonneg _) (by positivity))
      ((div_le_one (hs₀.trans_le hsb)).mpr hsb))

private theorem cutoff_partials (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a) (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |partials js (cutoff D a b) x| ≤ cost js.length * (D/b)^js.length :=
  cutoff_partials_of_le hD hb hba le_rfl hr js x

private theorem cutoff_physical_scaled {s : ℝ} (hD : 0 < D) (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2) (js : List Axis) (hj : js.length ≠ 0) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤
      s/b * (cost js.length / s^js.length) := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < (D^js.length)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (cutoff_partials_scaled hD hs₀ hsa hsb hr js hj x)
    (by positivity : 0 ≤ (D^js.length)⁻¹)).trans_eq ?_
  rw [div_pow]
  field_simp

private theorem cutoff_physical_of_le {s : ℝ} (hD : 0 < D) (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤ cost js.length / s^js.length := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < (D^js.length)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (cutoff_partials_of_le hD hs₀ hsa hsb hr js x) (by positivity :
    0 ≤ (D^js.length)⁻¹)).trans_eq ?_
  rw [div_pow]
  field_simp

private theorem cutoff_physical (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a) (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤ cost js.length / b^js.length :=
  cutoff_physical_of_le hD hb hba le_rfl hr js x

/-! Across the entire admissible range of radii, the worst-case ratio is b/a = 17/10. -/
theorem min_width_ge {R : ℝ} (hb : 0 ≤ b) (ha : R/3 ≤ a) (hout : a+b ≤ 9*R/10) :
    (10/17)*b ≤ min a b := by
  exact le_min (by linarith) (by linarith)

private theorem cutoff_physical_wide {R : ℝ} (hD : 0 < D) (hb : 0 < b)
    (ha : R/3 ≤ a) (hout : a+b ≤ 9*R/10) (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤
      (17/10 : ℝ)^(js.length-1) * (cost js.length / b^js.length) := by
  have h := le_min_iff.mp (min_width_ge hb.le ha hout)
  by_cases hj : js.length = 0
  · simpa only [hj,Nat.zero_sub,pow_zero,div_one,one_mul] using
      cutoff_physical_of_le hD (by positivity : 0 < (10/17)*b) h.1 h.2 hr js x
  refine (cutoff_physical_scaled hD (by positivity : 0 < (10/17)*b) h.1 h.2 hr js hj x).trans_eq ?_
  rw [mul_div_cancel_right₀ _ hb.ne',mul_pow,div_mul_eq_div_div,
    div_eq_mul_inv _ ((10/17)^js.length),← inv_pow,inv_div]
  generalize hn : js.length = n at *
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring
end CriticalNS.Radial

end Shard_RadialCutoff

section Shard_DampedOrders

/-!
# Physical Norms and Normalized Partial-Derivative Components

With physical period L and wavelength d, unit-torus derivatives carry the
factor r = d/L. Almost-everywhere L∞ control is upgraded to pointwise control
by continuity, and L¹ estimates retain the volume factor L³.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d r C : ℝ} {f g : Slice} {k : ℕ} {l m : List Axis}

@[expose] def scaledEntry (r : ℝ) (l : List Axis) (i : Axis) (f : Slice) (x : Torus) : ℝ :=
  r ^ l.length * partialsSlice l f x i

theorem smooth_scaledEntry (hf : SmoothSlice f) (r : ℝ) (l : List Axis) (i : Axis) :
    SmoothScalar (scaledEntry r l i f) :=
  contDiff_const.mul (smooth_partialsSlice hf l i)

theorem scaledEntry_smul (hf : SmoothSlice f) (r : ℝ) (l : List Axis) (i : Axis) (a : ℝ) :
    scaledEntry r l i (a • f) = a • scaledEntry r l i f := by
  funext x
  simp only [scaledEntry, partialsSlice_smul hf, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem scaledEntry_sub (hf : SmoothSlice f) (hg : SmoothSlice g)
    (r : ℝ) (l : List Axis) (i : Axis) :
    scaledEntry r l i (f-g) = scaledEntry r l i f - scaledEntry r l i g := by
  funext x
  simp only [scaledEntry, partialsSlice_sub hf hg, Pi.sub_apply, PiLp.sub_apply, mul_sub]

theorem scaledEntry_sum {ι : Type} {I : Finset ι} {F : ι → Slice}
    (hF : ∀ j ∈ I, SmoothSlice (F j)) (r : ℝ) (l : List Axis) (i : Axis) :
    scaledEntry r l i (∑ j ∈ I, F j) = ∑ j ∈ I, scaledEntry r l i (F j) := by
  funext x
  rw [← Finset.sum_coe_sort I, ← Finset.sum_coe_sort I (fun j => scaledEntry r l i (F j)),
    scaledEntry, partialsSlice_sum (V := fun j : I => F j) (fun j => hF j j.property)]
  simp only [Finset.sum_apply, scaledEntry, ← Finset.mul_sum]
  congr 1
  exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
    (fun j : I => partialsSlice l (F j) x) _

private theorem partials_scaledEntry (hf : SmoothSlice f) (r : ℝ) (l m : List Axis)
    (i : Axis) (x : Torus) :
    partials m (scaledEntry r l i f) x = r ^ l.length * partialsSlice (m ++ l) f x i := by
  have hs : scaledEntry r l i f = fun x => (r ^ l.length • partialsSlice l f) x i := rfl
  rw [hs, ← partialsSlice_apply, partialsSlice_smul (smooth_partialsSlice hf l),
    partialsSlice_append]
  rfl

private theorem weighted_partials_scaledEntry (hf : SmoothSlice f) (r : ℝ) (l m : List Axis)
    (i : Axis) (x : Torus) :
    r ^ m.length * partials m (scaledEntry r l i f) x = scaledEntry r (m ++ l) i f x := by
  rw [partials_scaledEntry hf, scaledEntry, List.length_append, pow_add, mul_assoc]

private theorem scaledEntry_le_jetMass (r : ℝ) (hl : l.length ≤ k)
    (i : Axis) (f : Slice) (x : Torus) :
    |scaledEntry r l i f x| ≤ jetMass r k (fun j => partialsSlice j f) x := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ‖r ^ j.length • partialsSlice j f x‖)
    (fun _ _ => norm_nonneg _) (mem_words.mpr hl))
  exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (r ^ l.length • partialsSlice l f x) i)

theorem jetMass_le_top (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C) (x : Torus) :
    jetMass (d/L) k (fun l => partialsSlice l f) x ≤ C := by
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  let J := jetMass (d/L) k (fun l => partialsSlice l f)
  have hc : Continuous J :=
    continuous_finsetSum _ fun l _ => ((smooth_partialsSlice hf l).smul _).continuous.norm
  have h : (fun x => max (J x) C) =ᵐ[dx] (fun _ => C) := by
    filter_upwards [jetMass_ae_le_top (g := fun j => partialsSlice j f)
      (k := k) hL hd (fun j _ => (smooth_partialsSlice hf j).integrable)] with x hx
    exact max_eq_right ((ENNReal.ofReal_le_ofReal_iff hC).mp (hx.trans hb))
  exact max_eq_right_iff.mp (congrFun
    (Measure.eq_of_ae_eq h (hc.max continuous_const) continuous_const) x)

theorem scaledEntry_le_top (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C)
    (hl : l.length ≤ k) (i : Axis) (x : Torus) :
    |scaledEntry (d/L) l i f x| ≤ C :=
  (scaledEntry_le_jetMass _ hl _ _ _).trans (jetMass_le_top hL hd hf hC hb x)

private theorem scaledEntry_le_one (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k 1 f ≤ ENNReal.ofReal C)
    (hl : l.length ≤ k) (i : Axis) :
    (∫ x, |scaledEntry (d/L) l i f x| ∂dx) ≤ C / L^3 := by
  have hi (j : List Axis) (_ : j ∈ words k) := (smooth_partialsSlice hf j).integrable
  have hi' : Integrable (scaledEntry (d/L) l i f) dx :=
    (smooth_scaledEntry hf _ _ _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [sliceNorm, physicalNorm_one_jetMass hL hd hi, ENNReal.ofReal_le_ofReal_iff hC] at hb
  rw [le_div_iff₀ (pow_pos hL _), mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (integral_mono hi'.abs (jetMass_integrable _ hi) (scaledEntry_le_jetMass _ hl i f))
    (pow_pos hL _).le).trans hb

theorem scaledEntry_partial_bound (hL : 0 < L) (hd : 0 < d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C)
    (hl : m.length + l.length ≤ k) (i : Axis) (x : Torus) :
    |partials m (scaledEntry (d/L) l i f) x| ≤ C / (d/L)^m.length := by
  rw [le_div_iff₀ (pow_pos (div_pos hd hL) _), mul_comm,
    ← abs_of_pos (pow_pos (div_pos hd hL) m.length), ← abs_mul,
    weighted_partials_scaledEntry hf]
  exact scaledEntry_le_top hL hd.le hf hC hb (by simpa only [List.length_append]) i x

theorem scaledEntry_partial_integral (hL : 0 < L) (hd : 0 < d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k 1 f ≤ ENNReal.ofReal C)
    (hl : m.length + l.length ≤ k) (i : Axis) :
    (∫ x, |partials m (scaledEntry (d/L) l i f) x| ∂dx) ≤ C / L^3 / (d/L)^m.length := by
  rw [le_div_iff₀ (pow_pos (div_pos hd hL) _), mul_comm, ← integral_const_mul]
  have hpow := pow_pos (div_pos hd hL) m.length
  have he (x : Torus) : (d/L)^m.length * |partials m (scaledEntry (d/L) l i f) x| =
      |scaledEntry (d/L) (m ++ l) i f x| := by
    rw [← weighted_partials_scaledEntry hf, abs_mul, abs_of_pos hpow]
  simp_rw [he]
  exact scaledEntry_le_one hL hd.le hf hC hb (by simpa only [List.length_append]) i

theorem norm_le_sqrt_three {z : Vec} (hC : 0 ≤ C) (h : ∀ i, |z i| ≤ C) :
    ‖z‖ ≤ √3 * C := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((Real.norm_eq_abs _).trans_le (h i)) 2))).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hC]
  norm_num

theorem sliceNorm_top_of_entries (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C)
    (hb : ∀ l ∈ words k, ∀ i x, |scaledEntry (d/L) l i f x| ≤ C) :
    sliceNorm L d k ∞ f ≤ ENNReal.ofReal ((words k).card * (√3 * C)) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine sliceNorm_top_of_orders L hd hf fun l hl x => ?_
  have h := norm_le_sqrt_three (z := (d/L)^l.length • partialsSlice l f x) hC (fun i => hb l hl i x)
  rw [physicalPartial, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_pow, div_eq_mul_inv, mul_assoc] at h
  exact h

end CriticalNS.Damped

end Shard_DampedOrders

section Shard_ShellScale

/-! All concentric shells in Section 5 share a common grid of radii spaced by ζR, allowing transition annuli of arbitrary real grid width. -/

namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff

variable [CriticalNS.Scale.Exponents]

@[expose] def beta (n : ℕ) : ℝ := 3 / 4 - 1 / (4 * (n + 1 : ℝ) ^ Scale.shellDecay)

@[expose] def zeta (n : ℕ) : ℝ := (beta (n + 1) - beta n) / 20

@[expose] def layer (n : ℕ) (R i : ℝ) : ℝ := (beta n + i*zeta n) * R

@[expose] def layerCut (n : ℕ) (D R i j : ℝ) :=
  cutoff D (layer n R i) ((j-i)*zeta n*R)

theorem beta_mem (n : ℕ) : beta n ∈ Ico (1/2:ℝ) (3/4) := by
  have hn₁ : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrp : (1 : ℝ) ≤ (n + 1 : ℝ) ^ Scale.shellDecay :=
    Real.one_le_rpow hn₁ Scale.shellDecay_pos.le
  unfold beta
  constructor
  · rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  · exact sub_lt_self _ (by positivity)

theorem zeta_pos (n : ℕ) : 0 < zeta n := by
  have hlt : (n + 1 : ℝ) ^ Scale.shellDecay < (n + 1 + 1 : ℝ) ^ Scale.shellDecay :=
    Real.rpow_lt_rpow (by positivity) (by linarith) Scale.shellDecay_pos
  have hdiv : 1 / (4 * (n + 1 + 1 : ℝ) ^ Scale.shellDecay) <
      1 / (4 * (n + 1 : ℝ) ^ Scale.shellDecay) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  unfold zeta beta
  push_cast
  linarith

private theorem zeta_eq (n : ℕ) : zeta n = (beta (n+1)-beta n)/20 := rfl

private theorem zeta_mvt (n : ℕ) :
    ∃ c ∈ Ioo (n + 1 : ℝ) (n + 2 : ℝ),
      zeta n = Scale.shellDecay / (80 * c ^ Scale.shellExp) := by
  let q := Scale.shellDecay
  let f : ℝ → ℝ := fun x => x ^ (-q)
  let f' : ℝ → ℝ := fun x => -q * x ^ (-q - 1)
  have hab : (n + 1 : ℝ) < (n + 2 : ℝ) := by linarith
  have hderiv : ∀ x ∈ Icc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    exact Real.hasDerivAt_rpow_const (Or.inl hx₀.ne')
  have hcont : ContinuousOn f (Icc (n + 1 : ℝ) (n + 2 : ℝ)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hcont
    (fun x hx => hderiv x (Ioo_subset_Icc_self hx))
  refine ⟨c, hc, ?_⟩
  have hc₀ : 0 < c := lt_trans (by positivity) hc.1
  have hn1 : 0 ≤ (n + 1 : ℝ) := by positivity
  have hn2 : 0 ≤ (n + 2 : ℝ) := by positivity
  have hsub : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
  rw [hsub, div_one] at hslope
  have hbeta : beta (n + 1) - beta n = (f (n + 1) - f (n + 2)) / 4 := by
    unfold beta f
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, Real.rpow_neg hn1, Real.rpow_neg hn2]
    ring
  have hf' : f' c = -(q / c ^ Scale.shellExp) := by
    unfold f'
    rw [show -q - 1 = -Scale.shellExp by unfold Scale.shellExp; ring, Real.rpow_neg hc₀.le]
    ring
  rw [zeta, hbeta, show f (n + 1 : ℝ) - f (n + 2 : ℝ) = -(f (n + 2 : ℝ) - f (n + 1 : ℝ)) by ring,
    ← hslope, hf', neg_neg]
  ring

theorem zeta_small_base (n : ℕ) : zeta n ≤ 1 / 160 := by
  cases n with
  | zero =>
    have h2 : (2 : ℝ) ^ Scale.shellDecay ≤ (2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        Scale.shellDecay_le_one
    have hpos : 0 < (2 : ℝ) ^ Scale.shellDecay := by positivity
    have hinv : (1 / 2 : ℝ) ≤ 1 / (2 : ℝ) ^ Scale.shellDecay :=
      one_div_le_one_div_of_le hpos h2
    unfold zeta beta
    push_cast
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num, Real.one_rpow]
    have hdiv : 1 / (8 : ℝ) ≤ 1 / (4 * (2 : ℝ) ^ Scale.shellDecay) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    linarith
  | succ k =>
    obtain ⟨c, hc, hzeta⟩ := zeta_mvt (k + 1)
    have hc2 : (2 : ℝ) ≤ c := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at hc
      linarith [hc.1]
    have hpow : (2 : ℝ) ≤ c ^ Scale.shellExp := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ Scale.shellExp :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) Scale.one_lt_shellExp.le
        _ ≤ c ^ Scale.shellExp :=
          Real.rpow_le_rpow (by norm_num) hc2 Scale.shellExp_pos.le
    rw [hzeta, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Scale.shellDecay_le_one]

theorem inv_zeta_rpow (n : ℕ) :
    (zeta n)⁻¹ ≤ Scale.zetaFactor * (n + 2 : ℝ) ^ Scale.shellExp := by
  obtain ⟨c, hc, hzeta⟩ := zeta_mvt n
  have hc₀ : 0 < c := lt_trans (by positivity) hc.1
  have hpow : c ^ Scale.shellExp ≤ (n + 2 : ℝ) ^ Scale.shellExp :=
    Real.rpow_le_rpow hc₀.le hc.2.le Scale.shellExp_pos.le
  rw [hzeta, inv_div, show 80 * c ^ Scale.shellExp / Scale.shellDecay =
      Scale.zetaFactor * c ^ Scale.shellExp by unfold Scale.zetaFactor; ring]
  exact mul_le_mul_of_nonneg_left hpow Scale.zetaFactor_pos.le

theorem layer_zero (n : ℕ) (R : ℝ) : layer n R 0 = beta n * R := by simp [layer]

theorem layer_twenty (n : ℕ) (R : ℝ) : layer n R 20 = beta (n+1) * R := by
  rw [layer,zeta_eq];ring

theorem layer_gap (n : ℕ) (R i j : ℝ) :
    layer n R i + (j-i)*zeta n*R = layer n R j := by unfold layer; ring

variable {D R i j : ℝ}

theorem layer_strict (n : ℕ) (hR : 0 < R) : StrictMono (layer n R) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_right hij (zeta_pos n)) (beta n)) hR

theorem layer_range (n : ℕ) (hR : 0 < R) (hi : 0 ≤ i) (hi' : i ≤ 20) :
    layer n R i ∈ Ico (R/2) (3*R/4) := by
  have h := (layer_strict n hR).monotone
  constructor
  · refine le_trans ?_ (h hi)
    rw [layer_zero]
    linarith [mul_le_mul_of_nonneg_right (beta_mem n).1 hR.le]
  · refine lt_of_le_of_lt (h hi') ?_
    rw [layer_twenty]
    linarith [mul_lt_mul_of_pos_right (beta_mem (n+1)).2 hR]

theorem layer_width (n : ℕ) (hR : 0 < R) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < (j-i)*zeta n*R ∧ (j-i)*zeta n*R ≤ layer n R i := by
  refine ⟨mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR,?_⟩
  linarith [(layer_range n hR hi (hij.le.trans hj)).1, (layer_range n hR (hi.trans hij.le) hj).2,
    layer_gap n R i j]

theorem layer_small (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hi' : i ≤ 20) :
    layer n R i / D < 1/2 := by
  rw [div_lt_iff₀ (show 0 < D by linarith)]
  linarith [(layer_range n hR hi hi').2]

theorem layerCut_smooth (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hij : i < j)
    (hj : j ≤ 20) : SmoothScalar (layerCut n D R i j) := by
  obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
  exact cutoff_smooth (by linarith : 0 < D) (hb.trans_le hba) hb
    (by rw [layer_gap];exact layer_small n hR hD (hi.trans hij.le) hj)

theorem layerCut_one (n : ℕ) (hR : 0 < R) (hij : i < j) {x : Torus}
    (hx : D * flatDist x 0 ≤ layer n R i) : layerCut n D R i j x = 1 :=
  cutoff_one (mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR) hx

theorem layerCut_zero (n : ℕ) (hR : 0 < R) (hij : i < j) {x : Torus}
    (hx : layer n R j ≤ D * flatDist x 0) : layerCut n D R i j x = 0 :=
  cutoff_zero (mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR) (by rw [layer_gap]; exact hx)

theorem layerCut_partials (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hij : i < j)
    (hj : j ≤ 20) (js : List Axis) (x : Torus) :
    |partials js (layerCut n D R i j) x| ≤ cost js.length * (D/((j-i)*zeta n*R))^js.length := by
  obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
  exact cutoff_partials (by linarith : 0 < D) hb hba
    (by rw [layer_gap];exact layer_small n hR hD (hi.trans hij.le) hj) js x

theorem layer_distance (n : ℕ) (hD : 0 < D) {x y : Torus}
    (hx : layer n R j ≤ D * flatDist x 0) (hy : D * flatDist y 0 ≤ layer n R i) :
    (j-i)*zeta n*R ≤ D * flatDist x y := by
  linarith [layer_gap n R i j,mul_le_mul_of_nonneg_left (flatDist_triangle x y 0) hD.le]


end CriticalNS.Radial

end Shard_ShellScale

section Shard_Radius

/-! Physical time and unit-torus coordinates in Section 5, where b is B, a is
the current-step energy δ, and D = b/a. The squared radius is Lipschitz on the
whole line; radial derivatives are subsequently taken only at times of positive radius. -/

namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Radial
variable {b a c d g s t : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

@[expose] def energyTime (E : ℝ → ℝ) (b a t : ℝ) := E (timeUnit b (a/b) * t) / a

@[expose] def shellRadius (E : ℝ → ℝ) (c b a t : ℝ) :=
  c * (b/a) * √(E (timeUnit b (a/b) * t))

theorem energyTime_eq (E : ℝ → ℝ) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    energyTime E b a t = energyAt E b a (t / τ b) := by
  have h := time_spacing hb (div_pos ha hb)
  rw [mul_div_cancel₀ _ hb.ne'] at h
  rw [energyTime,energyAt,← h]
  congr 2
  have hτ := τ_pos hb
  field_simp

theorem energyTime_lip (he : LipschitzWith K E) (hb : 0 < b) (ha : 0 < a) (s t : ℝ) :
    |energyTime E b a s - energyTime E b a t| ≤ (K:ℝ)*a / b^4 * (|s-t| / τ b) := by
  rw [energyTime_eq E hb ha,energyTime_eq E hb ha]
  apply (scaled_lipschitz he hb ha _ _).trans_eq
  rw [← sub_div, abs_div, abs_of_pos (τ_pos hb)]

theorem shellRadius_nonneg (hc : 0 ≤ c) (hb : 0 < b) (ha : 0 < a) (E : ℝ → ℝ) (t : ℝ) :
    0 ≤ shellRadius E c b a t := by unfold shellRadius; positivity

theorem shellRadius_upper (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    shellRadius E c b a t < (b/a)/40 := by
  have hd := div_pos hb ha
  have he := (le_supEnergy hE (timeUnit b (a/b) * t)).trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hc.le).trans_lt hsmall
  unfold shellRadius
  linarith [mul_lt_mul_of_pos_right h hd]

private theorem shellRadius_sq (he : ∀ t, 0 ≤ E t) (c b a t : ℝ) :
    shellRadius E c b a t ^ 2 = c^2 * (b/a)^2 * E (timeUnit b (a/b) * t) := by
  rw [shellRadius,mul_pow,Real.sq_sqrt (he _),mul_pow]

theorem shellRadius_sq_lip (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hb : 0 < b) (ha : 0 < a) (c s t : ℝ) :
    |shellRadius E c b a s ^ 2 - shellRadius E c b a t ^ 2| ≤
      c^2 * b ^ (-(1/2:ℝ)) * K * |s-t| := by
  have ht := timeUnit_pos hb (div_pos ha hb)
  have h := hK.dist_le_mul (timeUnit b (a/b) * s) (timeUnit b (a/b) * t)
  rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ht] at h
  rw [shellRadius_sq he,shellRadius_sq he,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ c^2*(b/a)^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c^2*(b/a)^2)).trans_eq ?_
  rw [← time_viscosity hb (div_pos ha hb)]
  field_simp


theorem shellRadius_sq_energy (he : ∀ t, 0 ≤ E t) (ha : 0 < a) (c b t : ℝ) :
    shellRadius E c b a t ^ 2 = c^2 * b^2 / a * energyTime E b a t := by
  rw [shellRadius_sq he, energyTime]
  field_simp

private theorem shellRadius_sq_lower (he : ∀ t, 0 ≤ E t) (hb : 0 < b) (ha : 0 < a)
    (ht : 2 * η b g ≤ energyTime E b a t) (c : ℝ) :
    (2*c^2 / a) * b^(2-g) ≤ shellRadius E c b a t ^ 2 := by
  rw [shellRadius_sq_energy he ha]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c^2*b^2/a))
  rw [η,sub_eq_add_neg,Real.rpow_add hb,Real.rpow_two]
  ring

theorem shellRadius_lower (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (ht : 2 * η b g ≤ energyTime E b a t) :
    √(2*c^2 / a) * b^(1-g/2) ≤ shellRadius E c b a t := by
  have h := Real.sqrt_le_sqrt (shellRadius_sq_lower he hb ha ht c)
  rw [Real.sqrt_sq (shellRadius_nonneg hc.le hb ha E t),
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (b ^ (2-g)),
    ← Real.rpow_mul hb.le, show (2-g)*(1/2) = 1-g/2 by ring] at h
  exact h

theorem shellRadius_floor (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (had : a ≤ d) (ht : 2 * η b g ≤ energyTime E b a t) :
    √(2*c^2 / d) * b^(1-g/2) ≤ shellRadius E c b a t := by
  refine le_trans ?_ (shellRadius_lower he hc hb ha ht)
  gcongr

theorem shellRadius_pos (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (ht : 2 * η b g ≤ energyTime E b a t) : 0 < shellRadius E c b a t :=
  lt_of_lt_of_le (by positivity) (shellRadius_lower he hc hb ha ht)


end CriticalNS.Scale

end Shard_Radius

section Shard_RadiusRate

/-! Derives relative derivative control for R on the entire positivity set from
the global Lipschitz constant of R². A single full-measure set serves all layers
and spatial points without requiring √E to be differentiable at zero. -/

namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Radial MeasureTheory
variable {b a c s t g : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

private theorem square_relative_rate {R : ℝ → ℝ} (hr : ∀ t, 0 ≤ R t)
    (hl : LipschitzWith K (fun t => R t ^ 2)) :
    ∀ᵐ t, 0 < R t → DifferentiableAt ℝ R t ∧ |deriv R t| / R t ≤ K / (2 * R t ^ 2) := by
  filter_upwards [hl.ae_differentiableAt_real] with t ht
  intro hp
  have h := ht.hasDerivAt.sqrt (sq_pos_of_pos hp).ne'
  simp only [Real.sqrt_sq (hr _)] at h
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv,abs_div,abs_of_pos (by positivity : 0 < 2*R t),div_div, mul_assoc, ← sq]
  have hd := norm_deriv_le_of_lipschitz (x₀ := t) hl
  rw [Real.norm_eq_abs] at hd
  exact div_le_div_of_nonneg_right hd (by positivity)

theorem shellRadius_rate (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) :
    let R := shellRadius E c b a
    ∀ᵐ t, 0 < R t → DifferentiableAt ℝ R t ∧
      |deriv R t| / R t ≤ c^2 * b^(-(1/2:ℝ)) * K / (2 * R t ^ 2) := by
  let H : ℝ≥0 := ⟨c^2 * b^(-(1/2:ℝ)) * K, by positivity⟩
  intro R
  refine square_relative_rate (K := H) (shellRadius_nonneg hc.le hb ha E) ?_
  exact LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq,Real.dist_eq]
    exact shellRadius_sq_lip he hK hb ha c s t

end CriticalNS.Scale

end Shard_RadiusRate
