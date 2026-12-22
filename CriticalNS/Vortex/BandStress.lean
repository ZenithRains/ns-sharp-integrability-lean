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

open MeasureTheory Set Filter Metric CriticalNS.Fourier UnitAddTorus
open scoped Real RealInnerProductSpace Topology NNReal

namespace CriticalNS.Directions

/-!
## Direction Moment

Reflecting along directions orthogonal to the frequency annihilates the spherical average of every divergence-free Fourier mode.
-/

open Chart Rotations
open scoped ContDiff ENNReal

/-- Reflecting across `(ℝ ∙ v)ᗮ` fixes `k ⊥ v` and negates `⟪x, v⟫`, killing the spherical average. -/
private theorem direction_moment (k v : Vec) (h : ⟪v, k⟫ = 0) (f : ℝ → ℂ) :
    (∫ x, (⟪x, v⟫ : ℂ) * f ⟪x, k⟫ ∂law) = 0 := by
  let R : Vec ≃ₗᵢ[ℝ] Vec := (ℝ ∙ v)ᗮ.reflection
  have hRv : R v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have hRk : R k = k := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)
  have hRxv (x : Vec) : ⟪R x, v⟫ = -⟪x, v⟫ := by
    simpa [hRv] using (R.inner_map_map x (-v)).trans (inner_neg_right x v)
  have hRxk (x : Vec) : ⟪R x, k⟫ = ⟪x, k⟫ := by simpa [hRk] using R.inner_map_map x k
  refine neg_eq_self.mp ?_
  rw [← integral_neg]
  simpa [hRxv, hRxk] using (direction_invariant R).integral_comp
    R.toHomeomorph.measurableEmbedding (fun x => (⟪x, v⟫ : ℂ) * f ⟪x, k⟫)

def mode (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) (x : Vec) : ℂ :=
  (∑ i, (x i : ℂ) * sliceCoeff φ.val k i) * mFourier k (wrap (r • x))

private theorem mode_zero (r : ℝ) (φ : SpatialTest) (k : Axis → ℤ) :
    (∫ x, mode r φ k x ∂law) = 0 := by
  let c := sliceCoeff φ.val k
  let χ (x : Vec) : ℂ := mFourier k (wrap (r • x))
  have htrans : ∑ j, ((frequency k j : ℝ) : ℂ) * c j = 0 := by
    have hd := mFourierCoeff_divergence φ.property.1 k
    change mFourierCoeff (fun x => (divergenceX φ.val x : ℂ)) k = _ at hd
    rw [test_divergence_zero] at hd
    simp only [Pi.zero_apply, Complex.ofReal_zero,
      show mFourierCoeff (fun _ : Torus => (0 : ℂ)) k = 0 by simp [mFourierCoeff]] at hd
    simpa [frequency, c, sliceCoeff] using
      (mul_eq_zero.mp hd.symm).resolve_left (by simp [Real.pi_ne_zero] : 2 * (π : ℂ) * Complex.I ≠ 0)
  have hchar (x : Vec) : χ x = Complex.exp (↑(2 * π * (r * ⟪x, frequency k⟫)) * Complex.I) := by
    have h := mFourier_scaled_wrap r x (-k)
    rw [neg_neg, show frequency (-k) = -frequency k by ext; simp [frequency],
      smul_neg, inner_neg_right, real_inner_smul_right] at h
    change mFourier k (wrap (r • x)) = _
    rw [h]; congr 3; ring
  let vr : Vec := WithLp.toLp 2 fun i => (c i).re
  let vi : Vec := WithLp.toLp 2 fun i => (c i).im
  have hvr : ⟪vr, frequency k⟫ = 0 := by
    simpa [vr, Hill.inner_sum, Complex.add_re, Complex.mul_re, mul_comm] using congrArg Complex.re htrans
  have hvi : ⟪vi, frequency k⟫ = 0 := by
    simpa [vi, Hill.inner_sum, Complex.add_im, Complex.mul_im, mul_comm] using congrArg Complex.im htrans
  have hi (v : Vec) : Integrable (fun x => (⟪x, v⟫ : ℂ) * χ x) law := by
    refine Integrable.of_bound ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul ((mFourier k).continuous.comp
        (wrap_continuous.comp (continuous_id.const_smul r)))).aestronglyMeasurable ‖v‖ ?_
    filter_upwards [sphere_probability.2] with x hx
    simpa [χ, norm_mFourier_apply, hx] using norm_inner_le_norm (𝕜 := ℝ) x v
  have hsplit : mode r φ k = fun x => (⟪x, vr⟫ : ℂ) * χ x + Complex.I * ((⟪x, vi⟫ : ℂ) * χ x) := by
    funext x
    simp only [mode, χ, Hill.inner_sum, Complex.ofReal_sum, Complex.ofReal_mul, ← mul_assoc,
      ← add_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg (· * _) <| Finset.sum_congr rfl fun i _ => by
      dsimp [vr, vi, c]
      conv_lhs => rw [← Complex.re_add_im (sliceCoeff φ.val k i)]
      ring
  rw [hsplit, integral_add (hi vr) ((hi vi).const_mul _), integral_const_mul]
  simp_rw [hchar]
  let e : ℝ → ℂ := fun s => Complex.exp (↑(2 * π * (r * s)) * Complex.I)
  rw [direction_moment _ vr hvr e, direction_moment _ vi hvi e]; simp

theorem flux_zero (r : ℝ) (φ : SpatialTest) :
    (∫ x, ⟪x.val, φ.val (wrap (r • x.val))⟫ ∂sphereLaw) = 0 := by
  rw [integral_sphereLaw (fun x => ⟪x, φ.val (wrap (r • x))⟫)]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_zero]
  have hsum := hasSum_integral_of_dominated_convergence (μ := law) (F := mode r φ)
    (f := fun x => (⟪x, φ.val (wrap (r • x))⟫ : ℂ)) (fun k _ => ∑ i, ‖sliceCoeff φ.val k i‖)
    (fun k => ((continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous).mul
        continuous_const).mul ((mFourier k).continuous.comp
          (wrap_continuous.comp (continuous_id.const_smul r)))).aestronglyMeasurable)
    (fun k => by
      filter_upwards [sphere_probability.2] with x hx
      rw [mode, norm_mul, norm_mFourier_apply, mul_one]
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_left (norm_nonneg _) ((Hill.coord_le x i).trans_eq hx))
    (ae_of_all _ fun _ => (hasSum_sum (f := fun i k => ‖sliceCoeff φ.val k i‖) (s := Finset.univ)
      fun i _ => (summable_mFourierCoeff (φ.property.1 i)).norm.hasSum).summable)
    (integrable_const _)
    (ae_of_all _ fun x => by
      rw [Hill.inner_sum]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, mode, Finset.sum_mul, mul_assoc]
      exact hasSum_sum fun i _ =>
        (hasSum_mFourier_apply (φ.property.1 i) (wrap (r • x))).mul_left (x i : ℂ))
  simp only [mode_zero] at hsum
  exact hsum.unique hasSum_zero

end CriticalNS.Directions

namespace CriticalNS.Radial

/-!
## Radial Jets

Higher-order Euclidean differentiation on transition annuli; homogeneous rescaling is used only on the punctured domain, with the origin handled locally as a constant.
-/

open scoped ContDiff

@[expose] def profile (t : ℝ) := 1 - Real.smoothTransition t

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  contDiff_const.sub Real.smoothTransition.contDiff

private theorem profile_mem (t : ℝ) : profile t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one t), sub_le_self _ (Real.smoothTransition.nonneg t)⟩

private theorem profile_derivatives :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv (k + 1) profile t‖ ≤ C := by
  intro k
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    ((profile_smooth.continuous_iteratedDeriv (k + 1) (by simp)).norm.continuousOn)
  refine ⟨‖iteratedDeriv (k + 1) profile t₀‖, norm_nonneg _, fun t => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rcases le_or_gt t 1 with h1 | h1
    · exact hmax ⟨h0, h1⟩
    · rw [Filter.EventuallyEq.iteratedDeriv_eq (g := fun _ => (0 : ℝ)) (hfg := by
        filter_upwards [isOpen_Ioi.mem_nhds h1] with s hs
        simp [profile, Real.smoothTransition.one_of_one_le hs.le])]
      simp
  · rw [Filter.EventuallyEq.iteratedDeriv_eq (g := fun _ => (1 : ℝ)) (hfg := by
      filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
      simp [profile, Real.smoothTransition.zero_of_nonpos hs.le])]
    simp [iteratedDeriv_const]

private theorem radial_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec, x ≠ 0 →
      ‖iteratedFDeriv ℝ (n + 1) (fun y : Vec => ‖y‖) x‖ * ‖x‖ ^ n ≤ C := by
  let f : Vec → ℝ := norm
  have hcont : ContinuousOn (iteratedFDeriv ℝ (n + 1) f) (sphere (0 : Vec) 1) :=
    fun u hu => (((contDiffAt_norm (n := ∞) ℝ fun h => by simp [h] at hu).continuousAt_iteratedFDeriv
      (by simp))).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Vec) 1).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Vec := ‖x‖⁻¹ • x
  have hu_mem : u ∈ sphere (0 : Vec) 1 := by simp [u, norm_smul, ha.ne']
  let g : Vec →L[ℝ] Vec := ‖x‖ • ContinuousLinearMap.id ℝ Vec
  have hgs : IsOpen (g ⁻¹' {0}ᶜ) := isOpen_compl_singleton.preimage g.continuous
  have hgu : g u = x := smul_inv_smul₀ ha.ne' x
  have hgx : g u ∈ ({0}ᶜ : Set Vec) := by simpa [hgu] using hx
  have hdil := g.iteratedFDerivWithin_comp_right (n := ∞) (x := u)
    (fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt) isOpen_compl_singleton.uniqueDiffOn
    hgs.uniqueDiffOn hgx (i := n + 1) (by simp)
  rw [iteratedFDerivWithin_of_isOpen (n + 1) hgs hgx,
    iteratedFDerivWithin_of_isOpen (n + 1) isOpen_compl_singleton hgx, hgu] at hdil
  have hlhs : iteratedFDeriv ℝ (n + 1) (f ∘ g) u = ‖x‖ • iteratedFDeriv ℝ (n + 1) f u := by
    rw [show f ∘ g = ‖x‖ • f by ext y; simp [f, g, norm_smul],
      iteratedFDeriv_const_smul_apply (a := ‖x‖)
        (contDiffAt_norm (n := (n + 1 : ℕ)) ℝ (smul_ne_zero (inv_ne_zero ha.ne') hx))]
  have hrhs : (iteratedFDeriv ℝ (n + 1) f x).compContinuousLinearMap (fun _ => g) =
      ‖x‖ ^ (n + 1) • iteratedFDeriv ℝ (n + 1) f x := by
    ext m; simp [g, ContinuousMultilinearMap.map_smul_univ]
  have hnorm := congrArg norm (hlhs.symm.trans (hdil.trans hrhs))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (pow_pos ha _)] at hnorm
  refine (mul_left_cancel₀ ha.ne' ?_).trans_le ((hM u hu_mem).trans (le_max_left _ _))
  rw [show ‖x‖ * (‖iteratedFDeriv ℝ (n + 1) f x‖ * ‖x‖ ^ n) =
    ‖x‖ ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 1) f x‖ by rw [pow_succ]; ring, ← hnorm]

private theorem affine_norm_jet (n : ℕ) (a b : ℝ) {x : Vec} (hx : x ≠ 0) :
    iteratedFDeriv ℝ (n + 1) (fun y : Vec => (‖y‖ - a) / b) x =
      b⁻¹ • iteratedFDeriv ℝ (n + 1) (fun y : Vec => ‖y‖) x := by
  have hnorm : ContDiffAt ℝ (n + 1 : ℕ) (fun y : Vec => ‖y‖) x := contDiffAt_norm ℝ hx
  rw [show (fun y : Vec => (‖y‖ - a) / b) = b⁻¹ • fun y => ‖y‖ - a by ext; simp [div_eq_inv_mul],
    iteratedFDeriv_const_smul_apply (a := b⁻¹) (hnorm.sub contDiffAt_const),
    show (fun y : Vec => ‖y‖ - a) = (fun y => ‖y‖) - fun _ => a from rfl,
    iteratedFDeriv_sub_apply hnorm contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, sub_zero]

end CriticalNS.Radial

namespace CriticalNS.Rotations

/-!
## Bad Translations for Rectilinear Ideal Paths

Here ℓ is the radius of the ball of admissible translations and d is the required
minimal separation. Both classes of ideal paths have the form x + s(t)ξ.
Choosing a unit normal orthogonal to ξ inside the orthogonal complement of the
rotation axis and testing separation along that normal eliminates the entire
parameter s, requiring no length, continuity, or measurability hypotheses on s.
-/

open Module Submodule
open scoped ENNReal

/-! Ratio of the volume to that of the ball of admissible translations, using outer measure without assuming measurability of the bad set. -/
@[expose] def fraction (ℓ : ℝ) (S : Set Vec) : ℝ :=
  volume.real S / volume.real (closedBall (0 : Vec) ℓ)

private theorem volume_displacementBall_pos {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < volume.real (closedBall (0 : Vec) ℓ) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ hℓ).ne' measure_closedBall_lt_top.ne

/-- Translates of a slab spaced by `2w` along the unit normal are pairwise disjoint in the ball of radius `2ℓ`. -/
private theorem fraction_le_of_subset_slab {n : Vec} (hn : ‖n‖ = 1) {a ℓ w : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) {S : Set Vec}
    (hS : S ⊆ closedBall (0 : Vec) ℓ ∩ {y | |⟪n, y⟫ + a| < w}) :
    fraction ℓ S ≤ 16 * w / ℓ := by
  let slab : Set Vec := closedBall (0 : Vec) ℓ ∩ {y | |⟪n, y⟫ + a| < w}
  let N := ⌊ℓ / (2 * w)⌋₊ + 1
  let t (i : ℕ) : Vec := ((i : ℝ) * (2 * w)) • n
  let F (i : ℕ) : Set Vec := (fun y => y - t i) ⁻¹' slab
  have hms : MeasurableSet slab := measurableSet_closedBall.inter
    (isOpen_lt ((continuous_const.inner continuous_id).add continuous_const).abs
      continuous_const).measurableSet
  have hdisj {i j : ℕ} (hij : i < j) : Disjoint (F i) (F j) := Set.disjoint_left.mpr fun y hi hj => by
    have h₁ := (abs_lt.mp (show |⟪n, y - t i⟫ + a| < w from hi.2)).2
    have h₂ := (abs_lt.mp (show |⟪n, y - t j⟫ + a| < w from hj.2)).1
    simp only [t, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one] at h₁ h₂
    linarith [mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 ≤ j by exact_mod_cast hij) hw.le]
  have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint F := fun _ _ _ _ hij =>
    (lt_or_gt_of_ne hij).elim hdisj fun h => (hdisj h).symm
  have hb (i : ℕ) (hi : i ∈ Finset.range N) : F i ⊆ closedBall (0 : Vec) (2 * ℓ) := fun y hy => by
    have ht : ‖t i‖ ≤ ℓ := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
      exact (le_div_iff₀ (by positivity)).mp
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
          (Nat.floor_le (by positivity)))
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_le_norm_sub_add y (t i), show ‖y - t i‖ ≤ ℓ by simpa [mem_closedBall] using hy.1]
  have hpack : (N : ℝ) * volume.real slab ≤ 8 * volume.real (closedBall (0 : Vec) ℓ) := by
    calc (N : ℝ) * volume.real slab
        = ∑ i ∈ Finset.range N, volume.real (F i) := by
            simp [F, fun i => (measurePreserving_sub_right volume (t i)).measureReal_preimage
              hms.nullMeasurableSet]
      _ = volume.real (⋃ i ∈ Finset.range N, F i) := (measureReal_biUnion_finset hd
          (fun _ _ => hms.preimage (measurable_sub_const _))
          (fun i hi => measure_ne_top_of_subset (hb i hi) measure_closedBall_lt_top.ne)).symm
      _ ≤ volume.real (closedBall (0 : Vec) (2 * ℓ)) :=
          measureReal_mono (iUnion₂_subset hb) measure_closedBall_lt_top.ne
      _ = 8 * volume.real (closedBall (0 : Vec) ℓ) := by
          rw [Measure.addHaar_real_closedBall volume _ (by positivity),
            Measure.addHaar_real_closedBall volume _ hℓ.le, finrank_euclideanSpace_fin]; ring
  rw [fraction, div_le_div_iff₀ (volume_displacementBall_pos hℓ) hℓ]
  calc volume.real S * ℓ
      ≤ volume.real slab * ((N : ℝ) * (2 * w)) := by
          gcongr
          · exact measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne
          · exact (div_le_iff₀ (by positivity)).mp
              (by simpa [N] using (Nat.lt_floor_add_one (ℓ / (2 * w))).le)
    _ = 2 * w * ((N : ℝ) * volume.real slab) := by ring
    _ ≤ 2 * w * (8 * volume.real (closedBall (0 : Vec) ℓ)) := by gcongr
    _ = 16 * w * volume.real (closedBall (0 : Vec) ℓ) := by ring

theorem fraction_mono {ℓ : ℝ} {S T : Set Vec} (h : S ⊆ T) (hT : T ⊆ closedBall (0 : Vec) ℓ) :
    fraction ℓ S ≤ fraction ℓ T :=
  div_le_div_of_nonneg_right
    (measureReal_mono h (measure_ne_top_of_subset hT measure_closedBall_lt_top.ne)) measureReal_nonneg

theorem fraction_biUnion_le {ι : Type*} {ℓ : ℝ} (I : Finset ι) (F : ι → Set Vec)
    (B : ℝ) (h : ∀ i ∈ I, fraction ℓ (F i) ≤ B) :
    fraction ℓ (⋃ i ∈ I, F i) ≤ I.card * B := by
  calc fraction ℓ (⋃ i ∈ I, F i)
      ≤ (∑ i ∈ I, volume.real (F i)) / volume.real (closedBall (0 : Vec) ℓ) :=
        div_le_div_of_nonneg_right (measureReal_biUnion_finset_le I F) measureReal_nonneg
    _ = ∑ i ∈ I, fraction ℓ (F i) := by rw [Finset.sum_div]; rfl
    _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum h
    _ = I.card * B := by simp

private theorem fraction_le_biUnion {ι : Type*} {ℓ B : ℝ} {S : Set Vec} {I : Finset ι}
    {F : ι → Set Vec} (hsub : S ⊆ ⋃ i ∈ I, F i) (hF : ∀ i ∈ I, F i ⊆ closedBall (0 : Vec) ℓ)
    (hb : ∀ i ∈ I, fraction ℓ (F i) ≤ B) : fraction ℓ S ≤ I.card * B :=
  (fraction_mono hsub (iUnion₂_subset hF)).trans (fraction_biUnion_le I F B hb)

private theorem finrank_line_le (ξ : Vec) : finrank ℝ (ℝ ∙ ξ) ≤ 1 :=
  if h : ξ = 0 then by rw [h, span_zero_singleton, finrank_bot]; exact Nat.zero_le _
  else (finrank_span_singleton h).le

/-- Orthogonal simultaneously to an at most one-dimensional subspace and an arbitrary direction. -/
private theorem exists_unit_normal (K : Submodule ℝ Vec) (hK : finrank ℝ K ≤ 1) (ξ : Vec) :
    ∃ n : Vec, ‖n‖ = 1 ∧ n ∈ Kᗮ ∧ ⟪n, ξ⟫ = 0 := by
  have hne : (K ⊔ ℝ ∙ ξ)ᗮ ≠ ⊥ := fun he => by
    have := Submodule.finrank_sup_add_finrank_inf_eq K (ℝ ∙ ξ)
    have := finrank_line_le ξ
    have := (K ⊔ ℝ ∙ ξ).finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
    rw [he, finrank_bot] at this; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hn : ‖v‖⁻¹ • v ∈ (K ⊔ ℝ ∙ ξ)ᗮ := (K ⊔ ℝ ∙ ξ)ᗮ.smul_mem _ hv
  exact ⟨‖v‖⁻¹ • v, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hv0,
    fun u hu => hn u (mem_sup_left hu),
    ((K ⊔ ℝ ∙ ξ).mem_orthogonal' _).mp hn ξ (mem_sup_right (mem_span_singleton_self ξ))⟩

/-- The ideal path need only lie on this line; the bad set already takes the union over all times simultaneously. -/
private def orbitBad (x ξ : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ (s : ℝ) (g h : Gamma), g ≠ h ∧
    dist (rotate g (x + s • ξ + y)) (rotate h (x + s • ξ + y)) < d}

private theorem orbitBad_fraction :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : Vec) (ℓ d : ℝ), 0 < ℓ → 0 < d →
      fraction ℓ (orbitBad x ξ ℓ d) ≤ C * d / ℓ := by
  obtain ⟨C, hC, hP⟩ := exists_uniform_inverse
  refine ⟨368 * C, by positivity, fun x ξ ℓ d hℓ hd => ?_⟩
  let I := Finset.univ.erase (1 : Gamma)
  let F (g : Gamma) : Set Vec :=
    {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ s : ℝ, ‖displacement g (x + s • ξ + y)‖ < d}
  refine (fraction_le_biUnion (S := orbitBad x ξ ℓ d) (I := I) (F := F) (B := 16 * C * d / ℓ)
    (fun y ⟨hy, s, g, k, hgk, hdist⟩ => by
      rw [dist_rotate_rotate] at hdist
      exact mem_iUnion₂.mpr ⟨g⁻¹ * k, Finset.mem_erase.mpr
        ⟨mt inv_mul_eq_one.mp hgk, Finset.mem_univ _⟩, hy, s, hdist⟩)
    (fun _ _ _ hy => hy.1) (fun g hg => by
      obtain ⟨n, hn, hp, he⟩ := exists_unit_normal (fixedSpace g)
        (finrank_fixedSpace (Finset.mem_erase.mp hg).1).le ξ
      rw [mul_assoc]
      refine fraction_le_of_subset_slab (a := ⟪n, x⟫) hn hℓ (mul_pos hC hd) fun y ⟨hy, s, h⟩ => ⟨hy, ?_⟩
      have hb : |⟪n, x + s • ξ + y⟫| ≤ C * ‖displacement g (x + s • ξ + y)‖ :=
        calc |⟪n, x + s • ξ + y⟫|
            = |⟪n, (normalPlane g).starProjection (x + s • ξ + y)⟫| := by
                rw [normalPlane, starProjection_orthogonal_val, inner_sub_right,
                  ((fixedSpace g).mem_orthogonal' n).mp hp _ ((fixedSpace g).starProjection_apply_mem _),
                  sub_zero]
          _ ≤ ‖(normalPlane g).starProjection (x + s • ξ + y)‖ := by
                simpa [hn] using abs_real_inner_le_norm n _
          _ ≤ C * ‖displacement g (x + s • ξ + y)‖ := hP g _
      rw [inner_add_right, inner_add_right, real_inner_smul_right, he, mul_zero, add_zero,
        add_comm ⟪n, x⟫] at hb
      exact hb.trans_lt (mul_lt_mul_of_pos_left h hC))).trans_eq ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_gamma]; push_cast; ring

/-- Two complete orbits require checking only 24 relative orientations. -/
private def otherOrbitBad (x ξ z η : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ (s t : ℝ) (g h : Gamma),
    dist (rotate g (x + s • ξ + y)) (rotate h (z + t • η)) < d}

private theorem otherOrbitBad_fraction (x ξ z η : Vec) {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) :
    fraction ℓ (otherOrbitBad x ξ z η ℓ d) ≤ 384 * d / ℓ := by
  let F (g : Gamma) : Set Vec :=
    {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ s t : ℝ, dist (x + s • ξ + y) (rotate g z + t • rotate g η) < d}
  refine (fraction_le_biUnion (S := otherOrbitBad x ξ z η ℓ d) (I := Finset.univ) (F := F) (B := 16 * d / ℓ)
    (fun y ⟨hy, s, t, g, h, hdist⟩ => by
      refine mem_iUnion₂.mpr ⟨g⁻¹ * h, Finset.mem_univ _, hy, s, t, ?_⟩
      rw [← (rotate g).symm.isometry.dist_eq, LinearIsometryEquiv.symm_apply_apply] at hdist
      rwa [← map_smul, ← map_add, rotate_mul, rotate_inv])
    (fun _ _ _ hy => hy.1) (fun g _ => by
      obtain ⟨n, hn, hnη, hnξ⟩ := exists_unit_normal (ℝ ∙ rotate g η) (finrank_line_le _) ξ
      have he := mem_orthogonal_singleton_iff_inner_left.mp hnη
      refine fraction_le_of_subset_slab (a := ⟪n, x⟫ - ⟪n, rotate g z⟫) hn hℓ hd fun y ⟨hy, s, t, h⟩ => ⟨hy, ?_⟩
      rw [dist_eq_norm] at h
      have hb := abs_real_inner_le_norm n (x + s • ξ + y - (rotate g z + t • rotate g η))
      rw [hn, one_mul, inner_sub_right, inner_add_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, he, hnξ, mul_zero, mul_zero,
        add_zero, add_zero, add_comm, add_sub_assoc] at hb
      exact hb.trans_lt h)).trans_eq ?_
  rw [Finset.card_univ, card_gamma]; push_cast; ring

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
    union_subset hS (union_subset (fun _ hy => hy.1) (iUnion₂_subset fun _ _ _ hy => hy.1))
  have hu (A B : Set Vec) : fraction ℓ (A ∪ B) ≤ fraction ℓ A + fraction ℓ B := by
    rw [fraction, fraction, fraction, ← add_div]
    exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg
  have hf : fraction ℓ T < 1 :=
    calc fraction ℓ T
        ≤ fraction ℓ S + fraction ℓ (orbitBad x ξ ℓ d ∪ ⋃ i ∈ I, F i) := hu _ _
      _ ≤ fraction ℓ S + (fraction ℓ (orbitBad x ξ ℓ d) + fraction ℓ (⋃ i ∈ I, F i)) := by
            gcongr; exact hu _ _
      _ ≤ fraction ℓ S + (C * d / ℓ + I.card * (384 * d / ℓ)) := by
            gcongr
            · exact h x ξ ℓ d hℓ hd
            · exact fraction_biUnion_le I F _ fun _ _ => otherOrbitBad_fraction _ _ _ _ hℓ hd
      _ = fraction ℓ S + (C + 384 * I.card) * d / ℓ := by ring
      _ < 1 := hsum
  obtain ⟨y, hy, he⟩ : ∃ y ∈ closedBall (0 : Vec) ℓ, y ∉ T := by
    by_contra! hc
    exact (not_le_of_gt hf) ((div_self (volume_displacementBall_pos hℓ).ne') ▸ fraction_mono hc hT)
  exact ⟨y, hy, fun hmem => he (Or.inl hmem),
    fun s g k hgk => le_of_not_gt fun hlt => he (Or.inr (Or.inl ⟨hy, s, g, k, hgk, hlt⟩)),
    fun i hi s t g k => le_of_not_gt fun hlt =>
      he (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hy, s, t, g, k, hlt⟩)))⟩

end CriticalNS.Rotations

namespace CriticalNS.Radial

/-!
## Radial Shell

Radial cutoff with fixed profile, extracting s⁻ᵏ order by order on a
transition annulus of radius a and width b, where 0 < s ≤ min a b; for narrow
annuli one may take s = b directly.
-/

open scoped ContDiff

variable {a b : ℝ}

@[expose] def shell (a b : ℝ) (x : Vec) := profile ((‖x‖-a)/b)

theorem shell_one (hb : 0 < b) {x : Vec} (hx : ‖x‖ ≤ a) : shell a b x = 1 := by
  simp [shell, profile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hb.le)]

theorem shell_support (hb : 0 < b) : tsupport (shell a b) ⊆ closedBall 0 (a+b) :=
  closure_minimal (fun x hx => by
    rw [mem_closedBall, dist_zero_right]
    refine le_of_not_gt fun hn => hx ?_
    simp [shell, profile, Real.smoothTransition.one_of_one_le
      ((one_le_div hb).mpr (by linarith : b ≤ ‖x‖ - a))]) isClosed_closedBall

private theorem shell_germ (hb : 0 < b) {x : Vec} (hx : ‖x‖ < a) :
    shell a b =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact shell_one hb hy.le

theorem shell_smooth (ha : 0 < a) (hb : 0 < b) : ContDiff ℝ ∞ (shell a b) :=
  contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x = 0
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq (shell_germ hb (by simpa using ha : ‖(0 : Vec)‖ < a))
    · exact profile_smooth.contDiffAt.comp x (((contDiffAt_norm ℝ hx).sub contDiffAt_const).div_const b)

theorem jet_bounds (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ i ≤ n, ∀ t, ‖iteratedFDeriv ℝ i profile t‖ ≤ C) ∧
      ∀ i < n, ∀ x : Vec, x ≠ 0 →
        ‖iteratedFDeriv ℝ (i+1) (fun y : Vec => ‖y‖) x‖ * ‖x‖^i ≤ C := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun i hi t => ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    rw [Nat.eq_zero_of_le_zero hi, norm_iteratedFDeriv_zero, Real.norm_of_nonneg (profile_mem t).1]
    exact (profile_mem t).2
  | succ n ih =>
    obtain ⟨C, hC, hp, hr⟩ := ih
    obtain ⟨U, _, hu⟩ := profile_derivatives n
    obtain ⟨V, _, hv⟩ := radial_bound n
    refine ⟨max C (max U V), hC.trans (le_max_left _ _), fun i hi t => ?_, fun i hi x hx => ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (hu t).trans ((le_max_left U V).trans (le_max_right _ _))
      · exact (hp i (Nat.le_of_lt_succ hi) t).trans (le_max_left _ _)
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
      · exact (hv x hx).trans ((le_max_right U V).trans (le_max_right _ _))
      · exact (hr i hi x hx).trans (le_max_left _ _)

@[expose] def jetCost (n : ℕ) := (jet_bounds n).choose

private theorem jetCost_ge (n : ℕ) : 1 ≤ jetCost n := (jet_bounds n).choose_spec.1

@[expose] def cost (n : ℕ) := (n.factorial : ℝ) * jetCost n * jetCost n ^ n

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by
  have := jetCost_ge n; unfold cost; positivity

/-! Setting t^n = s/b ensures that each lower-order derivative of the inner function retains at least one factor of s/b. -/
theorem shell_bound_scaled {s : ℝ} (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (x : Vec) {n : ℕ} (hn₀ : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ (s/b) * (cost n / s^n) := by
  have hb := hs₀.trans_le hsb
  rcases lt_or_ge ‖x‖ a with hx | hx
  · rw [((shell_germ hb hx).iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds,
      iteratedFDeriv_const_of_ne hn₀, Pi.zero_apply, norm_zero]
    have := cost_nonneg n; positivity
  let t : ℝ := (s / b) ^ (n : ℝ)⁻¹
  have ht1 : t ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hb).mpr hsb) (by positivity)
  have hp : t ^ n = s / b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn₀), Real.rpow_one]
  let f := fun y : Vec => (‖y‖ - a) / b
  have hx' : x ∈ ({0}ᶜ : Set Vec) := norm_pos_iff.mp ((hs₀.trans_le hsa).trans_le hx)
  have hf : ContDiffOn ℝ ∞ f {0}ᶜ := fun y hy =>
    (((contDiffAt_norm ℝ (show y ≠ 0 from hy)).sub contDiffAt_const).div_const b).contDiffWithinAt
  have hd (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f {0}ᶜ x‖ ≤ (t * (jetCost n / s)) ^ i := by
    cases i with
    | zero => omega
    | succ i =>
      have hb' : ‖iteratedFDeriv ℝ (i + 1) (fun y : Vec => ‖y‖) x‖ * s ^ i ≤ jetCost n :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le (hsa.trans hx) _)
          (norm_nonneg _)).trans ((jet_bounds n).choose_spec.2.2 i hn x hx')
      have hjc := jetCost_ge n
      calc ‖iteratedFDerivWithin ℝ (i + 1) f {0}ᶜ x‖
          = b⁻¹ * ‖iteratedFDeriv ℝ (i + 1) (fun y : Vec => ‖y‖) x‖ := by
              rw [iteratedFDerivWithin_of_isOpen (i + 1) isOpen_compl_singleton hx',
                affine_norm_jet _ _ _ hx', norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ b⁻¹ * (jetCost n ^ (i + 1) / s ^ i) := by
              gcongr
              exact ((le_div_iff₀ (by positivity)).mpr hb').trans
                (by gcongr; exact le_self_pow₀ hjc (Nat.succ_ne_zero i))
        _ = t ^ n * (jetCost n / s) ^ (i + 1) := by rw [hp, div_pow, pow_succ]; field_simp; ring
        _ ≤ t ^ (i + 1) * (jetCost n / s) ^ (i + 1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) ht1 hn) (by positivity)
        _ = (t * (jetCost n / s)) ^ (i + 1) := (mul_pow _ _ _).symm
  have hg (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i profile univ (f x)‖ ≤ jetCost n := by
    rw [iteratedFDerivWithin_univ]; exact (jet_bounds n).choose_spec.2.1 i hi _
  have h := norm_iteratedFDerivWithin_comp_le profile_smooth.contDiffOn hf
    (by simp : (n : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ isOpen_compl_singleton.uniqueDiffOn
    (mapsTo_univ _ _) hx' hg hd
  rw [iteratedFDerivWithin_of_isOpen n isOpen_compl_singleton hx', mul_pow, hp, div_pow] at h
  exact h.trans_eq (by unfold cost; ring)

theorem shell_bound (hb : 0 < b) (hba : b ≤ a) (x : Vec) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ cost n / b^n := by
  rcases eq_or_ne n 0 with rfl | hn
  · unfold shell
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (profile_mem _).1, pow_zero, div_one, cost]
    simpa using (profile_mem _).2.trans (jetCost_ge 0)
  · simpa [div_self hb.ne'] using shell_bound_scaled hb hba le_rfl x hn

end CriticalNS.Radial

namespace CriticalNS.Scheme

/-!
## Band Tests

All frequency bands share a single finite-dimensional projected test space; point selection preserves only linear functionals on this space.
-/

open Chart Rotations Damped
open scoped FourierTransform ContDiff

@[expose] def bandTests (S : Finset Freq) : Submodule ℝ SpatialTest where
  carrier := {φ | ∀ i, (fun x => φ.val x i) ∈ band S}
  add_mem' := by
    intro φ ψ hφ hψ i
    exact (band S).add_mem (hφ i) (hψ i)
  zero_mem' := fun _ => (band S).zero_mem
  smul_mem' := fun c φ hφ i => (band S).smul_mem c (hφ i)

def testEmbedding (S : Finset Freq) : bandTests S →ₗ[ℝ] (Axis → band S) where
  toFun φ i := ⟨fun x => φ.val.val x i, φ.property i⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem testEmbedding_injective (S : Finset Freq) : Function.Injective (testEmbedding S) :=
  fun _ _ he => by ext x i; exact congrFun (congrArg Subtype.val (congrFun he i)) x

instance tests_finite (S : Finset Freq) : FiniteDimensional ℝ (bandTests S) :=
  FiniteDimensional.of_injective (testEmbedding S) (testEmbedding_injective S)

theorem kernelTest_band {m : Freq → ℂ} (hm : FiniteSymbol m) {S : Finset Freq}
    (hs : ∀ k ∉ S, m (-k) = 0) (x : Torus) (i : Axis) :
    projectTest (kernelTest m x i) (hm.smooth_kernelTest x i) ∈ bandTests S := fun j =>
  ⟨test_smooth _ j, fun k hk => by
    have hc : sliceCoeff (kernelTest m x i) k = 0 := by
      rw [kernelTest_eq, hm.reflect.coeff_vectorDensity (integrable_const _),
        reflectedSymbol, hs k hk, zero_smul]
    have hz (a : Axis) : mFourierCoeff (fun y => (kernelTest m x i y a : ℂ)) k = 0 := congrFun hc a
    change mFourierCoeff (fun y => (leray (kernelTest m x i) y j : ℂ)) k = 0
    simp [mFourierCoeff_leray (hm.smooth_kernelTest x i), hz]⟩

theorem symbol_centered {G : Residual} {m : Freq → ℂ} (hm : FiniteSymbol m) {S : Finset Freq}
    (hs : ∀ k ∉ S, m (-k) = 0) (hg : ∀ φ ∈ bandTests S, G φ = 0) :
    hm.residual G = 0 := by
  ext x i; rw [hm.residual_apply]; exact hg _ (kernelTest_band hm hs x i)

theorem band_outside {D d r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (h : r ≤ d) (k : Freq) (hk : k ∉ freqBall (r/D) 2) : bandSymbol (d/D) (-k) = 0 := by
  by_contra hn
  have hm := ((bandSymbol_ne_zero_iff _ _).mp hn).2
  rw [norm_scaledFrequency (div_pos (hr.trans_le h) hD).le, frequency_neg, norm_neg] at hm
  exact hk <| (mem_freqBall (div_pos hr hD)).mpr <| by
    rw [norm_scaledFrequency (div_pos hr hD).le]; exact le_trans (by gcongr) hm.le

theorem band_centered {G : Residual} {D d r : ℝ} (hd : 0 < d) (hD : 0 < D) (hr : 0 < r)
    (h : r ≤ d) (hg : ∀ φ ∈ bandTests (freqBall (r/D) 2), G φ = 0) :
    residualBand hd hD G = 0 := by
  rw [residualBand, FiniteSymbol.physicalResidual, symbol_centered _ (band_outside hD hr h) hg, smul_zero]

end CriticalNS.Scheme

namespace CriticalNS.Radial

/-!
## Radial Cutoff

Toroidal cutoff of physical radius a and width b, separating unit-torus derivatives from physical derivatives order by order.
-/

open scoped ContDiff

open Bogovskii Chart Rotations
variable {D a b : ℝ}

theorem partials_period {f : Vec → ℝ} {r : ℝ}
    (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r) (hf : ContDiff ℝ ∞ f)
    (js : List Axis) : partials js (period f) = period (dirs (js.map Hill.axis) f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons, ih, List.map_cons]; ext x
    rw [partialX_local_period hr ((tsupport_dirs f _).trans hs) (contDiff_dirs hf _),
      period_eq_rep hr ((tsupport_dirs f _).trans hs)]; rfl

@[expose] def cutoff (D a b : ℝ) (x : Torus) := profile ((D * flatDist x 0 - a) / b)

theorem cutoff_mem (D a b : ℝ) (x : Torus) : cutoff D a b x ∈ Icc (0:ℝ) 1 := profile_mem _

theorem cutoff_abs (D a b : ℝ) (x : Torus) : |cutoff D a b x| ≤ 1 :=
  (abs_of_nonneg (cutoff_mem D a b x).1).trans_le (cutoff_mem D a b x).2

theorem cutoff_one (hb : 0 < b) {x : Torus} (hx : D * flatDist x 0 ≤ a) :
    cutoff D a b x = 1 := by
  simp [cutoff, profile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hb.le)]

theorem cutoff_zero (hb : 0 < b) {x : Torus} (hx : a + b ≤ D * flatDist x 0) :
    cutoff D a b x = 0 := by
  simp [cutoff, profile, Real.smoothTransition.one_of_one_le
    ((one_le_div hb).mpr (by linarith : b ≤ D * flatDist x 0 - a))]

theorem cutoff_act (D a b : ℝ) (g : Gamma) (x : Torus) :
    cutoff D a b (act g x) = cutoff D a b x := by
  simpa [cutoff, act_zero] using congrArg (fun d => profile ((D * d - a) / b)) (flatDist_act g x 0)

theorem cutoff_period (hD : 0 < D) (hb : 0 < b) (hr : (a+b)/D < 1/2) :
    cutoff D a b = period (shell (a/D) (b/D)) := by
  ext x
  rw [period_eq_rep (by rwa [← add_div]) (shell_support (div_pos hb hD)), shell, rep_norm, cutoff]
  congr 1; field_simp

theorem cutoff_smooth (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) (hr : (a+b)/D < 1/2) :
    SmoothScalar (cutoff D a b) := by
  rw [cutoff_period hD hb hr]
  exact contDiff_local_period (by rwa [← add_div]) (shell_support (div_pos hb hD))
    (shell_smooth (div_pos ha hD) (div_pos hb hD))

private theorem cutoff_partials (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a) (hr : (a + b) / D < 1 / 2)
    (js : List Axis) (x : Torus) :
    |partials js (cutoff D a b) x| ≤ cost js.length * (D / b) ^ js.length := by
  have hbD := div_pos hb hD
  have hf := shell_smooth (div_pos (hb.trans_le hba) hD) hbD
  have hs := shell_support (a := a / D) hbD
  rw [cutoff_period hD hb hr, partials_period (by rwa [← add_div]) hs hf,
    period_eq_rep (by rwa [← add_div]) ((tsupport_dirs _ _).trans hs), ← Real.norm_eq_abs]
  refine (norm_dirs_unit hf (fun v hv => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv; exact (Hill.axis_norm i).le) (rep x)).trans ?_
  rw [List.length_map]
  exact (shell_bound hbD (by gcongr) (rep x) js.length).trans_eq (by rw [div_eq_mul_inv, ← inv_pow, inv_div])

/-! Across the entire admissible range of radii, the worst-case ratio is b/a = 17/10. -/
theorem min_width_ge {R : ℝ} (hb : 0 ≤ b) (ha : R/3 ≤ a) (hout : a+b ≤ 9*R/10) :
    (10/17)*b ≤ min a b := le_min (by linarith) (by linarith)

end CriticalNS.Radial

namespace CriticalNS.Damped

/-!
## Physical Norms and Normalized Partial-Derivative Components

With physical period L and wavelength d, unit-torus derivatives carry the
factor r = d/L. Almost-everywhere L∞ control is upgraded to pointwise control
by continuity, and L¹ estimates retain the volume factor L³.
-/

open scoped ENNReal

variable {L d r C : ℝ} {f g : Slice} {k : ℕ} {l m : List Axis}

@[expose] def scaledEntry (r : ℝ) (l : List Axis) (i : Axis) (f : Slice) (x : Torus) : ℝ :=
  r ^ l.length * partialsSlice l f x i

theorem smooth_scaledEntry (hf : SmoothSlice f) (r : ℝ) (l : List Axis) (i : Axis) :
    SmoothScalar (scaledEntry r l i f) :=
  contDiff_const.mul (smooth_partialsSlice hf l i)

theorem scaledEntry_smul (hf : SmoothSlice f) (r : ℝ) (l : List Axis) (i : Axis) (a : ℝ) :
    scaledEntry r l i (a • f) = a • scaledEntry r l i f := funext fun x => by
  simp only [scaledEntry, partialsSlice_smul hf, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem scaledEntry_sub (hf : SmoothSlice f) (hg : SmoothSlice g)
    (r : ℝ) (l : List Axis) (i : Axis) :
    scaledEntry r l i (f-g) = scaledEntry r l i f - scaledEntry r l i g := funext fun x => by
  simp only [scaledEntry, partialsSlice_sub hf hg, Pi.sub_apply, PiLp.sub_apply, mul_sub]

theorem scaledEntry_sum {ι : Type} {I : Finset ι} {F : ι → Slice}
    (hF : ∀ j ∈ I, SmoothSlice (F j)) (r : ℝ) (l : List Axis) (i : Axis) :
    scaledEntry r l i (∑ j ∈ I, F j) = ∑ j ∈ I, scaledEntry r l i (F j) := funext fun x => by
  rw [← Finset.sum_coe_sort I, ← Finset.sum_coe_sort I (fun j => scaledEntry r l i (F j)),
    scaledEntry, partialsSlice_sum (V := fun j : I => F j) (fun j => hF j j.property)]
  simp only [Finset.sum_apply, scaledEntry, ← Finset.mul_sum]
  exact congrArg (r ^ l.length * ·) <|
    map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j : I => partialsSlice l (F j) x) _

private theorem weighted_partials_scaledEntry (hf : SmoothSlice f) (r : ℝ) (l m : List Axis)
    (i : Axis) (x : Torus) :
    r ^ m.length * partials m (scaledEntry r l i f) x = scaledEntry r (m ++ l) i f x := by
  change r ^ m.length * partials m (fun y => (r ^ l.length • partialsSlice l f) y i) x = _
  rw [← partialsSlice_apply, partialsSlice_smul (smooth_partialsSlice hf l), ← partialsSlice_append]
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, scaledEntry, List.length_append, pow_add]
  ring

private theorem scaledEntry_le_jetMass (r : ℝ) (hl : l.length ≤ k)
    (i : Axis) (f : Slice) (x : Torus) :
    |scaledEntry r l i f x| ≤ jetMass r k (fun j => partialsSlice j f) x :=
  ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (r ^ l.length • partialsSlice l f x) i)).trans
    (Finset.single_le_sum (f := fun j => ‖r ^ j.length • partialsSlice j f x‖)
      (fun _ _ => norm_nonneg _) (mem_words.mpr hl))

theorem jetMass_le_top (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C) (x : Torus) :
    jetMass (d/L) k (fun l => partialsSlice l f) x ≤ C := by
  have hc : Continuous (jetMass (d / L) k (fun l => partialsSlice l f)) :=
    continuous_finsetSum _ fun l _ => ((smooth_partialsSlice hf l).smul _).continuous.norm
  have h : (fun x => max (jetMass (d / L) k (fun l => partialsSlice l f) x) C) =ᵐ[dx] (fun _ => C) := by
    filter_upwards [jetMass_ae_le_top (g := fun j => partialsSlice j f)
      (k := k) hL hd (fun j _ => (smooth_partialsSlice hf j).integrable)] with y hy
    exact max_eq_right ((ENNReal.ofReal_le_ofReal_iff hC).mp (hy.trans hb))
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq h (hc.max continuous_const) continuous_const) x)

theorem scaledEntry_le_top (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C)
    (hl : l.length ≤ k) (i : Axis) (x : Torus) :
    |scaledEntry (d/L) l i f x| ≤ C :=
  (scaledEntry_le_jetMass _ hl _ _ _).trans (jetMass_le_top hL hd hf hC hb x)

theorem scaledEntry_partial_bound (hL : 0 < L) (hd : 0 < d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C)
    (hl : m.length + l.length ≤ k) (i : Axis) (x : Torus) :
    |partials m (scaledEntry (d/L) l i f) x| ≤ C / (d/L)^m.length := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (by positivity : 0 < (d / L) ^ m.length),
    ← abs_mul, weighted_partials_scaledEntry hf]
  exact scaledEntry_le_top hL hd.le hf hC hb (by simpa only [List.length_append]) i x

theorem scaledEntry_partial_integral (hL : 0 < L) (hd : 0 < d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k 1 f ≤ ENNReal.ofReal C)
    (hl : m.length + l.length ≤ k) (i : Axis) :
    (∫ x, |partials m (scaledEntry (d/L) l i f) x| ∂dx) ≤ C / L^3 / (d/L)^m.length := by
  have hi (j : List Axis) (_ : j ∈ words k) := (smooth_partialsSlice hf j).integrable
  rw [sliceNorm, physicalNorm_one_jetMass hL hd.le hi, ENNReal.ofReal_le_ofReal_iff hC] at hb
  rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul, le_div_iff₀ (by positivity), mul_comm]
  have he (x : Torus) : (d / L) ^ m.length * |partials m (scaledEntry (d / L) l i f) x| =
      |scaledEntry (d / L) (m ++ l) i f x| := by
    rw [← weighted_partials_scaledEntry hf, abs_mul, abs_of_pos (pow_pos (div_pos hd hL) _)]
  simp_rw [he]
  refine (mul_le_mul_of_nonneg_left (integral_mono
    ((smooth_scaledEntry hf _ _ _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).abs
    (jetMass_integrable _ hi)
    (scaledEntry_le_jetMass _ (by simpa only [List.length_append]) i f)) (by positivity)).trans hb

theorem norm_le_sqrt_three {z : Vec} (hC : 0 ≤ C) (h : ∀ i, |z i| ≤ C) :
    ‖z‖ ≤ √3 * C := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((Real.norm_eq_abs _).trans_le (h i)) 2)).trans_eq ?_
  simp [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3), Real.sqrt_sq hC]

theorem sliceNorm_top_of_entries (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C)
    (hb : ∀ l ∈ words k, ∀ i x, |scaledEntry (d/L) l i f x| ≤ C) :
    sliceNorm L d k ∞ f ≤ ENNReal.ofReal ((words k).card * (√3 * C)) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine sliceNorm_top_of_orders L hd hf fun l hl x => ?_
  have h := norm_le_sqrt_three (z := (d / L) ^ l.length • partialsSlice l f x) hC (hb l hl · x)
  rw [physicalPartial, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  rwa [norm_smul, Real.norm_of_nonneg (by positivity), div_pow, div_eq_mul_inv, mul_assoc] at h

end CriticalNS.Damped

namespace CriticalNS.Radial

/-!
## Shell Scale

All concentric shells in Section 5 share a common grid of radii spaced by ζR, allowing transition annuli of arbitrary real grid width.
-/

open scoped ContDiff

variable [CriticalNS.Scale.Exponents]

@[expose] def beta (n : ℕ) : ℝ := 3 / 4 - 1 / (4 * (n + 1 : ℝ) ^ Scale.shellDecay)

@[expose] def zeta (n : ℕ) : ℝ := (beta (n + 1) - beta n) / 20

@[expose] def layer (n : ℕ) (R i : ℝ) : ℝ := (beta n + i*zeta n) * R

@[expose] def layerCut (n : ℕ) (D R i j : ℝ) :=
  cutoff D (layer n R i) ((j-i)*zeta n*R)

theorem beta_mem (n : ℕ) : beta n ∈ Ico (1/2:ℝ) (3/4) := by
  have hrp : (1 : ℝ) ≤ (n + 1 : ℝ) ^ Scale.shellDecay := by
    scale_rpow_le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 1)
  exact ⟨by rw [beta, le_sub_comm, div_le_iff₀ (by positivity)]; linarith,
    sub_lt_self _ (by positivity)⟩

private theorem zeta_mvt (n : ℕ) :
    ∃ c ∈ Ioo (n + 1 : ℝ) (n + 2 : ℝ),
      zeta n = Scale.shellDecay / (80 * c ^ Scale.shellExp) := by
  have hd : ∀ x ∈ Icc (n + 1 : ℝ) (n + 2 : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (-Scale.shellDecay))
        (-Scale.shellDecay * x ^ (-Scale.shellDecay - 1)) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le (by positivity) hx.1).ne')
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-Scale.shellDecay)) _ (by linarith)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hc₀ : 0 < c := lt_trans (by positivity) hc.1
  rw [show (n + 2 : ℝ) - (n + 1 : ℝ) = 1 by ring, div_one] at hs
  have hexp : c ^ (-Scale.shellDecay - 1) = (c ^ Scale.shellExp)⁻¹ := by
    rw [← Real.rpow_neg hc₀.le]; congr 1; unfold Scale.shellExp; ring
  have hbeta : beta (n + 1) - beta n =
      -((n + 2 : ℝ) ^ (-Scale.shellDecay) - (n + 1 : ℝ) ^ (-Scale.shellDecay)) / 4 := by
    unfold beta; push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity)]; ring
  exact ⟨c, hc, by rw [zeta, hbeta, ← hs, hexp]; ring⟩

theorem zeta_pos (n : ℕ) : 0 < zeta n := by
  obtain ⟨c, hc, hz⟩ := zeta_mvt n
  have : 0 < c := lt_trans (by positivity) hc.1
  rw [hz]; positivity

theorem zeta_small_base (n : ℕ) : zeta n ≤ 1 / 160 := by
  cases n with
  | zero =>
    have h2 : (2 : ℝ) ^ Scale.shellDecay ≤ (2 : ℝ) ^ (1 : ℝ) := by
      scale_rpow_le (by norm_num : (1 : ℝ) ≤ 2)
    have hdiv : 1 / (8 : ℝ) ≤ 1 / (4 * (2 : ℝ) ^ Scale.shellDecay) := by
      gcongr; linarith [Real.rpow_one (2 : ℝ)]
    unfold zeta beta; push_cast
    rw [show (1 : ℝ) + 1 = 2 by norm_num, zero_add, Real.one_rpow]; linarith
  | succ k =>
    obtain ⟨c, hc, hzeta⟩ := zeta_mvt (k + 1)
    have hc2 : (2 : ℝ) ≤ c := by push_cast at hc; linarith [hc.1, Nat.cast_nonneg (α := ℝ) k]
    have hpow : (2 : ℝ) ≤ c ^ Scale.shellExp :=
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ 2 ^ Scale.shellExp := by scale_rpow_le (by norm_num : (1 : ℝ) ≤ 2)
        _ ≤ c ^ Scale.shellExp := by gcongr
    rw [hzeta]
    calc Scale.shellDecay / (80 * c ^ Scale.shellExp)
        ≤ 1 / (80 * 2) := by gcongr; exact Scale.shellDecay_le_one
      _ = 1 / 160 := by norm_num

theorem inv_zeta_rpow (n : ℕ) :
    (zeta n)⁻¹ ≤ Scale.zetaFactor * (n + 2 : ℝ) ^ Scale.shellExp := by
  obtain ⟨c, hc, hzeta⟩ := zeta_mvt n
  have hc₀ : 0 < c := lt_trans (by positivity) hc.1
  rw [hzeta, inv_div, show 80 * c ^ Scale.shellExp / Scale.shellDecay =
      Scale.zetaFactor * c ^ Scale.shellExp by unfold Scale.zetaFactor; ring]
  gcongr; exact hc.2.le

theorem layer_zero (n : ℕ) (R : ℝ) : layer n R 0 = beta n * R := by simp [layer]

theorem layer_twenty (n : ℕ) (R : ℝ) : layer n R 20 = beta (n+1) * R := by
  unfold layer zeta; ring

theorem layer_gap (n : ℕ) (R i j : ℝ) :
    layer n R i + (j-i)*zeta n*R = layer n R j := by unfold layer; ring

variable {D R i j : ℝ}

theorem layer_strict (n : ℕ) (hR : 0 < R) : StrictMono (layer n R) :=
  fun _ _ hij => by unfold layer; have := zeta_pos n; gcongr

theorem layer_range (n : ℕ) (hR : 0 < R) (hi : 0 ≤ i) (hi' : i ≤ 20) :
    layer n R i ∈ Ico (R/2) (3*R/4) :=
  ⟨by linarith [(layer_strict n hR).monotone hi, layer_zero n R,
      mul_le_mul_of_nonneg_right (beta_mem n).1 hR.le],
   by linarith [(layer_strict n hR).monotone hi', layer_twenty n R,
      mul_lt_mul_of_pos_right (beta_mem (n + 1)).2 hR]⟩

theorem layer_width (n : ℕ) (hR : 0 < R) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < (j-i)*zeta n*R ∧ (j-i)*zeta n*R ≤ layer n R i := by
  refine ⟨mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR, ?_⟩
  linarith [(layer_range n hR hi (hij.le.trans hj)).1, (layer_range n hR (hi.trans hij.le) hj).2,
    layer_gap n R i j]

theorem layer_small (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hi' : i ≤ 20) :
    layer n R i / D < 1/2 := by
  rw [div_lt_iff₀ (by linarith)]; linarith [(layer_range n hR hi hi').2]

theorem layerCut_smooth (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hij : i < j)
    (hj : j ≤ 20) : SmoothScalar (layerCut n D R i j) := by
  obtain ⟨hb, hba⟩ := layer_width n hR hi hij hj
  exact cutoff_smooth (by linarith) (hb.trans_le hba) hb
    (by rw [layer_gap]; exact layer_small n hR hD (hi.trans hij.le) hj)

theorem layerCut_one (n : ℕ) (hR : 0 < R) (hij : i < j) {x : Torus}
    (hx : D * flatDist x 0 ≤ layer n R i) : layerCut n D R i j x = 1 :=
  cutoff_one (mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR) hx

theorem layerCut_zero (n : ℕ) (hR : 0 < R) (hij : i < j) {x : Torus}
    (hx : layer n R j ≤ D * flatDist x 0) : layerCut n D R i j x = 0 :=
  cutoff_zero (mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR) (by rw [layer_gap]; exact hx)

theorem layerCut_partials (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hij : i < j)
    (hj : j ≤ 20) (js : List Axis) (x : Torus) :
    |partials js (layerCut n D R i j) x| ≤ cost js.length * (D/((j-i)*zeta n*R))^js.length := by
  obtain ⟨hb, hba⟩ := layer_width n hR hi hij hj
  exact cutoff_partials (by linarith) hb hba
    (by rw [layer_gap]; exact layer_small n hR hD (hi.trans hij.le) hj) js x

theorem layer_distance (n : ℕ) (hD : 0 < D) {x y : Torus}
    (hx : layer n R j ≤ D * flatDist x 0) (hy : D * flatDist y 0 ≤ layer n R i) :
    (j-i)*zeta n*R ≤ D * flatDist x y := by
  linarith [layer_gap n R i j, mul_le_mul_of_nonneg_left (flatDist_triangle x y 0) hD.le]

end CriticalNS.Radial

namespace CriticalNS.Scale

open Radial

/-!
## Radius

Physical time and unit-torus coordinates in Section 5, where b is B, a is
the current-step energy δ, and D = b/a. The squared radius is Lipschitz on the
whole line; radial derivatives are subsequently taken only at times of positive radius.
-/

section

variable {b a c d g s t : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

@[expose] def energyTime (E : ℝ → ℝ) (b a t : ℝ) := E (timeUnit b (a/b) * t) / a

@[expose] def shellRadius (E : ℝ → ℝ) (c b a t : ℝ) :=
  c * (b/a) * √(E (timeUnit b (a/b) * t))

theorem energyTime_eq (E : ℝ → ℝ) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    energyTime E b a t = energyAt E b a (t / τ b) := by
  have h := time_spacing hb (div_pos ha hb)
  rw [mul_div_cancel₀ _ hb.ne'] at h
  rw [energyTime, energyAt, ← h]; congr 2; have := τ_pos hb; field_simp

theorem energyTime_lip (he : LipschitzWith K E) (hb : 0 < b) (ha : 0 < a) (s t : ℝ) :
    |energyTime E b a s - energyTime E b a t| ≤ (K:ℝ)*a / b^4 * (|s-t| / τ b) := by
  rw [energyTime_eq E hb ha, energyTime_eq E hb ha]
  exact (scaled_lipschitz he hb ha _ _).trans_eq (by rw [← sub_div, abs_div, abs_of_pos (τ_pos hb)])

theorem shellRadius_nonneg (hc : 0 ≤ c) (hb : 0 < b) (ha : 0 < a) (E : ℝ → ℝ) (t : ℝ) :
    0 ≤ shellRadius E c b a t := by unfold shellRadius; positivity

theorem shellRadius_upper (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    shellRadius E c b a t < (b/a)/40 := by
  have h : c * √(E (timeUnit b (a / b) * t)) < 1 / 40 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((le_supEnergy hE _).trans (by linarith))) hc.le).trans_lt hsmall
  unfold shellRadius; nlinarith [div_pos hb ha]

private theorem shellRadius_sq (he : ∀ t, 0 ≤ E t) (c b a t : ℝ) :
    shellRadius E c b a t ^ 2 = c^2 * (b/a)^2 * E (timeUnit b (a/b) * t) := by
  rw [shellRadius, mul_pow, Real.sq_sqrt (he _), mul_pow]

theorem shellRadius_sq_lip (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hb : 0 < b) (ha : 0 < a) (c s t : ℝ) :
    |shellRadius E c b a s ^ 2 - shellRadius E c b a t ^ 2| ≤
      c^2 * b ^ (-(1/2:ℝ)) * K * |s-t| := by
  have h : |E (timeUnit b (a / b) * s) - E (timeUnit b (a / b) * t)| ≤
      K * (timeUnit b (a / b) * |s - t|) := by
    simpa [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (timeUnit_pos hb (div_pos ha hb))] using
      hK.dist_le_mul (timeUnit b (a / b) * s) (timeUnit b (a / b) * t)
  rw [shellRadius_sq he, shellRadius_sq he, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ c ^ 2 * (b / a) ^ 2)]
  calc c ^ 2 * (b / a) ^ 2 * |E (timeUnit b (a / b) * s) - E (timeUnit b (a / b) * t)|
      ≤ c ^ 2 * (b / a) ^ 2 * (K * (timeUnit b (a / b) * |s - t|)) := by gcongr
    _ = c ^ 2 * b ^ (-(1 / 2 : ℝ)) * K * |s - t| := by
        rw [← time_viscosity hb (div_pos ha hb)]; field_simp

theorem shellRadius_sq_energy (he : ∀ t, 0 ≤ E t) (ha : 0 < a) (c b t : ℝ) :
    shellRadius E c b a t ^ 2 = c^2 * b^2 / a * energyTime E b a t := by
  rw [shellRadius_sq he, energyTime]; field_simp

theorem shellRadius_lower (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (ht : 2 * η b g ≤ energyTime E b a t) :
    √(2*c^2 / a) * b^(1-g/2) ≤ shellRadius E c b a t := by
  have hsq : (2 * c ^ 2 / a) * b ^ (2 - g) ≤ shellRadius E c b a t ^ 2 := by
    rw [shellRadius_sq_energy he ha]
    calc (2 * c ^ 2 / a) * b ^ (2 - g)
        = c ^ 2 * b ^ 2 / a * (2 * η b g) := by
            rw [η, sub_eq_add_neg, Real.rpow_add hb, Real.rpow_two]; ring
      _ ≤ c ^ 2 * b ^ 2 / a * energyTime E b a t := by gcongr
  calc √(2 * c ^ 2 / a) * b ^ (1 - g / 2)
      = √((2 * c ^ 2 / a) * b ^ (2 - g)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (b ^ (2 - g)), ← Real.rpow_mul hb.le]
          congr 2; ring
    _ ≤ √(shellRadius E c b a t ^ 2) := Real.sqrt_le_sqrt hsq
    _ = shellRadius E c b a t := Real.sqrt_sq (shellRadius_nonneg hc.le hb ha E t)

theorem shellRadius_floor (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (had : a ≤ d) (ht : 2 * η b g ≤ energyTime E b a t) :
    √(2*c^2 / d) * b^(1-g/2) ≤ shellRadius E c b a t :=
  le_trans (by gcongr) (shellRadius_lower he hc hb ha ht)

theorem shellRadius_pos (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (ht : 2 * η b g ≤ energyTime E b a t) : 0 < shellRadius E c b a t :=
  lt_of_lt_of_le (by positivity) (shellRadius_lower he hc hb ha ht)

/-!
## Radius Rate

Derives relative derivative control for R on the entire positivity set from
the global Lipschitz constant of R². A single full-measure set serves all layers
and spatial points without requiring √E to be differentiable at zero.
-/

theorem shellRadius_rate (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) :
    let R := shellRadius E c b a
    ∀ᵐ t, 0 < R t → DifferentiableAt ℝ R t ∧
      |deriv R t| / R t ≤ c^2 * b^(-(1/2:ℝ)) * K / (2 * R t ^ 2) := by
  let H : ℝ≥0 := ⟨c ^ 2 * b ^ (-(1 / 2 : ℝ)) * K, by positivity⟩
  have hl : LipschitzWith H (fun t => shellRadius E c b a t ^ 2) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.dist_eq, Real.dist_eq]; exact shellRadius_sq_lip he hK hb ha c s t
  filter_upwards [hl.ae_differentiableAt_real] with t ht hp
  have h := ht.hasDerivAt.sqrt (sq_pos_of_pos hp).ne'
  simp only [Real.sqrt_sq (shellRadius_nonneg hc.le hb ha E _)] at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv, abs_div, abs_of_pos (by positivity : 0 < 2 * shellRadius E c b a t),
    div_div, mul_assoc, ← sq]
  exact div_le_div_of_nonneg_right
    (by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz (x₀ := t) hl) (by positivity)

end

end CriticalNS.Scale

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Radial.zeta n > 0`. -/
@[positivity CriticalNS.Radial.zeta _]
meta def evalRadialZeta : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Radial.zeta $inst $n) =>
    assertInstancesCommute
    pure (.positive q(@CriticalNS.Radial.zeta_pos $inst $n))
  | _, _, _ => throwError "not Radial.zeta"

/-- `positivity` extension: `Radial.cost n ≥ 0`. -/
@[positivity CriticalNS.Radial.cost _]
meta def evalRadialCost : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Radial.cost $n) =>
    assertInstancesCommute
    pure (.nonnegative q(CriticalNS.Radial.cost_nonneg $n))
  | _, _, _ => throwError "not Radial.cost"

end Mathlib.Meta.Positivity
