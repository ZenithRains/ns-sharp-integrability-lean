module

public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Transport.AnnularHeat
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.GreenTails
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.PrimaryWindows
public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bogovskii Rate Masses, Curl Jet Factors, Band Error Patches, and Radial Duals

Monograph chapter `CriticalNS.Correction.BogovskiiJets` consolidating 17 topological layer sections.
-/

public section
noncomputable section

open Set MeasureTheory Metric Filter CriticalNS.Fourier
open scoped Real

namespace CriticalNS.Bogovskii

/-!
## Bogovskii Rate

Logarithmic radial derivative of the normalized segment density. Factoring out R'/R leaves a kernel
given by the same 3D L¹-preserving dilation `dilate3` as the original density.
-/

section

open scoped ContDiff

variable {r r₀ t d : ℝ} {R : ℝ → ℝ}

@[expose] def rateProfile (x : Vec) : ℝ := -3 * density zero_lt_one x - fderiv ℝ (density zero_lt_one) x x
@[expose] def densityRate (_hr : 0 < r) (x : Vec) : ℝ := dilate3 r rateProfile x

private theorem rateProfile_smooth : ContDiff ℝ ∞ rateProfile :=
  (contDiff_const.mul (density_smooth zero_lt_one)).sub
    (((density_smooth zero_lt_one).fderiv_right (by simp)).clm_apply contDiff_id)

private theorem rateProfile_tsupport : tsupport rateProfile ⊆ closedBall 0 (1 / 16) :=
  closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr <| le_of_not_gt fun h => hx <| by
    have hs : x ∉ tsupport (density zero_lt_one) := by rw [density_tsupport, mem_closedBall_zero_iff]; exact h.not_ge
    rw [rateProfile, image_eq_zero_of_notMem_tsupport hs, fderiv_of_notMem_tsupport ℝ hs, zero_apply, mul_zero, sub_zero])
    isClosed_closedBall

theorem densityRate_smooth (hr : 0 < r) : ContDiff ℝ ∞ (densityRate hr) := dilate3_smooth r rateProfile_smooth

theorem densityRate_tsupport (hr : 0 < r) : tsupport (densityRate hr) ⊆ closedBall 0 (r / 16) := by
  rw [show densityRate hr = dilate3 r rateProfile from rfl]
  simpa only [mul_one_div] using dilate3_tsupport hr rateProfile_tsupport

theorem densityRate_compact (hr : 0 < r) : HasCompactSupport (densityRate hr) :=
  hasCompactSupport_of_tsupport_subset_closedBall (densityRate_tsupport hr)

theorem density_hasDerivAt (hR : ∀ s, 0 < R s) (ht : HasDerivAt R d t) (x : Vec) :
    HasDerivAt (fun s => density (hR s) x) ((d / R t) * densityRate (hR t) x) t := by
  have hp := hR t
  rw [show (fun s => density (hR s) x) = fun s => (R s ^ 3)⁻¹ * density zero_lt_one ((R s)⁻¹ • x) from
    funext fun s => density_rescale (hR s) x]
  have hi := (ht.pow 3).inv (pow_ne_zero _ hp.ne')
  have hf := ((density_smooth zero_lt_one).differentiable (by simp) ((R t)⁻¹ • x)).hasFDerivAt.comp_hasDerivAt t
    ((ht.inv hp.ne').smul_const x)
  refine (hi.mul hf).congr_deriv ?_
  simp only [Function.comp_apply, densityRate, dilate3, rateProfile, map_smul, smul_eq_mul,
    Nat.cast_ofNat, Pi.inv_apply, Pi.pow_apply]; field_simp; ring

end

/-!
## Bogovskii Slab

For fixed segment parameters, move all spatial derivatives from the input onto the density and
displacement using the unified `dir_slab_scaled` identity.
-/

section

open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ f : Vec → ℝ} {A B : ℝ} {w : ℝ → ℝ} {K : Vec → F}

private theorem smooth_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (hK : ContDiff ℝ ∞ K) (t : ℝ) :
    ContDiff ℝ ∞ (slab ρ f K t) := (contDiff_slab hρ hf hsρ hsf hK).comp (contDiff_id.prodMk contDiff_const)

private theorem dirs_slab_id_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (l : List Vec) (v : Vec) (t : ℝ) :
    (1 - t) • dirs (l ++ [v]) (slab ρ f id t) = dirs l (slab ρ f (fun _ => v) t) + dirs l (slab (dir v ρ) f id t) := by
  have h1 : (1 - t) • dir v (slab ρ f id t) = slab ρ f (fun _ => v) t + slab (dir v ρ) f id t := funext fun x => by
    simpa only [Pi.smul_apply, Pi.add_apply, show dir v (id : Vec → Vec) = fun _ => v from funext fun _ => by simp [dir]] using
      dir_slab_scaled hρ hf hsρ hsf contDiff_id v t x
  rw [dirs_append, dirs_cons, dirs_nil, ← dirs_smul (contDiff_dir v (smooth_slab hρ hf hsρ hsf contDiff_id t)), h1]
  exact dirs_add (smooth_slab hρ hf hsρ hsf contDiff_const t)
    (smooth_slab (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf contDiff_id t) l

private theorem dirs_slab_const_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (l : List Vec) (w : Vec) (t : ℝ) :
    ((1 - t) ^ l.length) • dirs l (slab ρ f (fun _ => w) t) = slab (dirs l ρ) f (fun _ => w) t := by
  induction l using List.reverseRec generalizing ρ with
  | nil => simp [dirs_nil]
  | append_singleton l v ih =>
    have hc := smooth_slab hρ hf hsρ hsf (show ContDiff ℝ ∞ (fun _ : Vec => w) from contDiff_const) t
    have h1 : (1 - t) • dir v (slab ρ f (fun _ => w) t) = slab (dir v ρ) f (fun _ => w) t := funext fun x => by
      have h0 : slab ρ f (dir v (fun _ : Vec => w)) t x = 0 := by simp [slab, fiber, dir]
      simpa only [Pi.smul_apply, h0, zero_add] using
        dir_slab_scaled hρ hf hsρ hsf (show ContDiff ℝ ∞ (fun _ : Vec => w) from contDiff_const) v t x
    rw [List.length_append, List.length_singleton, pow_succ, mul_smul, dirs_append, dirs_cons, dirs_nil,
      ← dirs_smul (contDiff_dir v hc), h1, dirs_append, dirs_cons, dirs_nil]
    exact ih (contDiff_dir v hρ) ((tsupport_dir _ _).trans hsρ)

variable [CompleteSpace F]

private theorem dirs_dir_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (hK : ContDiff ℝ ∞ K)
    (l : List Vec) (v : Vec) (t : ℝ) :
    dirs (l ++ [v]) (slab ρ f K t) = dirs l (slab ρ (dir v f) K t) + dirs l (slab (dir v ρ) f K t) := by
  rw [dirs_append, dirs_cons, dirs_nil, show dir v (slab ρ f K t) =
      slab ρ (dir v f) K t + slab (dir v ρ) f K t from funext (dir_slab hρ hf hsρ hsf hK v t)]
  exact dirs_add (smooth_slab hρ (contDiff_dir v hf) hsρ ((tsupport_dir _ _).trans hsf) hK t)
    (smooth_slab (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf hK t) l

private theorem continuous_dirs_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (hK : ContDiff ℝ ∞ K)
    (l : List Vec) (x : Vec) : Continuous (fun t => dirs l (slab ρ f K t) x) := by
  induction l using List.reverseRec generalizing ρ f with
  | nil => exact continuous_slab_time hρ hf hsρ hsf hK x
  | append_singleton l v ih =>
    simp only [dirs_dir_slab hρ hf hsρ hsf hK, Pi.add_apply]
    exact (ih hρ (contDiff_dir v hf) hsρ ((tsupport_dir _ _).trans hsf)).add
      (ih (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf)

private theorem dirs_weighted_eq (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (hK : ContDiff ℝ ∞ K)
    (hw : ContDiff ℝ ∞ w) (l : List Vec) (x : Vec) :
    dirs l (weighted w ρ f K) x = ∫ t in (0 : ℝ)..1, w t • dirs l (slab ρ f K t) x := by
  induction l using List.reverseRec generalizing ρ f with
  | nil => rfl
  | append_singleton l v ih =>
    have hs := (tsupport_dir v f).trans hsf; have hs' := (tsupport_dir v ρ).trans hsρ
    rw [dirs_append, dirs_cons, dirs_nil, dirs_dir_weighted hρ hf hsρ hsf hK hw,
      Pi.add_apply, ih hρ (contDiff_dir v hf) hsρ hs, ih (contDiff_dir v hρ) hf hs' hsf]
    simp only [dirs_dir_slab hρ hf hsρ hsf hK, Pi.add_apply, smul_add]
    exact (intervalIntegral.integral_add
      ((hw.continuous.smul (continuous_dirs_slab hρ (contDiff_dir v hf) hsρ hs hK l x)).intervalIntegrable _ _)
      ((hw.continuous.smul (continuous_dirs_slab (contDiff_dir v hρ) hf hs' hsf hK l x)).intervalIntegrable _ _)).symm

end

end CriticalNS.Bogovskii

namespace CriticalNS.Fourier

/-!
## Cutoff Entries

Products in the local error. One derivative on the tensor entry is pulled outside the product,
leaving only second-order partial derivatives of the cutoff. The bound records the highest derivative orders required for the cutoff and the stress.
-/

open Bogovskii

variable {χ : Torus → ℝ} {F : TensorField} {r s b t : ℝ} {K B : ℕ → ℝ} {n : ℕ}

@[expose] def CutoffPartials (r : ℝ) (K : ℕ → ℝ) (n : ℕ) (χ : Torus → ℝ) : Prop :=
  ∀ ks : List Axis, 1 ≤ ks.length → ks.length ≤ n → ∀ x, |partials ks χ x| ≤ K ks.length / r ^ ks.length

private def TensorPartials (s t : ℝ) (B : ℕ → ℝ) (n : ℕ) (F : TensorField) : Prop :=
  ∀ i j, ∀ ks : List Axis, ks.length ≤ n → partialMass ks (F i j) ≤ B ks.length * (t / s ^ ks.length)

def cutPiece (χ : Torus → ℝ) (F : TensorField) (i j : Axis) (is : List Axis) (x : Torus) : ℝ := partials is χ x * F i j x
def divProduct (χ : Torus → ℝ) (F : TensorField) (i k : Axis) (x : Torus) : ℝ := tensorDiv F x i * partialX k χ x
@[expose] def cutoffCost (z : ℝ) (K B : ℕ → ℝ) (m n : ℕ) : ℝ := leibnizSum n (fun a c => z ^ a * (K (a + m) * B c))

private theorem cutPiece_smooth (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i j : Axis) (is : List Axis) :
    SmoothScalar (cutPiece χ F i j is) := (hχ.partials is).mul (hF i j)

private theorem cutPiece_outside (hc : ∀ x, b < flatDist x 0 → χ x = 0) (F : TensorField) (i j : Axis)
    (is : List Axis) (x : Torus) (hx : b < flatDist x 0) : cutPiece χ F i j is x = 0 := by
  rw [cutPiece, partials_outside hc is x hx, zero_mul]

private theorem cutPiece_bound (hr : 0 < r) (hp : 0 < s) (hχ : SmoothScalar χ) (hF : SmoothTensor F)
    (i j : Axis) (is js : List Axis) (hi : 1 ≤ is.length) {m : ℕ} (hK : CutoffPartials r K m χ)
    (hB : TensorPartials s t B n F) (ha : js.length + is.length ≤ m) (hb : js.length ≤ n) :
    partialMass js (cutPiece χ F i j is) ≤ cutoffCost (s / r) K B is.length js.length * (t / r ^ is.length / s ^ js.length) :=
  partialMass_mul_scaled hp hr hχ (hF i j) js is K B t
    (fun ks hk x => by simpa only [List.length_append] using hK (ks ++ is) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) x)
    (fun ks hk => hB i j ks (hk.trans hb))

private theorem sum_axes_le {a : Axis → ℝ} {T : ℝ} (h : ∀ j, a j ≤ T) : (∑ j, a j) ≤ 3 * T :=
  (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j).trans_eq (by simp [Axis])

private theorem sliceMass_tensorApply_le (hr : 0 < r) (hp : 0 < s) (hχ : SmoothScalar χ) (hF : SmoothTensor F)
    (js : List Axis) {m : ℕ} (hK : CutoffPartials r K m χ) (hB : TensorPartials s t B n F)
    (ha : js.length + 1 ≤ m) (hb : js.length ≤ n) :
    sliceMass js (tensorApply F (gradientX χ)) ≤ 9 * cutoffCost (s / r) K B 1 js.length * (t / r / s ^ js.length) := by
  refine (sliceMass_components (smooth_tensorApply hF (smooth_gradientX hχ)) js).trans ?_
  rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_assoc, mul_assoc]
  refine sum_axes_le fun i => ?_
  rw [show (fun x => tensorApply F (gradientX χ) x i) = fun x => ∑ j, cutPiece χ F i j [j] x from
    funext fun x => by change (∑ j, F i j x * partialX j χ x) = _; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact (partialMass_sum_le Finset.univ (fun j _ => cutPiece_smooth hχ hF i j [j]) js).trans
    (sum_axes_le fun j => by simpa only [List.length_singleton, pow_one] using cutPiece_bound hr hp hχ hF i j [j] js le_rfl hK hB ha hb)

end CriticalNS.Fourier

namespace CriticalNS.Bogovskii

/-!
## Bogovskii Rate Mass

The absolute mass of the radial derivative is scale-invariant via `mass_dilate3`; the segment length retains the input support radius.
-/

section

open scoped ContDiff

variable {r b V : ℝ} {f w : Vec → ℝ}

@[expose] def densityRateMass := mass rateProfile
theorem densityRateMass_nonneg : 0 ≤ densityRateMass := mass_nonneg _
theorem mass_densityRate (hr : 0 < r) : mass (densityRate hr) = densityRateMass := mass_dilate3 hr rateProfile

/-!
## Bogovskii Separated

Fixed-time bound under separated supports. The three-dimensional change of variables yields a cubic power, and each spatial derivative costs one additional power.
-/

variable {ρ f : Vec → ℝ} {A B M N t δ : ℝ} {x : Vec}

/-! Exact time cutoff from support endpoints and displacement bounds, without smoothing the separation distance. -/
private theorem dirs_slab_zero_of_gap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {K : Vec → F} (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 < A + B) (hsep : ∀ y ∈ tsupport f, δ * (A + B) ≤ ‖y - x‖)
    (ht : 1 - δ < t) (ht' : t ≤ 1) (hK : ContDiff ℝ ∞ K) (l : List Vec) : dirs l (slab ρ f K t) x = 0 := by
  induction l using List.reverseRec generalizing ρ f with
  | nil =>
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => by_contra fun h => ?_)
    have hg := hsep _ (fiber_ne_zero h).2
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht')] at hg
    exact (mul_lt_mul_of_pos_right (by linarith : 1 - t < δ) hAB).not_ge
      (hg.trans (mul_le_mul_of_nonneg_left (displacement_le hsρ hsf h) (sub_nonneg.mpr ht')))
  | append_singleton l v ih =>
    rw [dirs_dir_slab hρ hf hsρ hsf hK, Pi.add_apply,
      ih hρ (contDiff_dir v hf) hsρ ((tsupport_dir _ _).trans hsf) (fun y hy => hsep y (tsupport_dir _ _ hy)),
      ih (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf hsep, add_zero]

private theorem norm_slab_mass {K : Vec → Vec} (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (hρ : ∀ y, ‖ρ y‖ ≤ M) (hK : ∀ z, ‖z‖ ≤ A + B → ‖K z‖ ≤ N)
    (hN : 0 ≤ N) (hf : Integrable f) (ht : t < 1) (x : Vec) :
    (1 - t) ^ 3 * ‖slab ρ f K t x‖ ≤ N * M * mass f := by
  have hshift : (∫ z, ‖f (x + (t - 1) • z)‖) = ((1 - t) ^ 3)⁻¹ * mass f := by
    have he := Measure.integral_comp_smul volume (fun y : Vec => ‖f (x + y)‖) (t - 1)
    rw [integral_add_left_eq_self (fun y => ‖f y‖) x, abs_inv, abs_pow, abs_sub_comm,
      abs_of_pos (sub_pos.mpr ht), smul_eq_mul] at he
    simpa only [mass, Vec, Axis, finrank_euclideanSpace, Fintype.card_fin] using he
  have hM := (norm_nonneg _).trans (hρ 0)
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (((hf.norm.comp_add_left x).comp_smul (sub_ne_zero.mpr ht.ne)).const_mul (N * M)) (ae_of_all _ fun z => by
      change ‖fiber ρ f K t x z‖ ≤ N * M * ‖f (x + (t - 1) • z)‖
      by_cases h : fiber ρ f K t x z = 0
      · rw [h, norm_zero]; positivity
      rw [fiber, norm_smul, norm_mul, mul_comm, mul_assoc N]
      exact mul_le_mul (hK z (displacement_le hsρ hsf h)) (mul_le_mul_of_nonneg_right (hρ _) (norm_nonneg _))
        (by positivity) hN)) (pow_nonneg (sub_nonneg.mpr ht.le) 3)).trans_eq ?_
  change (1 - t) ^ 3 * (∫ z, N * M * ‖f (x + (t - 1) • z)‖) = _
  rw [integral_const_mul, hshift]; have := sub_pos.mpr ht; field_simp

/-- Each term uses the k-th and (k−1)-th derivatives of the density; the displacement is only once differentiable. -/
private theorem norm_dirs_slab_id_mass (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (hAB : 0 ≤ A + B) (l : List Vec)
    (hM : ∀ y, ‖dirs l ρ y‖ ≤ (l.map norm).prod * M)
    (hN : ∀ m : List Vec, m.length + 1 = l.length → ∀ y, ‖dirs m ρ y‖ ≤ (m.map norm).prod * N)
    (ht : t < 1) (x : Vec) :
    (1 - t) ^ (l.length + 3) * ‖dirs l (slab ρ f id t) x‖ ≤
      (l.map norm).prod * ((A + B) * M + l.length * N) * mass f := by
  have hfi := integrable_supported hf.continuous hsf
  induction l using List.reverseRec generalizing ρ M N with
  | nil =>
    simp only [dirs_nil, List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.cast_zero, zero_mul, add_zero, zero_add] at hM ⊢
    exact norm_slab_mass hsρ hsf hM (fun _ h => h) hAB hfi ht x
  | append_singleton l v ih =>
    have h0 := sub_pos.mpr ht
    have h₁ : (1 - t) ^ (l.length + 3) * ‖dirs l (slab ρ f (fun _ => v) t) x‖ ≤ ‖v‖ * ((l.map norm).prod * N) * mass f := by
      have h := norm_slab_mass (K := fun _ => v) ((tsupport_dirs ρ l).trans hsρ) hsf (hN l (by simp))
        (fun _ _ => le_rfl) (norm_nonneg _) hfi ht x
      rwa [← dirs_slab_const_scaled hρ hf hsρ hsf, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (pow_nonneg h0.le _), ← mul_assoc, mul_comm ((1 - t) ^ 3), ← pow_add] at h
    have h₂ := ih (contDiff_dir v hρ) ((tsupport_dir v ρ).trans hsρ) (M := ‖v‖ * M) (N := ‖v‖ * N)
      (fun y => by simpa only [dirs_append, dirs_cons, dirs_nil, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, mul_assoc] using hM y)
      (fun m hm y => by
        simpa only [dirs_append, dirs_cons, dirs_nil, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton, mul_assoc] using
          hN (m ++ [v]) (by simp only [List.length_append, List.length_singleton]; omega) y)
    rw [List.length_append, List.length_singleton, show l.length + 1 + 3 = l.length + 3 + 1 by omega,
      pow_succ, mul_assoc, ← Real.norm_of_nonneg h0.le, ← norm_smul, ← Pi.smul_apply,
      dirs_slab_id_scaled hρ hf hsρ hsf l v t, Pi.add_apply, Real.norm_of_nonneg h0.le]
    calc (1 - t) ^ (l.length + 3) * ‖dirs l (slab ρ f (fun _ => v) t) x + dirs l (slab (dir v ρ) f id t) x‖
        ≤ (1 - t) ^ (l.length + 3) * (‖dirs l (slab ρ f (fun _ => v) t) x‖ + ‖dirs l (slab (dir v ρ) f id t) x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg h0.le _)
      _ = (1 - t) ^ (l.length + 3) * ‖dirs l (slab ρ f (fun _ => v) t) x‖ +
            (1 - t) ^ (l.length + 3) * ‖dirs l (slab (dir v ρ) f id t) x‖ := mul_add _ _ _
      _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, Nat.cast_add, Nat.cast_one]; ring

end

end CriticalNS.Bogovskii

namespace CriticalNS.Fourier

/-!
## Local Error

Arbitrary-order mass bounds for the local stress error. Integrating the divergence product by parts first
confines the logarithmic loss to the single partial derivative retained on the input; estimating the input divergence directly would lose r/s.
-/

open Bogovskii

variable {χ f g : Torus → ℝ} {F : TensorField} {r s b t D : ℝ} {K B : ℕ → ℝ}

@[expose] def divProductCost (z L : ℝ) (K B : ℕ → ℝ) (n : ℕ) : ℝ :=
  logSegmentCost z L (cutoffCost z K B 1) n + rawSegmentCost z (cutoffCost z K B 2) n

@[expose] def localErrorCost (z L : ℝ) (K B : ℕ → ℝ) (n : ℕ) : ℝ :=
  18 * divProductCost z L K B n + 9 * cutoffCost z K B 1 n

private theorem sliceMass_segment_sub_le (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hf : SmoothScalar f) (hg : SmoothScalar g) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (ht : ∀ x, b < flatDist x 0 → g x = 0) (js : List Axis) :
    sliceMass js (localSegment hr id (f - g)) ≤ sliceMass js (localSegment hr id f) + sliceMass js (localSegment hr id g) := by
  rw [localSegment_sub hr h₀ hb contDiff_id hf hg hs ht]
  exact sliceMass_sub_le (localSegment_smooth hr h₀ hb contDiff_id hf hs)
    (localSegment_smooth hr h₀ hb contDiff_id hg ht) js

private theorem divProduct_bound (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (hbr : b ≤ r)
    (hp : 0 < s) (hsr : s ≤ r) (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hF : SmoothTensor F) (i k : Axis) (js : List Axis)
    (hK : CutoffPartials r K (js.length + 2) χ) (hB : TensorPartials s t B (js.length + 1) F) :
    sliceMass js (localSegment hr id (divProduct χ F i k)) ≤
      3 * (divProductCost (s / r) (Real.log (r / s)) K B js.length * (t / r / s ^ js.length)) := by
  let U (j : Axis) := partialX j (cutPiece χ F i j [k])
  let V (j : Axis) := cutPiece χ F i j [j, k]
  have hu (j) : SmoothScalar (U j) := (cutPiece_smooth hχ hF i j [k]).partialX j
  have hv (j) : SmoothScalar (V j) := cutPiece_smooth hχ hF i j [j, k]
  have hsu (j : Axis) (x : Torus) (hx : b < flatDist x 0) : U j x = 0 := partialX_outside (cutPiece_outside hc F i j [k]) hx j
  have hsv (j : Axis) : ∀ x, b < flatDist x 0 → V j x = 0 := cutPiece_outside hc F i j [j, k]
  have hsub (j : Axis) : SmoothScalar (U j - V j) := (hu j).sub (hv j)
  have hsub_out (j : Axis) (x : Torus) (hx : b < flatDist x 0) : (U j - V j) x = 0 := by
    rw [Pi.sub_apply, hsu j x hx, hsv j x hx, sub_zero]
  rw [show divProduct χ F i k = fun x => ∑ j, (U j - V j) x from funext fun x => by
    rw [divProduct, tensorDiv_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      change partialX j (F i j) x * partialX k χ x =
        partialX j (fun y => partialX k χ y * F i j y) x - partialX j (partialX k χ) x * F i j x
      rw [partialX_mul (hχ.partialX k) (hF i j)]; ring,
    localSegment_sum hr h₀ hb contDiff_id Finset.univ (fun j _ => hsub j) (fun j _ => hsub_out j)]
  refine (sliceMass_sum_le (fun j => localSegment_smooth hr h₀ hb contDiff_id (hsub j) (hsub_out j)) js).trans
    (sum_axes_le fun j => ?_)
  rw [divProductCost, add_mul]
  refine (sliceMass_segment_sub_le hr h₀ hb (hu j) (hv j) (hsu j) (hsv j) js).trans (add_le_add ?_ ?_)
  · exact localSegment_id_input_scaled hr h₀ hb hbr (cutPiece_smooth hχ hF i j [k]) (cutPiece_outside hc F i j [k])
      hp hsr js j (cutoffCost (s / r) K B 1) (t / r) fun ks hk => by
        simpa only [List.length_singleton, pow_one] using cutPiece_bound hr hp hχ hF i j [k] ks le_rfl hK hB (by simp; omega) hk
  · rw [show t / r = r * (t / r ^ 2) by field_simp]
    exact localSegment_id_scaled hr h₀ hb hbr (hv j) (hsv j) hp js (cutoffCost (s / r) K B 2) (t / r ^ 2)
      fun ks hk => cutPiece_bound hr hp hχ hF i j [j, k] ks (by simp) hK hB (by simp; omega) (by omega)

/-! The k-th order error uses only orders 1 to k+2 of the cutoff and orders 0 to k+1 of the tensor. -/
private theorem localError_physical {R S : ℝ} (hD : 0 < D) (hR : 0 < R) (h₀ : R / D / 16 ≤ b)
    (hb : b < 1 / 2) (hbr : b ≤ R / D) (hS : 0 < S) (hsr : S ≤ R) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hF : SmoothTensor F) (js : List Axis)
    (hK : CutoffPartials (R / D) K (js.length + 2) χ)
    (hB : ∀ ks : List Axis, ks.length ≤ js.length + 1 →
      tensorMass (Chart.boxVolume D⁻¹) (physicalTensorPartial D ks F) ≤ B ks.length * t / S ^ ks.length) :
    physicalL1 D (Damped.physicalPartial D js (localError D (div_pos hR hD) χ F)) ≤
      localErrorCost (S / R) (Real.log (R / S)) K B js.length * t / R / S ^ js.length := by
  have hr := div_pos hR hD; have hp := div_pos hS hD; have hsr' := div_le_div_of_nonneg_right hsr hD.le
  have hTP : TensorPartials (S / D) (t / D ^ 3) B (js.length + 1) F := fun i j ks hj => by
    have hle : partialMass ks (F i j) ≤ tensorMass dx (partialsTensor ks F) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((continuous_tensorValue (smooth_partialsTensor hF ks)).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ fun x => (PiLp.norm_apply_le (column (partialsTensor ks F) j x) i).trans
          (PiLp.norm_apply_le (tensorValue (partialsTensor ks F) x) j))
    have h := hB ks hj
    rw [physicalTensorPartial, tensorMass_smul, tensorMass_box hD, abs_of_pos (inv_pos.mpr (pow_pos hD _)),
      inv_mul_le_iff₀ (pow_pos hD _), ← le_div_iff₀' (pow_pos hD 3)] at h
    exact hle.trans (h.trans_eq (by rw [div_pow]; field_simp))
  let T := divProductCost (S / D / (R / D)) (Real.log (R / D / (S / D))) K B js.length *
    (t / D ^ 3 / (R / D) / (S / D) ^ js.length)
  have hdiv_sm (a c : Axis) : SmoothScalar (divProduct χ F a c) := (hF.div a).mul (hχ.partialX c)
  have hdiv : sliceMass js (unitCurlAdj hr (cutoffCross χ (tensorDiv F))) ≤ 18 * T :=
    ((sliceMass_unitCurlAdj hr h₀ hb (cutoffCross_smooth hχ hF.div) (cutoffCross_outside hc _) js).trans
      (sum_axes_le (T := 3 * T + 3 * T) fun j => by
        rw [show (fun x => cutoffCross χ (tensorDiv F) x j) = divProduct χ F (j + 1) (j + 2) - divProduct χ F (j + 2) (j + 1) from
          funext fun x => cutoffCross_apply χ (tensorDiv F) x j]
        exact (sliceMass_segment_sub_le hr h₀ hb (hdiv_sm _ _) (hdiv_sm _ _)
          (fun x hx => by rw [divProduct, partialX_outside hc hx, mul_zero])
          (fun x hx => by rw [divProduct, partialX_outside hc hx, mul_zero]) js).trans
          (add_le_add (divProduct_bound hr h₀ hb hbr hp hsr' hχ hc hF _ _ js hK hTP)
            (divProduct_bound hr h₀ hb hbr hp hsr' hχ hc hF _ _ js hK hTP)))).trans_eq (by ring)
  have hloc : sliceMass js (localError D hr χ F) ≤
      D⁻¹ * (localErrorCost (S / R) (Real.log (R / S)) K B js.length * (t / D ^ 3 / (R / D) / (S / D) ^ js.length)) := by
    have hu := unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hF.div) (cutoffCross_outside hc _)
    have hv := smooth_tensorApply hF (smooth_gradientX hχ)
    rw [localError, patchError, sliceMass_smul (hu.sub hv), abs_of_pos (inv_pos.mpr hD), localErrorCost, add_mul]
    have happ := sliceMass_tensorApply_le hr hp hχ hF js hK hTP (by omega) (by omega)
    rw [div_div_div_cancel_right₀ hD.ne'] at happ
    have hdiv' : sliceMass js (unitCurlAdj hr (cutoffCross χ (tensorDiv F))) ≤
        18 * divProductCost (S / R) (Real.log (R / S)) K B js.length * (t / D ^ 3 / (R / D) / (S / D) ^ js.length) := by
      simpa only [T, div_div_div_cancel_right₀ hD.ne', mul_assoc] using hdiv
    exact mul_le_mul_of_nonneg_left ((sliceMass_sub_le hu hv js).trans (add_le_add hdiv' happ)) (by positivity)
  rw [Damped.physicalPartial, physicalL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hD _))]
  exact (mul_le_mul_of_nonneg_left hloc (by positivity : 0 ≤ D ^ 3 * (D ^ js.length)⁻¹)).trans_eq (by rw [div_pow]; field_simp)

end CriticalNS.Fourier

namespace CriticalNS.Bogovskii

/-!
## Bogovskii Curl Mass

Estimate the cross-product vector directly via the unified bilinear segment template
`integral_norm_segWeighted`, retaining the segment length and the t-weight.
-/

section

open scoped ContDiff

variable {r A B : ℝ} {ρ : Vec → ℝ} {f : Vec → Vec}

theorem mass_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A + B) :
    mass (curlAdj ρ f) ≤ (1 / 2) * (A + B) * mass ρ * mass f := by
  rw [show curlAdj ρ f = segWeighted id ρ f crossVec from
    funext (curlAdj_integral hρ hf hsρ hsf)]
  refine (integral_norm_segWeighted crossVec_zero_left hρ hf hsρ hsf contDiff_cross
    continuous_id hAB fun u z hz => (norm_crossVec_le u z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))).trans_eq ?_
  rw [integral_weight_id]; ring

/-!
## Bogovskii Moments

Truncated time integrals in the far region of the segment, keeping the constant weight and the t-weight for the curl transpose separately.
-/

variable {δ : ℝ} {w : ℝ → ℝ}

def inverseMoment (δ : ℝ) (k : ℕ) := ((δ ^ (k + 1))⁻¹ - 1) / (k + 1 : ℝ)
@[expose] def gapMoment (w : ℝ → ℝ) (δ : ℝ) (k : ℕ) := ∫ t in (0 : ℝ)..1 - δ, ‖w t‖ * ((1 - t) ^ (k + 3))⁻¹

private theorem invPow_continuous (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    ContinuousOn (fun t => ((1 - t) ^ k)⁻¹) (uIcc 0 (1 - δ)) := by
  rw [uIcc_of_le (sub_nonneg.mpr h₁)]
  exact ((continuousOn_const.sub continuousOn_id).pow _).inv₀ fun t ht => (pow_pos (by linarith [ht.2] : 0 < 1 - t) k).ne'

private theorem invPow_integral (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    (∫ t in (0 : ℝ)..1 - δ, ((1 - t) ^ (k + 2))⁻¹) = inverseMoment δ k := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => (t ^ (k + 2))⁻¹) 1, sub_sub_cancel, sub_zero]
  have he := integral_zpow (n := -((k + 2 : ℕ) : ℤ)) (a := δ) (b := 1)
    (Or.inr ⟨by omega, by rw [uIcc_of_le h₁]; exact fun h => hδ.not_ge h.1⟩)
  rw [show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by omega] at he
  simp only [zpow_neg, zpow_natCast, one_pow, inv_one] at he
  refine he.trans ?_; unfold inverseMoment; push_cast
  rw [show -((k : ℝ) + 2) + 1 = -(k + 1 : ℝ) by ring, div_neg_eq_neg_div, ← neg_div, neg_sub]

theorem gapMoment_id (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    gapMoment id δ k = inverseMoment δ (k + 1) - inverseMoment δ k := by
  rw [← invPow_integral hδ h₁ (k + 1), ← invPow_integral hδ h₁ k,
    ← intervalIntegral.integral_sub (invPow_continuous hδ h₁ _).intervalIntegrable (invPow_continuous hδ h₁ _).intervalIntegrable]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (sub_nonneg.mpr h₁)] at ht
  have ht0 : 0 < 1 - t := by linarith [ht.2]
  dsimp only [id_eq]
  rw [Real.norm_of_nonneg ht.1, show k + 1 + 2 = k + 3 by omega, show k + 3 = k + 2 + 1 by omega, pow_succ]
  field_simp; ring

theorem gapMoment_le (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) : gapMoment w δ k ≤ ((δ ^ (k + 2))⁻¹ - 1) / (k + 2 : ℝ) := by
  have hc := invPow_continuous hδ h₁ (k + 3); rw [gapMoment]
  refine (intervalIntegral.integral_mono_on (sub_nonneg.mpr h₁) (hw.norm.continuousOn.mul hc).intervalIntegrable
    hc.intervalIntegrable fun t ht => mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by linarith [ht.2]) _))
      (hw₁ _ ⟨ht.1, by linarith [ht.2]⟩)).trans ?_
  rw [invPow_integral hδ h₁ (k + 1), inverseMoment]; push_cast; exact le_of_eq (by ring_nf)

private theorem norm_dirs_weighted_gap {ρ f : Vec → ℝ} {A B M N : ℝ} {x : Vec}
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (hAB : 0 < A + B) (l : List Vec)
    (hM : ∀ y, ‖dirs l ρ y‖ ≤ (l.map norm).prod * M)
    (hN : ∀ m : List Vec, m.length + 1 = l.length → ∀ y, ‖dirs m ρ y‖ ≤ (m.map norm).prod * N)
    (hw : ContDiff ℝ ∞ w) (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport f, δ * (A + B) ≤ ‖y - x‖) :
    ‖dirs l (weighted w ρ f id) x‖ ≤ gapMoment w δ l.length * ((l.map norm).prod * ((A + B) * M + l.length * N) * mass f) := by
  rw [dirs_weighted_eq hρ hf hsρ hsf contDiff_id hw]
  have hc : Continuous (fun t => w t • dirs l (slab ρ f id t) x) :=
    hw.continuous.smul (continuous_dirs_slab hρ hf hsρ hsf contDiff_id l x)
  have hz : (∫ t in (1 - δ)..1, w t • dirs l (slab ρ f id t) x) = 0 := by
    rw [intervalIntegral.integral_of_le (sub_le_self _ hδ.le)]
    exact integral_eq_zero_of_ae <| (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (congrArg (w t • ·) (dirs_slab_zero_of_gap hρ hf hsρ hsf hAB hsep ht.1 ht.2 contDiff_id l)).trans (smul_zero _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 - δ))
    (hc.intervalIntegrable _ 1), hz, add_zero, gapMoment, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr h₁) (ae_of_all _ fun t ht => ?_)
    ((hw.continuous.norm.continuousOn.mul (invPow_continuous hδ h₁ _)).intervalIntegrable.mul_const _)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (pow_pos (by linarith [ht.2] : 0 < 1 - t) _)).mpr
    (norm_dirs_slab_id_mass hρ hf hsρ hsf hAB.le l hM hN (by linarith [ht.2]) x)) (norm_nonneg _)

end

end CriticalNS.Bogovskii

namespace CriticalNS.Fourier

/-!
## Error Cost

In addition to order-by-order estimates, give a uniform upper bound for the three lowest orders.
Cutoff constants are taken only up to order four and band stresses up to order three; logarithms arise solely from integration by parts on the input.
-/

open Bogovskii

variable {z L T M : ℝ} {K K' B B' N N' : ℕ → ℝ}

private theorem leibnizSum_scale_le (hz : 0 ≤ z) (hz₁ : z ≤ 1) {n : ℕ} {A B : ℕ → ℕ → ℝ}
    (hA : ∀ a c, a + c = n → 0 ≤ A a c) (hAB : ∀ a c, a + c = n → A a c ≤ B a c * M) :
    leibnizSum n (fun a c => z ^ a * A a c) ≤ leibnizSum n (fun a c => 1 ^ a * B a c) * M := by
  rw [← leibnizSum_mul]
  refine leibnizSum_mono fun a c e => ?_
  have h1 := hA a c e; have h2 := hAB a c e; have h3 : 0 ≤ B a c * M := h1.trans h2
  calc z ^ a * A a c ≤ 1 ^ a * (B a c * M) := by gcongr
    _ = 1 ^ a * B a c * M := by ring

theorem cutoffCost_nonneg (hz : 0 ≤ z) (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (m n : ℕ) :
    0 ≤ cutoffCost z K B m n :=
  leibnizSum_nonneg fun a c _ => mul_nonneg (pow_nonneg hz a) (mul_nonneg (hK _) (hB c))

theorem cutoffCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (m n : ℕ)
    (hK' : ∀ k ≤ n + m, K k ≤ K' k * M) (hB' : ∀ k ≤ n, B k ≤ B' k) :
    cutoffCost z K B m n ≤ cutoffCost 1 K' B' m n * M :=
  leibnizSum_scale_le hz hz₁ (fun a c _ => mul_nonneg (hK _) (hB c)) fun a c e => by
    have hu := hK' (a + m) (by omega); have hv := hB' c (by omega)
    have h1 := hK (a + m); have h2 := hB c; have h3 : 0 ≤ K' (a + m) * M := h1.trans hu
    calc K (a + m) * B c ≤ (K' (a + m) * M) * B' c := by gcongr
      _ = K' (a + m) * B' c * M := by ring

/-! Maximum over the three derivative orders actually used by the divergence inverse. -/
@[expose] def localErrorMax (K B : ℕ → ℝ) : ℝ :=
  max (localErrorCost 1 1 K B 0) (max (localErrorCost 1 1 K B 1) (localErrorCost 1 1 K B 2))

theorem localErrorMax_nonneg (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) : 0 ≤ localErrorMax K B := by
  have h1 := cutoffCost_nonneg zero_le_one hK hB 1; have h2 := cutoffCost_nonneg zero_le_one hK hB 2
  have hlog : 0 ≤ logSegmentCost 1 1 (cutoffCost 1 K B 1) 0 :=
    leibnizSum_nonneg fun a c _ => by have := derivativeCost_nonneg a; have := h1 c; have := h1 (c + 1); positivity
  have hraw : 0 ≤ rawSegmentCost 1 (cutoffCost 1 K B 2) 0 :=
    leibnizSum_nonneg fun a c _ => by have := densityMass_nonneg a; have := h2 c; positivity
  exact (show 0 ≤ localErrorCost 1 1 K B 0 by unfold localErrorCost divProductCost; have := h1 0; positivity).trans
    (le_max_left _ _)

private theorem localErrorCost_uniform (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (hK' : ∀ k ≤ 4, K k ≤ K' k * M)
    (hB' : ∀ k ≤ 3, B k ≤ B' k) {n : ℕ} (hn : n ≤ 2) :
    localErrorCost z L K B n ≤ localErrorMax K' B' * (M * max 1 L) := by
  let T := max 1 L; have hT : 1 ≤ T := le_max_left _ _; have hLT : L ≤ T := le_max_right _ _
  have hc (m k : ℕ) (ha : k + m ≤ n + 2) (hb : k ≤ n + 1) : cutoffCost z K B m k ≤ cutoffCost 1 K' B' m k * M :=
    cutoffCost_compare hz hz₁ hK hB m k (fun j hj => hK' j (by omega)) (fun j hj => hB' j (by omega))
  have hc' (m k : ℕ) (ha : k + m ≤ n + 2) (hb : k ≤ n + 1) : cutoffCost z K B m k ≤ cutoffCost 1 K' B' m k * (M * T) := by
    rw [← mul_assoc]
    exact (hc m k ha hb).trans (le_mul_of_one_le_right ((cutoffCost_nonneg hz hK hB m k).trans (hc m k ha hb)) hT)
  have hlog : logSegmentCost z L (cutoffCost z K B 1) n ≤ logSegmentCost 1 1 (cutoffCost 1 K' B' 1) n * (M * T) :=
    leibnizSum_scale_le hz hz₁ (fun a c _ => by
      have := derivativeCost_nonneg a; have := cutoffCost_nonneg hz hK hB 1 c; have := cutoffCost_nonneg hz hK hB 1 (c + 1); positivity)
      fun a c e => by
        have hda := derivativeCost_nonneg a; have hN0 := cutoffCost_nonneg hz hK hB 1 c; have hN1 := cutoffCost_nonneg hz hK hB 1 (c + 1)
        have hu := hc 1 c (by omega) (by omega); have hv := hc 1 (c + 1) (by omega) (by omega)
        have h1 : L * cutoffCost z K B 1 c ≤ T * (cutoffCost 1 K' B' 1 c * M) := by gcongr
        have h2 : cutoffCost z K B 1 (c + 1) ≤ T * (cutoffCost 1 K' B' 1 (c + 1) * M) := hv.trans (le_mul_of_one_le_left (hN1.trans hv) hT)
        calc 33 / 16 * derivativeCost a * (L * cutoffCost z K B 1 c + cutoffCost z K B 1 (c + 1))
            ≤ 33 / 16 * derivativeCost a * (T * (cutoffCost 1 K' B' 1 c * M) + T * (cutoffCost 1 K' B' 1 (c + 1) * M)) := by gcongr
          _ = 33 / 16 * derivativeCost a * (1 * cutoffCost 1 K' B' 1 c + cutoffCost 1 K' B' 1 (c + 1)) * (M * T) := by ring
  have hraw : rawSegmentCost z (cutoffCost z K B 2) n ≤ rawSegmentCost 1 (cutoffCost 1 K' B' 2) n * (M * T) :=
    leibnizSum_scale_le hz hz₁ (fun a c _ => by have := densityMass_nonneg a; have := cutoffCost_nonneg hz hK hB 2 c; positivity)
      fun a c e => by
        have hda := densityMass_nonneg a; have hu := hc' 2 c (by omega) (by omega)
        calc 17 / 32 * densityMass a * cutoffCost z K B 2 c
            ≤ 17 / 32 * densityMass a * (cutoffCost 1 K' B' 2 c * (M * T)) := by gcongr
          _ = 17 / 32 * densityMass a * cutoffCost 1 K' B' 2 c * (M * T) := by ring
  have hcmp : localErrorCost z L K B n ≤ localErrorCost 1 1 K' B' n * (M * T) := by
    have h9 := hc' 1 n (by omega) (by omega); unfold localErrorCost divProductCost; linarith
  have hmax : localErrorCost 1 1 K' B' n ≤ localErrorMax K' B' := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact hcmp.trans (mul_le_mul_of_nonneg_right hmax (by positivity))

end CriticalNS.Fourier

namespace CriticalNS.Bogovskii

/-!
## Bogovskii Curl Jet

Ordered directional derivatives of the vector segment operator at both endpoints, unifying L¹ and L∞
jet bounds via `norm_segWeighted`, `mass_curlAdj`, and `leibniz_deriv_bound`.
-/

section

open scoped ContDiff

variable {A B R U V : ℝ} {ρ : Vec → ℝ} {f : Vec → Vec} {l : List Vec}

private theorem norm_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A + B) (hU : ∀ x, ‖ρ x‖ ≤ U) (hV : ∀ x, ‖f x‖ ≤ V) (x : Vec) :
    ‖curlAdj ρ f x‖ ≤ (1 / 2) * ((U * V) * (π * (A + B) ^ 4)) := by
  rw [curlAdj_integral hρ hf hsρ hsf x]
  refine (norm_segWeighted (w := id) (B := crossVec) crossVec_zero_left hsρ hsf hU hV
    continuous_norm (fun _ => norm_nonneg _) norm_crossVec_le continuous_id x).trans_eq ?_
  rw [integral_weight_id, integral_displacement hAB]

theorem integrable_dirs_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (l : List Vec) :
    Integrable (dirs l (curlAdj ρ f)) :=
  integrable_segJoin (contDiff_dirs (contDiff_curlAdj hρ hf hsρ hsf) l).continuous hsρ hsf
    (((subset_tsupport _).trans (tsupport_dirs _ l)).trans
      (tsupport_curlAdj (hasCompactSupport_of_tsupport_subset_closedBall hsρ)
        (hasCompactSupport_of_tsupport_subset_closedBall hsf)))

theorem dirs_dir_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (v : Vec) (l : List Vec) :
    dirs (l ++ [v]) (curlAdj ρ f) = dirs l (curlAdj ρ (dir v f)) + dirs l (curlAdj (dir v ρ) f) := by
  have he (j : Axis) := dirs_dir_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id v l
  have he' (j : Axis) : dir v (fun y => f y j) = fun y => dir v f y j := dirs_coord hf [v] j
  ext x i
  rw [dirs_curlAdj_apply hρ hf hsρ hsf, Pi.add_apply, PiLp.add_apply,
    dirs_curlAdj_apply hρ (contDiff_dir v hf) hsρ ((tsupport_dir v f).trans hsf),
    dirs_curlAdj_apply (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf]
  simp only [dirs_append, dirs_cons, dirs_nil, he, he', Pi.add_apply, PiLp.add_apply]; ring

private theorem dirs_eq_foldr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : List Vec) (g : Vec → F) :
    dirs l g = l.foldr dir g := by
  induction l with | nil => rfl | cons _ _ ih => rw [dirs_cons, ih]; rfl

private theorem dirs_curlAdj_le_on (E : Set Vec) (M : (Vec → Vec) → ℝ)
    (hplus : ∀ {g h : Vec → Vec}, Integrable g → Integrable h → M (g + h) ≤ M g + M h)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (C : ℕ → ℕ → ℝ) {l : List Vec} (hl : ∀ v ∈ l, v ∈ E)
    (hterm : ∀ (a b : List Vec), a.length + b.length = l.length → (∀ v ∈ a, v ∈ E) → (∀ v ∈ b, v ∈ E) →
      M (curlAdj (dirs a ρ) (dirs b f)) ≤ C a.length b.length) :
    M (dirs l (curlAdj ρ f)) ≤ leibnizSum l.length C :=
  leibniz_deriv_bound (E := E) (fun g : Vec → ℝ => ContDiff ℝ ∞ g ∧ tsupport g ⊆ closedBall 0 A)
    (fun g : Vec → Vec => ContDiff ℝ ∞ g ∧ tsupport g ⊆ closedBall 0 B) dir dir curlAdj dirs M
    (fun v _ _ h => ⟨contDiff_dir v h.1, (tsupport_dir v _).trans h.2⟩)
    (fun v _ _ h => ⟨contDiff_dir v h.1, (tsupport_dir v _).trans h.2⟩) (fun _ _ _ _ => rfl)
    (fun k v a b _ ha hb => by
      rw [dirs_dir_curlAdj ha.1 hb.1 ha.2 hb.2]
      exact hplus (integrable_dirs_curlAdj ha.1 (contDiff_dir v hb.1) ha.2 ((tsupport_dir v _).trans hb.2) k)
        (integrable_dirs_curlAdj (contDiff_dir v ha.1) hb.1 ((tsupport_dir v _).trans ha.2) hb.2 k))
    ⟨hρ, hsρ⟩ ⟨hf, hsf⟩ hl C fun p q hpq hp hq => by simp_rw [← dirs_eq_foldr]; exact hterm p q hpq hp hq

@[expose] def curlMassFactor (k : ℕ) := 17 / 32 * densityMass k
@[expose] def curlTopFactor (k : ℕ) := π / 2 * (17 / 16) ^ 4 * densityTop k
theorem curlMassFactor_nonneg (k : ℕ) : 0 ≤ curlMassFactor k := mul_nonneg (by norm_num) (densityMass_nonneg _)
theorem curlTopFactor_nonneg (k : ℕ) : 0 ≤ curlTopFactor k := mul_nonneg (by positivity) (densityTop_nonneg _)
@[expose] def curlJetCost (R : ℝ) (C N : ℕ → ℝ) (k : ℕ) := leibnizSum k fun a b => R * (C a / R ^ a * N b)

private theorem mass_curlAdj_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1) (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R) (hl : ∀ v ∈ l, v ∈ E) (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (curlAdj (density hR) f)) ≤ curlJetCost R curlMassFactor N l.length := by
  refine dirs_curlAdj_le_on E mass mass_add_le (density_smooth hR) hf (density_tsupport hR).subset hsf _ hl fun a b hab ha hb => ?_
  have hA := mass_density_dirs (l := a) hR fun v h => hE v (ha v h); have hB := hN b (by omega) hb
  have hA₀ := (mass_nonneg _).trans hA; have hB₀ := mass_nonneg (dirs b f)
  refine (mass_curlAdj (contDiff_dirs (density_smooth hR) a) (contDiff_dirs hf b)
    ((tsupport_dirs _ a).trans (density_tsupport hR).subset) ((tsupport_dirs _ b).trans hsf) (by positivity)).trans ?_
  calc _ ≤ (1 / 2) * (R / 16 + R) * ((R ^ a.length)⁻¹ * densityMass a.length) * N b.length := by gcongr
    _ = _ := by unfold curlMassFactor; rw [div_eq_mul_inv]; ring

private theorem norm_curlAdj_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1) (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R) (hl : ∀ v ∈ l, v ∈ E) (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) → ∀ x, ‖dirs b f x‖ ≤ N b.length) (x : Vec) :
    ‖dirs l (curlAdj (density hR) f) x‖ ≤ curlJetCost R curlTopFactor N l.length :=
  dirs_curlAdj_le_on E (fun g => ‖g x‖) (fun _ _ => norm_add_le _ _) (density_smooth hR) hf
    (density_tsupport hR).subset hsf _ hl fun a b hab ha hb =>
    (norm_curlAdj (contDiff_dirs (density_smooth hR) a) (contDiff_dirs hf b)
      ((tsupport_dirs _ a).trans (density_tsupport hR).subset) ((tsupport_dirs _ b).trans hsf)
      (by positivity) (norm_density_dirs (l := a) hR fun v h => hE v (ha v h))
      (hN b (by omega) hb) x).trans_eq (by unfold curlTopFactor; field_simp; ring)

end

/-!
## Bogovskii Gap Scale

Exact scaling and directional factors under support separation.
-/

section

open scoped ContDiff

variable {δ R B : ℝ} {w : ℝ → ℝ} {f : Vec → ℝ} {x : Vec}

@[expose] def gapCost (w : ℝ → ℝ) (δ q : ℝ) (j k : ℕ) :=
  gapMoment w δ k * ((1 / 16 + q) * densityTop (k + j) + k * densityTop (k - 1 + j))

theorem gapCost_nonneg {q : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (h₁ : δ ≤ 1) (w : ℝ → ℝ) (j k : ℕ) :
    0 ≤ gapCost w δ q j k := by
  have hm : 0 ≤ gapMoment w δ k := intervalIntegral.integral_nonneg (sub_nonneg.mpr h₁) fun t ht =>
    mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg (by linarith [ht.2]) _))
  have := densityTop_nonneg (k + j); have := densityTop_nonneg (k - 1 + j); unfold gapCost; positivity

theorem norm_product_nonneg (l : List Vec) : 0 ≤ (l.map norm).prod :=
  List.prod_nonneg fun _ ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact norm_nonneg _

private theorem norm_dirs_weighted_density_gap (hR : 0 < R) (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f)
    (hsf : tsupport f ⊆ closedBall 0 B) (hw : ContDiff ℝ ∞ w) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hsep : ∀ y ∈ tsupport f, δ * (R / 16 + B) ≤ ‖y - x‖) (l : List Vec) :
    ‖dirs l (weighted w (density hR) f id) x‖ ≤
      gapCost w δ (B / R) 0 l.length * (l.map norm).prod / R ^ (l.length + 2) * mass f := by
  have hraw (m : List Vec) (y : Vec) :
      ‖dirs m (density hR) y‖ ≤ (m.map norm).prod * (densityTop m.length / R ^ (m.length + 3)) := by
    have he := norm_dirs (density_smooth hR) m y; rw [norm_density_deriv hR] at he
    exact (he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_densityTop _ _) (by positivity))
      (norm_product_nonneg m))).trans_eq (by rw [pow_add]; field_simp)
  have hid : (R / 16 + B) * (densityTop l.length / R ^ (l.length + 3)) +
      l.length * (densityTop (l.length - 1) / R ^ (l.length - 1 + 3)) =
      ((1 / 16 + B / R) * densityTop l.length + l.length * densityTop (l.length - 1)) / R ^ (l.length + 2) := by
    cases hlen : l.length with
    | zero => norm_num; field_simp
    | succ k => rw [Nat.succ_sub_one, show k.succ + 3 = k + 3 + 1 by omega, show k.succ + 2 = k + 3 by omega, pow_succ]; field_simp
  refine (norm_dirs_weighted_gap (N := densityTop (l.length - 1) / R ^ (l.length - 1 + 3))
    (density_smooth hR) hf (density_tsupport hR).subset hsf (by positivity) l (hraw l)
    (fun m hm y => by rw [show l.length - 1 = m.length by omega]; exact hraw m y) hw hδ h₁ hsep).trans_eq ?_
  rw [hid, gapCost]; simp only [Nat.add_zero]; ring

private theorem norm_dirs_curlAdj_gap {g : Vec → Vec} (hR : 0 < R) (hB : 0 ≤ B) (hg : ContDiff ℝ ∞ g)
    (hsg : tsupport g ⊆ closedBall 0 B) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hsep : ∀ y ∈ tsupport g, δ * (R / 16 + B) ≤ ‖y - x‖) (l : List Vec) (i : Axis) :
    ‖dirs l (curlAdj (density hR) g) x i‖ ≤
      gapCost id δ (B / R) 0 l.length * (l.map norm).prod / R ^ (l.length + 2) * (2 * mass g) := by
  have he (j : Axis) := norm_dirs_weighted_density_gap hR hB ((contDiff_piLp 2).mp hg j)
    ((tsupport_coord _ j).trans hsg) contDiff_id hδ h₁ (fun y hy => hsep y (tsupport_coord _ _ hy)) l
  have hc (j : Axis) : mass (fun y => g y j) ≤ mass g :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_supported hg.continuous hsg).norm
      (ae_of_all _ fun y => PiLp.norm_apply_le (g y) j)
  have hfac := div_nonneg (mul_nonneg (gapCost_nonneg (div_nonneg hB hR.le) hδ h₁ id 0 l.length) (norm_product_nonneg l))
    (pow_nonneg hR.le (l.length + 2))
  calc ‖dirs l (curlAdj (density hR) g) x i‖
      ≤ ‖dirs l (weighted id (density hR) (fun y => g y (i + 1)) id) x‖ +
        ‖dirs l (weighted id (density hR) (fun y => g y (i + 2)) id) x‖ :=
          norm_dirs_curlAdj_apply (density_smooth hR) hg (density_tsupport hR).subset hsg l x i
    _ ≤ gapCost id δ (B / R) 0 l.length * (l.map norm).prod / R ^ (l.length + 2) *
          (mass (fun y => g y (i + 1)) + mass (fun y => g y (i + 2))) := by rw [mul_add]; exact add_le_add (he _) (he _)
    _ ≤ _ := by rw [two_mul]; exact mul_le_mul_of_nonneg_left (add_le_add (hc _) (hc _)) hfac

end

end CriticalNS.Bogovskii

namespace CriticalNS.Fourier

open Chart Bogovskii Rotations

/-!
## Band Error

Local error for the actual band stress. The physical small scale S may be chosen independently,
retaining (S/d)^k at order k; setting S = min(d, R) yields a common bound for the three lowest orders.
-/

section

open scoped ENNReal

variable {χ : Torus → ℝ} {D d R S b ρ M : ℝ} {K K' : ℕ → ℝ} {G : Residual}

@[expose] def bandStressConstant (k : ℕ) := (bandStress_mass_cell k).choose
theorem bandStressConstant_pos (k : ℕ) : 0 < bandStressConstant k := (bandStress_mass_cell k).choose_spec.1
def scaledBandCost (z : ℝ) (k : ℕ) : ℝ := bandStressConstant k * z ^ k

private theorem localError_band_uniform (hd : 0 < d) (hD : 0 < D) (hR : 0 < R) (h₀ : R / D / 16 ≤ b)
    (hb : b < 1 / 2) (hbr : b ≤ R / D) (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R / D) K 4 χ) (hKn : ∀ k, 0 ≤ K k) (hM : 0 ≤ M)
    (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (js : List Axis) (hj : js.length ≤ 2) :
    physicalL1 D (Damped.physicalPartial D js (localError D (div_pos hR hD) χ (bandStress hd hD G))) ≤
      (localErrorMax K' bandStressConstant * (M * max 1 (Real.log (R / min d R))) * ρ) *
        min d 1 / R / (min d R) ^ js.length := by
  have hS := lt_min hd hR
  have hband := localError_physical hD hR h₀ hb hbr hS (min_le_right d R) hχ hc
    (smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)) js
    (fun ks hp hk => hK ks hp (by omega)) (B := scaledBandCost (min d R / d)) (t := ρ * min d 1) fun ks _ =>
      ((bandStress_mass_cell ks.length).choose_spec.2 hd hD hρ hf ht ks rfl).trans_eq
        (by rw [scaledBandCost, bandStressConstant, div_pow]; field_simp)
  have hz := (div_pos hS hd).le; have hz₁ := (div_le_one hd).mpr (min_le_left d R)
  have h := localErrorCost_uniform (B := scaledBandCost (min d R / d))
    (div_pos hS hR).le ((div_le_one hR).mpr (min_le_right d R))
    (Real.log_nonneg ((one_le_div hS).mpr (min_le_right d R))) hM hKn
    (fun k => mul_nonneg (bandStressConstant_pos k).le (pow_nonneg hz k)) hK'
    (fun k _ => mul_le_of_le_one_right (bandStressConstant_pos k).le (pow_le_one₀ hz hz₁)) hj
  have hρm : 0 ≤ ρ * min d 1 := mul_nonneg hρ (lt_min hd zero_lt_one).le
  refine hband.trans ?_; rw [mul_assoc _ ρ (min d 1)]; gcongr

/-!
## Band Patch

Compactly supported single-band patch. The unprojected divergence identity carries a minus sign; the mass and first-derivative bounds retain
min(d, 1) and min(d, 1)/d, with the two logarithmic losses coming from integration by parts on the input and the second divergence inverse.
-/

variable {χ : Torus → ℝ} {D d R b ρ M L T : ℝ} {K K' : ℕ → ℝ} {G : Residual}

@[expose] def bandPatch (hd : 0 < d) (hD : 0 < D) (hR : 0 < R) (χ : Torus → ℝ) (G : Residual) : TensorField :=
  compactPatch D (div_pos hR hD) χ (bandStress hd hD G) (localError D (div_pos hR hD) χ (bandStress hd hD G))

theorem smooth_bandPatch (hd : 0 < d) (hD : 0 < D) (hR : 0 < R) (h₀ : R / D / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞) :
    SmoothTensor (bandPatch hd hD hR χ G) :=
  compactPatch_smooth D _ h₀ hb hχ (smooth_bandStress hd hD hf)
    (localError_smooth D _ h₀ hb hχ hc (smooth_bandStress hd hD hf)) (localError_outside D _ h₀ hb hc _)

theorem bandPatch_symmetric (hd : 0 < d) (hD : 0 < D) (hR : 0 < R) (h₀ : R / D / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞)
    (x : Torus) (i j : Axis) : bandPatch hd hD hR χ G i j x = bandPatch hd hD hR χ G j i x :=
  compactPatch_symmetric D _ h₀ hb χ (bandStress_symmetric hd hD G)
    (localError_smooth D _ h₀ hb hχ hc (smooth_bandStress hd hD hf)) (localError_outside D _ h₀ hb hc _) x i j

theorem bandPatch_outside (hd : 0 < d) (hD : 0 < D) (hR : 0 < R) (h₀ : R / D / 16 ≤ b) (hb : b < 1 / 2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (G : Residual) (x : Torus) (hx : b < flatDist x 0) (i j : Axis) :
    bandPatch hd hD hR χ G i j x = 0 :=
  compactPatch_outside D _ h₀ hb hc _ (localError_outside D _ h₀ hb hc _) x hx i j

theorem bandPatch_div (hd : 0 < d) (hD : 0 < D) (hR : 0 < R) (h₀ : R / D / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hf : forceNorm G ≠ ∞) (he : EquivariantResidual G) :
    D⁻¹ • tensorDiv (bandPatch hd hD hR χ G) = -unitLocal (div_pos hR hD) χ (residualBand hd hD G) :=
  localBand_div hD hd _ h₀ hb hχ hc hg hf he

@[expose] def bandPatchCost (d R L M : ℝ) (K : ℕ → ℝ) : ℝ :=
  let T := Real.log (R / min d R)
  ((1 + L) * bandStressConstant 0 + 3 * bandStressConstant 1 / d) * min d 1 +
    compactConstant * (1 + T) * (localErrorMax K bandStressConstant * (M * max 1 T))

@[expose] def patchCost (L M T : ℝ) (K : ℕ → ℝ) : ℝ :=
  (1 + L) * bandStressConstant 0 + 3 * bandStressConstant 1 +
    compactConstant * (1 + T) * (localErrorMax K bandStressConstant * (M * max 1 T))

theorem bandPatch_bound (hd : 0 < d) (hD : 0 < D) (hR : 1 ≤ R) (h₀ : R / D / 16 ≤ b) (hb : b < 1 / 2)
    (hbr : b ≤ R / D) (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R / D) K 4 χ) (hKn : ∀ k, 0 ≤ K k) (hM : 0 ≤ M)
    (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hKn' : ∀ k, 0 ≤ K' k) :
    tensorW11 D (bandPatch hd hD (zero_lt_one.trans_le hR) χ G) ≤ bandPatchCost d R L M K' * ρ := by
  have h := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  have hu := localError_smooth D (div_pos (zero_lt_one.trans_le hR) hD) h₀ hb hχ hc h
  have hU := localError_band_uniform hd hD (zero_lt_one.trans_le hR) h₀ hb hbr hχ hc hρ hf ht hK hKn hM hK'
  have hm := localErrorMax_nonneg hKn' fun k => (bandStressConstant_pos k).le
  have hcut : tensorW11 D (cutoffTensor χ (bandStress hd hD G)) ≤
      ((1 + L) * bandStressConstant 0 + 3 * bandStressConstant 1 / d) * min d 1 * ρ := by
    have hl := (norm_nonneg _).trans (hL 0)
    have h0 := (bandStress_mass_cell 0).choose_spec.2 hd hD hρ hf ht [] rfl; rw [physicalTensorPartial_nil] at h0
    have h1 := (tensorGradientMass_le_sum h D).trans (sum_axes_le fun j => (bandStress_mass_cell 1).choose_spec.2 hd hD hρ hf ht [j] rfl)
    exact ((tensorW11_cutoff_le hχ h ha hL).trans (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
      (mul_le_mul_of_nonneg_left h1 zero_le_one))).trans_eq (by unfold bandStressConstant; ring)
  exact ((compactPatch_bound hD hR h₀ hb hbr hχ h hu (localError_outside D _ h₀ hb hc _) hd
    (by positivity) hU).trans (add_le_add_left hcut _)).trans_eq (by unfold bandPatchCost; ring)

theorem patchCost_nonneg (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) (hK : ∀ k, 0 ≤ K k) : 0 ≤ patchCost L M T K := by
  have := localErrorMax_nonneg hK fun k => (bandStressConstant_pos k).le
  have := bandStressConstant_pos 0; have := bandStressConstant_pos 1; have := compactConstant_pos
  unfold patchCost; positivity

theorem bandPatchCost_le (hd : 0 < d) (hR : 0 < R) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hT : Real.log (R / min d R) ≤ T) (hK : ∀ k, 0 ≤ K k) : bandPatchCost d R L M K ≤ patchCost L M T K := by
  have hl := Real.log_nonneg ((one_le_div (lt_min hd hR)).mpr (min_le_right d R))
  have hm := localErrorMax_nonneg hK fun k => (bandStressConstant_pos k).le
  have h0 := bandStressConstant_pos 0; have h1 := bandStressConstant_pos 1; have h2 := compactConstant_pos
  unfold bandPatchCost patchCost; dsimp only
  refine add_le_add ?_ ?_
  · rw [add_mul]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (min_le_right _ _))
      ((mul_le_mul_of_nonneg_left (min_le_left d 1) (by positivity : 0 ≤ 3 * bandStressConstant 1 / d)).trans_eq (div_mul_cancel₀ _ hd.ne'))
  · have := max_le_max (le_refl (1 : ℝ)) hT
    have : 0 ≤ 1 + T := by linarith
    gcongr

end

/-!
## Unit Curl Gap

Separated bound for the segment curl transpose, stated first for arbitrary directions and then specialized to coordinate partials.
-/

section

open Hill
open scoped ContDiff Topology

variable {r b δ : ℝ} {u : Slice} {x : Torus}

theorem dirs_axis_wrap (hu : SmoothSlice u) (js : List Axis) :
    dirs (js.map axis) (u ∘ wrap) = (partialsSlice js u) ∘ wrap := by
  induction js with
  | nil => rfl
  | cons i js ih => rw [List.map_cons, dirs_cons, ih, partialsSlice_cons]; exact funext fun y => fderiv_wrap_axis (smooth_partialsSlice hu js) y i

theorem product_axes (js : List Axis) : ((js.map axis).map norm).prod = 1 := by
  induction js with | nil => rfl | cons i _ ih => rw [List.map_cons, List.map_cons, List.prod_cons, axis_norm, ih, one_mul]

theorem compactVectorLift_mass (hb : b < 1 / 2) (hs : ∀ z, b < flatDist z 0 → u z = 0) :
    mass (compactVectorLift u) = ∫ z, ‖u z‖ ∂dx := by
  have he := integral_local_rep_tsupport (g := fun y => ‖compactVectorLift u y‖) hb
    ((tsupport_comp_subset norm_zero _).trans (compactVectorLift_support hs))
  rw [mass, ← he]; simp only [compactVectorLift_rep hb hs]

theorem dirs_unitCurlAdj_gap (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ z, b < flatDist z 0 → u z = 0) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hsep : ∀ z, flatDist z x < δ * (r / 16 + b) → u z = 0) (l : List Vec) (i : Axis) :
    ‖dirs l (unitCurlAdj hr u ∘ wrap) (rep x) i‖ ≤
      gapCost id δ (b / r) 0 l.length * (l.map norm).prod / r ^ (l.length + 2) * (2 * ∫ z, ‖u z‖ ∂dx) := by
  have h := curlAdj_lift_support hr h₀ hs
  have hwrap : ∀ {g : Vec → Vec}, tsupport g ⊆ closedBall 0 b → dirs l (period g ∘ wrap) = period (dirs l g) ∘ wrap := by
    intro g hg; induction l with
    | nil => rfl
    | cons v l ih =>
      rw [dirs_cons, ih, dirs_cons]; funext y
      have ht := (tsupport_dirs g l).trans hg
      rw [dir, show period (dirs l g) ∘ wrap = periodSum (dirs l g) from funext (period_wrap _),
        fderiv_periodSum hb ht, Function.comp_apply, period_eq_rep hb ((tsupport_dir _ _).trans ht)]; rfl
  have hgap_sub : tsupport (compactVectorLift u) ⊆ {y | δ * (r / 16 + b) ≤ ‖y - rep x‖} :=
    closure_minimal (fun y hy => le_of_not_gt fun he => by
      have hf := flatDist_wrap_le y (rep x); rw [wrap_rep, dist_eq_norm] at hf
      exact hy (by rw [compactVectorLift_apply, hsep _ (hf.trans_lt he), ite_self]))
      (isClosed_le continuous_const (by fun_prop))
  rw [unitCurlAdj_eq_period hr h₀ hb hs, hwrap h, Function.comp_apply, wrap_rep,
    period_eq_rep hb ((tsupport_dirs _ _).trans h), ← compactVectorLift_mass hb hs]
  exact norm_dirs_curlAdj_gap hr (by linarith) (compactVectorLift_smooth hb hu hs)
    (compactVectorLift_support hs) hδ h₁ (fun _ hy => hgap_sub hy) l i

theorem dirs_congr_ball {v : Slice} {a : ℝ} (h : ∀ z, flatDist z 0 ≤ a → u z = v z)
    (hx : flatDist x 0 < a) (l : List Vec) : dirs l (u ∘ wrap) (rep x) = dirs l (v ∘ wrap) (rep x) := by
  have he : (u ∘ wrap) =ᶠ[𝓝 (rep x)] (v ∘ wrap) :=
    (((continuous_flatDist 0).comp wrap_continuous).continuousAt.eventually
      (gt_mem_nhds (by rwa [wrap_rep] : flatDist (wrap (rep x)) 0 < a))).mono fun _ hy => h _ hy.le
  have hgerm : ∀ {f g : Vec → Vec}, f =ᶠ[𝓝 (rep x)] g → dirs l f =ᶠ[𝓝 (rep x)] dirs l g := by
    induction l with
    | nil => exact id
    | cons v l ih => exact fun hfg => (ih hfg).fderiv (𝕜 := ℝ) |>.mono fun _ hz => congrArg (fun T : Vec →L[ℝ] Vec => T v) hz
  exact (hgerm he).eq_of_nhds

end

/-!
## Unit Curl Jet

Segment curl transpose on the unit torus; compactly supported lifting and periodization preserve mass at every order.
-/

section

open scoped ContDiff

variable {b r : ℝ} {u : Slice}

private theorem dirs_compactVectorLift (hb : b < 1 / 2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (l : List Axis) :
    dirs (l.map Hill.axis) (compactVectorLift u) = compactVectorLift (partialsSlice l u) := by
  ext x i
  rw [← congrFun (dirs_coord (compactVectorLift_smooth hb hu hs) _ i) x]
  change dirs _ (compactLift (fun y => u y i)) x = compactLift (fun y => partialsSlice l u y i) x
  rw [← coordDerivs_eq_dirs, coordDerivs_compactLift hb (hu i) (component_outside hs i)]; simp only [partialsSlice_apply]

theorem unitCurlAdj_jet_mass (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (hbr : b ≤ r)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis) (N : ℕ → ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length → sliceMass ks u ≤ N ks.length) :
    sliceMass js (unitCurlAdj hr u) ≤ curlJetCost r curlMassFactor N js.length := by
  have hc := compactVectorLift_smooth hb hu hs; have hv := compactVectorLift_support hs; have ht := curlAdj_lift_support hr h₀ hs
  rw [sliceMass, unitCurlAdj_eq_period hr h₀ hb hs,
    partialsSlice_period_mass hb ht (contDiff_curlAdj (density_smooth hr) hc (density_tsupport hr).subset hv), coordDerivs_eq_dirs]
  refine (mass_curlAdj_on axes_norm_le hr hc (hv.trans (closedBall_subset_closedBall hbr)) (map_axes_mem js) N
    fun l hl he => ?_).trans_eq (by rw [List.length_map])
  obtain ⟨ks, rfl⟩ := list_axes_map l he; simp only [List.length_map] at hl ⊢
  rw [dirs_compactVectorLift hb hu hs, compactVectorLift_mass hb fun x hx => by
    ext i; rw [partialsSlice_apply, partials_outside (component_outside hs i) ks x hx, PiLp.zero_apply]]
  exact hN ks hl

theorem unitCurlAdj_jet_point (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (hbr : b ≤ r)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis) (N : ℕ → ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x, ‖partialsSlice ks u x‖ ≤ N ks.length) (x : Torus) :
    ‖partialsSlice js (unitCurlAdj hr u) x‖ ≤ curlJetCost r curlTopFactor N js.length := by
  have hc := compactVectorLift_smooth hb hu hs; have hv := compactVectorLift_support hs; have ht := curlAdj_lift_support hr h₀ hs
  rw [unitCurlAdj_eq_period hr h₀ hb hs,
    partialsSlice_period hb ht (contDiff_curlAdj (density_smooth hr) hc (density_tsupport hr).subset hv),
    period_eq_rep hb ((support_coordDerivs _ _).trans ht), coordDerivs_eq_dirs]
  refine (norm_curlAdj_on axes_norm_le hr hc (hv.trans (closedBall_subset_closedBall hbr)) (map_axes_mem js) N
    (fun l hl he y => ?_) (rep x)).trans_eq (by rw [List.length_map])
  obtain ⟨ks, rfl⟩ := list_axes_map l he; simp only [List.length_map] at hl ⊢
  rw [dirs_compactVectorLift hb hu hs, compactVectorLift_apply]
  split; · exact hN ks hl _
  · rw [norm_zero]; exact (norm_nonneg _).trans (hN ks hl 0)

end

end CriticalNS.Fourier

namespace CriticalNS.Radial

/-!
## Radial Gradient

Periodized radial cutoff. The gradient is read from the dual norm, and the Hessian introduces √3 only when combining rows.
-/

open Chart Bogovskii Hill
open scoped RealInnerProductSpace ContDiff

variable {r a b s D : ℝ} {f : Vec → ℝ}

theorem gradientX_period_dual (hr : r < 1 / 2) (hs : tsupport f ⊆ closedBall 0 r) (hf : ContDiff ℝ ∞ f) (x : Torus) :
    innerSL ℝ (gradientX (period f) x) = fderiv ℝ f (rep x) := by
  ext1 v
  have h := congrArg (fderiv ℝ f (rep x)) (axis_decomposition v)
  rw [map_sum] at h; rw [← h, innerSL_apply_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Real.inner_apply, map_smul, mul_comm]; change v j * partialX j (period f) x = v j * _; rw [partialX_local_period hr hs hf]

theorem norm_gradientX_period (hr : r < 1 / 2) (hs : tsupport f ⊆ closedBall 0 r) (hf : ContDiff ℝ ∞ f) (x : Torus) :
    ‖gradientX (period f) x‖ = ‖iteratedFDeriv ℝ 1 f (rep x)‖ := by
  rw [← innerSL_apply_norm ℝ, gradientX_period_dual hr hs hf, norm_iteratedFDeriv_one]

theorem cutoff_gradient (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) (hr : (a + b) / D < 1 / 2) (x : Torus) :
    ‖D⁻¹ • gradientX (cutoff D a b) x‖ ≤ cost 1 / b := by
  let s := min a b; have hs : 0 < s := lt_min ha hb
  rw [cutoff_period hD hb hr, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le]; rw [add_div] at hr
  rw [norm_gradientX_period hr (shell_support (div_pos hb hD)) (shell_smooth (div_pos ha hD) (div_pos hb hD))]
  refine (mul_le_mul_of_nonneg_left (shell_bound_scaled (div_pos hs hD)
    (div_le_div_of_nonneg_right (min_le_left a b) hD.le) (div_le_div_of_nonneg_right (min_le_right a b) hD.le)
    (rep x) (by decide : (1 : ℕ) ≠ 0)) (inv_pos.mpr hD).le).trans_eq ?_
  rw [pow_one]; change D⁻¹ * (s / D / (b / D) * (cost 1 / (s / D))) = _; field_simp

theorem cutoff_hessian (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a) (hr : (a + b) / D < 1 / 2) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (cutoff D a b)) x‖ ≤ Real.sqrt 3 * (cost 2 / b ^ 2) := by
  have ha := hb.trans_le hba; rw [cutoff_period hD hb hr]; rw [add_div] at hr
  refine norm_stress_le_rows_const (div_nonneg (cost_nonneg _) (by positivity)) fun j => ?_
  rw [PiLp.smul_apply, spatialGradient_apply, norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le]
  have hsh := shell_smooth (div_pos ha hD) (div_pos hb hD); have hsp := shell_support (a := a / D) (div_pos hb hD)
  have hpart : ‖partialSlice j (gradientX (period (shell (a / D) (b / D)))) x‖ ≤
      ‖iteratedFDeriv ℝ 2 (shell (a / D) (b / D)) (rep x)‖ := by
    rw [← gradientX_partialX (contDiff_local_period hr hsp hsh),
      show ∂[j] (period (shell (a / D) (b / D))) = partials [j] (period (shell (a / D) (b / D))) from rfl,
      partials_period hr hsp hsh [j], List.map_singleton, dirs_cons, dirs_nil,
      norm_gradientX_period hr ((tsupport_dir _ _).trans hsp) (contDiff_dir _ hsh)]
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, axis_norm,
      one_mul, List.length_singleton, dirs_cons, dirs_nil] using norm_iterated_dirs hsh [axis j] 1 (rep x)
  have h := hpart.trans (shell_bound_scaled (div_pos hb hD) (div_le_div_of_nonneg_right hba hD.le) le_rfl (rep x) (by decide : (2 : ℕ) ≠ 0))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_pos.mpr hD).le) (inv_pos.mpr hD).le).trans_eq (by field_simp)

end CriticalNS.Radial

namespace CriticalNS.Fourier

/-!
## Radial Dual

Dual constants after stripping the physical radius. Writing M for the interior ball function bound and N for the physical gradient bound,
these multiply the M/R and N costs respectively.
-/

open Rotations
open scoped ENNReal

variable {R D B G H M N : ℝ} {χ : Torus → ℝ} {φ : Slice}

def localGradientCost (W G : ℝ) := 1 + Real.sqrt 3 * (G * (W / 3))
def localValueCost (W G H : ℝ) := G + (W / 2 * H + Real.sqrt 3 * (G / 2))

private theorem width_scale (hD : 0 < D) (B R : ℝ) : D * (B * R / D + R / D / 16) = (B + 1 / 16) * R := by field_simp

private theorem scaled_radius (hD : 0 < D) (hR : 0 < R) (hB : 1 / 16 ≤ B) : R / D / 16 ≤ B * R / D := by
  rw [div_right_comm, div_eq_inv_mul R 16]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by simpa only [one_div] using hB : (16 : ℝ)⁻¹ ≤ B) hR.le) hD.le

theorem scaledTest_bound (hD : 0 < D) (hR : 0 < R) (hB : 1 / 16 ≤ B)
    (hc : ∀ x, B * R / D < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ 1)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G / R) (hM : ∀ z, flatDist z 0 ≤ B * R / D → ‖φ z‖ ≤ M) (x : Torus) :
    ‖unitTest (div_pos hR hD) χ φ x‖ ≤ localForceCost (B + 1 / 16) G * M :=
  (unitTest_physical hD (div_pos hR hD) (scaled_radius hD hR hB) hc hA hG hM x).trans_eq
    (by rw [width_scale hD]; unfold localForceCost; field_simp)

theorem scaledTest_gradient (hD : 0 < D) (hR : 0 < R) (hB : 1 / 16 ≤ B) (hb : B * R / D < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, B * R / D < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ 1)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G / R) (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H / R ^ 2)
    (hφ : SmoothSlice φ) (hM : ∀ z, flatDist z 0 ≤ B * R / D → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ B * R / D → ‖spatialGradient D φ z‖ ≤ N) (x : Torus) :
    ‖spatialGradient D (unitTest (div_pos hR hD) χ φ) x‖ ≤
      localGradientCost (B + 1 / 16) G * N + localValueCost (B + 1 / 16) G H * (M / R) :=
  (spatialGradient_unitTest hD (div_pos hR hD) (scaled_radius hD hR hB) hb hχ hc hφ hA hG hH hM hN x).trans_eq
    (by rw [width_scale hD]; unfold localGradientCost localValueCost; field_simp; ring)

theorem forceNorm_scaled (hD : 0 < D) (hR : 0 < R) (hB : 1 / 16 ≤ B) (hb : B * R / D < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, B * R / D < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ 1)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G / R) (F : Residual) :
    forceNorm (localizeResidual (div_pos hR hD) hb hχ hc F) ≤ ENNReal.ofReal (localForceCost (B + 1 / 16) G) * forceNorm F :=
  (forceNorm_localize hD (div_pos hR hD) (scaled_radius hD hR hB) hb hχ hc hA hG F).trans_eq
    (by rw [width_scale hD, show localForceCost ((B + 1 / 16) * R) (G / R) = localForceCost (B + 1 / 16) G by unfold localForceCost; field_simp])

theorem stressNorm_scaled (hD : 0 < D) (hR : 0 < R) (hB : 1 / 16 ≤ B) (hb : B * R / D < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, B * R / D < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ 1)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G / R) (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H / R ^ 2)
    (hact : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) {F : Residual} (hF : EquivariantResidual F) :
    stressNorm D (localizeResidual (div_pos hR hD) hb hχ hc F) ≤
      ENNReal.ofReal (localStressCost B (B + 1 / 16) G H) * stressNorm D F :=
  (stressNorm_localize hD (div_pos hR hD) (scaled_radius hD hR hB) hb hχ hc hA hG hH hact hF).trans_eq
    (by rw [width_scale hD, mul_div_cancel₀ _ hD.ne',
      show localStressCost (B * R) ((B + 1 / 16) * R) (G / R) (H / R ^ 2) = localStressCost B (B + 1 / 16) G H by
        unfold localStressCost; field_simp])

end CriticalNS.Fourier
