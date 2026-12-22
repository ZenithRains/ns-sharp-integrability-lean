module

public import CriticalNS.Correction.HarmonicDirection
public import CriticalNS.Correction.HarmonicProfile
public import CriticalNS.Correction.TorusMoments
public import CriticalNS.Vortex.ShellScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从局部调和性推出外球上的速度和物理梯度界。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier Radial
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {t D R ρ : ℝ} {x : Torus}

def gradL2 (K : Vec → ℝ) := √(∑ j, profileL2 (dir (axis j) K)^2)

theorem gradL2_nonneg (K : Vec → ℝ) : 0 ≤ gradL2 K := Real.sqrt_nonneg _

theorem harmonic_norm (hu : SmoothSlice u) (ht : 0 < t) (ht' : t < 1/2)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) :
    ‖u x‖ ≤ profileL2 weight * localScale t u := by
  rw [← harmonic_mean_slice hu ht h]
  exact norm_mean_le_sq ht ht' weight_smooth weight_tsupport.subset hu.continuous x

theorem harmonic_norm_direction (hu : SmoothSlice u) (ht : 0 < t) (ht' : t < 1/2)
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

theorem harmonic_gradient (hD : 0 < D) (hu : SmoothSlice u) (ht : 0 < t) (ht' : t < 1/2)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) :
    D * t * ‖spatialGradient D u x‖ ≤ gradL2 weight * localScale t u := by
  refine (gradient_of_coordinate hD ht (fun i => profileL2 (dir (axis i) weight) * localScale t u)
    (fun i => by
      have hi := harmonic_norm_direction hu ht ht' h (axis i)
      rwa [fderiv_wrap_axis hu,wrap_rep] at hi)).trans_eq ?_
  simp only [mul_pow,← Finset.sum_mul,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq
    (localScale_nonneg _ _),gradL2]

theorem localScale_physical (hD : 0 < D) (hρ : 0 < ρ) (u : Slice) :
    localScale (ρ/D) u = √(D^3 * ∫ z, ‖u z‖^2 ∂dx) / √(ρ^3) := by
  rw [localScale,div_pow,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
  field_simp

theorem harmonic_scaled (hD : 0 < D) (hR : 0 < R) (hρ : 0 < ρ) (hρ' : ρ/D < 1/2)
    (hu : SmoothSlice u) (h : ∀ z, flatDist z x < ρ/D → laplacianSlice u z = 0) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤
      (profileL2 weight + (R/ρ)*gradL2 weight) * (√(D^3 * ∫ z, ‖u z‖^2 ∂dx) / √(ρ^3)) := by
  rw [← localScale_physical hD hρ,add_mul,mul_assoc (R/ρ)]
  refine add_le_add (harmonic_norm hu (div_pos hρ hD) hρ' h) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (harmonic_gradient hD hu (div_pos hρ hD) hρ' h) (by positivity : 0 ≤ R/ρ))
  apply le_of_eq
  field_simp

theorem harmonic_of_separation (hD : 0 < D) (hu : SmoothSlice u)
    (hd : divergenceX u = 0) {b : ℝ} (hs : ∀ z, b < flatDist z 0 → curlX u z = 0)
    (hx : D*b + ρ ≤ D * flatDist x 0) :
    ∀ z, flatDist z x < ρ/D → laplacianSlice u z = 0 := by
  intro z hz
  apply laplacianSlice_outside hu hd hs
  rw [flatDist_comm,lt_div_iff₀' hD] at hz
  apply (mul_lt_mul_iff_right₀ hD).mp
  linarith [mul_le_mul_of_nonneg_left (flatDist_triangle x z 0) hD.le]

theorem vouter (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hu : SmoothSlice u)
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

def outerConstant (n : ℕ) :=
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
