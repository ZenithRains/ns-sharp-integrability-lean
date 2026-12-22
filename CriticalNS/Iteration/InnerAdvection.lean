module

public import CriticalNS.Correction.BogovskiiJets
public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Correction.HarmonicAnnuli
public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Transport.DampedJets
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Advection Commutators, Unit Test Decay, and Inner Component Separation

Monograph chapter `CriticalNS.Iteration.InnerAdvection` consolidating 15 topological layer sections.
-/

public section
noncomputable section

open Set MeasureTheory Metric CriticalNS.Fourier Filter CriticalNS.HarmonicMean
open scoped Real RealInnerProductSpace Topology NNReal

namespace CriticalNS.Fourier

/-!
## Advection Commutator

Cancellation in the mixed-stress localization from Section 5; the test field need only be constant on the closed inner ball.
-/

open Chart Radial Damped Rotations
open scoped ENNReal

variable {D R i j b : ℝ} {F : TensorField} {χ : Torus → ℝ} {v z w : Slice}

theorem outerTensor_push (g : Gamma) (v z : Slice) :
    pushTensor g (outerTensor v z) = outerTensor (push g v) (push g z) := by
  ext i j x
  rw [pushTensor_apply]
  simp only [outerTensor, push, rotate_apply]
  ring

theorem equivariant_advectiveStress (hv : Equivariant v) (hz : Equivariant z) :
    EquivariantTensor (advectiveStress v z) := fun g => by
  rw [advectiveStress, map_add, outerTensor_push, outerTensor_push,
    (equivariant_iff_push _).mp hv g, (equivariant_iff_push _).mp hz g]

theorem smooth_compl_cutoff (hχ : SmoothScalar χ) : SmoothScalar (1-χ) :=
  (contDiff_const (c := (1:ℝ))).sub hχ

variable [CriticalNS.Scale.Exponents]

@[expose] def activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) : Residual →ₗ[ℝ] Residual :=
  layerLocalize n hR hD (i:=13) (j:=17) (by norm_num) (by norm_num) (by norm_num)

@[expose] def outerCut (n : ℕ) (D R : ℝ) : Torus → ℝ := 1 - layerCut n D R 3 7

theorem smooth_outerCut (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) : SmoothScalar (outerCut n D R) :=
  smooth_compl_cutoff (layerCut_smooth n hR hD (by norm_num) (by norm_num) (by norm_num))

theorem outerCut_act (n : ℕ) (D R : ℝ) (g : Gamma) (x : Torus) :
    outerCut n D R (act g x) = outerCut n D R x := by
  simp only [outerCut, layerCut, Pi.sub_apply, Pi.one_apply, cutoff_act]

@[expose] def advectionCommutator (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) : Residual :=
  stressResidual D (smooth_advectiveStress hv hw) -
    activeLayer n hR hD (stressResidual D (smooth_advectiveStress hv hz))

theorem advectionCommutator_split (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) :
    let H := stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))
    advectionCommutator n hR hD hv hz hw =
      stressResidual D (smooth_advectiveStress hv (hw.sub hz)) + (H - activeLayer n hR hD H) := by
  have hd : 0 < D := by linarith
  have hχ := layerCut_smooth n hR hD (i := 3) (j := 7) (by norm_num) (by norm_num) (by norm_num)
  have hF := smooth_advectiveStress hv hz
  have hcut := cutoffTensor_outside (layerCut_outside n hR hd (by norm_num : (3 : ℝ) < 7))
    (advectiveStress v z)
  have hfix : activeLayer n hR hD (stressResidual D (smooth_cutoffTensor hχ hF)) =
      stressResidual D (smooth_cutoffTensor hχ hF) := by
    ext φ
    refine layerLocalize_apply_of_agree n hR hD (by norm_num) (by norm_num) (by norm_num)
      (div_le_div_of_nonneg_right ((layer_strict n hR).monotone (by norm_num : (7 : ℝ) ≤ 13)) hd.le)
      (fun φ₁ φ₂ h => ?_) φ
    rw [stressResidual_apply, stressResidual_apply]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rcases le_or_gt (flatDist x 0) (layer n R 7 / D) with hx | hx
    · rw [h x hx]
    · have ht : tensorDiv (cutoffTensor (layerCut n D R 3 7) (advectiveStress v z)) x = 0 := by
        ext i; rw [tensorDiv_apply]
        exact Finset.sum_eq_zero fun j _ => partialX_outside (fun y hy => hcut y hy i j) hx j
      rw [ht, smul_zero, inner_zero_right, inner_zero_right]
  have hsub : advectiveStress v (w - z) = advectiveStress v w - advectiveStress v z := by
    ext i j x; simp only [advectiveStress, outerTensor, Pi.add_apply, Pi.sub_apply, PiLp.sub_apply]; ring
  have hcompl : cutoffTensor (outerCut n D R) (advectiveStress v z) =
      advectiveStress v z - cutoffTensor (layerCut n D R 3 7) (advectiveStress v z) := by
    ext i j x; simp only [cutoffTensor, outerCut, Pi.sub_apply, Pi.one_apply]; ring
  have hW : stressResidual D (smooth_advectiveStress hv (hw.sub hz)) =
      stressResidual D (smooth_advectiveStress hv hw) - stressResidual D hF := by
    rw [← stressResidual_sub]; ext φ; simp [stressResidual_apply, hsub]
  have hH : stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD) hF) =
      stressResidual D hF - stressResidual D (smooth_cutoffTensor hχ hF) := by
    rw [← stressResidual_sub]; ext φ; simp [stressResidual_apply, hcompl]
  dsimp only
  rw [advectionCommutator, hW, hH, map_sub, hfix]
  abel

end CriticalNS.Fourier

namespace CriticalNS.Bogovskii

/-!
## Bogovskii Decay

For test fields decaying along the segment, the displacement length is replaced by the decay scale while keeping the arctan endpoint.
-/

open scoped ContDiff

variable {t b r M : ℝ} {u y x : Vec} {φ : Vec → Vec}

def angleSpan (t W Y : ℝ) := Real.arctan ((W-Y)/t) - Real.arctan (-Y/t)

private theorem norm_curlLift_decay (hr : 0 < r) (hb : r/16 ≤ b) (ht : 0 < t)
    (hM : 0 ≤ M) (hy : ‖y‖ ≤ b)
    (hφ : ∀ z, ‖z‖ ≤ b → (1+(‖z-x‖/t)^2)*‖φ z‖ ≤ M) :
    ‖curlLift (density hr) φ y‖ ≤ π * t * M := by
  rw [curlLift_restrict (density_tsupport hr).subset]
  refine norm_density_average hr fun u hu => ?_
  have hu' : ‖u‖ ≤ b := hu.trans hb
  have hint : (∫ s in (0:ℝ)..1, (1 + ((‖y - u‖ * s - ‖x - u‖) / t) ^ 2)⁻¹ * M * ‖y - u‖) =
      angleSpan t ‖y - u‖ ‖x - u‖ * t * M := by
    have h := intervalIntegral.smul_integral_comp_mul_sub (a := 0) (b := 1)
      (fun q : ℝ => (1 + q ^ 2)⁻¹) (‖y - u‖ / t) (‖x - u‖ / t)
    rw [smul_eq_mul, mul_zero, zero_sub, mul_one, ← sub_div, ← neg_div,
      integral_inv_one_add_sq] at h
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, angleSpan, ← h]
    simp_rw [show ∀ s : ℝ, ‖y - u‖ / t * s - ‖x - u‖ / t = (‖y - u‖ * s - ‖x - u‖) / t from
      fun s => by ring]
    field_simp
  have hcont : Continuous (fun s : ℝ => (1 + ((‖y - u‖ * s - ‖x - u‖) / t) ^ 2)⁻¹ * M * ‖y - u‖) := by
    fun_prop (disch := intros; positivity)
  have hray (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖ray φ y u s‖ ≤ (1 + ((‖y - u‖ * s - ‖x - u‖) / t) ^ 2)⁻¹ * M * ‖y - u‖ := by
    have hdist : |‖y - u‖ * s - ‖x - u‖| ≤ ‖(1 - s) • u + s • y - x‖ := by
      have h := abs_norm_sub_norm_le (s • (y - u)) (x - u)
      rwa [norm_smul, Real.norm_of_nonneg hs.1, mul_comm,
        show s • (y - u) - (x - u) = (1 - s) • u + s • y - x by module] at h
    have hsq : ((‖y - u‖ * s - ‖x - u‖) / t) ^ 2 ≤ (‖(1 - s) • u + s • y - x‖ / t) ^ 2 := by
      rw [div_pow, div_pow, ← sq_abs (‖y - u‖ * s - ‖x - u‖)]
      gcongr
    rw [ray, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖crossVec (φ ((1 - s) • u + s • y)) (y - u)‖
        ≤ ‖crossVec (φ ((1 - s) • u + s • y)) (y - u)‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
      _ ≤ ‖φ ((1 - s) • u + s • y)‖ * ‖y - u‖ := norm_crossVec_le _ _
      _ ≤ (1 + ((‖y - u‖ * s - ‖x - u‖) / t) ^ 2)⁻¹ * M * ‖y - u‖ := by
          gcongr
          rw [le_inv_mul_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)).trans
            (hφ _ (ray_inside hy hu' hs))
  have hang : angleSpan t ‖y - u‖ ‖x - u‖ ≤ π := by
    unfold angleSpan
    linarith [Real.arctan_lt_pi_div_two ((‖y - u‖ - ‖x - u‖) / t),
      Real.neg_pi_div_two_lt_arctan (-‖x - u‖ / t)]
  calc ‖rayIntegral φ y u‖
      ≤ ∫ s in (0:ℝ)..1, (1 + ((‖y - u‖ * s - ‖x - u‖) / t) ^ 2)⁻¹ * M * ‖y - u‖ :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (ae_of_all _ fun s hs => hray s (Ioc_subset_Icc_self hs)) (hcont.intervalIntegrable _ _)
    _ = angleSpan t ‖y - u‖ ‖x - u‖ * t * M := hint
    _ ≤ π * t * M := by gcongr

end CriticalNS.Bogovskii

namespace CriticalNS.Fourier

/-!
## Inner Input

Pre-projection localization difference across layers 13 through 17. Separation is used only at the inputs of the line-segment operator.
-/

open Chart Bogovskii Radial

variable {D R r b : ℝ} {u z : Slice}

variable [CriticalNS.Scale.Exponents]

def innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) : Slice :=
  unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z - z

private theorem innerInput_smooth (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    SmoothSlice (innerInput n hR hD z) := by
  have hd : 0 < D := by linarith
  exact (unitLocal_smooth (div_pos hR hd) (layer_bounds n hR hd (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)).1
    (layer_small n hR hD (by norm_num) (by norm_num))
    (layerCut_smooth n hR hD (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17) (by norm_num))
    (layerCut_outside n hR hd (by norm_num)) hz).sub hz

end CriticalNS.Fourier

namespace CriticalNS.Scale

/-!
## Local Gain

Retain the bandwise mass, band-free bound, and powers of the realized radius lower bound for the linear commutator.
Only the coefficients are handled here; verifying the commutator estimate for the field itself is a separate analytic proposition.
-/

open Damped
variable {b R d p c : ℝ}

private theorem linearStress_uniform (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ (√b)⁻¹ * R^(-(1/4:ℝ)) := by
  refine (pow_le_pow_iff_left₀ (linearStress_pos hb hr hd).le (by positivity)
    (by decide : 4 ≠ 0)).mp ((linearStress_fourth hb hr hd).trans_eq ?_)
  rw [mul_pow, inv_pow, show √b ^ 4 = b ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hb.le],
    ← Real.rpow_mul_natCast hr.le, show -(1 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp

end CriticalNS.Scale

namespace CriticalNS.Fourier

/-!
## Local Velocity

Torus proof of the relation vlocalone. For any splitting scale r, short waves use only the Laplacian mass,
while long waves use the vorticity support radius R. Setting r = R confines the band count solely to the zeroth-order velocity mass.
-/

open Chart Damped

variable {L R r B : ℝ} {v : Slice}

private theorem physicalL1_split (hL : 0 < L) (hv : SmoothSlice v) (r : ℝ) (js : List Axis) :
    physicalL1 L (physicalPartial L js v) ≤
      physicalL1 L (physicalPartial L js (fineVelocity L r v)) +
      physicalL1 L (physicalPartial L js (coarseVelocity L r v)) := by
  have hc := smooth_coarse hL r v
  have hi := physicalPartial_integrable hv L js
  have hj := physicalPartial_integrable hc L js
  rw [fineVelocity, physicalPartial_sub hv hc, physicalL1, physicalL1, physicalL1, ← mul_add,
    ← integral_add (hi.sub hj).norm hj.norm]
  exact mul_le_mul_of_nonneg_left
    (integral_mono hi.norm ((hi.sub hj).norm.add hj.norm) fun _ => norm_le_norm_sub_add _ _) (by positivity)

@[expose] def localVelocityCost (L R : ℝ) : ℝ :=
  4/3 * kernelMoment (greenProfile bandProfile) 0 + greenTaylorCost [] *
    (1 + Real.log (L/R) / Real.log 2)

@[expose] def localDerivativeCost (j : Axis) : ℝ :=
  2 * (kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 + greenTaylorCost [j])

@[expose] def velocityGradientCost : ℝ := ∑ j, localDerivativeCost j

theorem localVelocityCost_nonneg (hR : 0 < R) (hRL : R ≤ L) : 0 ≤ localVelocityCost L R := by
  have := Real.log_nonneg ((one_le_div hR).mpr hRL)
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have := greenTaylorCost_nonneg []
  have := kernelMoment_nonneg (greenProfile bandProfile) 0
  unfold localVelocityCost; positivity

theorem velocityGradientCost_nonneg : 0 ≤ velocityGradientCost :=
  Finset.sum_nonneg fun j _ => by
    have := kernelMoment_nonneg (derivsProfile [j] (greenProfile bandProfile)) 0
    have := greenTaylorCost_nonneg [j]
    unfold localDerivativeCost; positivity

theorem physicalL1_laplace (hL : 0 < L) (v : Slice) :
    physicalL1 L (physicalLaplace L v) = L * ∫ x, ‖laplacianSlice v x‖ ∂dx := by
  rw [physicalLaplace, physicalL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hL 2))]
  field_simp

theorem vlocalone (hL : 0 < L) (hR : 0 < R) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : physicalL1 L (physicalLaplace L v) ≤ Real.sqrt B) :
    physicalL1 L v ≤ localVelocityCost L R * Real.sqrt B * R^2 ∧
      (∫ x, ‖spatialGradient L v x‖ ∂boxVolume L⁻¹) ≤ velocityGradientCost * Real.sqrt B * R := by
  rw [physicalL1_laplace hL] at hΔ
  have hRL : R ≤ L := (div_le_one hL).mp (by linarith)
  constructor
  · have hsp := physicalL1_split hL hv R []
    have hco := coarse_velocity_moment hL hb hv hd hs hΔ R []
    simp only [physicalPartial_nil, List.length_nil, pow_zero, inv_one,
      Finset.sum_const, nsmul_eq_mul, mul_one] at hsp hco
    have hc := greenTaylorCost_nonneg []
    calc physicalL1 L v
        ≤ 4 / 3 * kernelMoment (greenProfile bandProfile) 0 * √B * R ^ 2 +
            greenTaylorCost [] * √B * R ^ 2 * (retained L R).card :=
          hsp.trans (add_le_add (fine_L1 hL hR hv hz hΔ) hco)
      _ ≤ 4 / 3 * kernelMoment (greenProfile bandProfile) 0 * √B * R ^ 2 +
            greenTaylorCost [] * √B * R ^ 2 * (1 + Real.log (L / R) / Real.log 2) := by
          gcongr; exact retained_card_log hR hRL
      _ = localVelocityCost L R * √B * R ^ 2 := by unfold localVelocityCost; ring
  · refine (Damped.integral_gradient_le L hL hv).trans ?_
    rw [directionalMass, velocityGradientCost, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hco := coarse_velocity_moment hL hb hv hd hs hΔ R [j]
    simp only [List.length_singleton, pow_one] at hco
    have hc := greenTaylorCost_nonneg [j]
    have hj : physicalL1 L (physicalPartial L [j] v) ≤ localDerivativeCost j * √B * R :=
      calc physicalL1 L (physicalPartial L [j] v)
          ≤ 2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 * √B * R +
              greenTaylorCost [j] * √B * R ^ 2 * ∑ k ∈ retained L R, (wavelength L k)⁻¹ :=
            (physicalL1_split hL hv R [j]).trans (add_le_add (fine_gradient_L1 hL hR hv hz hΔ j) hco)
        _ ≤ 2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 * √B * R +
              greenTaylorCost [j] * √B * R ^ 2 * (2 * R⁻¹) := by
            gcongr; exact sum_retained_inv hL hR
        _ = localDerivativeCost j * √B * R := by unfold localDerivativeCost; field_simp
    simpa only [physicalPartial, List.length_singleton, pow_one, partialsSlice_cons,
      partialsSlice_nil, physicalDiff] using hj

end CriticalNS.Fourier

namespace CriticalNS.HarmonicMean

open Hill Bogovskii Chart

/-!
## Mean Control

Four smooth averages suffice to close the physical-scale estimates for local velocity and its gradient.
-/

section

open scoped ContDiff

variable {u : Slice} {t D A M R ρ : ℝ} {x : Torus} {C : (Vec → ℝ) → ℝ}

@[expose] def meanColumn (C : (Vec → ℝ) → ℝ) : Vec :=
  WithLp.toLp 2 (fun j => C (dir (axis j) weight))

private theorem gradient_of_means (hD : 0 < D) (ht : 0 < t) (hu : SmoothSlice u)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M)
    (hc : ∀ j, ‖mean (dir (axis j) weight) t u x‖ ≤ C (dir (axis j) weight) * A) :
    D * t * ‖spatialGradient D u x‖ ≤ ‖meanColumn C‖ * A + ‖remainderColumn‖ * (t^2 * M) := by
  let U := A • meanColumn C + (t ^ 2 * M) • remainderColumn
  have hU (j : Axis) : t * ‖partialSlice j u x‖ ≤ U j := by
    have hj := norm_direction_le_mean hu ht h (axis j)
    rw [fderiv_wrap_axis hu, wrap_rep] at hj
    refine (hj.trans (add_le_add (hc j) le_rfl)).trans_eq ?_
    simp only [U, meanColumn, remainderColumn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have he : √(∑ i, (U i) ^ 2) = ‖U‖ := by
    rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  refine ((gradient_of_coordinate hD ht (fun j => U j) hU).trans
    (he.le.trans (norm_add_le _ _))).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hA, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 2 * M)]
  ring

/-!
## Unit Test Decay

When the cutoff acts on the projected test kernel, the cost involves only the test radius times the cutoff gradient.
-/

variable {u : Slice} {K : Vec → ℝ} {χ : Torus → ℝ} {t r b G : ℝ} {x : Torus}

@[expose] def rayCost (G : ℝ) (K : Vec → ℝ) := projectedCost K + π * G * decayCost K

private theorem rayCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (hG : 0 ≤ G) : 0 ≤ rayCost G K := by
  have := projectedCost_nonneg hK hs; have := decayCost_nonneg hK hs; unfold rayCost; positivity

private theorem norm_mean_leray_unitLocal_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hx : b + flatDist x 0 < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ y, b < flatDist y 0 → χ y = 0)
    (hm : ∀ y, χ y ∈ Icc (0:ℝ) 1) (hG : 0 ≤ G) (hg : ∀ y, t * ‖gradientX χ y‖ ≤ G)
    (hu : SmoothSlice u) :
    ‖mean K t (leray (unitLocal hr χ u - u)) x‖ ≤
      rayCost G K * ((∫ y, ‖u y‖ ∂dx) / t^3) := by
  have hv := (unitLocal_smooth hr h₀ hb hχ hc hu).sub hu
  have ht3 : 0 < t ^ 3 := by positivity
  let v := t ^ 3 • mean K t (leray (unitLocal hr χ u - u)) x
  have hsub (y : Torus) :
      ‖unitTest hr χ (leray (bump K t x v)) y - leray (bump K t x v) y‖ ≤ rayCost G K * ‖v‖ := by
    let φ := leray (bump K t x v)
    have hd := decayCost_nonneg hK hs
    have hφ : ‖φ y‖ ≤ projectedCost K * ‖v‖ := norm_leray_bump ht ht' hK hs x v y
    rw [rayCost, add_mul]
    rcases le_or_gt (flatDist y 0) b with hy | hy
    · have he : unitTest hr χ φ y - φ y =
          (χ y - 1) • φ y + crossVec (gradientX χ y) (curlLift (density hr) (φ ∘ wrap) (rep y)) := by
        rw [unitTest, sub_smul, one_smul, add_sub_right_comm]
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (abs_le.mpr ⟨by linarith [(hm y).1], by linarith [(hm y).2]⟩)).trans hφ
      · have hlift : ‖curlLift (density hr) (φ ∘ wrap) (rep y)‖ ≤ π * t * (decayCost K * ‖v‖) := by
          refine norm_curlLift_decay (x := rep x) hr h₀ ht (by positivity) (by rwa [rep_norm]) fun z hz => ?_
          have hzx := (norm_sub_le z (rep x)).trans_lt ((add_le_add hz (rep_norm x).le).trans_lt hx)
          have hEq : flatDist (wrap z) x = ‖z - rep x‖ := by
            rw [← rep_dist, ← rep_wrap (cube_of_norm_lt hzx), wrap_sub, wrap_rep]
          rw [Function.comp_apply, ← hEq]
          exact norm_leray_bump_decay ht ht' hK hs (by linarith) v
        calc ‖crossVec (gradientX χ y) (curlLift (density hr) (φ ∘ wrap) (rep y))‖
            ≤ ‖gradientX χ y‖ * ‖curlLift (density hr) (φ ∘ wrap) (rep y)‖ := norm_crossVec_le _ _
          _ ≤ ‖gradientX χ y‖ * (π * t * (decayCost K * ‖v‖)) := by gcongr
          _ = π * (t * ‖gradientX χ y‖) * decayCost K * ‖v‖ := by ring
          _ ≤ π * G * decayCost K * ‖v‖ := by gcongr; exact hg y
    · rw [unitTest_outside hr hc _ y hy, zero_sub, norm_neg]
      exact hφ.trans (le_add_of_nonneg_right (by positivity))
  have hmain : ‖v‖ ≤ rayCost G K * ∫ y, ‖u y‖ ∂dx := by
    rcases (norm_nonneg v).eq_or_lt with he | hpos
    · rw [← he]; exact mul_nonneg (rayCost_nonneg hK hs hG) (integral_nonneg fun _ => norm_nonneg _)
    refine (mul_le_mul_iff_right₀ hpos).mp ?_
    have hφs := smooth_leray (bump_smooth ht ht' hK hs x v)
    have he : ⟪v, v⟫ = ∫ y, ⟪u y, unitTest hr χ (leray (bump K t x v)) y -
        leray (bump K t x v) y⟫ ∂dx := by
      refine (mean_leray_pairing ht ht' hK hs hv x v).trans ?_
      simp only [Pi.sub_apply, inner_sub_right, inner_sub_left, real_inner_comm _ (leray _ _)]
      rw [integral_sub (integrable_inner_slice (unitLocal_smooth hr h₀ hb hχ hc hu) hφs)
            (integrable_inner_slice hu hφs),
          integral_sub (integrable_inner_slice hu (unitTest_smooth hr hb hχ hc hφs))
            (integrable_inner_slice hu hφs),
          integral_unitLocal hr h₀ hb hχ hc hu hφs]
    rw [real_inner_self_eq_norm_sq] at he
    rw [← sq, ← Real.norm_of_nonneg (sq_nonneg ‖v‖), he, ← mul_assoc, mul_comm ‖v‖, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hu.integrable.norm.const_mul _) (ae_of_all _ fun y => ?_)
    calc ‖⟪u y, unitTest hr χ (leray (bump K t x v)) y - leray (bump K t x v) y⟫‖
        ≤ ‖u y‖ * ‖unitTest hr χ (leray (bump K t x v)) y - leray (bump K t x v) y‖ := norm_inner_le_norm _ _
      _ ≤ ‖u y‖ * (rayCost G K * ‖v‖) := by gcongr; exact hsub y
      _ = rayCost G K * ‖v‖ * ‖u y‖ := mul_comm _ _
  rw [← mul_div_assoc, le_div_iff₀ ht3, mul_comm]
  simpa only [v, norm_smul, Real.norm_of_nonneg ht3.le] using hmain

end

end CriticalNS.HarmonicMean

namespace CriticalNS.Fourier

/-!
## Inner Separation

Inner second-derivative bound for velocity localization. The intermediate layer a remains optional, and an arbitrary-direction version is also given beyond the first two orders.
-/

open Hill Bogovskii Chart Radial
open scoped ContDiff

variable [CriticalNS.Scale.Exponents] {D R a : ℝ} {z : Slice} {x : Torus}

def innerGap (n : ℕ) (a : ℝ) := (13-a)*zeta n / (1/16 + layerRatio n 17)

def innerJetCost (n : ℕ) (a : ℝ) (k : ℕ) :=
  2 * gapCost id (innerGap n a) (layerRatio n 17) 0 k * layerCutCost n 13 17 1

private theorem innerRatio_pos (n : ℕ) : 0 < layerRatio n 17 :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (layerRatio_mem n (by norm_num) (by norm_num)).1

private theorem innerGap_mem (n : ℕ) (ha : 0 ≤ a) (ha' : a < 13) : innerGap n a ∈ Ioc (0:ℝ) 1 := by
  have hq := innerRatio_pos n
  have hζ := zeta_pos n
  have h := (layer_width n zero_lt_one ha ha' (by norm_num)).2.trans
    ((layer_strict n zero_lt_one).monotone (a := a) (b := 17) (by linarith))
  change (13 - a) * zeta n * 1 ≤ layerRatio n 17 * 1 at h
  rw [mul_one, mul_one] at h
  unfold innerGap
  exact ⟨div_pos (mul_pos (by linarith) hζ) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem innerInput_laplacian_bound (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a) :
    ‖laplacianSlice (leray (innerInput n hR hD z)) x‖ ≤
      D^2 * (4*√3 * innerJetCost n a 2 / R^5 * physicalL1 D z) := by
  have hd : 0 < D := by linarith
  have hr := div_pos hR hd
  have h₀ := (layer_bounds n hR hd (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hD (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)
  have hχ := layerCut_smooth n hR hD (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17) (by norm_num)
  obtain ⟨hδ, h₁⟩ := innerGap_mem n ha ha'
  have hq := innerRatio_pos n
  have hgap : ∀ y, flatDist y x < innerGap n a * (R / D / 16 + layer n R 17 / D) →
      cutoffCross (layerCut n D R 13 17) z y = 0 := by
    intro y hy
    have heq : innerGap n a * (R / D / 16 + layer n R 17 / D) = (13 - a) * zeta n * R / D := by
      have : R / D / 16 + layer n R 17 / D = (1 / 16 + layerRatio n 17) * (R / D) := by
        unfold layer layerRatio; ring
      rw [this, innerGap, ← mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_div_assoc]
    rw [heq, lt_div_iff₀' hd] at hy
    have hy13 : D * flatDist y 0 ≤ layer n R 13 :=
      le_of_not_gt fun h => hy.not_ge (layer_distance n hd h.le hx)
    have h13 : 0 < layer n R 13 := (half_pos hR).trans_le (layer_range n hR (by norm_num) (by norm_num)).1
    have hg := (cutoff_closed_inside (div_pos h13 hd) hχ
      (fun u hu => layerCut_inside n hR hd (by norm_num) u hu.le) y ((le_div_iff₀' hd).mpr hy13)).2
    rw [cutoffCross, hg]; ext j
    change crossProduct (z y).ofLp (0 : Vec).ofLp j = _
    simp [cross_apply_cyclic]
  have hmass : (∫ y, ‖cutoffCross (layerCut n D R 13 17) z y‖ ∂dx) ≤
      layerCutCost n 13 17 1 / (R / D) * ∫ y, ‖z y‖ ∂dx := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hz.integrable.norm.const_mul _)
      (ae_of_all _ fun y => ?_)
    have hg := layerCut_gradient n hR hD (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17)
      (by norm_num) y
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_le_iff₀ hd] at hg
    exact (norm_crossVec_le _ _).trans ((mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans_eq (by field_simp))
  have hpart (i j k : Axis) :
      |∂[i] (fun y => ∂[j] (fun y => (innerInput n hR hD z y) k) y) x| ≤
        innerJetCost n a 2 / (R / D) ^ 5 * ∫ y, ‖z y‖ ∂dx := by
    have he := dirs_congr_ball (u := innerInput n hR hD z) (a := layer n R 13 / D)
      (v := unitCurlAdj hr (cutoffCross (layerCut n D R 13 17) z))
      (fun y hy => by
        rw [innerInput, Pi.sub_apply, unitLocal,
          layerCut_one n hR (by norm_num : (13 : ℝ) < 17) ((le_div_iff₀' hd).mp hy),
          one_smul, add_sub_cancel_left])
      ((lt_div_iff₀' hd).mpr (hx.trans_lt (layer_strict n hR ha'))) ([i, j].map axis)
    have h := dirs_unitCurlAdj_gap hr h₀ hb (cutoffCross_smooth hχ hz)
      (cutoffCross_outside (layerCut_outside n hR hd (by norm_num)) z) hδ h₁ hgap ([i, j].map axis) k
    rw [← he, dirs_axis_wrap (innerInput_smooth n hR hD hz) [i, j], Function.comp_apply, wrap_rep,
      List.length_map, product_axes, mul_one,
      show (layer n R 17 / D) / (R / D) = layerRatio n 17 by unfold layer layerRatio; field_simp] at h
    simp only [List.length_cons, List.length_nil, zero_add, partialsSlice_cons, partialsSlice_nil,
      partialSlice_apply, Real.norm_eq_abs] at h
    have hnn := gapCost_nonneg hq.le hδ h₁ id 0 2
    calc |∂[i] (fun y => ∂[j] (fun y => (innerInput n hR hD z y) k) y) x|
        ≤ gapCost id (innerGap n a) (layerRatio n 17) 0 2 / (R / D) ^ (2 + 2) *
            (2 * ∫ y, ‖cutoffCross (layerCut n D R 13 17) z y‖ ∂dx) := h
      _ ≤ gapCost id (innerGap n a) (layerRatio n 17) 0 2 / (R / D) ^ (2 + 2) *
            (2 * (layerCutCost n 13 17 1 / (R / D) * ∫ y, ‖z y‖ ∂dx)) := by gcongr
      _ = innerJetCost n a 2 / (R / D) ^ 5 * ∫ y, ‖z y‖ ∂dx := by
          rw [innerJetCost]; norm_num; field_simp
  refine (norm_laplacian_leray (innerInput_smooth n hR hD hz) hpart).trans_eq ?_
  rw [physicalL1, div_pow]; field_simp

end CriticalNS.Fourier

namespace CriticalNS.Scale

open Damped

/-!
## Local Advection

Scaling for nonlinear localization. Comparing d with R/√B equates the inner-ball derivative term and the long-wavelength bound
at √B/R. When the prior field is nonzero, e > 2 gives the stronger bound R ≥ √(2c²/δ) B.
-/

section

variable {b R d a c : ℝ}

theorem advection_mass_inner (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    (√b)⁻¹ * bandMass b d / R + √b * bandMass b d / R^2 ≤
      d/R + b*d/R^2 := by
  have hm := bandMass_le hb hd
  refine add_le_add ?_ ?_
  · calc (√b)⁻¹ * bandMass b d / R
        ≤ (√b)⁻¹ * (√b * d) / R := by gcongr
      _ = d / R := by field_simp
  · calc √b * bandMass b d / R ^ 2
        ≤ √b * (√b * d) / R ^ 2 := by gcongr
      _ = b * d / R ^ 2 := by rw [← mul_assoc, ← sq, Real.sq_sqrt hb.le]

theorem advection_large (hb : 0 < b) (hd : 0 < d) (R : ℝ) :
    √b * R^2 * bandPeak b d = b⁻¹ * R^2 / d^3 := by
  have := Real.sqrt_pos.mpr hb; unfold bandPeak τ; field_simp

theorem radius_active {E : ℝ → ℝ} {t : ℝ} (he : ∀ t, 0 ≤ E t) (hc : 0 < c)
    (hb : 0 < b) (ha : 0 < a) (ht : 2 ≤ energyTime E b a t) :
    √(2*c^2 / a) * b ≤ shellRadius E c b a t := by
  simpa using shellRadius_lower he hc hb ha (show 2 * η b 0 ≤ energyTime E b a t by simpa [η] using ht)

/-!
## Local Dyadic

The stress coefficient on each band lies below two geometric curves. Summing the decreasing and increasing sides separately
yields total constant 2 + 8/7, independent of the ratio of maximum to minimum frequency.
-/

variable {b d D R : ℝ}

theorem sum_two_profiles {α : Type*} (I : Finset α) {f g u : α → ℝ} {A B M : ℝ}
    (hf : ∀ J : Finset α, J ⊆ I → (∀ j ∈ J, f j ≤ M) → ∑ j ∈ J, f j ≤ A*M)
    (hg : ∀ J : Finset α, J ⊆ I → (∀ j ∈ J, g j ≤ M) → ∑ j ∈ J, g j ≤ B*M)
    (hu : ∀ j ∈ I, u j ≤ f j ∧ u j ≤ g j) (hm : ∀ j ∈ I, min (f j) (g j) ≤ M) :
    ∑ j ∈ I, u j ≤ (A+B)*M := by
  rw [← Finset.sum_filter_add_sum_filter_not I (fun j => f j ≤ M), add_mul]
  refine add_le_add
    ((Finset.sum_le_sum fun j hj => (hu j (Finset.mem_filter.mp hj).1).1).trans
      (hf _ (Finset.filter_subset _ I) fun _ hj => (Finset.mem_filter.mp hj).2))
    ((Finset.sum_le_sum fun j hj => (hu j (Finset.mem_filter.mp hj).1).2).trans
      (hg _ (Finset.filter_subset _ I) fun j hj => by
        obtain ⟨hI, hf'⟩ := Finset.mem_filter.mp hj
        exact (min_le_iff.mp (hm j hI)).resolve_left hf'))

theorem sum_linearStress (hb : 0 < b) (hr : 0 < R) (hD : 0 < D) (I : Finset ℕ) :
    (∑ i ∈ I, linearStress b R (wavelength D i)) ≤
      22/7 * ((√b)⁻¹ * R^(-(1/4:ℝ))) := by
  rw [show (22 / 7 : ℝ) = 2 / (2 - 1) + 8 / (8 - 1) by norm_num]
  refine sum_two_profiles I (f := fun i => wavelength D i / R)
    (g := fun i => R ^ 2 / (b ^ 2 * wavelength D i ^ 3))
    (fun J _ hJ => sum_geometric_falling (by norm_num : (1 : ℝ) < 2)
      (fun i => div_nonneg (wavelength_pos hD i).le hr.le)
      (fun i => by rw [wavelength_succ]; ring) (by positivity) hJ)
    (fun J _ hJ => sum_geometric_rising (by norm_num : (1 : ℝ) < 8)
      (fun i => by have := wavelength_pos hD i; positivity)
      (fun i => by have := wavelength_pos hD i; rw [wavelength_succ]; field_simp; norm_num)
      (by positivity) hJ)
    (fun i _ => ⟨linearStress_le hb hr (wavelength_pos hD i), linearStress_peak hb hr (wavelength_pos hD i)⟩)
    (fun i _ => ?_)
  have hi := wavelength_pos hD i
  have hp : 0 < min (wavelength D i / R) (R ^ 2 / (b ^ 2 * wavelength D i ^ 3)) :=
    lt_min (by positivity) (by positivity)
  refine (pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : 4 ≠ 0)).mp ?_
  rw [pow_succ (min _ _)]
  refine (mul_le_mul (pow_le_pow_left₀ hp.le (min_le_left _ _) 3) (min_le_right _ _)
    hp.le (by positivity)).trans_eq ?_
  rw [mul_pow (√b)⁻¹, inv_pow,
    show √b ^ 4 = b ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hb.le],
    ← Real.rpow_mul_natCast hr.le, show -(1 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp

theorem sum_linearForce (hb : 0 < b) (hr : 0 < R) (hD : 0 < D) (I : Finset ℕ) :
    let M := (√b)⁻¹ * R^(-(1/4:ℝ))
    (∑ i ∈ I, linearForce b R (wavelength D i)) ≤
      (22/7*M) / R + min (I.card / R) (4 * √(M/R)) := by
  intro M
  have hM : 0 < M := by unfold M; positivity
  simp only [linearForce_eq, mul_add, ← div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_div]
  refine add_le_add (div_le_div_of_nonneg_right (sum_linearStress hb hr hD I) hr.le) (le_min ?_ ?_)
  · calc ∑ i ∈ I, linearStress b R (wavelength D i) / wavelength D i
        ≤ ∑ _i ∈ I, (1 : ℝ) / R := Finset.sum_le_sum fun i _ => by
          have hi := wavelength_pos hD i
          exact (div_le_div_of_nonneg_right (linearStress_le hb hr hi) hi.le).trans_eq (by field_simp)
      _ = I.card / R := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  · rw [show (4 : ℝ) = 2 / (2 - 1) + 2 / (2 - 1) by norm_num]
    refine sum_two_profiles I (f := fun i => wavelength D i / R) (g := fun i => M / wavelength D i)
      (fun J _ hJ => sum_geometric_falling (by norm_num : (1 : ℝ) < 2)
        (fun i => div_nonneg (wavelength_pos hD i).le hr.le)
        (fun i => by rw [wavelength_succ]; ring) (by positivity) hJ)
      (fun J _ hJ => sum_geometric_rising (by norm_num : (1 : ℝ) < 2)
        (fun i => div_nonneg hM.le (wavelength_pos hD i).le)
        (fun i => by have := wavelength_pos hD i; rw [wavelength_succ]; field_simp)
        (by positivity) hJ)
      (fun i _ => by
        have hi := wavelength_pos hD i
        refine ⟨?_, div_le_div_of_nonneg_right (linearStress_uniform hb hr hi) hi.le⟩
        calc linearStress b R (wavelength D i) / wavelength D i
            ≤ wavelength D i ^ 2 * sigma (wavelength D i) / R / wavelength D i := by
              gcongr; exact linearStress_mass hb hr hi
          _ = wavelength D i / R * sigma (wavelength D i) := by field_simp
          _ ≤ wavelength D i / R := mul_le_of_le_one_right (by positivity) (min_le_left _ _))
      (fun i _ => by
        have hi := wavelength_pos hD i
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (by positivity) (by positivity))
          (by positivity)).trans_eq (by field_simp))

end

end CriticalNS.Scale

namespace CriticalNS.Fourier

/-!
## Inner Difference

Projection difference on the closed ball of layer 8. For any 8 < a < 13, local remainder and global mass are priced separately.
-/

open Hill Bogovskii Chart Radial
open scoped ContDiff

variable [CriticalNS.Scale.Exponents] {D R a : ℝ} {z : Slice} {x : Torus}

def innerWidth (n : ℕ) (a : ℝ) := (a-8)*zeta n

private theorem innerWidth_pos (n : ℕ) (ha : 8 < a) : 0 < innerWidth n a :=
  mul_pos (sub_pos.mpr ha) (zeta_pos n)

end CriticalNS.Fourier

namespace CriticalNS.Scale

/-!
## Advection Balance

Choose the threshold at the intersection of the short- and long-band scaling curves on the positive half-line. Retain the full denominator and active-radius dependence alongside separate exponents.
-/

open Real

theorem balance_crossing {b R d : ℝ} (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    let P := fun t : ℝ => (1/R + b/R^2) * t
    let Q := fun t : ℝ => b⁻¹ * R^2 / t^3
    let X := R / (b*(R+b))^((1:ℝ)/4)
    0 < X ∧ P X = Q X ∧
      P X = (R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)) ∧
      min (P d) (Q d) ≤ P X := by
  intro P Q X
  have hRb : 0 < R + b := by positivity
  set u := b ^ ((1 : ℝ) / 4); set v := (R + b) ^ ((1 : ℝ) / 4)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hu4 : u ^ 4 = b := by rw [← rpow_mul_natCast hb.le]; norm_num
  have hv4 : v ^ 4 = R + b := by rw [← rpow_mul_natCast hRb.le]; norm_num
  have hv3 : (R + b) ^ ((3 : ℝ) / 4) = v ^ 3 := by symm; rw [← rpow_mul_natCast hRb.le]; norm_num
  have hX_pos : 0 < X := by positivity
  have hX_eq : X = R / (u * v) := by simp only [X, mul_rpow hb.le hRb.le, u, v]
  have hPX : P X = (R + b) ^ ((3 : ℝ) / 4) / (R * b ^ ((1 : ℝ) / 4)) := by
    change (1 / R + b / R ^ 2) * X = (R + b) ^ ((3 : ℝ) / 4) / (R * u)
    rw [hX_eq, hv3]; field_simp; linarith
  have hPQ : P X = Q X := by
    rw [hPX, hv3]; change v ^ 3 / (R * u) = b⁻¹ * R ^ 2 / X ^ 3
    rw [hX_eq]; field_simp; linarith
  refine ⟨hX_pos, hPQ, hPX, ?_⟩
  have _ := hd
  rcases le_total d X with h | h
  · exact (min_le_left _ _).trans (by dsimp [P]; gcongr)
  · exact (min_le_right _ _).trans ((by dsimp [Q]; gcongr : Q d ≤ Q X).trans hPQ.symm.le)

theorem crossing_in_window {b R : ℝ} (hb : 1 ≤ b) (hr : 2 * √b ≤ R) :
    let X := R / (b*(R+b))^((1:ℝ)/4)
    1 ≤ X ∧ X ≤ R ∧ (X^4*b*(R+b) = R^4) := by
  intro X
  have hsqrt : 1 ≤ √b := by simpa using sqrt_le_sqrt hb
  have hR0 : 0 < R := by linarith
  have h4b : 4 * b ≤ R ^ 2 := by
    have : (2 * √b) ^ 2 = 4 * b := by rw [mul_pow, sq_sqrt (by linarith)]; ring
    nlinarith [sq_nonneg (R - 2 * √b)]
  have hprod_le : b * (R + b) ≤ R ^ 4 := by
    have h2R : 2 * R ≤ R ^ 2 := by nlinarith
    have hbR : 8 * (b * R) ≤ R ^ 4 := by nlinarith [mul_le_mul h4b h2R (by positivity) (by positivity)]
    have hbb : 16 * (b * b) ≤ R ^ 4 := by nlinarith [mul_le_mul h4b h4b (by positivity) (by positivity)]
    nlinarith
  have hprod_ge : 1 ≤ b * (R + b) := by nlinarith
  set D := (b * (R + b)) ^ ((1 : ℝ) / 4)
  have hD_pos : 0 < D := by positivity
  have hD4 : D ^ 4 = b * (R + b) := by rw [← rpow_mul_natCast (by linarith)]; norm_num
  have hD_le_R : D ≤ R := by
    calc D ≤ (R ^ 4) ^ ((1 : ℝ) / 4) := rpow_le_rpow (by linarith) hprod_le (by norm_num)
      _ = R := by rw [← rpow_natCast R 4, ← rpow_mul hR0.le]; norm_num
  refine ⟨(one_le_div hD_pos).mpr hD_le_R, div_le_self hR0.le (one_le_rpow hprod_ge (by norm_num)), ?_⟩
  change (R / D) ^ 4 * b * (R + b) = R ^ 4
  rw [mul_assoc, hD4.symm]; field_simp

theorem active_crossing_bound {b R κ : ℝ} (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R) :
    (R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)) ≤
    ((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹ := by
  have hR : 0 < R := (mul_pos hk hb).trans_le hr
  have hRb_div : (R + b) / R ≤ (κ + 1) / κ := by rw [div_le_div_iff₀ hR hk]; nlinarith
  have hRsplit : R = R ^ ((3 : ℝ) / 4) * R ^ ((1 : ℝ) / 4) := by rw [← rpow_add hR]; norm_num
  have hksplit : κ ^ ((3 : ℝ) / 4) * κ ^ ((1 : ℝ) / 4) = κ := by rw [← rpow_add hk]; norm_num
  have hbsplit : b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) = √b := by
    rw [← rpow_add hb, sqrt_eq_rpow]; norm_num
  calc (R + b) ^ ((3 : ℝ) / 4) / (R * b ^ ((1 : ℝ) / 4))
      = ((R + b) / R) ^ ((3 : ℝ) / 4) / R ^ ((1 : ℝ) / 4) / b ^ ((1 : ℝ) / 4) := by
        rw [div_rpow (by positivity) hR.le, div_div, div_div]; nth_rw 2 [hRsplit]; ring
    _ ≤ ((κ + 1) / κ) ^ ((3 : ℝ) / 4) / (κ * b) ^ ((1 : ℝ) / 4) / b ^ ((1 : ℝ) / 4) := by gcongr
    _ = ((κ + 1) ^ ((3 : ℝ) / 4) / κ) * (√b)⁻¹ := by
        rw [div_rpow (by positivity) hk.le, mul_rpow hk.le hb.le, div_div, div_div,
          show κ ^ ((3 : ℝ) / 4) * (κ ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) =
            (κ ^ ((3 : ℝ) / 4) * κ ^ ((1 : ℝ) / 4)) * (b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) by ring,
          hksplit, hbsplit, ← div_div, div_eq_mul_inv]

end CriticalNS.Scale

namespace CriticalNS.Fourier

open Hill Bogovskii Chart Radial

/-!
## Inner Decay

Integrate the projected test kernel along the segment first, avoiding charging the full cost of the cutoff gradient to the global mass.
-/

section

open scoped ContDiff

variable {D R a : ℝ} {z : Slice} {x : Torus}

@[expose] def innerSlope (a : ℝ) := (a-8) * Radial.cost 1 / 4

private theorem innerSlope_nonneg (ha : 8 < a) : 0 ≤ innerSlope a := by
  have := Radial.cost_nonneg 1; unfold innerSlope; positivity

variable [CriticalNS.Scale.Exponents]

private theorem innerInput_mean (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 8 < a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R 8)
    (K : Vec → ℝ) (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    ‖mean K (innerWidth n a * R / D) (leray (innerInput n hR hD z)) x‖ ≤
      rayCost (innerSlope a) K * (physicalL1 D z / (innerWidth n a * R)^3) := by
  have hd : 0 < D := by linarith
  have hw := innerWidth_pos n ha
  have h₀ := (layer_bounds n hR hd (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)).1
  have hχ := layerCut_smooth n hR hD (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17) (by norm_num)
  have hsmall : innerWidth n a * R / D < 1 / 2 :=
    (div_le_div_of_nonneg_right (layer_width n hR (by norm_num : (0 : ℝ) ≤ 8) ha (by linarith)).2
      hd.le).trans_lt (layer_small n hR hD (by norm_num) (by norm_num))
  have hrad : layer n R 17 / D + flatDist x 0 < 1 / 2 := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hd]
    linarith [(layer_range n hR (i := 17) (by norm_num) (by norm_num)).2,
      (layer_range n hR (i := 8) (by norm_num) (by norm_num)).2]
  have hgrad (y : Torus) : innerWidth n a * R / D * ‖gradientX (layerCut n D R 13 17) y‖ ≤ innerSlope a := by
    have hh := layerCut_gradient n hR hD (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17)
      (by norm_num) y
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_le_iff₀ hd] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    have := zeta_pos n
    rw [layerCutCost, layerFactor, innerSlope, innerWidth, pow_one]; norm_num; field_simp
  refine (norm_mean_leray_unitLocal_sub (div_pos hR hd) h₀ (layer_small n hR hD (by norm_num) (by norm_num))
    (div_pos (mul_pos hw hR) hd) hsmall hK hs hrad hχ (layerCut_outside n hR hd (by norm_num))
    (cutoff_mem _ _ _) (innerSlope_nonneg ha) hgrad hz).trans_eq ?_
  rw [physicalL1, div_pow]; field_simp

end

/-!
## Inner Decay Scale

Two refined constants and a uniform quartic inverse-width bound at layer 11.
-/

section

open scoped ContDiff

section
variable [CriticalNS.Scale.Exponents]

def innerSpan (n : ℕ) := 1/16 + layerRatio n 17

@[expose] def jetLeading : ℝ := Radial.cost 1 / 2 * ((13/32)^4/4) *
    ((13/16)*densityTop 2 + 2*densityTop 1)

end

theorem jetLeading_nonneg : 0 ≤ jetLeading := by
  have := Radial.cost_nonneg 1; have := densityTop_nonneg 1; have := densityTop_nonneg 2
  unfold jetLeading; positivity

variable [CriticalNS.Scale.Exponents]

private theorem innerJet_scaled_le (n : ℕ) : (zeta n)^5 * innerJetCost n 11 2 ≤ jetLeading := by
  have hrat := layerRatio_mem n (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)
  have hs0 : 0 ≤ innerSpan n := by unfold innerSpan; linarith [hrat.1]
  have hs' : innerSpan n < 13 / 16 := by unfold innerSpan; linarith [hrat.2]
  have hz := zeta_pos n
  have hc := Radial.cost_nonneg 1
  have h₁ := densityTop_nonneg 1; have h₂ := densityTop_nonneg 2
  have hgap11 : innerGap n 11 = 2 * zeta n / innerSpan n := by rw [innerGap, innerSpan]; norm_num
  have hcut : layerCutCost n 13 17 1 = Radial.cost 1 / (4 * zeta n) := by
    rw [layerCutCost, layerFactor, pow_one, ← div_eq_mul_inv]; norm_num
  obtain ⟨hδ, h1⟩ := innerGap_mem n (by norm_num : (0 : ℝ) ≤ 11) (by norm_num)
  have hmom : (zeta n) ^ 4 * gapMoment id (innerGap n 11) 2 ≤ (13 / 32) ^ 4 / 4 := by
    have hm := gapMoment_le continuous_id
      (fun t ht => by rw [id_eq, Real.norm_of_nonneg ht.1]; exact ht.2) hδ h1 2
    have hsp : innerSpan n / 2 ≤ 13 / 32 := by linarith
    calc (zeta n) ^ 4 * gapMoment id (innerGap n 11) 2
        ≤ (zeta n) ^ 4 * (((innerGap n 11) ^ (2 + 2))⁻¹ - 1) / ((2 : ℕ) + 2) := by
          rw [mul_div_assoc]; gcongr
      _ = (innerSpan n / 2) ^ 4 / 4 - (zeta n) ^ 4 / 4 := by rw [hgap11]; norm_num; field_simp
      _ ≤ (innerSpan n / 2) ^ 4 / 4 := sub_le_self _ (by positivity)
      _ ≤ (13 / 32) ^ 4 / 4 := by gcongr
  have hscaled : (zeta n) ^ 5 * innerJetCost n 11 2 =
      Radial.cost 1 / 2 * ((zeta n) ^ 4 * gapMoment id (innerGap n 11) 2) *
        (innerSpan n * densityTop 2 + 2 * densityTop 1) := by
    rw [innerJetCost, hcut, gapCost, innerSpan]; norm_num; field_simp; ring
  rw [hscaled, jetLeading]
  gcongr

end

/-!
## Inner Components

On layer 8, the velocity difference requires only the cubed inverse width, while the physical gradient loses one additional power.
-/

section

open scoped ContDiff

variable {D R : ℝ} {z : Slice} {x : Torus}

@[expose] def innerVelocityFactor (J : ℝ) :=
  rayCost (innerSlope 11) weight / 27 + 18*√3 * mass potential * J

@[expose] def innerGradientFactor (J : ℝ) :=
  ‖meanColumn (rayCost (innerSlope 11))‖ / 81 + 12*√3 * ‖remainderColumn‖ * J

theorem innerVelocityFactor_nonneg {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ innerVelocityFactor J := by
  have := rayCost_nonneg weight_smooth weight_tsupport.subset (innerSlope_nonneg (by norm_num : (8 : ℝ) < 11))
  have := mass_nonneg potential; unfold innerVelocityFactor; positivity

theorem innerGradientFactor_nonneg {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ innerGradientFactor J := by
  unfold innerGradientFactor; positivity

variable [CriticalNS.Scale.Exponents]

theorem innerComponents (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ ≤ innerVelocityFactor jetLeading * (zeta n)⁻¹^3 * (physicalL1 D z / R^3) ∧
    R * ‖spatialGradient D d x‖ ≤
      innerGradientFactor jetLeading * (zeta n)⁻¹^4 * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have ha : (8 : ℝ) < 11 := by norm_num
  have ha' : (11 : ℝ) < 13 := by norm_num
  have hs := zeta_pos n
  have hw := innerWidth_pos n ha
  have hw11 : innerWidth n 11 = 3 * zeta n := by rw [innerWidth]; norm_num
  have hJ : 0 ≤ innerJetCost n 11 2 := by
    obtain ⟨hδ, h₁⟩ := innerGap_mem n (by norm_num : (0 : ℝ) ≤ 11) ha'
    have := gapCost_nonneg (innerRatio_pos n).le hδ h₁ id 0 2
    have := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17) 1
    unfold innerJetCost; positivity
  have hZ : 0 ≤ physicalL1 D z := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have ht := div_pos (mul_pos hw hR) hd
  have hU := smooth_leray (innerInput_smooth n hR hD hz)
  have hl (y : Torus) (hy : flatDist y x < innerWidth n 11 * R / D) :
      ‖laplacianSlice (leray (innerInput n hR hD z)) y‖ ≤
        D ^ 2 * (4 * √3 * innerJetCost n 11 2 / R ^ 5 * physicalL1 D z) := by
    refine innerInput_laplacian_bound n hR hD hz (by norm_num) ha' ?_
    have hy' := (lt_div_iff₀' hd).mp hy
    unfold innerWidth at hy'
    linarith [layer_gap n R 8 11, mul_le_mul_of_nonneg_left (flatDist_triangle y x 0) hd.le]
  have hc := innerInput_mean n hR hD hz ha ha' hx
  have hleray : leray (innerInput n hR hD z) =
      leray (unitLocal (div_pos hR hd) (layerCut n D R 13 17) z) - z := by
    rw [innerInput, leray_sub (unitLocal_smooth (div_pos hR hd)
      (layer_bounds n hR hd (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)).1
      (layer_small n hR hD (by norm_num) (by norm_num))
      (layerCut_smooth n hR hD (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17) (by norm_num))
      (layerCut_outside n hR hd (by norm_num)) hz) hz, hp]
  have hjet := innerJet_scaled_le n
  have hmass := mass_nonneg potential
  dsimp only
  rw [← hleray]
  constructor
  · rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    calc (zeta n) ^ 3 * ‖leray (innerInput n hR hD z) x‖
        ≤ (zeta n) ^ 3 * (rayCost (innerSlope 11) weight * (physicalL1 D z / (innerWidth n 11 * R) ^ 3) +
            (innerWidth n 11 * R / D) ^ 2 / 2 * (mass potential *
              (D ^ 2 * (4 * √3 * innerJetCost n 11 2 / R ^ 5 * physicalL1 D z)))) := by
          gcongr; exact (norm_slice_le_mean hU ht hl).trans (by gcongr; exact hc _ weight_smooth weight_tsupport.subset)
      _ = innerVelocityFactor ((zeta n) ^ 5 * innerJetCost n 11 2) * (physicalL1 D z / R ^ 3) := by
          rw [innerVelocityFactor, hw11]; field_simp; ring
      _ ≤ innerVelocityFactor jetLeading * (physicalL1 D z / R ^ 3) := by
          unfold innerVelocityFactor; gcongr
  · have hg := gradient_of_means (C := rayCost (innerSlope 11)) hd ht hU (by positivity) (by positivity) hl
      fun _ => hc _ (contDiff_dir _ weight_smooth) ((tsupport_dir _ _).trans weight_tsupport.subset)
    rw [hw11, mul_div_cancel₀ _ hd.ne'] at hg
    rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    calc (zeta n) ^ 4 * (R * ‖spatialGradient D (leray (innerInput n hR hD z)) x‖)
        = (zeta n) ^ 3 / 3 * (3 * zeta n * R * ‖spatialGradient D (leray (innerInput n hR hD z)) x‖) := by ring
      _ ≤ (zeta n) ^ 3 / 3 * (‖meanColumn (rayCost (innerSlope 11))‖ *
            (physicalL1 D z / (3 * zeta n * R) ^ 3) + ‖remainderColumn‖ *
            ((3 * zeta n * R / D) ^ 2 * (D ^ 2 * (4 * √3 * innerJetCost n 11 2 / R ^ 5 * physicalL1 D z)))) := by
          gcongr
      _ = innerGradientFactor ((zeta n) ^ 5 * innerJetCost n 11 2) * (physicalL1 D z / R ^ 3) := by
          rw [innerGradientFactor]; field_simp; ring
      _ ≤ innerGradientFactor jetLeading * (physicalL1 D z / R ^ 3) := by
          unfold innerGradientFactor; gcongr

end

end CriticalNS.Fourier
