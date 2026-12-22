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

section Shard_AdvectionCommutator

/-! Cancellation in the mixed-stress localization from Section 5; the test field need only be constant on the closed inner ball. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Rotations
open scoped Real RealInnerProductSpace ENNReal

variable {D R i j b : ℝ} {F : TensorField} {χ : Torus → ℝ} {v z w : Slice}

private theorem tensorDiv_outside (hF : ∀ x, b < flatDist x 0 → ∀ i j, F i j x = 0)
    {x : Torus} (hx : b < flatDist x 0) : tensorDiv F x = 0 := by
  ext i
  rw [tensorDiv_apply]
  exact Finset.sum_eq_zero (fun j _ => partialX_outside (fun y hy => hF y hy i j) hx j)

private theorem stressResidual_agree (D : ℝ) (hF : SmoothTensor F)
    (hs : ∀ x, b < flatDist x 0 → ∀ i j, F i j x = 0)
    (φ ψ : SpatialTest) (h : ∀ x, flatDist x 0 ≤ b → φ.val x = ψ.val x) :
    stressResidual D hF φ = stressResidual D hF ψ := by
  rw [stressResidual_apply,stressResidual_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rcases le_or_gt (flatDist x 0) b with hx | hx
  · rw [h x hx]
  · rw [tensorDiv_outside hs hx,smul_zero,inner_zero_right,inner_zero_right]

private theorem layerLocalize_stress_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hF : SmoothTensor F) (hb : b ≤ layer n R i / D)
    (hs : ∀ x, b < flatDist x 0 → ∀ i j, F i j x = 0) :
    layerLocalize n hR hD hi hij hj (stressResidual D hF) = stressResidual D hF := by
  ext φ
  exact layerLocalize_apply_of_agree n hR hD hi hij hj hb (stressResidual_agree D hF hs) φ

theorem outerTensor_push (g : Gamma) (v z : Slice) :
    pushTensor g (outerTensor v z) = outerTensor (push g v) (push g z) := by
  ext i j x
  rw [pushTensor_apply]
  simp only [outerTensor,push,rotate_apply]
  ring

private theorem advectiveStress_push (g : Gamma) (v z : Slice) :
    pushTensor g (advectiveStress v z) = advectiveStress (push g v) (push g z) := by
  rw [advectiveStress,map_add,outerTensor_push,outerTensor_push,advectiveStress]

theorem equivariant_advectiveStress (hv : Equivariant v) (hz : Equivariant z) :
    EquivariantTensor (advectiveStress v z) := by
  intro g
  rw [advectiveStress_push,(equivariant_iff_push _).mp hv g,(equivariant_iff_push _).mp hz g]

private theorem advectiveStress_sub (v w z : Slice) :
    advectiveStress v (w-z) = advectiveStress v w - advectiveStress v z := by
  ext i j x
  simp only [advectiveStress,outerTensor,Pi.add_apply,Pi.sub_apply,PiLp.sub_apply]
  ring

private theorem cutoffTensor_compl (χ : Torus → ℝ) (F : TensorField) :
    cutoffTensor (1-χ) F = F - cutoffTensor χ F := by
  ext i j x
  simp only [cutoffTensor,Pi.sub_apply,Pi.one_apply]
  ring

theorem smooth_compl_cutoff (hχ : SmoothScalar χ) : SmoothScalar (1-χ) :=
  (contDiff_const (c := (1:ℝ))).sub hχ

private theorem layerLocalize_compl (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hF : SmoothTensor F) (hχ : SmoothScalar χ) (hb : b ≤ layer n R i / D)
    (hs : ∀ x, b < flatDist x 0 → χ x = 0) :
    let L := layerLocalize n hR hD hi hij hj
    let G := stressResidual D hF
    let H := stressResidual D (smooth_cutoffTensor (smooth_compl_cutoff hχ) hF)
    G - L G = H - L H := by
  have he : stressResidual D (smooth_cutoffTensor (smooth_compl_cutoff hχ) hF) =
      stressResidual D (hF.sub (smooth_cutoffTensor hχ hF)) := by
    ext φ
    rw [stressResidual_apply,stressResidual_apply,cutoffTensor_compl]
  dsimp only
  rw [he,stressResidual_sub D hF (smooth_cutoffTensor hχ hF),map_sub,layerLocalize_stress_inside n hR hD hi hij hj
    (smooth_cutoffTensor hχ hF) hb (cutoffTensor_outside hs F)]
  abel

@[expose] def activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) : Residual →ₗ[ℝ] Residual :=
  layerLocalize n hR hD (i:=13) (j:=17) (by norm_num) (by norm_num) (by norm_num)

@[expose] def outerCut (n : ℕ) (D R : ℝ) : Torus → ℝ := 1 - layerCut n D R 3 7

theorem smooth_outerCut (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) : SmoothScalar (outerCut n D R) :=
  smooth_compl_cutoff (layerCut_smooth n hR hD (by norm_num) (by norm_num) (by norm_num))

theorem outerCut_act (n : ℕ) (D R : ℝ) (g : Gamma) (x : Torus) :
    outerCut n D R (act g x) = outerCut n D R x := by
  simp only [outerCut,layerCut,Pi.sub_apply,Pi.one_apply,cutoff_act]

private theorem activeLayer_inner (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hF : SmoothTensor F) :
    let K := stressResidual D (smooth_cutoffTensor
      (layerCut_smooth n hR hD (i:=3) (j:=7) (by norm_num) (by norm_num) (by norm_num)) hF)
    activeLayer n hR hD K = K := by
  have hd : 0 < D := by linarith
  exact layerLocalize_stress_inside n hR hD (by norm_num) (by norm_num) (by norm_num) _
    (div_le_div_of_nonneg_right ((layer_strict n hR).monotone (by norm_num : (7:ℝ) ≤ 13)) hd.le)
    (cutoffTensor_outside (layerCut_outside n hR hd (by norm_num)) _)

private theorem activeLayer_outer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hF : SmoothTensor F) :
    let L := activeLayer n hR hD
    let G := stressResidual D hF
    let H := stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD) hF)
    G - L G = H - L H := by
  have hd : 0 < D := by linarith
  exact layerLocalize_compl n hR hD (by norm_num) (by norm_num) (by norm_num) hF
    (layerCut_smooth n hR hD (by norm_num) (by norm_num) (by norm_num))
    (div_le_div_of_nonneg_right ((layer_strict n hR).monotone (by norm_num : (7:ℝ) ≤ 13)) hd.le)
    (layerCut_outside n hR hd (by norm_num))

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
  have he : stressResidual D (smooth_advectiveStress hv (hw.sub hz)) =
      stressResidual D ((smooth_advectiveStress hv hw).sub (smooth_advectiveStress hv hz)) := by
    ext φ
    rw [stressResidual_apply,stressResidual_apply,advectiveStress_sub]
  dsimp only
  rw [advectionCommutator,← activeLayer_outer n hR hD (smooth_advectiveStress hv hz),
    he,stressResidual_sub D (smooth_advectiveStress hv hw) (smooth_advectiveStress hv hz)]
  abel

private theorem advectionCommutator_equivariant (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) (hew : Equivariant w) :
    EquivariantResidual (advectionCommutator n hR hD hv hz hw) := by
  have hd : 0 < D := by linarith
  have h₁ := (equivariant_advectiveStress hev hew).residual hd (smooth_advectiveStress hv hw)
  have h₂ := EquivariantResidual.layer n hR hD (i:=13) (j:=17) (by norm_num) (by norm_num)
    (by norm_num) ((equivariant_advectiveStress hev hez).residual hd (smooth_advectiveStress hv hz))
  intro g
  rw [advectionCommutator,activeLayer,map_sub,h₁ g,h₂ g]
end CriticalNS.Fourier

end Shard_AdvectionCommutator

section Shard_BogovskiiDecay

/-! For test fields decaying along the segment, the displacement length is replaced by the decay scale while keeping the arctan endpoint. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory CriticalNS.Fourier
open scoped Real ContDiff

variable {t b r M : ℝ} {u y x : Vec} {φ : Vec → Vec}

@[expose] def angleSpan (t W Y : ℝ) := Real.arctan ((W-Y)/t) - Real.arctan (-Y/t)

private theorem angleSpan_le (t W Y : ℝ) : angleSpan t W Y ≤ π := by
  unfold angleSpan
  linarith [Real.arctan_lt_pi_div_two ((W-Y)/t),Real.neg_pi_div_two_lt_arctan (-Y/t)]

private theorem integral_line_decay (ht : 0 < t) (W Y M : ℝ) :
    (∫ s in (0:ℝ)..1, (1+((W*s-Y)/t)^2)⁻¹ * M * W) = angleSpan t W Y * t * M := by
  have h := intervalIntegral.smul_integral_comp_mul_sub (a := 0) (b := 1)
    (fun q : ℝ => (1+q^2)⁻¹) (W/t) (Y/t)
  rw [smul_eq_mul,mul_zero,zero_sub,mul_one,← sub_div,← neg_div,integral_inv_one_add_sq] at h
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,angleSpan,← h]
  simp_rw [show ∀ s : ℝ, W/t*s-Y/t = (W*s-Y)/t from fun s => by ring]
  field_simp

private theorem line_distance_le {s : ℝ} (hs : 0 ≤ s) (u y x : Vec) :
    |‖y-u‖*s-‖x-u‖| ≤ ‖(1-s) • u + s • y - x‖ := by
  have h := abs_norm_sub_norm_le (s • (y-u)) (x-u)
  rw [norm_smul,Real.norm_of_nonneg hs,mul_comm,show s • (y-u) - (x-u) =
    (1-s) • u + s • y - x by module] at h
  exact h

private theorem norm_ray_decay (ht : 0 < t) (hu : ‖u‖ ≤ b) (hy : ‖y‖ ≤ b)
    (hφ : ∀ z, ‖z‖ ≤ b → (1+(‖z-x‖/t)^2)*‖φ z‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖ray φ y u s‖ ≤ (1+((‖y-u‖*s-‖x-u‖)/t)^2)⁻¹ * M * ‖y-u‖ := by
  have hg := hφ _ (ray_inside hy hu hs)
  have hq := div_le_div_of_nonneg_right (line_distance_le hs.1 u y x) ht.le
  rw [← abs_of_pos ht,← abs_div] at hq
  rw [abs_of_pos ht] at hq
  have hs' := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at hs'
  rw [ray,norm_smul,Real.norm_of_nonneg hs.1]
  refine ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (norm_crossVec_le _ _)).trans ?_
  refine mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ (by positivity)).mpr ?_) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs') (norm_nonneg _)).trans hg

private theorem norm_rayIntegral_decay_exact (ht : 0 < t) (hu : ‖u‖ ≤ b) (hy : ‖y‖ ≤ b)
    (hφ : ∀ z, ‖z‖ ≤ b → (1+(‖z-x‖/t)^2)*‖φ z‖ ≤ M) :
    ‖rayIntegral φ y u‖ ≤ angleSpan t ‖y-u‖ ‖x-u‖ * t * M := by
  have hc : Continuous (fun s : ℝ => (1+((‖y-u‖*s-‖x-u‖)/t)^2)⁻¹ * M * ‖y-u‖) := by
    fun_prop (disch := intros; positivity)
  rw [rayIntegral,← integral_line_decay ht]
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun s hs => norm_ray_decay ht hu hy hφ (Ioc_subset_Icc_self hs))
    (hc.intervalIntegrable _ _)

private theorem norm_curlLift_decay (hr : 0 < r) (hb : r/16 ≤ b) (ht : 0 < t)
    (hM : 0 ≤ M) (hy : ‖y‖ ≤ b)
    (hφ : ∀ z, ‖z‖ ≤ b → (1+(‖z-x‖/t)^2)*‖φ z‖ ≤ M) :
    ‖curlLift (density hr) φ y‖ ≤ π * t * M := by
  rw [curlLift_restrict (density_tsupport hr).subset]
  refine norm_density_average hr (fun u hu => ?_)
  exact (norm_rayIntegral_decay_exact ht (hu.trans hb) hy hφ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (angleSpan_le _ _ _) ht.le) hM)
end CriticalNS.Bogovskii

end Shard_BogovskiiDecay

section Shard_InnerInput

/-! Pre-projection localization difference across layers 13 through 17. Separation is used only at the inputs of the line-segment operator. -/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Radial
open scoped Real

variable {D R r b : ℝ} {u z : Slice}

private theorem integral_norm_components (hu : SmoothSlice u) :
    (∑ j, ∫ x, ‖u x j‖ ∂dx) ≤ Real.sqrt 3 * ∫ x, ‖u x‖ ∂dx := by
  have hi (j : Axis) := ((hu j).memLp 1).integrable le_rfl
  rw [← integral_finsetSum _ (fun j _ => (hi j).norm), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hu.integrable.norm.const_mul _) (ae_of_all _ fun x => ?_)
  change (∑ j, ‖u x j‖) ≤ Real.sqrt 3 * ‖u x‖
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), EuclideanSpace.norm_sq_eq]
  simpa [Axis] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Axis => (1:ℝ))
    (fun j => ‖u x j‖)

private theorem unitCurlAdj_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    (∫ x, ‖unitCurlAdj hr u x‖ ∂dx) ≤
      (1/2) * (r/16+b) * (Real.sqrt 3 * ∫ x, ‖u x‖ ∂dx) := by
  refine (sliceMass_unitCurlAdj hr h₀ hb hu hs []).trans ?_
  have h (j : Axis) := localSegment_mass hr h₀ hb contDiff_id (hu j) (component_outside hs j)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans ?_
  rw [integral_weight_id, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (integral_norm_components hu) (by linarith)

variable [CriticalNS.Scale.Exponents]

@[expose] def innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) : Slice :=
  unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z - z

@[expose] def innerInputCost (n : ℕ) :=
  1 + (1/2) * (1/16 + layerRatio n 17) * (Real.sqrt 3 * layerCutCost n 13 17 1)

private theorem innerInput_eq (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) (x : Torus)
    (hx : D * flatDist x 0 ≤ layer n R 13) :
    innerInput n hR hD z x = unitCurlAdj (div_pos hR (by linarith : 0 < D))
      (cutoffCross (layerCut n D R 13 17) z) x := by
  rw [innerInput, Pi.sub_apply, unitLocal, layerCut_one n hR (by norm_num : (13:ℝ) < 17) hx,
    one_smul, add_sub_cancel_left]

private theorem innerCross_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) (x : Torus)
    (hx : D * flatDist x 0 ≤ layer n R 13) :
    cutoffCross (layerCut n D R 13 17) z x = 0 := by
  have hd : 0 < D := by linarith
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have ha := (half_pos hR).trans_le (layer_range n hR hi (by norm_num)).1
  have hg := (cutoff_closed_inside (div_pos ha hd) (layerCut_smooth n hR hD hi hij (by norm_num))
    (fun y hy => layerCut_inside n hR hd hij y hy.le) x ((le_div_iff₀' hd).mpr hx)).2
  rw [cutoffCross, hg]
  ext j
  change crossProduct (z x).ofLp (0 : Vec).ofLp j = _
  simp only [cross_apply_cyclic, PiLp.zero_apply, mul_zero, sub_zero]

private theorem innerCross_outside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) (x : Torus)
    (hx : layer n R 17 / D < flatDist x 0) :
    cutoffCross (layerCut n D R 13 17) z x = 0 :=
  cutoffCross_outside (layerCut_outside n hR (by linarith : 0 < D)
    (by norm_num : (13:ℝ) < 17)) z x hx

private theorem innerCross_mass (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    (∫ x, ‖cutoffCross (layerCut n D R 13 17) z x‖ ∂dx) ≤
      layerCutCost n 13 17 1 / (R/D) * ∫ x, ‖z x‖ ∂dx := by
  have hd : 0 < D := by linarith
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hz.integrable.norm.const_mul _)
    (ae_of_all _ fun x => ?_)
  have h := layerCut_gradient n hR hD (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) x
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_le_iff₀ hd] at h
  exact (norm_crossVec_le _ _).trans ((mul_le_mul_of_nonneg_left h
    (norm_nonneg (z x))).trans_eq (by field_simp))

private theorem innerInput_smooth (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    SmoothSlice (innerInput n hR hD z) := by
  have hd : 0 < D := by linarith
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  exact (unitLocal_smooth (div_pos hR hd) h₀ (layer_small n hR hD (by norm_num) (by norm_num))
    (layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num))
    (layerCut_outside n hR hd (by norm_num)) hz).sub hz

private theorem innerInputCost_nonneg (n : ℕ) : 0 ≤ innerInputCost n := by
  have h := (layerRatio_mem n (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hu : 0 ≤ layerRatio n 17 := by linarith
  have hc := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) 1
  unfold innerInputCost
  positivity

private theorem innerInput_mass (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    (∫ x, ‖innerInput n hR hD z x‖ ∂dx) ≤ innerInputCost n * ∫ x, ‖z x‖ ∂dx := by
  have hd : 0 < D := by linarith
  have hr := div_pos hR hd
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  let χ := layerCut n D R 13 17
  let u := cutoffCross χ z
  have hu : SmoothSlice u := cutoffCross_smooth
    (layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num)) hz
  have hc := innerCross_outside n hR hD z
  have hi := (unitCurlAdj_smooth hr h₀ hb hu hc).integrable.norm
  have h (x : Torus) : ‖innerInput n hR hD z x‖ ≤ ‖z x‖ + ‖unitCurlAdj hr u x‖ := by
    have he : innerInput n hR hD z x = (χ x - 1) • z x + unitCurlAdj hr u x := by
      rw [innerInput, Pi.sub_apply, unitLocal, sub_smul, one_smul, add_sub_right_comm]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    have hp : χ x ∈ Set.Icc (0:ℝ) 1 := cutoff_mem _ _ _ _
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hz.integrable.norm.add hi) (ae_of_all _ h)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hz.integrable.norm hi]
  have hA := (unitCurlAdj_mass hr h₀ hb hu hc).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (innerCross_mass n hR hD hz)
      (Real.sqrt_nonneg _)) (by linarith))
  refine (add_le_add_right hA _).trans_eq ?_
  unfold innerInputCost layer layerRatio
  field_simp

end CriticalNS.Fourier

end Shard_InnerInput

section Shard_LocalGain

/-! Retain the bandwise mass, band-free bound, and powers of the realized radius lower bound for the linear commutator.
Only the coefficients are handled here; verifying the commutator estimate for the field itself is a separate analytic proposition. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b R d p c : ℝ}

private theorem linearStress_uniform (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ (√b)⁻¹ * R^(-(1/4:ℝ)) := by
  refine (pow_le_pow_iff_left₀ (linearStress_pos hb hr hd).le (by positivity)
    (by decide : 4 ≠ 0)).mp ((linearStress_fourth hb hr hd).trans_eq ?_)
  rw [mul_pow,inv_pow,show √b ^ 4 = b^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul,Real.sq_sqrt hb.le],
    ← Real.rpow_mul_natCast hr.le,show -(1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
  field_simp

private theorem linearStress_gain (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (hr : c*b^p ≤ R) :
    linearStress b R d ≤ c^(-(1/4:ℝ)) * b^(-(1/2+p/4)) := by
  have h := mul_pos hc (Real.rpow_pos_of_pos hb p)
  refine (linearStress_uniform hb (h.trans_le hr) hd).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h hr (by norm_num : -(1/4:ℝ) ≤ 0))
      (by positivity : 0 ≤ (√b)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos hb p).le,
      ← Real.rpow_mul hb.le,Real.sqrt_eq_rpow,← Real.rpow_neg hb.le,
      mul_left_comm,← Real.rpow_add hb,show -(1/2:ℝ)+p * -(1/4) = -(1/2+p/4) by ring]

private theorem linearForce_gain (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (hr : c*b^p ≤ R) :
    linearForce b R d ≤ (c^(-(1/4:ℝ))*b^(-(1/2+p/4))+1)/(c*b^p) := by
  have h := mul_pos hc (Real.rpow_pos_of_pos hb p)
  refine (linearForce_le hb (h.trans_le hr) hd).trans ?_
  exact div_le_div₀ (by positivity) (add_le_add_left (linearStress_gain hb hd hc hr) 1) h hr

end CriticalNS.Scale

end Shard_LocalGain

section Shard_LocalVelocity

/-!
Torus proof of the relation vlocalone. For any splitting scale r, short waves use only the Laplacian mass,
while long waves use the vorticity support radius R. Setting r = R confines the band count solely to the zeroth-order velocity mass.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Chart Damped
open scoped Real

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
  exact mul_le_mul_of_nonneg_left (integral_mono hi.norm ((hi.sub hj).norm.add hj.norm)
    (fun _ => norm_le_norm_sub_add _ _)) (pow_pos hL _).le

private theorem local_velocity_split (hL : 0 < L) (hr : 0 < r) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L v ≤
      4/3 * kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B * r^2 +
      greenTaylorCost [] * Real.sqrt B * R^2 * (retained L r).card := by
  have h := physicalL1_split hL hv r []
  have ht := coarse_velocity_moment hL hb hv hd hs hΔ r []
  simp only [physicalPartial_nil, List.length_nil, pow_zero, inv_one,
    Finset.sum_const, nsmul_eq_mul, mul_one] at h ht
  exact h.trans (add_le_add (fine_L1 hL hr hv hz hΔ) ht)

private theorem local_derivative_split (hL : 0 < L) (hr : 0 < r) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (j : Axis) :
    physicalL1 L (physicalPartial L [j] v) ≤
      2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 * Real.sqrt B * r +
      greenTaylorCost [j] * Real.sqrt B * R^2 * (2 * r⁻¹) := by
  have ht := coarse_velocity_moment hL hb hv hd hs hΔ r [j]
  simp only [List.length_singleton, pow_one] at ht
  have hc := greenTaylorCost_nonneg [j]
  exact (physicalL1_split hL hv r [j]).trans (add_le_add (fine_gradient_L1 hL hr hv hz hΔ j)
    (ht.trans (mul_le_mul_of_nonneg_left (sum_retained_inv hL hr) (by positivity))))

@[expose] def localVelocityCost (L R : ℝ) : ℝ :=
  4/3 * kernelMoment (greenProfile bandProfile) 0 + greenTaylorCost [] *
    (1 + Real.log (L/R) / Real.log 2)

@[expose] def localDerivativeCost (j : Axis) : ℝ :=
  2 * (kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 + greenTaylorCost [j])

@[expose] def velocityGradientCost : ℝ := ∑ j, localDerivativeCost j

theorem localVelocityCost_nonneg (hR : 0 < R) (hRL : R ≤ L) : 0 ≤ localVelocityCost L R := by
  have h := Real.log_nonneg ((one_le_div hR).mpr hRL)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc := greenTaylorCost_nonneg []
  have hm := kernelMoment_nonneg (greenProfile bandProfile) 0
  unfold localVelocityCost
  positivity

private theorem localDerivativeCost_nonneg (j : Axis) : 0 ≤ localDerivativeCost j :=
  mul_nonneg (by norm_num) (add_nonneg (kernelMoment_nonneg _ _) (greenTaylorCost_nonneg [j]))

theorem velocityGradientCost_nonneg : 0 ≤ velocityGradientCost :=
  Finset.sum_nonneg fun j _ => localDerivativeCost_nonneg j

private theorem local_velocity_L1 (hL : 0 < L) (hR : 0 < R) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L v ≤ localVelocityCost L R * Real.sqrt B * R^2 := by
  have hRL : R ≤ L := (div_le_one hL).mp (by linarith)
  have hc := greenTaylorCost_nonneg []
  refine ((local_velocity_split hL hR hb hv hz hd hs hΔ).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (retained_card_log hR hRL) (by positivity)))).trans_eq ?_
  unfold localVelocityCost
  ring

private theorem local_derivative_L1 (hL : 0 < L) (hR : 0 < R) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (j : Axis) :
    physicalL1 L (physicalPartial L [j] v) ≤ localDerivativeCost j * Real.sqrt B * R := by
  refine (local_derivative_split hL hR hb hv hz hd hs hΔ j).trans_eq ?_
  unfold localDerivativeCost
  field_simp

private theorem local_directionalMass (hL : 0 < L) (hR : 0 < R) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    directionalMass L v ≤ velocityGradientCost * Real.sqrt B * R := by
  rw [directionalMass, velocityGradientCost, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [physicalPartial, List.length_singleton, pow_one, partialsSlice_cons,
    partialsSlice_nil, physicalDiff] using local_derivative_L1 hL hR hb hv hz hd hs hΔ j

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
  exact ⟨local_velocity_L1 hL hR hb hv hz hd hs hΔ,
    (Damped.integral_gradient_le L hL hv).trans
      (local_directionalMass hL hR hb hv hz hd hs hΔ)⟩

end CriticalNS.Fourier

end Shard_LocalVelocity

section Shard_MeanControl

/-! Four smooth averages suffice to close the physical-scale estimates for local velocity and its gradient. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {t D A M R ρ : ℝ} {x : Torus} {C : (Vec → ℝ) → ℝ}

@[expose] def meanColumn (C : (Vec → ℝ) → ℝ) : Vec :=
  WithLp.toLp 2 (fun j => C (dir (axis j) weight))

@[expose] def meanScale (C : (Vec → ℝ) → ℝ) (q : ℝ) := C weight + q * ‖meanColumn C‖

private theorem gradient_of_means (hD : 0 < D) (ht : 0 < t) (hu : SmoothSlice u)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M)
    (hc : ∀ j, ‖mean (dir (axis j) weight) t u x‖ ≤ C (dir (axis j) weight) * A) :
    D * t * ‖spatialGradient D u x‖ ≤ ‖meanColumn C‖ * A + ‖remainderColumn‖ * (t^2 * M) := by
  let U := A • meanColumn C + (t^2*M) • remainderColumn
  have hU (j : Axis) : t * ‖partialSlice j u x‖ ≤ U j := by
    have hj := norm_direction_le_mean hu ht h (axis j)
    rw [fderiv_wrap_axis hu,wrap_rep] at hj
    refine (hj.trans (add_le_add (hc j) le_rfl)).trans_eq ?_
    simp only [U,meanColumn,remainderColumn,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have he : √(∑ i, (U i)^2) = ‖U‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
  refine ((gradient_of_coordinate hD ht (fun j => U j) hU).trans
    (he.le.trans (norm_add_le _ _))).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (by positivity : 0 ≤ t^2 * M)]
  ring

private theorem local_of_means (hD : 0 < D) (hR : 0 ≤ R) (hρ : 0 < ρ) (hu : SmoothSlice u)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ z, D * flatDist z x < ρ → ‖laplacianSlice u z‖ ≤ D^2 * M)
    (hc : ‖mean weight (ρ/D) u x‖ ≤ C weight * A)
    (hd : ∀ j, ‖mean (dir (axis j) weight) (ρ/D) u x‖ ≤ C (dir (axis j) weight) * A) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤
      meanScale C (R/ρ) * A + remainderScale (R/ρ) * (ρ^2 * M) := by
  have h' : ∀ z, flatDist z x < ρ/D → ‖laplacianSlice u z‖ ≤ D^2 * M :=
    fun z hz => h z ((lt_div_iff₀' hD).mp hz)
  have h₁ := (norm_slice_le_mean hu (div_pos hρ hD) h').trans (add_le_add hc le_rfl)
  have h₂ := mul_le_mul_of_nonneg_left
    (gradient_of_means hD (div_pos hρ hD) hu hA (mul_nonneg (sq_nonneg _) hM) h' hd)
    (by positivity : 0 ≤ R/ρ)
  rw [mul_div_cancel₀ _ hD.ne',← mul_assoc,div_mul_cancel₀ _ hρ.ne'] at h₂
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [meanScale,remainderScale,div_pow]
  field_simp
  ring

private theorem local_of_means_all (hD : 0 < D) (hR : 0 ≤ R) (hρ : 0 < ρ) (hu : SmoothSlice u)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ z, D * flatDist z x < ρ → ‖laplacianSlice u z‖ ≤ D^2 * M)
    (hc : ∀ K : Vec → ℝ, ContDiff ℝ ∞ K → tsupport K ⊆ closedBall 0 1 →
      ‖mean K (ρ/D) u x‖ ≤ C K * A) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤
      meanScale C (R/ρ) * A + remainderScale (R/ρ) * (ρ^2 * M) :=
  local_of_means hD hR hρ hu hA hM h (hc _ weight_smooth weight_tsupport.subset)
    (fun _ => hc _ (contDiff_dir _ weight_smooth) ((tsupport_dir _ _).trans weight_tsupport.subset))
end CriticalNS.HarmonicMean

end Shard_MeanControl

section Shard_UnitTestDecay

/-! When the cutoff acts on the projected test kernel, the cost involves only the test radius times the cutoff gradient. -/
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {K : Vec → ℝ} {χ : Torus → ℝ} {t r b G : ℝ} {x : Torus}

@[expose] def rayCost (G : ℝ) (K : Vec → ℝ) := projectedCost K + π * G * decayCost K

private theorem rayCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (hG : 0 ≤ G) : 0 ≤ rayCost G K :=
  add_nonneg (projectedCost_nonneg hK hs)
    (mul_nonneg (mul_nonneg Real.pi_pos.le hG) (decayCost_nonneg hK hs))

private theorem norm_curlLift_projected_bump (hr : 0 < r) (h₀ : r/16 ≤ b)
    (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hx : b + flatDist x 0 < 1/2)
    (v : Vec) {y : Torus} (hy : flatDist y 0 ≤ b) :
    ‖curlLift (density hr) (leray (bump K t x v) ∘ wrap) (rep y)‖ ≤
      π * t * (decayCost K * ‖v‖) := by
  refine norm_curlLift_decay (x := rep x) hr h₀ ht
    (mul_nonneg (decayCost_nonneg hK hs) (norm_nonneg _)) (by rwa [rep_norm]) ?_
  intro z hz
  have hd := (norm_sub_le z (rep x)).trans_lt ((add_le_add hz (rep_norm x).le).trans_lt hx)
  have he : flatDist (wrap z) x = ‖z-rep x‖ := by
    rw [← rep_dist,← rep_wrap (cube_of_norm_lt hd),wrap_sub,wrap_rep]
  have hh : flatDist (wrap z) x < 1 := by rw [he]; linarith
  rw [Function.comp_apply,← he]
  exact norm_leray_bump_decay ht ht' hK hs hh v

private theorem norm_unitTest_sub_bump (hr : 0 < r) (h₀ : r/16 ≤ b)
    (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hx : b + flatDist x 0 < 1/2)
    (hc : ∀ y, b < flatDist y 0 → χ y = 0) (hm : ∀ y, χ y ∈ Icc (0:ℝ) 1)
    (hG : 0 ≤ G) (hg : ∀ y, t * ‖gradientX χ y‖ ≤ G) (v : Vec) (y : Torus) :
    ‖unitTest hr χ (leray (bump K t x v)) y - leray (bump K t x v) y‖ ≤ rayCost G K * ‖v‖ := by
  let φ := leray (bump K t x v)
  have hd := decayCost_nonneg hK hs
  have hb : ‖φ y‖ ≤ projectedCost K * ‖v‖ := norm_leray_bump ht ht' hK hs x v y
  rw [rayCost,add_mul]
  rcases le_or_gt (flatDist y 0) b with hy | hy
  · have he : unitTest hr χ φ y - φ y =
        (χ y - 1) • φ y + crossVec (gradientX χ y) (curlLift (density hr) (φ ∘ wrap) (rep y)) := by
      rw [unitTest,sub_smul,one_smul,add_sub_right_comm]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ⟨by linarith [(hm y).1],by linarith [(hm y).2]⟩)).trans hb
    refine (norm_crossVec_le _ _).trans
      ((mul_le_mul_of_nonneg_left
        (norm_curlLift_projected_bump hr h₀ ht ht' hK hs hx v hy) (norm_nonneg _)).trans ?_)
    calc
      _ = π * (t * ‖gradientX χ y‖) * decayCost K * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg y) Real.pi_pos.le) hd)
        (norm_nonneg _)
  rw [unitTest_outside hr hc _ y hy,zero_sub,norm_neg]
  exact hb.trans (le_add_of_nonneg_right (by positivity))

private theorem paired_unitLocal_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ y, b < flatDist y 0 → χ y = 0)
    (hu : SmoothSlice u) {φ : Slice} (hφ : SmoothSlice φ) :
    (∫ y, ⟪φ y,(unitLocal hr χ u - u) y⟫ ∂dx) =
      ∫ y, ⟪u y,unitTest hr χ φ y - φ y⟫ ∂dx := by
  have hv := unitLocal_smooth hr h₀ hb hχ hc hu
  have hw := unitTest_smooth hr hb hχ hc hφ
  simp only [Pi.sub_apply,inner_sub_right,inner_sub_left,real_inner_comm _ (φ _)]
  rw [integral_sub (integrable_inner_slice hv hφ) (integrable_inner_slice hu hφ),
    integral_sub (integrable_inner_slice hu hw) (integrable_inner_slice hu hφ),
    integral_unitLocal hr h₀ hb hχ hc hu hφ]

private theorem norm_mean_leray_unitLocal_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hx : b + flatDist x 0 < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ y, b < flatDist y 0 → χ y = 0)
    (hm : ∀ y, χ y ∈ Icc (0:ℝ) 1) (hG : 0 ≤ G) (hg : ∀ y, t * ‖gradientX χ y‖ ≤ G)
    (hu : SmoothSlice u) :
    ‖mean K t (leray (unitLocal hr χ u - u)) x‖ ≤
      rayCost G K * ((∫ y, ‖u y‖ ∂dx) / t^3) := by
  have hv := (unitLocal_smooth hr h₀ hb hχ hc hu).sub hu
  have ht3 := pow_pos ht 3
  let v := t^3 • mean K t (leray (unitLocal hr χ u - u)) x
  have hmain : ‖v‖ ≤ rayCost G K * ∫ y, ‖u y‖ ∂dx := by
    rcases (norm_nonneg v).eq_or_lt with he | hpos
    · rw [← he]
      exact mul_nonneg (rayCost_nonneg hK hs hG) (integral_nonneg fun _ => norm_nonneg _)
    refine (mul_le_mul_iff_right₀ hpos).mp ?_
    have he : ⟪v,v⟫ = ∫ y, ⟪u y,unitTest hr χ (leray (bump K t x v)) y -
        leray (bump K t x v) y⟫ ∂dx :=
      (mean_leray_pairing ht ht' hK hs hv x v).trans (paired_unitLocal_sub hr h₀ hb hχ hc hu
        (smooth_leray (bump_smooth ht ht' hK hs x v)))
    rw [real_inner_self_eq_norm_sq] at he
    rw [← sq,← Real.norm_of_nonneg (sq_nonneg ‖v‖),he,← mul_assoc,mul_comm ‖v‖,← integral_const_mul]
    refine norm_integral_le_of_norm_le (hu.integrable.norm.const_mul _) (ae_of_all _ fun y => ?_)
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left
        (norm_unitTest_sub_bump hr h₀ ht ht' hK hs hx hc hm hG hg v y)
        (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [← mul_div_assoc,le_div_iff₀ ht3,mul_comm]
  simpa only [v,norm_smul,Real.norm_of_nonneg ht3.le] using hmain
end CriticalNS.HarmonicMean

end Shard_UnitTestDecay

section Shard_InnerSeparation

/-! Inner second-derivative bound for velocity localization. The intermediate layer a remains optional, and an arbitrary-direction version is also given beyond the first two orders. -/
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

variable [CriticalNS.Scale.Exponents] {D R a : ℝ} {z : Slice} {x : Torus}

@[expose] def innerGap (n : ℕ) (a : ℝ) := (13-a)*zeta n / (1/16 + layerRatio n 17)

@[expose] def innerJetCost (n : ℕ) (a : ℝ) (k : ℕ) :=
  2 * gapCost id (innerGap n a) (layerRatio n 17) 0 k * layerCutCost n 13 17 1

private theorem innerRatio_pos (n : ℕ) : 0 < layerRatio n 17 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (layerRatio_mem n (by norm_num) (by norm_num)).1

private theorem innerGap_mem (n : ℕ) (ha : 0 ≤ a) (ha' : a < 13) : innerGap n a ∈ Ioc (0:ℝ) 1 := by
  have hq := innerRatio_pos n
  have h := (layer_width n zero_lt_one ha ha' (by norm_num)).2.trans
    ((layer_strict n zero_lt_one).monotone (a := a) (b := 17) (by linarith))
  change (13-a) * zeta n * 1 ≤ layerRatio n 17 * 1 at h
  rw [mul_one,mul_one] at h
  unfold innerGap
  have hζ := zeta_pos n
  exact ⟨div_pos (mul_pos (by linarith) hζ) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem innerJetCost_nonneg (n : ℕ) (ha : 0 ≤ a) (ha' : a < 13) (k : ℕ) :
    0 ≤ innerJetCost n a k := by
  obtain ⟨hδ,h₁⟩ := innerGap_mem n ha ha'
  exact mul_nonneg (mul_nonneg (by norm_num)
    (gapCost_nonneg (innerRatio_pos n).le hδ h₁ _ _ _))
    (layerCutCost_nonneg n (by norm_num) _)

private theorem innerGap_eq (n : ℕ) (a : ℝ) (R D : ℝ) :
    innerGap n a * (R/D/16 + layer n R 17/D) = (13-a)*zeta n*R/D := by
  have hq := innerRatio_pos n
  have he : R/D/16 + layer n R 17/D = (1/16 + layerRatio n 17) * (R/D) := by
    unfold layer layerRatio
    ring
  rw [he,innerGap,← mul_assoc,div_mul_cancel₀ _ (by positivity),← mul_div_assoc]

private theorem innerCross_gap (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice)
    (hx : D * flatDist x 0 ≤ layer n R a) :
    ∀ y, flatDist y x < innerGap n a * (R/D/16 + layer n R 17/D) →
      cutoffCross (layerCut n D R 13 17) z y = 0 := by
  intro y hy
  have hd : 0 < D := by linarith
  rw [innerGap_eq,lt_div_iff₀' hd] at hy
  exact innerCross_inside n hR hD z y
    (le_of_not_gt fun h => hy.not_ge (layer_distance n hd h.le hx))

private theorem dirs_innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a)
    (l : List Vec) (i : Axis) :
    ‖dirs l (innerInput n hR hD z ∘ wrap) (rep x) i‖ ≤
      innerJetCost n a l.length * (l.map norm).prod / (R/D)^(l.length+3) *
        ∫ y, ‖z y‖ ∂dx := by
  have hd : 0 < D := by linarith
  have hr := div_pos hR hd
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have hχ := layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)
  obtain ⟨hδ,h₁⟩ := innerGap_mem n ha ha'
  have he := dirs_congr_ball (u := innerInput n hR hD z) (a := layer n R 13/D)
    (v := unitCurlAdj hr (cutoffCross (layerCut n D R 13 17) z))
    (fun y hy => innerInput_eq n hR hD z y ((le_div_iff₀' hd).mp hy))
    ((lt_div_iff₀' hd).mpr (hx.trans_lt (layer_strict n hR ha'))) l
  rw [he]
  have h := dirs_unitCurlAdj_gap hr h₀ hb (cutoffCross_smooth hχ hz)
    (innerCross_outside n hR hD z) hδ h₁ (innerCross_gap n hR hD z hx) l i
  rw [show (layer n R 17/D) / (R/D) = layerRatio n 17 by
    unfold layer layerRatio
    field_simp] at h
  have hnn := gapCost_nonneg (innerRatio_pos n).le hδ h₁ id 0 l.length
  refine (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (innerCross_mass n hR hD hz) (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg (mul_nonneg hnn (norm_product_nonneg _)) (by positivity)))).trans_eq ?_
  rw [innerJetCost,show l.length+3 = l.length+2+1 by omega,pow_succ _ (l.length+2)]
  field_simp

private theorem partials_innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a)
    (js : List Axis) (i : Axis) :
    ‖partialsSlice js (innerInput n hR hD z) x i‖ ≤
      innerJetCost n a js.length / (R/D)^(js.length+3) * ∫ y, ‖z y‖ ∂dx := by
  have h := dirs_innerInput n hR hD hz ha ha' hx (js.map axis) i
  rwa [dirs_axis_wrap (innerInput_smooth n hR hD hz),Function.comp_apply,wrap_rep,
    List.length_map,product_axes,mul_one] at h

private theorem physical_dirs_innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a)
    (l : List Vec) (i : Axis) :
    ‖dirs l (innerInput n hR hD z ∘ wrap) (rep x) i‖ / D^l.length ≤
      innerJetCost n a l.length * (l.map norm).prod / R^(l.length+3) * physicalL1 D z := by
  have hd : 0 < D := by linarith
  refine (div_le_div_of_nonneg_right (dirs_innerInput n hR hD hz ha ha' hx l i)
    (pow_nonneg hd.le _)).trans_eq ?_
  rw [physicalL1,div_pow,pow_add D]
  field_simp

private theorem innerInput_laplacian_bound (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a) :
    ‖laplacianSlice (leray (innerInput n hR hD z)) x‖ ≤
      D^2 * (4*√3 * innerJetCost n a 2 / R^5 * physicalL1 D z) := by
  have hd : 0 < D := by linarith
  have h (i j k : Axis) :=
    partials_innerInput n hR hD hz ha ha' hx [i,j] k
  simp only [List.length_cons,List.length_nil,zero_add,partialsSlice_cons,partialsSlice_nil,
    partialSlice_apply,Real.norm_eq_abs] at h
  refine (norm_laplacian_leray (innerInput_smooth n hR hD hz) h).trans_eq ?_
  rw [physicalL1,div_pow]
  norm_num
  field_simp
end CriticalNS.Fourier

end Shard_InnerSeparation

section Shard_LocalAdvection

/-! Scaling for nonlinear localization. Comparing d with R/√B equates the inner-ball derivative term and the long-wavelength bound
at √B/R. When the prior field is nonzero, e > 2 gives the stronger bound R ≥ √(2c²/δ) B. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b R d a c : ℝ}

private theorem adaptive_band {b R d : ℝ} (hb : 1 ≤ b) (hR : (√b) ≤ R) (hd : 0 < d) :
    1 ≤ R / (√b) ∧ R / (√b) ≤ R ∧
    (d ≤ R / (√b) →
      max 1 d / R ≤ 1 / (√b) ∧ b * d / R^2 ≤ (√b) / R) ∧
    (R / (√b) ≤ d → b⁻¹ * R^2 / d^3 ≤ (√b) / R) := by
  have hb0 : 0 < b := by positivity
  have hsb1 : 1 ≤ (√b) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb
  have hsb0 : 0 < (√b) := by positivity
  have hR0 : 0 < R := lt_of_lt_of_le hsb0 hR
  have hsq : (√b) ^ 2 = b := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ R / (√b) := by
    rw [le_div_iff₀ hsb0, one_mul]
    exact hR
  have h2 : R / (√b) ≤ R := by
    rw [div_le_iff₀ hsb0]
    calc
      R = R * 1 := (mul_one R).symm
      _ ≤ R * (√b) := mul_le_mul_of_nonneg_left hsb1 hR0.le
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hd_le
    have hds : d * (√b) ≤ R := (le_div_iff₀ hsb0).mp hd_le
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ hR0 hsb0, one_mul]
      exact (le_div_iff₀ hsb0).mp (max_le h1 hd_le)
    · rw [div_le_div_iff₀ (by positivity) hR0]
      have hmul : 0 ≤ (√b) * R := by positivity
      have hbd : b * d * R = (√b) * R * (d * (√b)) := by
        calc
          b * d * R = (√b) ^ 2 * d * R := by rw [hsq]
          _ = (√b) * R * (d * (√b)) := by ring
      calc
        b * d * R = (√b) * R * (d * (√b)) := hbd
        _ ≤ (√b) * R * R := mul_le_mul_of_nonneg_left hds hmul
        _ = (√b) * R ^ 2 := by ring
  · intro hd_ge
    have hRds : R ≤ d * (√b) := (div_le_iff₀ hsb0).mp hd_ge
    rw [div_le_div_iff₀ (by positivity) hR0]
    have hpow : R ^ 3 ≤ (d * (√b)) ^ 3 :=
      pow_le_pow_left₀ hR0.le hRds 3
    have hcube : (d * (√b)) ^ 3 = b * (√b) * d ^ 3 := by
      calc
        (d * (√b)) ^ 3 = (√b) ^ 2 * (√b) * d ^ 3 := by ring
        _ = b * (√b) * d ^ 3 := by rw [hsq]
    rw [hcube] at hpow
    calc
      b⁻¹ * R ^ 2 * R = b⁻¹ * R ^ 3 := by ring
      _ ≤ b⁻¹ * (b * (√b) * d ^ 3) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = b⁻¹ * b * ((√b) * d ^ 3) := by ring
      _ = (√b) * d ^ 3 := by rw [inv_mul_cancel₀ hb0.ne', one_mul]

theorem advection_mass_inner (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    (√b)⁻¹ * bandMass b d / R + √b * bandMass b d / R^2 ≤
      d/R + b*d/R^2 := by
  have hp := Real.sqrt_pos.mpr hb
  refine add_le_add ?_ ?_
  · apply div_le_div_of_nonneg_right _ hr.le
    exact (mul_le_mul_of_nonneg_left (bandMass_le hb hd) (inv_pos.mpr hp).le).trans_eq
      (by field_simp)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
    exact (mul_le_mul_of_nonneg_left (bandMass_le hb hd) hp.le).trans_eq
      (by rw [← mul_assoc,← sq,Real.sq_sqrt hb.le])

private theorem advection_outer (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    (√b)⁻¹ * bandMass b d / R * (1 + d⁻¹) ≤ 2 * (max 1 d / R) := by
  have hp := Real.sqrt_pos.mpr hb
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bandMass_le hb hd) (inv_pos.mpr hp).le) hr.le)
      (by positivity : 0 ≤ 1 + d⁻¹)).trans ?_
  rw [inv_mul_cancel_left₀ hp.ne', show d/R*(1+d⁻¹) = (d+1)/R by field_simp,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [le_max_left 1 d,le_max_right 1 d]) hr.le

theorem advection_large (hb : 0 < b) (hd : 0 < d) (R : ℝ) :
    √b * R^2 * bandPeak b d = b⁻¹ * R^2 / d^3 := by
  have hp := Real.sqrt_pos.mpr hb
  unfold bandPeak τ
  field_simp


private theorem advection_split (hb : 1 ≤ b) (hr : √b ≤ R) (hd : 0 < d) :
    (d ≤ R / √b →
      d ≤ R ∧
      (√b)⁻¹ * bandMass b d / R + √b * bandMass b d / R^2 ≤
        1 / √b + √b / R ∧
      (√b)⁻¹ * bandMass b d / R * (1 + d⁻¹) ≤ 2 * (1 / √b)) ∧
    (R / √b ≤ d → 1 ≤ min d R ∧ √b * R^2 * bandPeak b d ≤ √b/R) := by
  have hb' := zero_lt_one.trans_le hb
  have hr' := (Real.sqrt_pos.mpr hb').trans_le hr
  obtain ⟨h₁,h₂,hs,hl⟩ := adaptive_band hb hr hd
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := hs h
    have h' := (div_le_div_of_nonneg_right (le_max_right 1 d) hr'.le).trans ha
    exact ⟨h.trans h₂, (advection_mass_inner hb' hr' hd).trans (add_le_add h' hb),
      (advection_outer hb' hr' hd).trans (mul_le_mul_of_nonneg_left ha (by norm_num))⟩
  · intro h
    exact ⟨le_min (h₁.trans h) (h₁.trans h₂),(advection_large hb' hd R).le.trans (hl h)⟩

theorem radius_active {E : ℝ → ℝ} {t : ℝ} (he : ∀ t, 0 ≤ E t) (hc : 0 < c)
    (hb : 0 < b) (ha : 0 < a) (ht : 2 ≤ energyTime E b a t) :
    √(2*c^2 / a) * b ≤ shellRadius E c b a t := by
  have h : 2 * η b 0 ≤ energyTime E b a t := by simpa [η] using ht
  simpa using shellRadius_lower he hc hb ha h

private theorem advection_active_gain {E : ℝ → ℝ} {t : ℝ} (he : ∀ t, 0 ≤ E t) (hc : 0 < c)
    (hb : 0 < b) (ha : 0 < a) (ht : 2 ≤ energyTime E b a t) :
    √b / shellRadius E c b a t ≤ (√(2*c^2/a))⁻¹ * b^(-(1/2:ℝ)) := by
  refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (radius_active he hc hb ha ht)).trans_eq ?_
  rw [Real.rpow_neg hb.le,← Real.sqrt_eq_rpow]
  have hp := Real.sqrt_pos.mpr hb
  field_simp
  exact Real.sq_sqrt hb.le


end CriticalNS.Scale

end Shard_LocalAdvection

section Shard_LocalDyadic

/-! The stress coefficient on each band lies below two geometric curves. Summing the decreasing and increasing sides separately
yields total constant 2 + 8/7, independent of the ratio of maximum to minimum frequency. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b d D R : ℝ}

private theorem min_profiles (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    min (d/R) (R^2 / (b^2*d^3)) ≤ (√b)⁻¹ * R^(-(1/4:ℝ)) := by
  have hp : 0 < min (d/R) (R^2 / (b^2*d^3)) := lt_min (by positivity) (by positivity)
  apply (pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : 4 ≠ 0)).mp
  rw [pow_succ (min _ _)]
  refine (mul_le_mul (pow_le_pow_left₀ hp.le (min_le_left _ _) 3)
    (min_le_right _ _) hp.le (by positivity)).trans_eq ?_
  rw [mul_pow ((√b)⁻¹),inv_pow,show √b ^ 4 = b^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hb.le],
    ← Real.rpow_mul_natCast hr.le,show -(1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
  field_simp

private theorem linearStress_profiles (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ d/R ∧ linearStress b R d ≤ R^2 / (b^2*d^3) :=
  ⟨linearStress_le hb hr hd,linearStress_peak hb hr hd⟩


theorem sum_two_profiles {α : Type*} (I : Finset α) {f g u : α → ℝ} {A B M : ℝ}
    (hf : ∀ J : Finset α, J ⊆ I → (∀ j ∈ J, f j ≤ M) → ∑ j ∈ J, f j ≤ A*M)
    (hg : ∀ J : Finset α, J ⊆ I → (∀ j ∈ J, g j ≤ M) → ∑ j ∈ J, g j ≤ B*M)
    (hu : ∀ j ∈ I, u j ≤ f j ∧ u j ≤ g j) (hm : ∀ j ∈ I, min (f j) (g j) ≤ M) :
    ∑ j ∈ I, u j ≤ (A+B)*M := by
  rw [← Finset.sum_filter_add_sum_filter_not I (fun j => f j ≤ M),add_mul]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun j hj => (hu j (Finset.mem_filter.mp hj).1).1).trans ?_
    exact hf _ (Finset.filter_subset _ I) (fun _ hj => (Finset.mem_filter.mp hj).2)
  · refine (Finset.sum_le_sum fun j hj => (hu j (Finset.mem_filter.mp hj).1).2).trans ?_
    refine hg _ (Finset.filter_subset _ I) ?_
    intro j hj
    obtain ⟨hI,hf'⟩ := Finset.mem_filter.mp hj
    exact (min_le_iff.mp (hm j hI)).resolve_left hf'

theorem sum_linearStress (hb : 0 < b) (hr : 0 < R) (hD : 0 < D) (I : Finset ℕ) :
    (∑ i ∈ I, linearStress b R (wavelength D i)) ≤
      22/7 * ((√b)⁻¹ * R^(-(1/4:ℝ))) := by
  rw [show (22/7:ℝ) = 2/(2-1)+8/(8-1) by norm_num]
  refine sum_two_profiles I (f := fun i => wavelength D i/R)
    (g := fun i => R^2/(b^2*wavelength D i^3)) ?_ ?_
    (fun i _ => linearStress_profiles hb hr (wavelength_pos hD i))
    (fun i _ => min_profiles hb hr (wavelength_pos hD i))
  · intro J _ hJ
    exact sum_geometric_falling (by norm_num : (1:ℝ) < 2)
      (fun i => div_nonneg (wavelength_pos hD i).le hr.le)
      (fun i => by rw [wavelength_succ]; ring) (by positivity) hJ
  · intro J _ hJ
    exact sum_geometric_rising (by norm_num : (1:ℝ) < 8)
      (fun i => by have hi := wavelength_pos hD i; positivity)
      (fun i => by have hi := wavelength_pos hD i; rw [wavelength_succ]; field_simp; norm_num)
      (by positivity) hJ


private theorem linearStress_diff (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d / d ≤ d / R ∧
      linearStress b R d / d ≤ ((√b)⁻¹ * R^(-(1/4:ℝ))) / d := by
  refine ⟨?_,div_le_div_of_nonneg_right (linearStress_uniform hb hr hd) hd.le⟩
  refine (div_le_div_of_nonneg_right (linearStress_mass hb hr hd) hd.le).trans ?_
  rw [show d^2 * sigma d / R / d = d/R * sigma d by field_simp]
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

private theorem sum_linearStress_diff (hb : 0 < b) (hr : 0 < R) (hD : 0 < D) (I : Finset ℕ) :
    (∑ i ∈ I, linearStress b R (wavelength D i) / wavelength D i) ≤
      4 * √(((√b)⁻¹ * R^(-(1/4:ℝ)))/R) := by
  let M := (√b)⁻¹ * R^(-(1/4:ℝ))
  have hM : 0 < M := by unfold M; positivity
  change _ ≤ 4 * √(M/R)
  rw [show (4:ℝ) = 2/(2-1)+2/(2-1) by norm_num]
  refine sum_two_profiles I (f := fun i => wavelength D i/R) (g := fun i => M/wavelength D i)
    ?_ ?_ (fun i _ => linearStress_diff hb hr (wavelength_pos hD i)) ?_
  · intro J _ hJ
    exact sum_geometric_falling (by norm_num : (1:ℝ) < 2)
      (fun i => div_nonneg (wavelength_pos hD i).le hr.le)
      (fun i => by rw [wavelength_succ]; ring) (by positivity) hJ
  · intro J _ hJ
    exact sum_geometric_rising (by norm_num : (1:ℝ) < 2)
      (fun i => div_nonneg hM.le (wavelength_pos hD i).le)
      (fun i => by have hi := wavelength_pos hD i; rw [wavelength_succ]; field_simp)
      (by positivity) hJ
  · intro i _
    have hi := wavelength_pos hD i
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    refine (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (by positivity)
      (by positivity)) (by positivity)).trans_eq ?_
    change wavelength D i/R * (M/wavelength D i) = M/R
    field_simp

theorem sum_linearForce (hb : 0 < b) (hr : 0 < R) (hD : 0 < D) (I : Finset ℕ) :
    let M := (√b)⁻¹ * R^(-(1/4:ℝ))
    (∑ i ∈ I, linearForce b R (wavelength D i)) ≤
      (22/7*M) / R + min (I.card / R) (4 * √(M/R)) := by
  intro M
  simp only [linearForce_eq,mul_add,← div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_div]
  refine add_le_add (div_le_div_of_nonneg_right (sum_linearStress hb hr hD I) hr.le)
    (le_min ?_ (sum_linearStress_diff hb hr hD I))
  calc
    _ ≤ ∑ _i ∈ I, (1:ℝ)/R := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := wavelength_pos hD i
      exact (div_le_div_of_nonneg_right (linearStress_le hb hr hi) hi.le).trans_eq (by field_simp)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]


end CriticalNS.Scale

end Shard_LocalDyadic

section Shard_InnerDifference

/-! Projection difference on the closed ball of layer 8. For any 8 < a < 13, local remainder and global mass are priced separately. -/
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

variable [CriticalNS.Scale.Exponents] {D R a : ℝ} {z : Slice} {x : Torus}

@[expose] def innerWidth (n : ℕ) (a : ℝ) := (a-8)*zeta n

@[expose] def innerFarCost (n : ℕ) (a : ℝ) :=
  projectionScale (innerWidth n a)⁻¹ * innerInputCost n / (innerWidth n a)^3

@[expose] def innerNearCost (n : ℕ) (a : ℝ) :=
  remainderScale (innerWidth n a)⁻¹ * (innerWidth n a)^2 * (4*√3 * innerJetCost n a 2)

@[expose] def innerDiffCost (n : ℕ) (a : ℝ) := innerFarCost n a + innerNearCost n a

private theorem innerWidth_pos (n : ℕ) (ha : 8 < a) : 0 < innerWidth n a :=
  mul_pos (sub_pos.mpr ha) (zeta_pos n)

private theorem innerFarCost_nonneg (n : ℕ) (ha : 8 < a) : 0 ≤ innerFarCost n a := by
  have hw := innerWidth_pos n ha
  exact div_nonneg (mul_nonneg (projectionScale_nonneg (by positivity))
    (innerInputCost_nonneg _)) (by positivity)

private theorem innerNearCost_nonneg (n : ℕ) (ha : 8 < a) (ha' : a < 13) : 0 ≤ innerNearCost n a := by
  have hw := innerWidth_pos n ha
  exact mul_nonneg (mul_nonneg (remainderScale_nonneg (by positivity)) (sq_nonneg _))
    (mul_nonneg (by positivity) (innerJetCost_nonneg n (by linarith) ha' 2))

private theorem innerDiffCost_nonneg (n : ℕ) (ha : 8 < a) (ha' : a < 13) : 0 ≤ innerDiffCost n a :=
  add_nonneg (innerFarCost_nonneg n ha) (innerNearCost_nonneg n ha ha')

private theorem innerWidth_small (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (ha : 8 < a) (ha' : a < 13) :
    innerWidth n a * R / D < 1/2 := by
  have hw := (layer_width n hR (by norm_num : (0:ℝ) ≤ 8) ha (by linarith)).2
  exact (div_le_div_of_nonneg_right hw (by linarith : 0 ≤ D)).trans_lt
    (layer_small n hR hD (by norm_num) (by norm_num))

private theorem innerWidth_cover (n : ℕ) (hd : 0 < D) (hx : D * flatDist x 0 ≤ layer n R 8)
    {y : Torus} (hy : D * flatDist y x < innerWidth n a * R) :
    D * flatDist y 0 ≤ layer n R a := by
  unfold innerWidth at hy
  linarith [layer_gap n R 8 a, mul_le_mul_of_nonneg_left (flatDist_triangle y x 0) hd.le]

private theorem innerInput_physical_mass (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    physicalL1 D (innerInput n hR hD z) ≤ innerInputCost n * physicalL1 D z := by
  have hd : 0 < D := by linarith
  unfold physicalL1
  exact (mul_le_mul_of_nonneg_left (innerInput_mass n hR hD hz)
    (by positivity : 0 ≤ D^3)).trans_eq (mul_left_comm _ _ _)

private theorem innerdiff_input (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 8 < a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R 8) :
    ‖leray (innerInput n hR hD z) x‖ + R * ‖spatialGradient D (leray (innerInput n hR hD z)) x‖ ≤
      innerDiffCost n a * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have hw := innerWidth_pos n ha
  have hJ := innerJetCost_nonneg n (by linarith) ha' 2
  have hZ : 0 ≤ physicalL1 D z :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have h := leray_local_physical (x := x) hd hR.le (mul_pos hw hR) (innerWidth_small n hR hD ha ha')
    (innerInput_smooth n hR hD hz)
    (by positivity : 0 ≤ 4*√3 * innerJetCost n a 2 / R^5 * physicalL1 D z)
    (fun y hy => innerInput_laplacian_bound n hR hD hz (by linarith) ha'
      (innerWidth_cover n hd hx hy))
  rw [show R / (innerWidth n a * R) = (innerWidth n a)⁻¹ by field_simp] at h
  refine (h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (innerInput_physical_mass n hR hD hz)
      (by positivity : 0 ≤ (innerWidth n a * R)^3))
    (projectionScale_nonneg (by positivity))) le_rfl)).trans_eq ?_
  rw [innerDiffCost,innerFarCost,innerNearCost,add_mul]
  congr 1 <;> field_simp

private theorem leray_innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    leray (innerInput n hR hD z) = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) z) - leray z := by
  have hd : 0 < D := by linarith
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  exact leray_sub (unitLocal_smooth (div_pos hR hd) h₀ (layer_small n hR hD (by norm_num) (by norm_num))
    (layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num))
    (layerCut_outside n hR hd (by norm_num)) hz) hz

private theorem innerdiff_of_layer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (ha : 8 < a) (ha' : a < 13)
    (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤ innerDiffCost n a * (physicalL1 D z / R^3) := by
  have h := innerdiff_input n hR hD hz ha ha' hx
  rw [leray_innerInput n hR hD hz,hp] at h
  exact h

private theorem innerdiff (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤ innerDiffCost n 11 * (physicalL1 D z / R^3) :=
  innerdiff_of_layer n hR hD hz hp (by norm_num) (by norm_num) hx

private theorem innerdiff_of_mass (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8)
    {N : ℝ} (hN : physicalL1 D z ≤ N) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤ innerDiffCost n 11 * (N / R^3) :=
  (innerdiff n hR hD hz hp hx).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hN (by positivity)) (innerDiffCost_nonneg n (by norm_num) (by norm_num)))
end CriticalNS.Fourier

end Shard_InnerDifference

section Shard_AdvectionBalance

/-! Choose the threshold at the intersection of the short- and long-band scaling curves on the positive half-line. Retain the full denominator and active-radius dependence alongside separate exponents. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal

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
  set u := b ^ ((1 : ℝ) / 4)
  set v := (R + b) ^ ((1 : ℝ) / 4)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have huv : (b * (R + b)) ^ ((1 : ℝ) / 4) = u * v := mul_rpow hb.le hRb.le
  have hu4 : u ^ 4 = b := by rw [← rpow_mul_natCast hb.le]; norm_num
  have hv4 : v ^ 4 = R + b := by rw [← rpow_mul_natCast hRb.le]; norm_num
  have hv3 : (R + b) ^ ((3 : ℝ) / 4) = v ^ 3 := by
    symm; rw [← rpow_mul_natCast hRb.le]; norm_num
  have hX_pos : 0 < X := by positivity
  have hX_eq : X = R / (u * v) := by simp only [X, huv]
  have hPX : P X = (R + b) ^ ((3 : ℝ) / 4) / (R * b ^ ((1 : ℝ) / 4)) := by
    change (1 / R + b / R ^ 2) * X = (R + b) ^ ((3 : ℝ) / 4) / (R * u)
    rw [hX_eq, hv3]; field_simp; linarith
  have hPQ : P X = Q X := by
    rw [hPX, hv3]
    change v ^ 3 / (R * u) = b⁻¹ * R ^ 2 / X ^ 3
    rw [hX_eq]; field_simp; linarith
  refine ⟨hX_pos, hPQ, hPX, ?_⟩
  rcases le_total d X with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))
  · have hQd : Q d ≤ Q X :=
      (div_le_div_iff₀ (pow_pos hd 3) (pow_pos hX_pos 3)).mpr
        (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    exact (min_le_right _ _).trans (hQd.trans hPQ.symm.le)

private theorem crossing_margin {b R : ℝ} (hb : 0 < b) (hr : 0 < R) :
    (R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)) ≤
      (b*R)^(-(1:ℝ)/4) + Real.sqrt b/R := by
  have hRb : 0 < R + b := by linarith
  have hx0 : 0 < R / (R + b) := div_pos hr hRb
  have hx1 : R / (R + b) ≤ 1 := (div_le_one hRb).mpr (by linarith)
  have hy0 : 0 < b / (R + b) := div_pos hb hRb
  have hy1 : b / (R + b) ≤ 1 := (div_le_one hRb).mpr (by linarith)
  have hpow_x : R / (R + b) ≤ (R / (R + b)) ^ ((3:ℝ)/4) := by
    simpa using rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num : (3:ℝ)/4 ≤ 1)
  have hpow_y : b / (R + b) ≤ (b / (R + b)) ^ ((3:ℝ)/4) := by
    simpa using rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num : (3:ℝ)/4 ≤ 1)
  have hsum : 1 ≤ (R ^ ((3:ℝ)/4) + b ^ ((3:ℝ)/4)) / (R + b) ^ ((3:ℝ)/4) := by
    have h1 : 1 = R / (R + b) + b / (R + b) := by field_simp
    rw [h1, add_div, ← div_rpow hr.le hRb.le, ← div_rpow hb.le hRb.le]
    linarith
  have hsub : (R + b) ^ ((3:ℝ)/4) ≤ R ^ ((3:ℝ)/4) + b ^ ((3:ℝ)/4) := by
    exact ( one_le_div (rpow_pos_of_pos hRb _) ).mp hsum
  have hden : 0 < R * b ^ ((1:ℝ)/4) := by positivity
  rw [div_le_iff₀ hden]
  calc
    (R + b) ^ ((3:ℝ)/4) ≤ R ^ ((3:ℝ)/4) + b ^ ((3:ℝ)/4) := hsub
    _ = ((b * R) ^ (-(1:ℝ)/4) + Real.sqrt b / R) * (R * b ^ ((1:ℝ)/4)) := by
      have hterm1 : (b * R) ^ (-(1:ℝ)/4) * (R * b ^ ((1:ℝ)/4)) = R ^ ((3:ℝ)/4) := by
        rw [mul_rpow hb.le hr.le]
        calc
          b ^ (-(1:ℝ)/4) * R ^ (-(1:ℝ)/4) * (R * b ^ ((1:ℝ)/4))
              = (b ^ (-(1:ℝ)/4) * b ^ ((1:ℝ)/4)) * (R ^ (-(1:ℝ)/4) * R ^ (1:ℝ)) := by
                rw [rpow_one]; ring
          _ = 1 * R ^ ((3:ℝ)/4) := by
            rw [← rpow_add hb, ← rpow_add hr]
            norm_num
          _ = R ^ ((3:ℝ)/4) := one_mul _
      have hterm2 : (Real.sqrt b / R) * (R * b ^ ((1:ℝ)/4)) = b ^ ((3:ℝ)/4) := by
        rw [sqrt_eq_rpow]
        calc
          (b ^ ((1:ℝ)/2) / R) * (R * b ^ ((1:ℝ)/4))
              = b ^ ((1:ℝ)/2) * b ^ ((1:ℝ)/4) := by
                field_simp [hr.ne']
          _ = b ^ ((3:ℝ)/4) := by
            rw [← rpow_add hb]
            norm_num
      linarith

theorem crossing_in_window {b R : ℝ} (hb : 1 ≤ b) (hr : 2 * √b ≤ R) :
    let X := R / (b*(R+b))^((1:ℝ)/4)
    1 ≤ X ∧ X ≤ R ∧ (X^4*b*(R+b) = R^4) := by
  intro X
  have hb0 : 0 ≤ b := by linarith
  have hsqrt : 1 ≤ √b := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt hb
  have hR2 : 2 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have h4b : 4 * b ≤ R ^ 2 := by
    have hsq : (2 * √b) ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_nonneg (R - 2 * √b), sqrt_nonneg b]
    have h4 : (2 * √b) ^ 2 = 4 * b := by
      calc (2 * √b) ^ 2 = 4 * (√b) ^ 2 := by ring
      _ = 4 * b := by rw [sq_sqrt hb0]
    linarith
  have hbR : 8 * (b * R) ≤ R ^ 4 := by
    have h2R : 2 * R ≤ R ^ 2 := by nlinarith
    calc 8 * (b * R) = (4 * b) * (2 * R) := by ring
    _ ≤ R ^ 2 * R ^ 2 := mul_le_mul h4b h2R (by positivity) (by positivity)
    _ = R ^ 4 := by ring
  have hbb : 16 * (b * b) ≤ R ^ 4 := by
    calc 16 * (b * b) = (4 * b) * (4 * b) := by ring
    _ ≤ R ^ 2 * R ^ 2 := mul_le_mul h4b h4b (by positivity) (by positivity)
    _ = R ^ 4 := by ring
  have hprod_le : b * (R + b) ≤ R ^ 4 := by
    have hR4_pos : 0 ≤ R ^ 4 := by positivity
    have hexp : b * (R + b) = b * R + b * b := by ring
    linarith
  have hprod_ge : 1 ≤ b * (R + b) := by nlinarith
  have hprod_pos : 0 < b * (R + b) := by linarith
  set D := (b * (R + b)) ^ ((1 : ℝ) / 4)
  have hD_pos : 0 < D := by positivity
  have hD4 : D ^ 4 = b * (R + b) := by
    rw [← rpow_natCast D 4, ← rpow_mul (le_of_lt hprod_pos)]
    have h14 : ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 := by ring
    rw [h14, rpow_one]
  have hD_ge_one : 1 ≤ D := one_le_rpow hprod_ge (by linarith)
  have hD_le_R : D ≤ R := by
    have hR4_eq : (R ^ 4) ^ ((1 : ℝ) / 4) = R := by
      have hR4_nonneg : 0 ≤ R := le_of_lt hR0
      rw [← rpow_natCast R 4, ← rpow_mul hR4_nonneg]
      have h41 : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by ring
      rw [h41, rpow_one]
    calc D ≤ (R ^ 4) ^ ((1 : ℝ) / 4) := rpow_le_rpow (le_of_lt hprod_pos) hprod_le (by linarith)
    _ = R := hR4_eq
  refine ⟨?_, ?_, ?_⟩
  · change 1 ≤ R / D
    rwa [one_le_div hD_pos]
  · change R / D ≤ R
    exact div_le_self (le_of_lt hR0) hD_ge_one
  · change (R / D) ^ 4 * b * (R + b) = R ^ 4
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    calc (R / D) ^ 4 * b * (R + b)
      _ = (R / D) ^ 4 * (b * (R + b)) := by ring
      _ = (R / D) ^ 4 * D ^ 4 := by rw [hD4]
      _ = R ^ 4 := by field_simp

theorem active_crossing_bound {b R κ : ℝ} (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R) :
    (R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)) ≤
    ((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹ := by
  have hkb : 0 < κ * b := by positivity
  have hR : 0 < R := lt_of_lt_of_le hkb hr
  have hRb_div : (R + b) / R ≤ (κ + 1) / κ := by
    rw [div_le_div_iff₀ hR hk]
    nlinarith
  have hpow1 : ((R + b) / R) ^ ((3 : ℝ) / 4) ≤ ((κ + 1) / κ) ^ ((3 : ℝ) / 4) :=
    rpow_le_rpow (by positivity) hRb_div (by norm_num)
  have hpow2 : (κ * b) ^ ((1 : ℝ) / 4) ≤ R ^ ((1 : ℝ) / 4) :=
    rpow_le_rpow hkb.le hr (by norm_num)
  have h_lhs : (R + b) ^ ((3 : ℝ) / 4) / R =
      ((R + b) / R) ^ ((3 : ℝ) / 4) / R ^ ((1 : ℝ) / 4) := by
    have hRsplit : R = R ^ ((3 : ℝ) / 4) * R ^ ((1 : ℝ) / 4) := by
      rw [← rpow_add hR]
      norm_num
    rw [div_rpow (by positivity) hR.le]
    nth_rw 2 [hRsplit]
    rw [← div_div]
  have h_rhs : ((κ + 1) / κ) ^ ((3 : ℝ) / 4) / (κ * b) ^ ((1 : ℝ) / 4) / b ^ ((1 : ℝ) / 4) =
      ((κ + 1) ^ ((3 : ℝ) / 4) / κ) * (√b)⁻¹ := by
    have hksplit : κ ^ ((3 : ℝ) / 4) * κ ^ ((1 : ℝ) / 4) = κ := by
      rw [← rpow_add hk]
      norm_num
    have hbsplit : b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) = √b := by
      rw [← rpow_add hb, sqrt_eq_rpow]
      norm_num
    have hdenom : κ ^ ((3 : ℝ) / 4) * (κ ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) =
        κ * √b := by
      calc κ ^ ((3 : ℝ) / 4) * (κ ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4))
          = (κ ^ ((3 : ℝ) / 4) * κ ^ ((1 : ℝ) / 4)) * (b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) := by ring
        _ = κ * √b := by rw [hksplit, hbsplit]
    rw [div_rpow (by positivity) hk.le, mul_rpow hk.le hb.le, div_div, div_div, hdenom,
      ← div_div, div_eq_mul_inv]
  have h_mono : ((R + b) / R) ^ ((3 : ℝ) / 4) / R ^ ((1 : ℝ) / 4) ≤
      ((κ + 1) / κ) ^ ((3 : ℝ) / 4) / (κ * b) ^ ((1 : ℝ) / 4) :=
    div_le_div₀ (by positivity) hpow1 (by positivity) hpow2
  calc (R + b) ^ ((3 : ℝ) / 4) / (R * b ^ ((1 : ℝ) / 4))
      = ((R + b) ^ ((3 : ℝ) / 4) / R) / b ^ ((1 : ℝ) / 4) := by rw [div_div]
    _ = (((R + b) / R) ^ ((3 : ℝ) / 4) / R ^ ((1 : ℝ) / 4)) / b ^ ((1 : ℝ) / 4) := by rw [h_lhs]
    _ ≤ (((κ + 1) / κ) ^ ((3 : ℝ) / 4) / (κ * b) ^ ((1 : ℝ) / 4)) / b ^ ((1 : ℝ) / 4) :=
        div_le_div_of_nonneg_right h_mono (by positivity)
    _ = ((κ + 1) ^ ((3 : ℝ) / 4) / κ) * (√b)⁻¹ := h_rhs

end CriticalNS.Scale

end Shard_AdvectionBalance

section Shard_InnerDecay

/-! Integrate the projected test kernel along the segment first, avoiding charging the full cost of the cutoff gradient to the global mass. -/
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

variable {D R a : ℝ} {z : Slice} {x : Torus}

@[expose] def innerSlope (a : ℝ) := (a-8) * Radial.cost 1 / 4

private theorem innerSlope_nonneg (ha : 8 < a) : 0 ≤ innerSlope a :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) (Radial.cost_nonneg _)) (by norm_num)

variable [CriticalNS.Scale.Exponents]

@[expose] def innerRayCost (n : ℕ) (a : ℝ) :=
  meanScale (rayCost (innerSlope a)) (innerWidth n a)⁻¹ / (innerWidth n a)^3

@[expose] def innerDecayCost (n : ℕ) (a : ℝ) := innerRayCost n a + innerNearCost n a

private theorem innerRayCost_nonneg (n : ℕ) (ha : 8 < a) : 0 ≤ innerRayCost n a := by
  have hw := innerWidth_pos n ha
  exact div_nonneg (add_nonneg (rayCost_nonneg weight_smooth weight_tsupport.subset
    (innerSlope_nonneg ha)) (mul_nonneg (by positivity) (norm_nonneg _))) (by positivity)

private theorem innerDecayCost_nonneg (n : ℕ) (ha : 8 < a) (ha' : a < 13) : 0 ≤ innerDecayCost n a :=
  add_nonneg (innerRayCost_nonneg n ha) (innerNearCost_nonneg n ha ha')

private theorem innerSlope_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (ha : 8 < a) (y : Torus) :
    innerWidth n a * R / D * ‖gradientX (layerCut n D R 13 17) y‖ ≤ innerSlope a := by
  have hd : 0 < D := by linarith
  have hh := layerCut_gradient n hR hD (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) y
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_le_iff₀ hd] at hh
  have ht := div_pos (mul_pos (innerWidth_pos n ha) hR) hd
  refine (mul_le_mul_of_nonneg_left hh ht.le).trans_eq ?_
  have hz := zeta_pos n
  rw [layerCutCost,layerFactor,innerSlope,innerWidth,pow_one]
  norm_num
  field_simp

private theorem innerRay_radius (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hx : D * flatDist x 0 ≤ layer n R 8) : layer n R 17 / D + flatDist x 0 < 1/2 := by
  have hd : 0 < D := by linarith
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hd]
  linarith [(layer_range n hR (i := 17) (by norm_num) (by norm_num)).2,
    (layer_range n hR (i := 8) (by norm_num) (by norm_num)).2]

private theorem innerInput_mean (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 8 < a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R 8)
    (K : Vec → ℝ) (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    ‖mean K (innerWidth n a * R / D) (leray (innerInput n hR hD z)) x‖ ≤
      rayCost (innerSlope a) K * (physicalL1 D z / (innerWidth n a * R)^3) := by
  have hd : 0 < D := by linarith
  have hw := innerWidth_pos n ha
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hχ := layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)
  refine (norm_mean_leray_unitLocal_sub (div_pos hR hd) h₀ (layer_small n hR hD
    (by norm_num) (by norm_num)) (div_pos (mul_pos hw hR) hd) (innerWidth_small n hR hD ha ha')
    hK hs (innerRay_radius n hR hD hx) hχ (layerCut_outside n hR hd (by norm_num))
    (cutoff_mem _ _ _) (innerSlope_nonneg ha) (innerSlope_le n hR hD ha) hz).trans_eq ?_
  rw [physicalL1,div_pow]
  field_simp

private theorem innerdiff_decay_input (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 8 < a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R 8) :
    ‖leray (innerInput n hR hD z) x‖ + R * ‖spatialGradient D (leray (innerInput n hR hD z)) x‖ ≤
      innerDecayCost n a * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have hw := innerWidth_pos n ha
  have hJ := innerJetCost_nonneg n (by linarith) ha' 2
  have hZ : 0 ≤ physicalL1 D z :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have h := local_of_means_all (x := x) (C := rayCost (innerSlope a)) hd hR.le (mul_pos hw hR)
    (smooth_leray (innerInput_smooth n hR hD hz))
    (by positivity : 0 ≤ physicalL1 D z / (innerWidth n a * R)^3)
    (by positivity : 0 ≤ 4*√3 * innerJetCost n a 2 / R^5 * physicalL1 D z)
    (fun y hy => innerInput_laplacian_bound n hR hD hz (by linarith) ha'
      (innerWidth_cover n hd hx hy)) (innerInput_mean n hR hD hz ha ha' hx)
  rw [show R / (innerWidth n a * R) = (innerWidth n a)⁻¹ by field_simp] at h
  refine h.trans_eq ?_
  rw [innerDecayCost,innerRayCost,innerNearCost,add_mul]
  congr 1 <;> field_simp

private theorem innerdiff_decay (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (ha : 8 < a) (ha' : a < 13)
    (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤ innerDecayCost n a * (physicalL1 D z / R^3) := by
  have h := innerdiff_decay_input n hR hD hz ha ha' hx
  rw [leray_innerInput n hR hD hz,hp] at h
  exact h
end CriticalNS.Fourier

end Shard_InnerDecay

section Shard_InnerDecayScale

/-! Two refined constants and a uniform quartic inverse-width bound at layer 11. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

@[expose] def innerSpan (n : ℕ) := 1/16 + layerRatio n 17

@[expose] def jetLeading : ℝ := Radial.cost 1 / 2 * ((13/32)^4/4) *
    ((13/16)*densityTop 2 + 2*densityTop 1)

private theorem innerSpan_bounds (n : ℕ) : innerSpan n ∈ Ico (0:ℝ) (13/16) := by
  have h := layerRatio_mem n (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  unfold innerSpan
  constructor <;> linarith [h.1,h.2]

private theorem innerGap_eleven (n : ℕ) : innerGap n 11 = 2*zeta n / innerSpan n := by
  rw [innerGap,innerSpan]
  norm_num

private theorem innerWidth_eleven (n : ℕ) : innerWidth n 11 = 3*zeta n := by
  rw [innerWidth]
  norm_num

private theorem innerCutCost_one (n : ℕ) :
    layerCutCost n 13 17 1 = Radial.cost 1 / (4*zeta n) := by
  rw [layerCutCost,layerFactor,pow_one,← div_eq_mul_inv]
  norm_num

private theorem gapMoment_eleven (n : ℕ) :
    (zeta n)^4 * gapMoment id (innerGap n 11) 2 =
      (innerSpan n/2)^4 / 4 - zeta n * (innerSpan n/2)^3 / 3 + (zeta n)^4 / 12 := by
  obtain ⟨hδ,h₁⟩ := innerGap_mem n (by norm_num : (0:ℝ) ≤ 11) (by norm_num)
  have hz := zeta_pos n
  have hs := (innerSpan_bounds n).1
  rw [gapMoment_id hδ h₁,innerGap_eleven,inverseMoment,inverseMoment]
  norm_num
  field_simp
  ring

private theorem gapMoment_eleven_le (n : ℕ) :
    (zeta n)^4 * gapMoment id (innerGap n 11) 2 ≤ (13/32)^4 / 4 := by
  obtain ⟨hδ,h₁⟩ := innerGap_mem n (by norm_num : (0:ℝ) ≤ 11) (by norm_num)
  obtain ⟨hs,hs'⟩ := innerSpan_bounds n
  have hz := zeta_pos n
  have hw (t : ℝ) (ht : t ∈ Icc 0 1) : ‖id t‖ ≤ 1 := by
    rw [id_eq,Real.norm_of_nonneg ht.1]
    exact ht.2
  refine (mul_le_mul_of_nonneg_left (gapMoment_le continuous_id hw hδ h₁ 2)
    (pow_nonneg hz.le _)).trans ?_
  rw [innerGap_eleven]
  norm_num
  calc
    _ = (innerSpan n/2)^4 / 4 - (zeta n)^4 / 4 := by field_simp
    _ ≤ (innerSpan n/2)^4 / 4 := sub_le_self _ (by positivity)
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ innerSpan n/2)
        (by linarith : innerSpan n/2 ≤ (13:ℝ)/32) 4
      linarith

theorem jetLeading_nonneg : 0 ≤ jetLeading := by
  have hc := Radial.cost_nonneg 1
  have h₁ := densityTop_nonneg 1
  have h₂ := densityTop_nonneg 2
  unfold jetLeading
  positivity

private theorem innerJet_scaled (n : ℕ) :
    (zeta n)^5 * innerJetCost n 11 2 = Radial.cost 1 / 2 *
      ((zeta n)^4 * gapMoment id (innerGap n 11) 2) *
      (innerSpan n * densityTop 2 + 2*densityTop 1) := by
  have hz := zeta_pos n
  rw [innerJetCost,innerCutCost_one,gapCost,innerSpan]
  norm_num
  field_simp
  ring

private theorem innerJet_scaled_le (n : ℕ) : (zeta n)^5 * innerJetCost n 11 2 ≤ jetLeading := by
  obtain ⟨hs,hs'⟩ := innerSpan_bounds n
  have hc := Radial.cost_nonneg 1
  have h₁ := densityTop_nonneg 1
  have h₂ := densityTop_nonneg 2
  rw [innerJet_scaled,jetLeading]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (gapMoment_eleven_le n) (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_right hs'.le h₂) le_rfl) (by positivity) (by positivity)

@[expose] def innerRayLeading (s : ℝ) :=
  s * rayCost (innerSlope 11) weight / 27 + ‖meanColumn (rayCost (innerSlope 11))‖ / 81

@[expose] def innerNearFactor (s : ℝ) :=
  4*√3 * ((9/2)*s*mass potential + 3*‖remainderColumn‖)

@[expose] def innerDecayLeading : ℝ := innerRayLeading (1/160) + innerNearFactor (1/160) * jetLeading

private theorem innerRayLeading_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ innerRayLeading s := by
  have hr := rayCost_nonneg weight_smooth weight_tsupport.subset
    (innerSlope_nonneg (by norm_num : (8:ℝ) < 11))
  unfold innerRayLeading
  positivity

private theorem innerNearFactor_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ innerNearFactor s := by
  have hm := mass_nonneg potential
  unfold innerNearFactor
  positivity

private theorem innerDecayLeading_nonneg : 0 ≤ innerDecayLeading :=
  add_nonneg (innerRayLeading_nonneg (by norm_num))
    (mul_nonneg (innerNearFactor_nonneg (by norm_num)) jetLeading_nonneg)

private theorem innerRay_scaled (n : ℕ) :
    (zeta n)^4 * innerRayCost n 11 = innerRayLeading (zeta n) := by
  have hz := zeta_pos n
  rw [innerRayCost,innerWidth_eleven,meanScale,innerRayLeading]
  field_simp
  ring

private theorem innerNear_scaled (n : ℕ) :
    (zeta n)^4 * innerNearCost n 11 = innerNearFactor (zeta n) * ((zeta n)^5 * innerJetCost n 11 2) := by
  have hz := zeta_pos n
  rw [innerNearCost,innerWidth_eleven,remainderScale,innerNearFactor]
  field_simp
  ring

private theorem innerDecay_scaled (n : ℕ) :
    (zeta n)^4 * innerDecayCost n 11 =
      innerRayLeading (zeta n) + innerNearFactor (zeta n) * ((zeta n)^5 * innerJetCost n 11 2) := by
  rw [innerDecayCost,mul_add,innerRay_scaled,innerNear_scaled]

private theorem innerDecay_scaled_le (n : ℕ) : (zeta n)^4 * innerDecayCost n 11 ≤ innerDecayLeading := by
  have hs := Scale.zeta_small n
  have hz := zeta_pos n
  have hm := mass_nonneg potential
  have hr := rayCost_nonneg weight_smooth weight_tsupport.subset
    (innerSlope_nonneg (by norm_num : (8:ℝ) < 11))
  have hJ := innerJetCost_nonneg n (by norm_num : (0:ℝ) ≤ 11) (by norm_num) 2
  rw [innerDecay_scaled,innerDecayLeading]
  refine add_le_add ?_ (mul_le_mul ?_ (innerJet_scaled_le n) (by positivity)
    (innerNearFactor_nonneg (by norm_num)))
  · unfold innerRayLeading
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hr) (by norm_num)) le_rfl
  · unfold innerNearFactor
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) hm) le_rfl) (by positivity)

private theorem innerDecayCost_le (n : ℕ) : innerDecayCost n 11 ≤ innerDecayLeading * (zeta n)⁻¹^4 := by
  have hz := zeta_pos n
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact innerDecay_scaled_le n

private theorem innerDecayCost_le_m {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    innerDecayCost n 11 ≤ innerDecayLeading * Scale.zetaInvScale^4 * Scale.m N n ^ 8 := by
  have hz := zeta_pos n
  refine ((innerDecayCost_le n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Scale.inv_zeta_le hN n) 4) innerDecayLeading_nonneg)).trans_eq ?_
  ring
end CriticalNS.Fourier

end Shard_InnerDecayScale

section Shard_InnerComponents

/-! On layer 8, the velocity difference requires only the cubed inverse width, while the physical gradient loses one additional power. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

variable {D R : ℝ} {z : Slice} {x : Torus}

@[expose] def innerVelocityFactor (J : ℝ) :=
  rayCost (innerSlope 11) weight / 27 + 18*√3 * mass potential * J

@[expose] def innerGradientFactor (J : ℝ) :=
  ‖meanColumn (rayCost (innerSlope 11))‖ / 81 + 12*√3 * ‖remainderColumn‖ * J

theorem innerVelocityFactor_nonneg {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ innerVelocityFactor J := by
  have hr := rayCost_nonneg weight_smooth weight_tsupport.subset
    (innerSlope_nonneg (by norm_num : (8:ℝ) < 11))
  have hm := mass_nonneg potential
  unfold innerVelocityFactor
  positivity

theorem innerGradientFactor_nonneg {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ innerGradientFactor J := by
  unfold innerGradientFactor
  positivity

private theorem innerDecayLeading_eq : innerDecayLeading =
    (1/160)*innerVelocityFactor jetLeading + innerGradientFactor jetLeading := by
  unfold innerDecayLeading innerVelocityFactor innerGradientFactor innerRayLeading innerNearFactor
  ring

private theorem innerComponents_scaled (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (innerInput n hR hD z)
    let J := (zeta n)^5 * innerJetCost n 11 2
    (zeta n)^3 * ‖d x‖ ≤ innerVelocityFactor J * (physicalL1 D z / R^3) ∧
    (zeta n)^4 * (R*‖spatialGradient D d x‖) ≤ innerGradientFactor J * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have ha : (8:ℝ) < 11 := by norm_num
  have ha' : (11:ℝ) < 13 := by norm_num
  have hp := zeta_pos n
  have hw := innerWidth_pos n ha
  have hJ := innerJetCost_nonneg n (by norm_num : (0:ℝ) ≤ 11) ha' 2
  have hZ : 0 ≤ physicalL1 D z :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have ht := div_pos (mul_pos hw hR) hd
  have hU := smooth_leray (innerInput_smooth n hR hD hz)
  have hl (y : Torus) (hy : flatDist y x < innerWidth n 11 * R / D) :=
    innerInput_laplacian_bound n hR hD hz (by norm_num) ha'
      (innerWidth_cover n hd hx ((lt_div_iff₀' hd).mp hy))
  have hc := innerInput_mean n hR hD hz ha ha' hx
  dsimp only
  constructor
  · have h := (norm_slice_le_mean hU ht hl).trans (add_le_add
      (hc _ weight_smooth weight_tsupport.subset) le_rfl)
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le 3)).trans_eq ?_
    rw [innerVelocityFactor,innerWidth_eleven]
    field_simp
    ring
  · have h := gradient_of_means (C := rayCost (innerSlope 11)) hd ht hU
      (by positivity : 0 ≤ physicalL1 D z / (innerWidth n 11 * R)^3)
      (by positivity : 0 ≤ D^2 * (4*√3 * innerJetCost n 11 2 / R^5 * physicalL1 D z))
      hl (fun _ => hc _ (contDiff_dir _ weight_smooth)
        ((tsupport_dir _ _).trans weight_tsupport.subset))
    rw [innerWidth_eleven,mul_div_cancel₀ _ hd.ne'] at h
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (zeta n)^3/3)).trans_eq ?_)
    · exact le_of_eq (by ring)
    · rw [innerGradientFactor]
      field_simp
      ring

theorem innerComponents (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ ≤ innerVelocityFactor jetLeading * (zeta n)⁻¹^3 * (physicalL1 D z / R^3) ∧
    R * ‖spatialGradient D d x‖ ≤
      innerGradientFactor jetLeading * (zeta n)⁻¹^4 * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have hs := zeta_pos n
  have hZ : 0 ≤ physicalL1 D z / R^3 :=
    div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
  have h := innerComponents_scaled n hR hD hz hx
  dsimp only at h ⊢
  rw [leray_innerInput n hR hD hz,hp] at h
  constructor
  · rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact h.1.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (innerJet_scaled_le n)
        (mul_nonneg (by positivity) (mass_nonneg _)))) hZ)
  · rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact h.2.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (innerJet_scaled_le n) (by positivity))) hZ)

private theorem innerComponents_m {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hz : SmoothSlice z) (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8)
    {M : ℝ} (hM : physicalL1 D z ≤ M) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ ≤ innerVelocityFactor jetLeading * Scale.zetaInvScale^3 * Scale.m N n ^ 6 * (M / R^3) ∧
    R * ‖spatialGradient D d x‖ ≤
      innerGradientFactor jetLeading * Scale.zetaInvScale^4 * Scale.m N n ^ 8 * (M / R^3) := by
  have hd : 0 < D := by linarith
  have hs := zeta_pos n
  have hzi := Scale.zetaInvScale_pos
  have hZ : 0 ≤ physicalL1 D z / R^3 :=
    div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
  have hm := div_le_div_of_nonneg_right hM (by positivity : 0 ≤ R^3)
  have h := innerComponents n hR hD hz hp hx
  have hv := innerVelocityFactor_nonneg jetLeading_nonneg
  have hg := innerGradientFactor_nonneg jetLeading_nonneg
  constructor
  · refine h.1.trans (mul_le_mul ?_ hm hZ (by positivity))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (Scale.inv_zeta_le hN n) 3) hv).trans_eq (by ring)
  · refine h.2.trans (mul_le_mul ?_ hm hZ (by positivity))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (Scale.inv_zeta_le hN n) 4) hg).trans_eq (by ring)

private theorem innerdiff_m {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hz : SmoothSlice z) (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8)
    {M : ℝ} (hM : physicalL1 D z ≤ M) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤
      innerDecayLeading * Scale.zetaInvScale^4 * Scale.m N n ^ 8 * (M / R^3) := by
  have hd : 0 < D := by linarith
  have hzi := Scale.zetaInvScale_pos
  have hZ : 0 ≤ physicalL1 D z / R^3 :=
    div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
  have hl := innerDecayLeading_nonneg
  exact (innerdiff_decay n hR hD hz hp (a:=11) (by norm_num) (by norm_num) hx).trans
    (mul_le_mul (innerDecayCost_le_m hN n)
      (div_le_div_of_nonneg_right hM (by positivity)) hZ (by positivity))
end CriticalNS.Fourier

end Shard_InnerComponents
