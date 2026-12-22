module

public import CriticalNS.Vortex.TensorRotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
把任意张量作群平均。对称性与球内支撑保留，质量和梯度总量不增。
行散度和测试意义的投影行散度均与该平均交换，无需原张量等变。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart
open scoped Real ENNReal RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {V : ι → TensorField} {F : TensorField} {D r : ℝ}

def tensorOrbit : TensorField →ₗ[ℝ] TensorField := ∑ g, pushTensor g

def tensorAverage : TensorField →ₗ[ℝ] TensorField := (24 : ℝ)⁻¹ • tensorOrbit

theorem tensorOrbit_apply (F : TensorField) : tensorOrbit F = ∑ g, pushTensor g F := by
  rw [tensorOrbit, LinearMap.sum_apply]

theorem tensorAverage_apply (F : TensorField) :
    tensorAverage F = (24 : ℝ)⁻¹ • ∑ g, pushTensor g F := by
  rw [tensorAverage, LinearMap.smul_apply, tensorOrbit_apply]

theorem tensorOrbit_equivariant (F : TensorField) : EquivariantTensor (tensorOrbit F) := by
  intro g
  rw [tensorOrbit_apply, map_sum]
  simp_rw [← pushTensor_mul]
  exact Rotations.sum_mul_left g (fun h => pushTensor h F)

theorem tensorAverage_equivariant (F : TensorField) : EquivariantTensor (tensorAverage F) := by
  intro g
  rw [tensorAverage, LinearMap.smul_apply, map_smul, tensorOrbit_equivariant F g]

theorem EquivariantTensor.average_eq_self (h : EquivariantTensor F) :
    tensorAverage F = F := by
  simp [tensorAverage_apply, h _, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem tensorAverage_idempotent (F : TensorField) : tensorAverage (tensorAverage F) = tensorAverage F :=
  (tensorAverage_equivariant F).average_eq_self

theorem tensorAverage_symmetric (h : ∀ x i j, F i j x = F j i x)
    (x : Torus) (i j : Axis) : tensorAverage F i j x = tensorAverage F j i x := by
  simp only [tensorAverage_apply, Pi.smul_apply, Finset.sum_apply, pushTensor_symmetric _ h x i j]

theorem tensorAverage_trace_zero (h : ∀ x, ∑ i, F i i x = 0) (x : Torus) :
    ∑ i, tensorAverage F i i x = 0 := by
  simp only [tensorAverage_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [pushTensor_trace, h, Finset.sum_const_zero, mul_zero]

theorem tensorAverage_zero_of_radius
    (h : ∀ x, r < D * flatDist x 0 → tensorValue F x = 0)
    {x : Torus} (hx : r < D * flatDist x 0) : tensorValue (tensorAverage F) x = 0 := by
  have he (g : Gamma) : tensorValue F (act g⁻¹ x) = 0 :=
    h _ (by simpa only [act_zero] using (show r < D * flatDist (act g⁻¹ x) (act g⁻¹ 0) from
      by rw [flatDist_act]; exact hx))
  simp only [tensorAverage_apply, tensorValue_smul, tensorValue_sum, tensorValue_push,
    he, map_zero, Finset.sum_const_zero, smul_zero]

theorem tensorSum_entry (V : ι → TensorField) (i j : Axis) :
    (∑ a, V a) i j = fun x => ∑ a, V a i j x := by
  funext x
  simp only [Finset.sum_apply]

theorem smoothTensor_sum (hV : ∀ a, SmoothTensor (V a)) : SmoothTensor (∑ a, V a) := by
  intro i j
  rw [tensorSum_entry]
  exact ContDiff.sum (fun a _ => hV a i j)

theorem smooth_tensorAverage (hF : SmoothTensor F) : SmoothTensor (tensorAverage F) := by
  rw [tensorAverage_apply]
  exact smoothTensor_smul (smoothTensor_sum (fun g => smooth_pushTensor hF g)) _

theorem tensorDiv_sum (hV : ∀ a, SmoothTensor (V a)) :
    tensorDiv (∑ a, V a) = ∑ a, tensorDiv (V a) := by
  ext x i
  rw [tensorDiv_apply]
  conv_rhs => rw [Finset.sum_apply]
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change _ = P (∑ a, tensorDiv (V a) x)
  rw [map_sum]
  change _ = ∑ a, tensorDiv (V a) x i
  simp_rw [tensorDiv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensorSum_entry, partialX_sum _ (g := fun a => V a i j) (fun a _ => hV a i j)]

theorem tensorDiv_average (hF : SmoothTensor F) :
    tensorDiv (tensorAverage F) = Rotations.average (tensorDiv F) := by
  have hv (g : Gamma) := smooth_pushTensor hF g
  rw [tensorAverage_apply, tensorDiv_smul (smoothTensor_sum hv), tensorDiv_sum hv,
    Rotations.average, orbit_eq_sum]
  simp only [tensorDiv_pushTensor hF]

theorem leray_tensorDiv_average (hF : SmoothTensor F) :
    leray (tensorDiv (tensorAverage F)) = Rotations.average (leray (tensorDiv F)) := by
  rw [tensorDiv_average hF, leray_average hF.div]

theorem physicalTensorPartial_smul (hF : SmoothTensor F) (D a : ℝ) (js : List Axis) :
    physicalTensorPartial D js (a • F) = a • physicalTensorPartial D js F := by
  rw [physicalTensorPartial, partialsTensor_smul hF, physicalTensorPartial, smul_comm]

theorem physicalTensorPartial_sum (hV : ∀ a, SmoothTensor (V a)) (D : ℝ) (l : Axis) :
    physicalTensorPartial D [l] (∑ a, V a) = ∑ a, physicalTensorPartial D [l] (V a) := by
  funext i j x
  rw [tensorSum_entry]
  change (D^1)⁻¹ * partialX l ((∑ a, V a) i j) x =
    ∑ a, (D^1)⁻¹ * partialX l (V a i j) x
  rw [tensorSum_entry, partialX_sum _ (g := fun a => V a i j) (fun a _ => hV a i j), Finset.mul_sum]

theorem tensorGradient_smul (hF : SmoothTensor F) (D a : ℝ) (x : Torus) :
    tensorGradient D (a • F) x = a • tensorGradient D F x := by
  apply PiLp.ext
  intro l
  change tensorValue (physicalTensorPartial D [l] (a • F)) x = _
  rw [physicalTensorPartial_smul hF]
  rfl

theorem tensorGradient_sum (hV : ∀ a, SmoothTensor (V a)) (D : ℝ) (x : Torus) :
    tensorGradient D (∑ a, V a) x = ∑ a, tensorGradient D (V a) x := by
  apply PiLp.ext
  intro l
  change tensorValue (physicalTensorPartial D [l] (∑ a, V a)) x = _
  rw [physicalTensorPartial_sum hV, tensorValue_sum]
  exact (map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => StressSpace) l)
    (fun a => tensorGradient D (V a) x) Finset.univ).symm

theorem norm_tensorAverage_le (F : TensorField) (x : Torus) :
    ‖tensorValue (tensorAverage F) x‖ ≤ (24 : ℝ)⁻¹ * ∑ g : Gamma, ‖tensorValue F (act g⁻¹ x)‖ := by
  rw [tensorAverage_apply, tensorValue_smul, tensorValue_sum, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (24:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  simp only [tensorValue_push, LinearIsometry.norm_map]

theorem norm_tensorGradient_average_le (hF : SmoothTensor F) (D : ℝ) (x : Torus) :
    ‖tensorGradient D (tensorAverage F) x‖ ≤
      (24 : ℝ)⁻¹ * ∑ g : Gamma, ‖tensorGradient D F (act g⁻¹ x)‖ := by
  have hv (g : Gamma) := smooth_pushTensor hF g
  rw [tensorAverage_apply, tensorGradient_smul (smoothTensor_sum hv), tensorGradient_sum hv, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (24:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  simp only [norm_tensorGradient_push hF]

theorem integral_le_orbit_average {f h : Torus → ℝ} (hf : ∀ x, 0 ≤ f x) (hh : Integrable h dx)
    (hb : ∀ x, f x ≤ (24:ℝ)⁻¹ * ∑ g : Gamma, h (act g⁻¹ x)) :
    (∫ x, f x ∂dx) ≤ ∫ x, h x ∂dx := by
  have hi (g : Gamma) : Integrable (fun x => h (act g⁻¹ x)) dx :=
    (measurePreserving_act g⁻¹).integrable_comp_of_integrable hh
  refine (integral_mono_of_nonneg (ae_of_all _ hf)
    ((integrable_finsetSum _ (fun g _ => hi g)).const_mul _) (ae_of_all _ hb)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ (fun g _ => hi g)]
  simp only [integral_act, Finset.sum_const, Finset.card_univ, card_gamma,
    nsmul_eq_mul, Nat.cast_ofNat, inv_mul_cancel_left₀ (by norm_num : (24:ℝ) ≠ 0)]

theorem tensorMass_average_le (hD : 0 < D) (hi : Integrable (tensorValue F) dx) :
    tensorMass (boxVolume D⁻¹) (tensorAverage F) ≤ tensorMass (boxVolume D⁻¹) F := by
  rw [tensorMass_box hD, tensorMass_box hD]
  exact mul_le_mul_of_nonneg_left (integral_le_orbit_average (fun _ => norm_nonneg _)
    hi.norm (norm_tensorAverage_le F)) (by positivity)

theorem tensorGradientMass_average_le (hD : 0 < D) (hF : SmoothTensor F) :
    tensorGradientMass D (tensorAverage F) ≤ tensorGradientMass D F := by
  rw [tensorGradientMass_box hD, tensorGradientMass_box hD]
  exact mul_le_mul_of_nonneg_left (integral_le_orbit_average (fun _ => norm_nonneg _)
    ((continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (norm_tensorGradient_average_le hF D)) (by positivity)

theorem stressResidual_smul (D : ℝ) (hF : SmoothTensor F) (a : ℝ) :
    stressResidual D (smoothTensor_smul hF a) = a • stressResidual D hF := by
  ext φ
  rw [LinearMap.smul_apply, stressResidual_apply, stressResidual_apply, tensorDiv_smul hF]
  simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul, smul_eq_mul, mul_left_comm]

theorem stressResidual_average (hD : 0 < D) (hF : SmoothTensor F) :
    stressResidual D (smooth_tensorAverage hF) = residualAverage (stressResidual D hF) := by
  have hv (g : Gamma) := smooth_pushTensor hF g
  have he : stressResidual D (smooth_tensorAverage hF) =
      stressResidual D (smoothTensor_smul (smoothTensor_sum hv) (24:ℝ)⁻¹) := by
    ext φ
    rw [stressResidual_apply, stressResidual_apply, tensorAverage_apply]
  rw [he, stressResidual_smul D (smoothTensor_sum hv), ← stressResidual_sum_of_eq hD hv (smoothTensor_sum hv) rfl,
    residualAverage_apply]
  simp only [stressResidual_push hD hF]

theorem stressResidual_average_eq {G : Residual} (hD : 0 < D) (hF : SmoothTensor F)
    (he : stressResidual D hF = G) (hG : EquivariantResidual G) :
    stressResidual D (smooth_tensorAverage hF) = G := by
  rw [stressResidual_average hD hF, he, hG.average_eq_self]

theorem tensorAverage_mass_gradient_le (hD : 0 < D) (hF : SmoothTensor F) :
    tensorMass (boxVolume D⁻¹) (tensorAverage F) + tensorGradientMass D (tensorAverage F) ≤
      tensorMass (boxVolume D⁻¹) F + tensorGradientMass D F :=
  add_le_add (tensorMass_average_le hD ((continuous_tensorValue hF).integrable_of_hasCompactSupport
    (.of_compactSpace _))) (tensorGradientMass_average_le hD hF)

end CriticalNS.Fourier
