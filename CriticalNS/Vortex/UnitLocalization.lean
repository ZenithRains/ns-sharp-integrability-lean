module

public import CriticalNS.Vortex.CompactInverse
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.PrimaryWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Foundation.HeatSobolev

/-!
# Localized Tensor Patches, Adjoint Curl Pairings, and Linear Slice Mass Bounds

Monograph chapter `CriticalNS.Vortex.UnitLocalization` consolidating 7 topological layer sections.
-/

public section
noncomputable section

section Shard_TensorCutoff

/-!
Spatial cutoff and row divergence of a tensor. The second term in the product
gradient is the outer product of the gradient vector with the original tensor,
whose Frobenius norm equals the product of their norms exactly.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real

variable {χ : Torus → ℝ} {F H : TensorField} {u : Slice} {D A B b : ℝ}

@[expose] def tensorApply (F : TensorField) (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i => ∑ j, F i j x * u x j

@[expose] def cutoffTensor (χ : Torus → ℝ) (F : TensorField) : TensorField :=
  fun i j x => χ x * F i j x

theorem smooth_tensorApply (hF : SmoothTensor F) (hu : SmoothSlice u) :
    SmoothSlice (tensorApply F u) := by
  intro i
  change SmoothScalar (fun x => ∑ j, F i j x * u x j)
  exact ContDiff.sum (fun j _ => ContDiff.mul (hF i j) (hu j))

theorem smooth_cutoffTensor (hχ : SmoothScalar χ) (hF : SmoothTensor F) :
    SmoothTensor (cutoffTensor χ F) := fun i j => ContDiff.mul hχ (hF i j)

private theorem cutoffTensor_symmetric (χ : Torus → ℝ) (hs : ∀ x i j, F i j x = F j i x)
    (x : Torus) (i j : Axis) :
    cutoffTensor χ F i j x = cutoffTensor χ F j i x := by
  rw [cutoffTensor, cutoffTensor, hs x i j]

theorem cutoffTensor_outside (hχ : ∀ x, b < flatDist x 0 → χ x = 0) (F : TensorField)
    (x : Torus) (hx : b < flatDist x 0) (i j : Axis) : cutoffTensor χ F i j x = 0 := by
  rw [cutoffTensor, hχ x hx, zero_mul]

theorem tensorDiv_cutoff (hχ : SmoothScalar χ) (hF : SmoothTensor F) :
    tensorDiv (cutoffTensor χ F) =
      fun x => χ x • tensorDiv F x + tensorApply F (gradientX χ) x := by
  ext x i
  rw [tensorDiv_apply]
  change (∑ j, partialX j (fun y => χ y * F i j y) x) =
    χ x * tensorDiv F x i + ∑ j, F i j x * partialX j χ x
  rw [tensorDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialX_mul hχ (hF i j)]
  ring

theorem tensorValue_cutoff (χ : Torus → ℝ) (F : TensorField) (x : Torus) :
    tensorValue (cutoffTensor χ F) x = χ x • tensorValue F x := rfl

@[expose] def gradientOuter (v : Vec) (M : StressSpace) : TensorGradientSpace :=
  WithLp.toLp 2 fun j => v j • M

private theorem norm_gradientOuter (v : Vec) (M : StressSpace) : ‖gradientOuter v M‖ = ‖v‖ * ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖v j • M‖^2 = _
  rw [norm_smul, mul_pow]

private theorem tensorGradient_cutoff (hχ : SmoothScalar χ) (hF : SmoothTensor F) (D : ℝ) (x : Torus) :
    tensorGradient D (cutoffTensor χ F) x =
      χ x • tensorGradient D F x + gradientOuter (D⁻¹ • gradientX χ x) (tensorValue F x) := by
  ext l j i
  change (D^1)⁻¹ * partialX l (fun y => χ y * F i j y) x =
    χ x * ((D^1)⁻¹ * partialX l (F i j) x) + D⁻¹ * partialX l χ x * F i j x
  rw [partialX_mul hχ (hF i j)]
  ring

private theorem norm_tensorGradient_cutoff (hχ : SmoothScalar χ) (hF : SmoothTensor F)
    (D : ℝ) (x : Torus) :
    ‖tensorGradient D (cutoffTensor χ F) x‖ ≤ |χ x| * ‖tensorGradient D F x‖ +
      ‖D⁻¹ • gradientX χ x‖ * ‖tensorValue F x‖ := by
  rw [tensorGradient_cutoff hχ hF]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, norm_gradientOuter])

private theorem tensorMass_cutoff_le (hF : SmoothTensor F) (D : ℝ) (h : ∀ x, |χ x| ≤ A) :
    tensorMass (boxVolume D⁻¹) (cutoffTensor χ F) ≤ A * tensorMass (boxVolume D⁻¹) F := by
  have hi := (continuous_tensorValue hF).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  rw [tensorMass, tensorMass, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.const_mul _)
    (ae_of_all _ fun x => ?_)
  change ‖tensorValue (cutoffTensor χ F) x‖ ≤ _
  rw [tensorValue_cutoff, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

private theorem tensorGradientMass_cutoff_le (hχ : SmoothScalar χ) (hF : SmoothTensor F)
    (ha : ∀ x, |χ x| ≤ A) (hb : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ B) :
    tensorGradientMass D (cutoffTensor χ F) ≤
      A * tensorGradientMass D F + B * tensorMass (boxVolume D⁻¹) F := by
  have hi := (continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  have hj := (continuous_tensorValue hF).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  rw [tensorGradientMass, tensorGradientMass, tensorMass, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hi.const_mul A) (hj.const_mul B)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hi.const_mul _).add (hj.const_mul _)) (ae_of_all _ fun x =>
      (norm_tensorGradient_cutoff hχ hF D x).trans (add_le_add
        (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))))

private theorem physicalGradient_le_of_partials (hD : 0 < D) (hB : 0 ≤ B)
    (h : ∀ i x, |partialX i χ x| ≤ B * D) (x : Torus) :
    ‖D⁻¹ • gradientX χ x‖ ≤ Real.sqrt 3 * B := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine le_trans (b := ∑ _ : Axis, B^2) (Finset.sum_le_sum fun i _ => ?_) (by simp [Axis])
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  change ‖D⁻¹ * partialX i χ x‖ ≤ B
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hD), inv_mul_le_iff₀ hD, mul_comm]
  exact h i x

private theorem cutoffTensor_push (χ : Torus → ℝ) (F : TensorField) (g : Gamma) :
    pushTensor g (cutoffTensor χ F) = cutoffTensor (fun x => χ (act g⁻¹ x)) (pushTensor g F) := by
  funext i j x
  rw [pushTensor_apply, cutoffTensor, cutoffTensor, pushTensor_apply]
  ring

private theorem tensorApply_push (F : TensorField) (u : Slice) (g : Gamma) :
    tensorApply (pushTensor g F) (push g u) = push g (tensorApply F u) := by
  ext x i
  rw [push, rotate_apply]
  change (∑ j, pushTensor g F i j x * push g u x j) =
    ((g.ε i : ℤ) : ℝ) * ∑ j, F (g.perm i) j (act g⁻¹ x) * u (act g⁻¹ x) j
  rw [← Equiv.sum_comp g.perm
    (fun j => F (g.perm i) j (act g⁻¹ x) * u (act g⁻¹ x) j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pushTensor_apply, push, rotate_apply]
  rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp only [h, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one] <;> ring

theorem EquivariantTensor.cutoff (he : EquivariantTensor F)
    (hχ : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) :
    EquivariantTensor (cutoffTensor χ F) := by
  intro g
  rw [cutoffTensor_push, funext (hχ g⁻¹), he g]

theorem EquivariantTensor.apply (he : EquivariantTensor F) (hu : Equivariant u) :
    Equivariant (tensorApply F u) := by
  rw [equivariant_iff_push] at hu ⊢
  intro g
  rw [← tensorApply_push, he g, hu g]

theorem equivariant_gradient (hχ : SmoothScalar χ) (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) :
    Equivariant (gradientX χ) := by
  rw [equivariant_iff_push]
  intro g
  rw [← gradientX_act_inv hχ, funext (he g⁻¹)]

end CriticalNS.Fourier

end Shard_TensorCutoff

section Shard_TensorSums

/-!
Sums finitely many localized tensors and averages over the group of
orientation-preserving rotations. Totals are measured in the physical W¹,¹ norm,
and projected residuals superpose linearly.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {V : ι → TensorField} {F H : TensorField} {D b : ℝ}

@[expose] def tensorW11 (D : ℝ) (F : TensorField) : ℝ :=
  tensorMass (boxVolume D⁻¹) F + tensorGradientMass D F

private theorem tensorW11_nonneg (D : ℝ) (F : TensorField) : 0 ≤ tensorW11 D F :=
  add_nonneg (tensorMass_nonneg _ _) (tensorGradientMass_nonneg _ _)

theorem smoothTensor_add (hF : SmoothTensor F) (hH : SmoothTensor H) : SmoothTensor (F+H) :=
  fun i j => ContDiff.add (hF i j) (hH i j)

theorem tensorDiv_add (hF : SmoothTensor F) (hH : SmoothTensor H) :
    tensorDiv (F+H) = tensorDiv F + tensorDiv H := by
  have he := tensorDiv_sub (smoothTensor_add hF hH) hH
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

private theorem tensorGradient_add (hF : SmoothTensor F) (hH : SmoothTensor H) (D : ℝ) (x : Torus) :
    tensorGradient D (F+H) x = tensorGradient D F x + tensorGradient D H x := by
  have he := tensorGradient_sub (smoothTensor_add hF hH) hH D x
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem stressResidual_add (D : ℝ) (hF : SmoothTensor F) (hH : SmoothTensor H) :
    stressResidual D (smoothTensor_add hF hH) = stressResidual D hF + stressResidual D hH := by
  ext φ
  rw [LinearMap.add_apply, stressResidual_apply, stressResidual_apply, stressResidual_apply,
    tensorDiv_add hF hH]
  simp_rw [Pi.add_apply, smul_add, inner_add_right]
  exact integral_add
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite (hF.div.smul _)))
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite (hH.div.smul _)))

theorem integral_norm_add_le {E : Type*} [NormedAddCommGroup E] {f h : Torus → E}
    (hf : Continuous f) (hh : Continuous h) (μ : Measure Torus) [IsFiniteMeasure μ] :
    (∫ x, ‖f x + h x‖ ∂μ) ≤ (∫ x, ‖f x‖ ∂μ) + ∫ x, ‖h x‖ ∂μ := by
  have hi := hf.norm.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hj := hh.norm.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_add_le _ _)

private theorem tensorW11_add_le (D : ℝ) (hF : SmoothTensor F) (hH : SmoothTensor H) :
    tensorW11 D (F+H) ≤ tensorW11 D F + tensorW11 D H := by
  rw [tensorW11, tensorW11, tensorW11, add_add_add_comm]
  refine add_le_add (integral_norm_add_le (continuous_tensorValue hF) (continuous_tensorValue hH) _) ?_
  simp only [tensorGradientMass, tensorGradient_add hF hH]
  exact integral_norm_add_le (continuous_tensorGradient hF D) (continuous_tensorGradient hH D) _

theorem integral_norm_sum_le {E : Type*} [NormedAddCommGroup E] {f : ι → Torus → E}
    (hf : ∀ i, Continuous (f i)) (μ : Measure Torus) [IsFiniteMeasure μ] :
    (∫ x, ‖∑ i, f i x‖ ∂μ) ≤ ∑ i, ∫ x, ‖f i x‖ ∂μ := by
  have hi (i : ι) := (hf i).norm.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun i _ => hi i)) (ae_of_all _ fun _ => norm_sum_le _ _)

theorem tensorMass_sum_le (D : ℝ) (hV : ∀ i, SmoothTensor (V i)) :
    tensorMass (boxVolume D⁻¹) (∑ i, V i) ≤ ∑ i, tensorMass (boxVolume D⁻¹) (V i) := by
  simp only [tensorMass, tensorValue_sum]
  exact integral_norm_sum_le (fun i => continuous_tensorValue (hV i)) _

private theorem tensorGradientMass_sum_le (D : ℝ) (hV : ∀ i, SmoothTensor (V i)) :
    tensorGradientMass D (∑ i, V i) ≤ ∑ i, tensorGradientMass D (V i) := by
  simp only [tensorGradientMass, tensorGradient_sum hV]
  exact integral_norm_sum_le (fun i => continuous_tensorGradient (hV i) D) _

private theorem tensorW11_sum_le (D : ℝ) (hV : ∀ i, SmoothTensor (V i)) :
    tensorW11 D (∑ i, V i) ≤ ∑ i, tensorW11 D (V i) := by
  simp only [tensorW11, Finset.sum_add_distrib]
  exact add_le_add (tensorMass_sum_le D hV) (tensorGradientMass_sum_le D hV)

theorem tensorAverage_sum_bound (hD : 0 < D) (hV : ∀ i, SmoothTensor (V i)) :
    tensorW11 D (tensorAverage (∑ i, V i)) ≤ ∑ i, tensorW11 D (V i) :=
  (tensorAverage_mass_gradient_le hD (smoothTensor_sum hV)).trans (tensorW11_sum_le D hV)

theorem tensorAverage_sum_symmetric (hV : ∀ a x i j, V a i j x = V a j i x) :
    ∀ x i j, tensorAverage (∑ a, V a) i j x = tensorAverage (∑ a, V a) j i x := by
  apply tensorAverage_symmetric
  intro x i j
  simp only [Finset.sum_apply, hV _ x i j]

theorem tensorAverage_sum_outside (hV : ∀ a x, b < flatDist x 0 → ∀ i j, V a i j x = 0)
    (x : Torus) (hx : b < flatDist x 0) : tensorValue (tensorAverage (∑ a, V a)) x = 0 := by
  refine tensorAverage_zero_of_radius (D := 1) (r := b) ?_ (by simpa only [one_mul] using hx)
  intro y hy
  rw [one_mul] at hy
  ext j i
  change (∑ a, V a) i j y = 0
  simp only [Finset.sum_apply, hV _ y hy, Finset.sum_const_zero]

private theorem stressResidual_average_sum (hD : 0 < D) (hV : ∀ i, SmoothTensor (V i)) :
    stressResidual D (smooth_tensorAverage (smoothTensor_sum hV)) =
      residualAverage (∑ i, stressResidual D (hV i)) := by
  rw [stressResidual_average hD (smoothTensor_sum hV),
    stressResidual_sum_of_eq hD hV (smoothTensor_sum hV) rfl]

theorem tensorW11_cutoff_le {χ : Torus → ℝ} {A B : ℝ} (hχ : SmoothScalar χ)
    (hF : SmoothTensor F) (ha : ∀ x, |χ x| ≤ A) (hb : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ B) :
    tensorW11 D (cutoffTensor χ F) ≤
      (A+B) * tensorMass (boxVolume D⁻¹) F + A * tensorGradientMass D F :=
  (add_le_add (tensorMass_cutoff_le hF D ha) (tensorGradientMass_cutoff_le hχ hF ha hb)).trans_eq
    (by ring)

private theorem bandStress_mass_gradient :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ {D d ρ : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, 0 ≤ ρ →
      forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      tensorMass (boxVolume D⁻¹) (bandStress hd hD G) ≤ A * ρ * min d 1 ∧
      tensorGradientMass D (bandStress hd hD G) ≤ B * ρ / d * min d 1 := by
  obtain ⟨A, hA, ha⟩ := bandStress_mass
  obtain ⟨B, hB, hb⟩ := bandStress_mass_cell 1
  refine ⟨A, hA, 3*B, by positivity, ?_⟩
  intro D d ρ hd hD G hρ hf ht
  refine ⟨ha hd hD hρ hf ht, ?_⟩
  have hs := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  refine (tensorGradientMass_le_sum hs D).trans
    ((Finset.sum_le_sum (fun j _ => hb hd hD hρ hf ht [j] rfl)).trans_eq ?_)
  simp [Axis]
  ring

private theorem bandStress_cutoff_bound :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ {D d ρ L : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual},
      0 ≤ ρ → forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      ∀ {χ : Torus → ℝ}, SmoothScalar χ → (∀ x, |χ x| ≤ 1) → (∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L) →
      tensorW11 D (cutoffTensor χ (bandStress hd hD G)) ≤ ((1+L)*A + B) * ρ := by
  obtain ⟨A, hA, B, hB, hb⟩ := bandStress_mass_gradient
  refine ⟨A, hA, B, hB, ?_⟩
  intro D d ρ L hd hD G hρ hf ht χ hχ ha hL
  have hp := (norm_nonneg _).trans (hL 0)
  have hs := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  obtain ⟨hm, hg⟩ := hb hd hD hρ hf ht
  refine (tensorW11_cutoff_le hχ hs ha hL).trans ?_
  rw [one_mul, add_mul _ B ρ, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (hm.trans
    (mul_le_of_le_one_right (by positivity) (min_le_right _ _))) (by positivity)) ?_
  exact hg.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hd.ne'))

end CriticalNS.Fourier

end Shard_TensorSums

section Shard_CompactPatch

/-!
One band of the localized stress. In unit coordinates, W denotes the transpose
of the curl preimage. Converting to physical divergence introduces a single
factor of D⁻¹, and the product term F∇χ is canceled pointwise by the corrector.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real ENNReal

variable {D r b R d ρ : ℝ} {χ : Torus → ℝ} {F : TensorField} {u W : Slice} {G : Residual}

@[expose] def patchError (D : ℝ) (χ : Torus → ℝ) (F : TensorField) (W : Slice) : Slice :=
  D⁻¹ • (W - tensorApply F (gradientX χ))

@[expose] def compactPatch (D : ℝ) (hr : 0 < r) (χ : Torus → ℝ) (F : TensorField) (u : Slice) : TensorField :=
  cutoffTensor χ F + compactCorrection D hr u

private theorem patchError_smooth (D : ℝ) (hχ : SmoothScalar χ) (hF : SmoothTensor F) (hW : SmoothSlice W) :
    SmoothSlice (patchError D χ F W) :=
  (hW.sub (smooth_tensorApply hF (smooth_gradientX hχ))).smul _

private theorem patchError_equivariant (D : ℝ) (hχ : SmoothScalar χ)
    (hc : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : EquivariantTensor F) (hW : Equivariant W) :
    Equivariant (patchError D χ F W) := by
  have he := hF.apply (equivariant_gradient hχ hc)
  intro g x
  simp only [patchError, Pi.smul_apply, Pi.sub_apply, hW g, he g, map_smul, map_sub]

theorem gradientX_outside (hχ : ∀ x, b < flatDist x 0 → χ x = 0) {x : Torus}
    (hx : b < flatDist x 0) : gradientX χ x = 0 := by
  ext i
  exact partialX_outside hχ hx i

private theorem patchError_outside (D : ℝ) (hχ : ∀ x, b < flatDist x 0 → χ x = 0)
    (F : TensorField) (hW : ∀ x, b < flatDist x 0 → W x = 0)
    (x : Torus) (hx : b < flatDist x 0) : patchError D χ F W x = 0 := by
  have he : tensorApply F (gradientX χ) x = 0 := by
    ext i
    simp [tensorApply, gradientX_outside hχ hx]
  rw [patchError, Pi.smul_apply, Pi.sub_apply, hW x hx, he, sub_zero, smul_zero]

theorem compactPatch_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hF : SmoothTensor F) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothTensor (compactPatch D hr χ F u) :=
  smoothTensor_add (smooth_cutoffTensor hχ hF) (compactCorrection_smooth D hr h₀ hb hu hs)

theorem compactPatch_symmetric (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (χ : Torus → ℝ) (hF : ∀ x i j, F i j x = F j i x) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (x : Torus) (i j : Axis) : compactPatch D hr χ F u i j x = compactPatch D hr χ F u j i x := by
  simp only [compactPatch, Pi.add_apply, cutoffTensor_symmetric χ hF x i j,
    compactCorrection_symmetric D hr h₀ hb hu hs x i j]

theorem compactPatch_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : ∀ x, b < flatDist x 0 → χ x = 0) (F : TensorField)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) (hx : b < flatDist x 0)
    (i j : Axis) : compactPatch D hr χ F u i j x = 0 := by
  simp only [compactPatch, Pi.add_apply, cutoffTensor_outside hχ F x hx,
    compactCorrection_outside D hr h₀ hb hs x hx, zero_add]

private theorem compactPatch_div (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hF : SmoothTensor F) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u)
    (hw : u = patchError D χ F W) :
    D⁻¹ • tensorDiv (compactPatch D hr χ F u) =
      fun x => χ x • (D⁻¹ • tensorDiv F x) + D⁻¹ • W x := by
  rw [compactPatch, tensorDiv_add (smooth_cutoffTensor hχ hF)
    (compactCorrection_smooth D hr h₀ hb hu hs), smul_add, compactCorrection_div hD hr h₀ hb hu hs he,
    tensorDiv_cutoff hχ hF, hw]
  funext x
  simp only [patchError, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_add, smul_sub]
  rw [smul_comm, add_assoc, add_sub_cancel]

private theorem compactPatch_band_div (hD : 0 < D) (hd : 0 < d) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ) (hf : forceNorm G ≠ ∞) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u)
    (hw : u = patchError D χ (bandStress hd hD G) W) :
    D⁻¹ • tensorDiv (compactPatch D hr χ (bandStress hd hD G) u) =
      fun x => -(χ x • residualBand hd hD G x) + D⁻¹ • W x := by
  rw [compactPatch_div hD hr h₀ hb hχ (smooth_bandStress hd hD hf) hu hs he hw]
  funext x
  have ht : D⁻¹ • tensorDiv (bandStress hd hD G) x = -residualBand hd hD G x :=
    congrFun (bandStress_div hd hD hf) x
  rw [ht, smul_neg]

theorem compactPatch_bound {A : ℝ} (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D) (hχ : SmoothScalar χ)
    (hF : SmoothTensor F) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hd : 0 < d) (hA : 0 ≤ A)
    (hU : ∀ js : List Axis, js.length ≤ 2 →
      physicalL1 D (Damped.physicalPartial D js u) ≤ A * min d 1 / R / (min d R)^js.length) :
    tensorW11 D (compactPatch D (div_pos (zero_lt_one.trans_le hR) hD) χ F u) ≤
      tensorW11 D (cutoffTensor χ F) + compactConstant * (1 + Real.log (R / min d R)) * A :=
  (tensorW11_add_le D (smooth_cutoffTensor hχ hF)
    (compactCorrection_smooth D _ h₀ hb hu hs)).trans
    (add_le_add_right (compactCorrection_band hD hR h₀ hb hbr hu hs hd hA hU) _)

private theorem compactPatch_band_bound :
    ∃ C₀ > (0:ℝ), ∃ C₁ > (0:ℝ), ∀ {D d R b ρ A L : ℝ}
      (hD : 0 < D) (hd : 0 < d) (hR : 1 ≤ R), R/D/16 ≤ b → b < 1/2 → b ≤ R/D →
      ∀ {χ : Torus → ℝ}, SmoothScalar χ → (∀ x, |χ x| ≤ 1) → (∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L) →
      ∀ {G : Residual}, 0 ≤ ρ → forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      ∀ {u : Slice}, SmoothSlice u → (∀ x, b < flatDist x 0 → u x = 0) → 0 ≤ A →
      (∀ js : List Axis, js.length ≤ 2 →
        physicalL1 D (Damped.physicalPartial D js u) ≤ A * min d 1 / R / (min d R)^js.length) →
      tensorW11 D (compactPatch D (div_pos (zero_lt_one.trans_le hR) hD) χ (bandStress hd hD G) u) ≤
        ((1+L)*C₀ + C₁) * ρ + compactConstant * (1 + Real.log (R / min d R)) * A := by
  obtain ⟨C₀, hC₀, C₁, hC₁, hC⟩ := bandStress_cutoff_bound
  refine ⟨C₀, hC₀, C₁, hC₁, ?_⟩
  intro D d R b ρ A L hD hd hR h₀ hb hbr χ hχ hχ₀ hχ₁ G hρ hf ht u hu hs hA hU
  have hF := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  exact (compactPatch_bound hD hR h₀ hb hbr hχ hF hu hs hd hA hU).trans
    (add_le_add_left (hC hd hD hρ hf ht hχ hχ₀ hχ₁) _)

end CriticalNS.Fourier

end Shard_CompactPatch

section Shard_UnitCurlAdj

/-!
Transfers the transpose of the Euclidean curl preimage to the unit torus,
computing spatial gains in unit coordinates. For each rotated scalar column,
both integration variables are rotated simultaneously before invoking the
orientation-preserving property of the cross product.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Rotations Set Metric
open scoped Real ContDiff

variable {u : Slice} {f : Torus → ℝ} {r b : ℝ}

@[expose] def compactVectorLift (u : Slice) (x : Vec) : Vec :=
  WithLp.toLp 2 fun i => compactLift (fun y => u y i) x

theorem compactVectorLift_rep (hb : b < 1/2) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (x : Torus) : compactVectorLift u (rep x) = u x := by
  ext i
  exact compactLift_rep hb (component_outside hs i) x

theorem compactVectorLift_support (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    tsupport (compactVectorLift u) ⊆ closedBall 0 b := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  refine le_of_not_gt fun h => hx ?_
  ext i
  exact compactLift_zero (component_outside hs i) h

theorem compactVectorLift_smooth (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ContDiff ℝ ∞ (compactVectorLift u) :=
  (contDiff_piLp 2).mpr fun i => compactLift_smooth hb (hu i) (component_outside hs i)

@[expose] def unitCurlAdj (hr : 0 < r) (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i =>
    localSegment hr id (fun y => u y (i+1)) x (i+2) -
    localSegment hr id (fun y => u y (i+2)) x (i+1)

private theorem unitCurlAdj_apply (hr : 0 < r) (u : Slice) (x : Torus) (i : Axis) :
    unitCurlAdj hr u x i = localSegment hr id (fun y => u y (i+1)) x (i+2) -
      localSegment hr id (fun y => u y (i+2)) x (i+1) := rfl

theorem curlAdj_lift_support (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    tsupport (curlAdj (density hr) (compactVectorLift u)) ⊆ closedBall 0 b := by
  have hV := compactVectorLift_support hs
  have hc := (isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) hV
  exact (tsupport_curlAdj (density_compact hr) hc).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      ((density_tsupport hr).subset.trans (closedBall_subset_closedBall h₀)) hV)

theorem unitCurlAdj_eq_period (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    unitCurlAdj hr u = period (curlAdj (density hr) (compactVectorLift u)) := by
  have ht := curlAdj_lift_support hr h₀ hs
  ext x i
  rw [unitCurlAdj_apply, period_eq_rep hb ht, curlAdj_apply, localSegment, localSegment,
    period_eq_rep hb (segmentLift_support hr h₀ (component_outside hs (i+1)) _),
    period_eq_rep hb (segmentLift_support hr h₀ (component_outside hs (i+2)) _)]
  rfl

theorem unitCurlAdj_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothSlice (unitCurlAdj hr u) := by
  have h (i : Axis) := localSegment_smooth hr h₀ hb contDiff_id (hu i) (component_outside hs i)
  intro i
  exact ContDiff.sub (h (i+1) (i+2)) (h (i+2) (i+1))

private theorem unitCurlAdj_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) (hx : b < flatDist x 0) :
    unitCurlAdj hr u x = 0 := by
  ext i
  have h (j : Axis) := localSegment_outside hr h₀ hb id (component_outside hs j) x hx
  rw [unitCurlAdj_apply, h (i+1), h (i+2), PiLp.zero_apply, PiLp.zero_apply, sub_zero,
    PiLp.zero_apply]

private theorem compactLift_act (g : Gamma) (f : Torus → ℝ) (x : Vec) :
    compactLift (fun y => f (act g⁻¹ y)) (rotate g x) = compactLift f x := by
  simp only [compactLift, LinearIsometryEquiv.norm_map, wrap_rotate, act_inv_act]

private theorem segment_slab_rotate (hr : 0 < r) (g : Gamma) (f : Torus → ℝ) (t : ℝ) (x : Vec) :
    Bogovskii.slab (density hr) (compactLift (fun y => f (act g⁻¹ y))) id t (rotate g x) =
      rotate g (Bogovskii.slab (density hr) (compactLift f) id t x) := by
  let R := (rotate g).toContinuousLinearEquiv
  rw [Bogovskii.slab, Bogovskii.slab, ← (rotate g).measurePreserving.integral_comp
    (rotate g).toMeasurableEquiv.measurableEmbedding
    (fun z => fiber (density hr) (compactLift (fun y => f (act g⁻¹ y))) id t (rotate g x) z)]
  change _ = R (∫ z, fiber (density hr) (compactLift f) id t x z)
  rw [← R.integral_comp_comm]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change fiber _ _ _ _ _ (rotate g z) = rotate g (fiber _ _ _ _ _ z)
  simp only [fiber, id_eq, ← map_smul, ← map_add, density_radial, compactLift_act]

private theorem localSegment_push (hr : 0 < r) (w : ℝ → ℝ) (g : Gamma) (f : Torus → ℝ) :
    localSegment hr w (fun y => f (act g⁻¹ y)) = push g (localSegment hr w f) := by
  have he (x : Vec) :
      weighted w (density hr) (compactLift (fun y => f (act g⁻¹ y))) id (rotate g x) =
        rotate g (weighted w (density hr) (compactLift f) id x) := by
    rw [weighted, weighted, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    simp_rw [segment_slab_rotate hr g, ← map_smul]
    exact (rotate g).toLinearIsometry.integral_comp_comm _
  funext x
  obtain ⟨y, rfl⟩ := (actEquiv (A := UnitAddCircle) g).surjective x
  change _ = rotate g (localSegment hr w f (act g⁻¹ (act g y)))
  rw [act_inv_act]
  exact period_rotate g (rotate g).toContinuousLinearEquiv he y

private theorem localSegment_sign (hr : 0 < r) (w : ℝ → ℝ) (ε : ℤˣ) (f : Torus → ℝ) :
    localSegment hr w (fun x => ((ε : ℤ) : ℝ) * f x) = ((ε : ℤ) : ℝ) • localSegment hr w f := by
  rcases Int.units_eq_one_or ε with h | h
  · simp [h]
  simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_smul]
  exact localSegment_neg hr w f

private theorem localSegment_push_component (hr : 0 < r) (w : ℝ → ℝ) (g : Gamma) (u : Slice)
    (x : Torus) (i : Axis) :
    localSegment hr w (fun y => push g u y i) x = ((g.ε i : ℤ) : ℝ) •
      rotate g (localSegment hr w (fun y => u y (g.perm i)) (act g⁻¹ x)) := by
  simp only [push, rotate_apply]
  rw [localSegment_sign, localSegment_push hr w g (fun y => u y (g.perm i))]
  rfl

private theorem unitCurlAdj_sum (hr : 0 < r) (u : Slice) (x : Torus) :
    unitCurlAdj hr u x =
      ∑ i, crossVec (EuclideanSpace.single i 1) (localSegment hr id (fun y => u y i) x) := by
  ext i
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change unitCurlAdj hr u x i = P (∑ j,
    crossVec (EuclideanSpace.single j 1) (localSegment hr id (fun y => u y j) x))
  rw [map_sum]
  change unitCurlAdj hr u x i = ∑ j,
    crossVec (EuclideanSpace.single j 1) (localSegment hr id (fun y => u y j) x) i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [unitCurlAdj_apply, crossVec, cross_apply] <;> abel

private theorem unitCurlAdj_push (hr : 0 < r) (g : Gamma) (u : Slice) :
    unitCurlAdj hr (push g u) = push g (unitCurlAdj hr u) := by
  funext x
  rw [unitCurlAdj_sum, push, unitCurlAdj_sum, map_sum]
  rw [← Equiv.sum_comp g.perm (fun j => rotate g
    (crossVec (EuclideanSpace.single j 1) (localSegment hr id (fun y => u y j) (act g⁻¹ x))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [localSegment_push_component, crossVec_smul_swap, ← rotate_single, rotate_crossVec]

private theorem unitCurlAdj_equivariant (hr : 0 < r) (he : Equivariant u) :
    Equivariant (unitCurlAdj hr u) := by
  rw [equivariant_iff_push] at he ⊢
  intro g
  rw [← unitCurlAdj_push, he g]

theorem unitCurlAdj_eq_rep (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) :
    unitCurlAdj hr u x = curlAdj (density hr) (compactVectorLift u) (rep x) := by
  have ht := curlAdj_lift_support hr h₀ hs
  rw [unitCurlAdj_eq_period hr h₀ hb hs, period_eq_rep hb ht]

theorem compactVectorLift_apply (u : Slice) (x : Vec) :
    compactVectorLift u x = if ‖x‖ < 1/2 then u (wrap x) else 0 := by
  ext i
  split <;> simp only [compactVectorLift, compactLift, PiLp.zero_apply] <;>
    first | rw [ite_eq_left (by assumption)] | rw [ite_eq_right (by assumption)]

end CriticalNS.Fourier

end Shard_UnitCurlAdj

section Shard_UnitLocalization

/-!
Spatially localized operators on the torus: the physical gradient factor D⁻¹
cancels the length D in the curl preimage. Operators are formulated first for
general input fields, and the divergence of the bandwise stress corrector is
then expressed via the local operator action.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Rotations
open scoped Real ENNReal

variable {u : Slice} {χ : Torus → ℝ} {D d r b : ℝ} {F : TensorField} {G : Residual}

@[expose] def cutoffCross (χ : Torus → ℝ) (u : Slice) : Slice :=
  fun x => crossVec (u x) (gradientX χ x)

@[expose] def unitLocal (hr : 0 < r) (χ : Torus → ℝ) (u : Slice) : Slice :=
  fun x => χ x • u x + unitCurlAdj hr (cutoffCross χ u) x

@[expose] def localError (D : ℝ) (hr : 0 < r) (χ : Torus → ℝ) (F : TensorField) : Slice :=
  patchError D χ F (unitCurlAdj hr (cutoffCross χ (tensorDiv F)))

theorem cutoffCross_apply (χ : Torus → ℝ) (u : Slice) (x : Torus) (i : Axis) :
    cutoffCross χ u x i = u x (i+1) * partialX (i+2) χ x - u x (i+2) * partialX (i+1) χ x :=
  cross_apply_cyclic (u x).ofLp (gradientX χ x).ofLp i

theorem cutoffCross_smooth (hχ : SmoothScalar χ) (hu : SmoothSlice u) :
    SmoothSlice (cutoffCross χ u) := by
  intro i
  simp only [cutoffCross_apply]
  exact ContDiff.sub (ContDiff.mul (hu _) (hχ.partialX _)) (ContDiff.mul (hu _) (hχ.partialX _))

theorem cutoffCross_outside (hχ : ∀ x, b < flatDist x 0 → χ x = 0) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : cutoffCross χ u x = 0 := by
  ext i
  simp only [cutoffCross_apply, partialX_outside hχ hx, mul_zero, sub_zero, PiLp.zero_apply]

private theorem cutoffCross_equivariant (hχ : SmoothScalar χ)
    (hc : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hu : Equivariant u) :
    Equivariant (cutoffCross χ u) := by
  intro g x
  rw [cutoffCross, cutoffCross, hu g, equivariant_gradient hχ hc g x, rotate_crossVec]

theorem unitLocal_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    SmoothSlice (unitLocal hr χ u) := by
  have h : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  exact h.add (unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u))

theorem unitLocal_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : unitLocal hr χ u x = 0 := by
  rw [unitLocal, hc x hx, zero_smul, zero_add,
    unitCurlAdj_outside hr h₀ hb (cutoffCross_outside hc u) x hx]

theorem unitLocal_equivariant (hr : 0 < r) (hχ : SmoothScalar χ)
    (hc : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hu : Equivariant u) :
    Equivariant (unitLocal hr χ u) := by
  have he := unitCurlAdj_equivariant hr (cutoffCross_equivariant hχ hc hu)
  intro g x
  rw [unitLocal, unitLocal, hc g, hu g, he g, map_add, map_smul]

theorem localError_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hF : SmoothTensor F) :
    SmoothSlice (localError D hr χ F) :=
  patchError_smooth D hχ hF (unitCurlAdj_smooth hr h₀ hb
    (cutoffCross_smooth hχ hF.div) (cutoffCross_outside hc _))

theorem localError_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (F : TensorField) (x : Torus)
    (hx : b < flatDist x 0) : localError D hr χ F x = 0 :=
  patchError_outside D hc F (unitCurlAdj_outside hr h₀ hb (cutoffCross_outside hc _)) x hx

private theorem localError_equivariant (D : ℝ) (hr : 0 < r) (hχ : SmoothScalar χ)
    (hc : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : SmoothTensor F)
    (he : EquivariantTensor F) : Equivariant (localError D hr χ F) :=
  patchError_equivariant D hχ hc he
    (unitCurlAdj_equivariant hr (cutoffCross_equivariant hχ hc (he.div hF)))

private theorem compactPatch_div_local (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : SmoothTensor F)
    (he : EquivariantTensor F) :
    D⁻¹ • tensorDiv (compactPatch D hr χ F (localError D hr χ F)) =
      D⁻¹ • unitLocal hr χ (tensorDiv F) := by
  rw [compactPatch_div hD hr h₀ hb hχ hF (localError_smooth D hr h₀ hb hχ hc hF)
    (localError_outside D hr h₀ hb hc F) (localError_equivariant D hr hχ hg hF he)
    (W := unitCurlAdj hr (cutoffCross χ (tensorDiv F))) rfl]
  funext x
  rw [Pi.smul_apply, unitLocal, smul_add, smul_comm]

private theorem compactLift_const_mul (a : ℝ) (f : Torus → ℝ) (x : Vec) :
    compactLift (fun y => a * f y) x = a * compactLift f x := by
  unfold compactLift
  split <;> simp

private theorem localSegment_const_mul (hr : 0 < r) (w : ℝ → ℝ) (a : ℝ) (f : Torus → ℝ) :
    localSegment hr w (fun y => a * f y) = a • localSegment hr w f := by
  have h (t : ℝ) (x z : Vec) :
      fiber (density hr) (compactLift (fun y => a * f y)) id t x z =
        a • fiber (density hr) (compactLift f) id t x z := by
    rw [fiber, compactLift_const_mul, fiber, mul_left_comm, mul_smul]
  funext x
  simp_rw [localSegment, period, periodSum, weighted, Bogovskii.slab, h, integral_smul,
    smul_comm (w _) a, intervalIntegral.integral_smul, tsum_const_smul'', Pi.smul_apply]
  rfl

theorem unitCurlAdj_smul (hr : 0 < r) (a : ℝ) (u : Slice) :
    unitCurlAdj hr (a • u) = a • unitCurlAdj hr u := by
  ext x i
  simp only [unitCurlAdj_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    localSegment_const_mul, mul_sub]

private theorem cutoffCross_smul (χ : Torus → ℝ) (a : ℝ) (u : Slice) :
    cutoffCross χ (a • u) = a • cutoffCross χ u := by
  ext x i
  simp only [cutoffCross_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, mul_assoc]

theorem unitLocal_smul (hr : 0 < r) (χ : Torus → ℝ) (a : ℝ) (u : Slice) :
    unitLocal hr χ (a • u) = a • unitLocal hr χ u := by
  funext x
  simp only [unitLocal, Pi.smul_apply, cutoffCross_smul, unitCurlAdj_smul, smul_add,
    smul_comm _ a]

theorem localBand_div (hD : 0 < D) (hd : 0 < d) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hf : forceNorm G ≠ ∞)
    (he : EquivariantResidual G) :
    D⁻¹ • tensorDiv (compactPatch D hr χ (bandStress hd hD G)
      (localError D hr χ (bandStress hd hD G))) = -unitLocal hr χ (residualBand hd hD G) := by
  rw [compactPatch_div_local hD hr h₀ hb hχ hc hg (smooth_bandStress hd hD hf)
    (he.bandStress_eq hd hD hf), ← unitLocal_smul, bandStress_div hd hD hf,
    ← neg_one_smul ℝ (residualBand hd hD G), unitLocal_smul, neg_one_smul]

end CriticalNS.Fourier

end Shard_UnitLocalization

section Shard_BogovskiiLinear

/-! Commutes the local segment operator with finite sums solely for smooth inputs supported inside the ball. -/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii
open scoped ContDiff

variable {f g χ : Torus → ℝ} {r b : ℝ} {w : ℝ → ℝ} {u v : Slice}

private theorem localSegment_add (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hw : ContDiff ℝ ∞ w) (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (ht : ∀ x, b < flatDist x 0 → g x = 0) :
    localSegment hr w (f+g) = localSegment hr w f + localSegment hr w g := by
  have hst (x : Torus) (hx : b < flatDist x 0) : (f+g) x = 0 := by
    rw [Pi.add_apply, hs x hx, ht x hx, add_zero]
  have hi {q : Torus → ℝ} (hq : SmoothScalar q) (hz : ∀ x, b < flatDist x 0 → q x = 0)
      (t : ℝ) (x : Vec) : Integrable (fiber (density hr) (compactLift q) id t x) :=
    integrable_fiber (density_smooth hr) (compactLift_smooth hb hq hz)
      (density_tsupport hr).subset (compactLift_support hz) contDiff_id t x
  have hi' {q : Torus → ℝ} (hq : SmoothScalar q) (hz : ∀ x, b < flatDist x 0 → q x = 0)
      (x : Vec) :
      IntervalIntegrable (fun t => w t • slab (density hr) (compactLift q) id t x) volume 0 1 :=
    (hw.continuous.smul ((contDiff_slab (density_smooth hr) (compactLift_smooth hb hq hz)
      (density_tsupport hr).subset (compactLift_support hz) contDiff_id).continuous.comp
        (f := fun t : ℝ => (x,t)) (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have h (t : ℝ) (x : Vec) : slab (density hr) (compactLift (f+g)) id t x =
      slab (density hr) (compactLift f) id t x + slab (density hr) (compactLift g) id t x := by
    unfold slab
    rw [← integral_add (hi hf hs t x) (hi hg ht t x)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [fiber, compactLift]
    split <;> simp [mul_add, add_smul]
  funext x
  rw [Pi.add_apply, localSegment, localSegment, localSegment,
    period_eq_rep hb (segmentLift_support hr h₀ hst w),
    period_eq_rep hb (segmentLift_support hr h₀ hs w),
    period_eq_rep hb (segmentLift_support hr h₀ ht w)]
  simp_rw [weighted, h, smul_add]
  exact intervalIntegral.integral_add (hi' hf hs _) (hi' hg ht _)

theorem localSegment_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hw : ContDiff ℝ ∞ w) (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (ht : ∀ x, b < flatDist x 0 → g x = 0) :
    localSegment hr w (f-g) = localSegment hr w f - localSegment hr w g := by
  have ht' (x : Torus) (hx : b < flatDist x 0) : (-g) x = 0 := by
    rw [Pi.neg_apply, ht x hx, neg_zero]
  rw [sub_eq_add_neg, sub_eq_add_neg, localSegment_add (g := -g) hr h₀ hb hw hf hg.neg hs ht',
    localSegment_neg]

private theorem localSegment_zero (hr : 0 < r) (w : ℝ → ℝ) : localSegment hr w 0 = 0 := by
  simpa using! localSegment_const_mul hr w 0 0

theorem localSegment_sum {ι : Type*} (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hw : ContDiff ℝ ∞ w) (s : Finset ι) {V : ι → Torus → ℝ}
    (hV : ∀ a ∈ s, SmoothScalar (V a))
    (hs : ∀ a ∈ s, ∀ x, b < flatDist x 0 → V a x = 0) :
    localSegment hr w (fun x => ∑ a ∈ s, V a x) = ∑ a ∈ s, localSegment hr w (V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact localSegment_zero hr w
  | @insert a s ha ih =>
    have hVs (i) (hi : i ∈ s) := hV i (Finset.mem_insert_of_mem hi)
    have hss (i) (hi : i ∈ s) := hs i (Finset.mem_insert_of_mem hi)
    have hq : SmoothScalar (fun x => ∑ i ∈ s, V i x) := ContDiff.sum (fun i hi => hVs i hi)
    have ht (x : Torus) (hx : b < flatDist x 0) :
        (fun y => ∑ i ∈ s, V i y) x = 0 := Finset.sum_eq_zero fun i hi => hss i hi x hx
    simp only [Finset.sum_insert ha]
    exact (localSegment_add hr h₀ hb hw (hV a (by simp)) hq (hs a (by simp)) ht).trans
      (congrArg (_ + ·) (ih hVs hss))

theorem unitCurlAdj_add (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (ht : ∀ x, b < flatDist x 0 → v x = 0) :
    unitCurlAdj hr (u+v) = unitCurlAdj hr u + unitCurlAdj hr v := by
  have he (j : Axis) : localSegment hr id (fun x => (u+v) x j) =
      localSegment hr id (fun x => u x j) + localSegment hr id (fun x => v x j) :=
    localSegment_add hr h₀ hb contDiff_id (hu j) (hv j)
      (component_outside hs j) (component_outside ht j)
  ext x i
  rw [unitCurlAdj_apply, he, he, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, unitCurlAdj_apply, unitCurlAdj_apply]
  ring

private theorem cutoffCross_add (χ : Torus → ℝ) (u v : Slice) :
    cutoffCross χ (u+v) = cutoffCross χ u + cutoffCross χ v := by
  ext x i
  simp only [Pi.add_apply, PiLp.add_apply, cutoffCross_apply]
  ring

theorem unitLocal_add (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (hv : SmoothSlice v) :
    unitLocal hr χ (u+v) = unitLocal hr χ u + unitLocal hr χ v := by
  funext x
  simp only [unitLocal, Pi.add_apply, smul_add, cutoffCross_add,
    unitCurlAdj_add hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_smooth hχ hv)
      (cutoffCross_outside hc u) (cutoffCross_outside hc v)]
  exact add_add_add_comm _ _ _ _

theorem unitLocal_zero (hr : 0 < r) (χ : Torus → ℝ) : unitLocal hr χ 0 = 0 := by
  simpa using unitLocal_smul hr χ 0 0

theorem unitLocal_sum {ι : Type*} (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (s : Finset ι) {V : ι → Slice} (hV : ∀ a ∈ s, SmoothSlice (V a)) :
    unitLocal hr χ (∑ a ∈ s, V a) = ∑ a ∈ s, unitLocal hr χ (V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, unitLocal_zero]
  | @insert a s ha ih =>
    have hVs (i) (hi : i ∈ s) := hV i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, unitLocal_add hr h₀ hb hχ hc
      (hV a (by simp)) (smoothSlice_sum _ hVs), ih hVs]

end CriticalNS.Fourier

end Shard_BogovskiiLinear

section Shard_SliceMass

/-!
Vector partial derivatives are measured via the L¹ mass of their Euclidean norm.
The transpose of the curl preimage sums cross products along coordinate axes,
counting the vector mass of the segment operator once per scalar input.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii
open scoped Real

variable {u v : Slice} {r b : ℝ}

@[expose] def sliceMass (js : List Axis) (u : Slice) : ℝ := ∫ x, ‖partialsSlice js u x‖ ∂dx

theorem sliceMass_smul (hu : SmoothSlice u) (a : ℝ) (js : List Axis) :
    sliceMass js (a • u) = |a| * sliceMass js u := by
  simp only [sliceMass, partialsSlice_smul hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    integral_const_mul]

theorem sliceMass_sub_le (hu : SmoothSlice u) (hv : SmoothSlice v) (js : List Axis) :
    sliceMass js (u-v) ≤ sliceMass js u + sliceMass js v := by
  have hi := (smooth_partialsSlice hu js).integrable.norm
  have hj := (smooth_partialsSlice hv js).integrable.norm
  simp only [sliceMass, partialsSlice_sub hu hv, Pi.sub_apply]
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_sub_le _ _)

theorem sliceMass_sum_le {ι : Type*} [Fintype ι] {V : ι → Slice}
    (hV : ∀ i, SmoothSlice (V i)) (js : List Axis) :
    sliceMass js (∑ i, V i) ≤ ∑ i, sliceMass js (V i) := by
  rw [sliceMass, partialsSlice_sum hV]
  simpa only [sliceMass, physicalL1, one_pow, one_mul] using
    physicalL1_sum_le (D := 1) one_pos (V := fun i => partialsSlice js (V i))
      (fun i => (smooth_partialsSlice (hV i) js).integrable)

theorem sliceMass_components (hu : SmoothSlice u) (js : List Axis) :
    sliceMass js u ≤ ∑ i, partialMass js (fun x => u x i) := by
  have hi (i : Axis) := integrable_partialMass (hu i) js
  simp only [partialMass]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun i _ => hi i)) (ae_of_all _ fun x => ?_)
  simpa only [partialsSlice_apply] using norm_three_le_sum (partialsSlice js u x)

private theorem sum_axis_cross_apply (w : Axis → Vec) (i : Axis) :
    (∑ j, crossVec (Hill.axis j) (w j)) i =
      w (i+1) (i+2) - w (i+2) (i+1) := by
  have he : (∑ j, crossVec (Hill.axis j) (w j)) i =
      ∑ j, crossVec (Hill.axis j) (w j) i :=
    map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => crossVec (Hill.axis j) (w j)) Finset.univ
  rw [he]
  change (∑ j, crossProduct (Hill.axis j).ofLp (w j).ofLp i) = _
  simp [cross_apply_cyclic, Finset.sum_sub_distrib, ite_mul]

private theorem partials_unitCurlAdj (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (js : List Axis) (x : Torus) :
    partialsSlice js (unitCurlAdj hr u) x =
      ∑ j, crossVec (Hill.axis j) (partialsSlice js (localSegment hr id (fun y => u y j)) x) := by
  have ht (j : Axis) := localSegment_smooth hr h₀ hb contDiff_id (hu j) (component_outside hs j)
  ext i
  rw [partialsSlice_apply, sum_axis_cross_apply, partialsSlice_apply, partialsSlice_apply]
  exact congrFun (partials_sub (ht (i+1) (i+2)) (ht (i+2) (i+1)) js) x

theorem sliceMass_unitCurlAdj (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis) :
    sliceMass js (unitCurlAdj hr u) ≤
      ∑ j, sliceMass js (localSegment hr id (fun y => u y j)) := by
  have hi (j : Axis) := (smooth_partialsSlice
    (localSegment_smooth hr h₀ hb contDiff_id (hu j) (component_outside hs j)) js).integrable.norm
  unfold sliceMass
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hi j)) (ae_of_all _ fun x => ?_)
  change ‖partialsSlice js (unitCurlAdj hr u) x‖ ≤ ∑ j, ‖partialsSlice js (localSegment hr id (fun y => u y j)) x‖
  rw [partials_unitCurlAdj hr h₀ hb hu hs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_crossVec_le _ _).trans_eq (by rw [Hill.axis_norm, one_mul])

end CriticalNS.Fourier

end Shard_SliceMass
