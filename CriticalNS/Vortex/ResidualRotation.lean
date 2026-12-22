module

public import CriticalNS.Vortex.ResidualDyadic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
保向带符号置换在原始残差上的作用。测试场按逆旋转变换，因此力和应力
的两个代表按同一个旋转推前。两个范数均严格不变，群平均均为收缩。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Rotations
open scoped Real ENNReal RealInnerProductSpace

variable {u : Slice} {m : (Axis → ℤ) → ℂ} {G : Residual} {D d r : ℝ}

/-- 把应力视为三列，给出矩阵 A ↦ g A gᵀ 的等距线性作用。 -/
def rotateStress (g : Gamma) : StressSpace →ₗᵢ[ℝ] StressSpace where
  toFun A := WithLp.toLp 2 fun j => ((g.ε j : ℤ) : ℝ) • rotate g (A (g.perm j))
  map_add' A B := by
    ext j i
    simp [map_add, smul_add]
  map_smul' a A := by
    ext j i
    simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]
    rw [smul_comm]
  norm_map' A := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Equiv.sum_comp g.perm (fun j => ‖A j‖^2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [h]

theorem rotateStress_apply (g : Gamma) (A : StressSpace) (j : Axis) :
    rotateStress g A j = ((g.ε j : ℤ) : ℝ) • rotate g (A (g.perm j)) := rfl

theorem rotateStress_one (A : StressSpace) : rotateStress 1 A = A := by
  apply PiLp.ext
  intro j
  simp [rotateStress_apply]

theorem rotateStress_mul (g h : Gamma) (A : StressSpace) :
    rotateStress (g*h) A = rotateStress g (rotateStress h A) := by
  apply PiLp.ext
  intro j
  simp [rotateStress_apply, rotate_mul, map_smul, smul_smul]

theorem spatialGradient_push (hu : SmoothSlice u) (g : Gamma) (D : ℝ) (x : Torus) :
    spatialGradient D (push g u) x = rotateStress g (spatialGradient D u (act g⁻¹ x)) := by
  apply PiLp.ext
  intro j
  rw [spatialGradient_apply, partialSlice_push hu, rotateStress_apply, spatialGradient_apply,
    map_smul, smul_comm]

def pushTest (g : Gamma) : SpatialTest →ₗ[ℝ] SpatialTest where
  toFun φ := ⟨push g φ.val, smooth_push (test_smooth φ) g, by
    rw [leray_push (test_smooth φ), test_projected]⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    exact map_add (rotate g) (φ.val _) (ψ.val _)
  map_smul' a φ := by
    apply Subtype.ext
    funext x
    exact map_smul (rotate g) a (φ.val _)

theorem pushTest_apply (g : Gamma) (φ : SpatialTest) : (pushTest g φ).val = push g φ.val := rfl

theorem pushTest_one (φ : SpatialTest) : pushTest 1 φ = φ := Subtype.ext (push_one φ.val)

theorem pushTest_mul (g h : Gamma) (φ : SpatialTest) :
    pushTest (g*h) φ = pushTest g (pushTest h φ) := Subtype.ext (push_mul g h φ.val)

def pushResidual (g : Gamma) : Residual →ₗ[ℝ] Residual where
  toFun G := G.comp (pushTest g⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pushResidual_apply (g : Gamma) (G : Residual) (φ : SpatialTest) :
    pushResidual g G φ = G (pushTest g⁻¹ φ) := rfl

theorem pushResidual_one (G : Residual) : pushResidual 1 G = G := by
  ext φ
  rw [pushResidual_apply, inv_one, pushTest_one]

theorem pushResidual_mul (g h : Gamma) (G : Residual) :
    pushResidual (g*h) G = pushResidual g (pushResidual h G) := by
  ext φ
  simp only [pushResidual_apply, mul_inv_rev, pushTest_mul]

def EquivariantResidual (G : Residual) : Prop := ∀ g, pushResidual g G = G

def residualOrbit : Residual →ₗ[ℝ] Residual := ∑ g, pushResidual g

def residualAverage : Residual →ₗ[ℝ] Residual := (24 : ℝ)⁻¹ • residualOrbit

theorem residualOrbit_apply (G : Residual) : residualOrbit G = ∑ g, pushResidual g G := by
  rw [residualOrbit, LinearMap.sum_apply]

theorem residualAverage_apply (G : Residual) :
    residualAverage G = (24 : ℝ)⁻¹ • ∑ g, pushResidual g G := by
  rw [residualAverage, LinearMap.smul_apply, residualOrbit_apply]

theorem residualOrbit_equivariant (G : Residual) : EquivariantResidual (residualOrbit G) := by
  intro g
  rw [residualOrbit_apply, map_sum]
  simp_rw [← pushResidual_mul]
  exact Rotations.sum_mul_left g (fun h => pushResidual h G)

theorem residualAverage_equivariant (G : Residual) : EquivariantResidual (residualAverage G) := by
  intro g
  rw [residualAverage, LinearMap.smul_apply, map_smul, residualOrbit_equivariant G g]

theorem EquivariantResidual.average_eq_self (h : EquivariantResidual G) :
    residualAverage G = G := by
  simp [residualAverage_apply, h _, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem forceTest_push_le (g : Gamma) (φ : SpatialTest) (h : ‖forceTest φ‖ ≤ 1) :
    ‖forceTest (pushTest g φ)‖ ≤ 1 := by
  rw [forceTest_norm_le_iff, pushTest_apply]
  intro x
  rw [push, LinearIsometryEquiv.norm_map]
  exact (forceTest_norm_le_iff φ).mp h _

theorem stressTest_push_le (D : ℝ) (g : Gamma) (φ : SpatialTest) (h : ‖stressTest D φ‖ ≤ 1) :
    ‖stressTest D (pushTest g φ)‖ ≤ 1 := by
  rw [stressTest_norm_le_iff, pushTest_apply]
  intro x
  rw [spatialGradient_push (test_smooth φ), LinearIsometry.norm_map]
  exact (stressTest_norm_le_iff D φ).mp h _

theorem dualSize_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E}
    (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1) (g : Gamma) (G : Residual) :
    dualSize J (pushResidual g G) = dualSize J G := by
  have h (a : Gamma) (H : Residual) : dualSize J (pushResidual a H) ≤ dualSize J H := by
    change dualSize J (H.comp (pushTest a⁻¹)) ≤ dualSize J H
    simpa only [ENNReal.ofReal_one, one_mul] using dualSize_transfer
      (J := J) (K := J) (pushTest a⁻¹) zero_lt_one (hJ a⁻¹) H
  refine le_antisymm (h g G) ?_
  have hi := h g⁻¹ (pushResidual g G)
  rw [← pushResidual_mul, inv_mul_cancel, pushResidual_one] at hi
  exact hi

theorem forceNorm_push (g : Gamma) (G : Residual) :
    forceNorm (pushResidual g G) = forceNorm G := dualSize_push forceTest_push_le g G

theorem stressNorm_push (D : ℝ) (g : Gamma) (G : Residual) :
    stressNorm D (pushResidual g G) = stressNorm D G := dualSize_push (stressTest_push_le D) g G

theorem dualSize_average_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E}
    (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1) (G : Residual) :
    dualSize J (residualAverage G) ≤ dualSize J G := by
  let T := (24 : ℝ)⁻¹ • ∑ g : Gamma, pushTest g⁻¹
  have he : residualAverage G = G.comp T := by
    ext φ
    simp only [residualAverage_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      pushResidual_apply, LinearMap.comp_apply, T, map_smul, map_sum]
  have hb (φ : SpatialTest) (hφ : ‖J φ‖ ≤ 1) : ‖J (T φ)‖ ≤ 1 := by
    unfold T
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (24 : ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun g _ => hJ g⁻¹ φ hφ))) (by norm_num : 0 ≤ (24 : ℝ)⁻¹)).trans_eq ?_
    norm_num
  rw [he]
  simpa only [ENNReal.ofReal_one, one_mul] using
    dualSize_transfer (J := J) (K := J) T zero_lt_one hb G

theorem forceNorm_average_le (G : Residual) :
    forceNorm (residualAverage G) ≤ forceNorm G := dualSize_average_le forceTest_push_le G

theorem stressNorm_average_le (D : ℝ) (G : Residual) :
    stressNorm D (residualAverage G) ≤ stressNorm D G := dualSize_average_le (stressTest_push_le D) G

theorem FiniteSymbol.testMap_push (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k, m (act g k) = m k) (φ : SpatialTest) :
    hm.testMap (pushTest g φ) = pushTest g (hm.testMap φ) :=
  Subtype.ext (hm.vector_push g he φ.val)

theorem lowResidual_push (hr : 0 < r) (g : Gamma) (G : Residual) :
    lowResidual hr (pushResidual g G) = pushResidual g (lowResidual hr G) := by
  ext φ
  exact congrArg G ((finite_lowPassSymbol hr).testMap_push g⁻¹ (lowPassSymbol_act r g⁻¹) φ).symm

theorem highResidual_push (hr : 0 < r) (g : Gamma) (G : Residual) :
    highResidual hr (pushResidual g G) = pushResidual g (highResidual hr G) := by
  rw [highResidual_eq, lowResidual_push, highResidual_eq, map_sub]

theorem EquivariantResidual.low (h : EquivariantResidual G) (hr : 0 < r) :
    EquivariantResidual (lowResidual hr G) := by
  intro g
  rw [← lowResidual_push, h g]

theorem EquivariantResidual.high (h : EquivariantResidual G) (hr : 0 < r) :
    EquivariantResidual (highResidual hr G) := by
  intro g
  rw [← highResidual_push, h g]

theorem kernel_act (g : Gamma) (he : ∀ k, m (act g k) = m k) (x : Torus) :
    kernel m (act g x) = kernel m x := by
  unfold kernel realSynthesis synthesis
  congr 1
  rw [← (actEquiv (A := ℤ) g).toEquiv.tsum_eq (fun k => m k * UnitAddTorus.mFourier k (act g x))]
  exact tsum_congr fun k => by
    change m (act g k) * UnitAddTorus.mFourier (act g k) (act g x) = _
    rw [he, mFourier_act]

theorem kernelTest_push (g : Gamma) (he : ∀ k, m (act g k) = m k) (x : Torus) (i : Axis) :
    push g⁻¹ (kernelTest m x i) =
      ((g.ε i : ℤ) : ℝ) • kernelTest m (act g⁻¹ x) (g.perm i) := by
  have hr := rotate_single g⁻¹ (g.perm i)
  simp only [perm_inv, ε_inv, Equiv.symm_apply_apply] at hr
  funext y
  have hk : kernel m (x - act g y) = kernel m (act g⁻¹ x-y) := by
    rw [← kernel_act g he (act g⁻¹ x-y), act_sub, act_act_inv]
  rw [push, inv_inv, kernelTest, map_smul, hr, hk, smul_comm]
  rfl

theorem FiniteSymbol.residual_push (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k, m (act g k) = m k) (G : Residual) :
    hm.residual (pushResidual g G) = push g (hm.residual G) := by
  ext x i
  have hp : pushTest g⁻¹ (projectTest (kernelTest m x i) (hm.smooth_kernelTest x i)) =
      ((g.ε i : ℤ) : ℝ) • projectTest (kernelTest m (act g⁻¹ x) (g.perm i))
        (hm.smooth_kernelTest _ _) := by
    apply Subtype.ext
    change push g⁻¹ (leray (kernelTest m x i)) =
      ((g.ε i : ℤ) : ℝ) • leray (kernelTest m (act g⁻¹ x) (g.perm i))
    rw [← leray_push (hm.smooth_kernelTest _ _), kernelTest_push g he,
      leray_smul (hm.smooth_kernelTest _ _)]
  rw [hm.residual_apply, pushResidual_apply, hp, map_smul, push, rotate_apply, smul_eq_mul]
  rfl

theorem FiniteSymbol.residual_average (hm : FiniteSymbol m)
    (he : ∀ g k, m (act g k) = m k) (G : Residual) :
    hm.residual (residualAverage G) = Rotations.average (hm.residual G) := by
  rw [residualAverage_apply, Rotations.average, orbit_eq_sum]
  simp_rw [← hm.residual_push _ (he _)]
  ext x i
  rw [hm.residual_apply, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    PiLp.smul_apply, Finset.sum_apply]
  congr 1

theorem residualBand_push (hd : 0 < d) (hD : 0 < D) (g : Gamma) (G : Residual) :
    residualBand hd hD (pushResidual g G) = push g (residualBand hd hD G) := by
  have hm := finite_bandSymbol (div_pos hd hD)
  rw [residualBand, FiniteSymbol.physicalResidual, hm.residual_push g (bandSymbol_act _ g)]
  funext x
  simp only [push, residualBand, FiniteSymbol.physicalResidual, Pi.smul_apply, map_smul]

theorem EquivariantResidual.band (h : EquivariantResidual G) (hd : 0 < d) (hD : 0 < D) :
    Equivariant (residualBand hd hD G) := by
  rw [equivariant_iff_push]
  intro g
  rw [← residualBand_push, h g]

theorem residualOrbit_push (g : Gamma) (G : Residual) :
    residualOrbit (pushResidual g G) = residualOrbit G := by
  rw [residualOrbit_apply, residualOrbit_apply]
  simp_rw [← pushResidual_mul]
  exact Rotations.sum_mul_right g (fun h => pushResidual h G)

theorem residualAverage_push (g : Gamma) (G : Residual) :
    residualAverage (pushResidual g G) = residualAverage G := by
  rw [residualAverage, LinearMap.smul_apply, LinearMap.smul_apply, residualOrbit_push]

theorem residualAverage_idempotent (G : Residual) :
    residualAverage (residualAverage G) = residualAverage G :=
  (residualAverage_equivariant G).average_eq_self

theorem lowResidual_average (hr : 0 < r) (G : Residual) :
    lowResidual hr (residualAverage G) = residualAverage (lowResidual hr G) := by
  rw [residualAverage_apply, residualAverage_apply]
  simp_rw [← lowResidual_push hr]
  ext φ
  simp only [lowResidual, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]

theorem highResidual_average (hr : 0 < r) (G : Residual) :
    highResidual hr (residualAverage G) = residualAverage (highResidual hr G) := by
  rw [highResidual_eq, lowResidual_average, highResidual_eq, map_sub]

end CriticalNS.Fourier
