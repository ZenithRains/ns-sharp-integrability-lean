module

public import CriticalNS.Correction.UnitTestGradient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 对偶估计。力范数无需旋转假设。应力范数仅在取测试场中心值时使用群平均。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set MeasureTheory Rotations
open scoped ENNReal

variable {D r b G H : ℝ} {χ : Torus → ℝ} {F : Residual}

def averageTest : SpatialTest →ₗ[ℝ] SpatialTest := (24:ℝ)⁻¹ • ∑ g : Gamma, pushTest g

theorem averageTest_push (g : Gamma) (φ : SpatialTest) :
    pushTest g (averageTest φ) = averageTest φ := by
  rw [averageTest,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  simp_rw [← pushTest_mul]
  exact congrArg (fun v : SpatialTest => (24:ℝ)⁻¹ • v)
    (Rotations.sum_mul_left g (fun h => pushTest h φ))

theorem averageTest_equivariant (φ : SpatialTest) : Equivariant (averageTest φ).val := by
  rw [equivariant_iff_push]
  exact fun g => congrArg Subtype.val (averageTest_push g φ)

theorem averageTest_zero (φ : SpatialTest) : (averageTest φ).val 0 = 0 := by
  apply eq_zero_of_fixed
  intro g
  rw [← averageTest_equivariant φ g,act_zero]

theorem EquivariantResidual.average_test (hF : EquivariantResidual F) (φ : SpatialTest) :
    F (averageTest φ) = F φ := by
  have h (g : Gamma) : F (pushTest g φ) = F φ := by
    simpa only [pushResidual_apply,inv_inv] using
      congrArg (fun U : Residual => U φ) (hF g⁻¹)
  simp only [averageTest,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,h]
  simp [← Nat.cast_smul_eq_nsmul ℝ]

theorem averageTest_contracts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E}
    (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1)
    {φ : SpatialTest} (hφ : ‖J φ‖ ≤ 1) : ‖J (averageTest φ)‖ ≤ 1 := by
  rw [averageTest,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,
    norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (24:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun g _ => hJ g φ hφ))) (by norm_num : 0 ≤ (24:ℝ)⁻¹)).trans_eq ?_
  norm_num

theorem averageTest_bound (hD : 0 < D) {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1)
    (z : Torus) : ‖(averageTest φ).val z‖ ≤ D * flatDist z 0 := by
  have h := (stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)
  have hL := gradient_lipschitz hD (test_smooth (averageTest φ)) h 0 z
  rwa [averageTest_zero,sub_zero,mul_one,flatDist_comm] at hL

def localForceCost (W G : ℝ) := 1 + G*(W/2)

def localStressCost (B W G H : ℝ) :=
  (B*G + 1) + (B*W/2*H + Real.sqrt 3*(G*(B/2 + W/3)))

theorem localForceCost_pos {W : ℝ} (hW : 0 ≤ W) (hG : 0 ≤ G) :
    0 < localForceCost W G := by unfold localForceCost; positivity

theorem localStressCost_pos {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) (hG : 0 ≤ G)
    (hH : 0 ≤ H) : 0 < localStressCost B W G H := by unfold localStressCost; positivity

theorem forceNorm_localize (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G) (F : Residual) :
    forceNorm (localizeResidual hr hb hχ hc F) ≤
      ENNReal.ofReal (localForceCost (D*(b+r/16)) G) * forceNorm F := by
  have hb₀ := (show 0 < r/16 by positivity).trans_le h₀
  have hG₀ := (norm_nonneg _).trans (hG 0)
  refine dualSize_transfer (J := forceTest) (K := forceTest) (localizeTest hr hb hχ hc)
    (localForceCost_pos (by positivity) hG₀) (fun φ hφ => ?_) F
  rw [forceTest_norm_le_iff,localizeTest_apply]
  intro x
  simpa only [localForceCost,one_mul,mul_one] using unitTest_physical hD hr h₀ hc hA hG
    (fun z _ => (forceTest_norm_le_iff φ).mp hφ z) x

theorem stressNorm_localize_of_equivariant (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H)
    (he : EquivariantResidual (localizeResidual hr hb hχ hc F)) :
    stressNorm D (localizeResidual hr hb hχ hc F) ≤
      ENNReal.ofReal (localStressCost (D*b) (D*(b+r/16)) G H) * stressNorm D F := by
  have hb₀ := (show 0 < r/16 by positivity).trans_le h₀
  have hG₀ := (norm_nonneg _).trans (hG 0)
  have hH₀ := (norm_nonneg _).trans (hH 0)
  have hL : localizeResidual hr hb hχ hc F =
      F.comp ((localizeTest hr hb hχ hc).comp averageTest) := by
    ext φ
    exact (he.average_test φ).symm
  rw [hL]
  refine dualSize_transfer (J := stressTest D) (K := stressTest D) _
    (localStressCost_pos (by positivity) (by positivity) hG₀ hH₀) (fun φ hφ => ?_) F
  rw [stressTest_norm_le_iff,LinearMap.comp_apply,localizeTest_apply]
  have hN := (stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)
  intro x
  have hM (z : Torus) (hz : flatDist z 0 ≤ b) : ‖(averageTest φ).val z‖ ≤ D * b :=
    (averageTest_bound hD hφ z).trans (mul_le_mul_of_nonneg_left hz hD.le)
  simpa only [localStressCost,one_mul,mul_one] using spatialGradient_unitTest hD hr h₀ hb hχ hc
    (test_smooth (averageTest φ)) hA hG hH hM (fun z _ => hN z) x

theorem stressNorm_localize (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H)
    (hact : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : EquivariantResidual F) :
    stressNorm D (localizeResidual hr hb hχ hc F) ≤
      ENNReal.ofReal (localStressCost (D*b) (D*(b+r/16)) G H) * stressNorm D F :=
  stressNorm_localize_of_equivariant hD hr h₀ hb hχ hc hA hG hH
    (EquivariantResidual.localize hr hb hχ hc hF hact)
end CriticalNS.Fourier
