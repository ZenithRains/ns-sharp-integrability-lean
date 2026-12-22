module

public import CriticalNS.Correction.UnitTestDual
public import CriticalNS.Vortex.ResidualHeat
public import CriticalNS.Vortex.ResidualRotation

/-! 局域化在测试空间、残差及测度上的定义。消去外侧投影时只在测试空间中使用转置。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set MeasureTheory Metric Chart Bogovskii Rotations
open scoped RealInnerProductSpace ContDiff

variable {r b : ℝ} {χ : Torus → ℝ} {φ ψ u : Slice}

theorem unitTest_add (hr : 0 < r) (χ : Torus → ℝ) (hφ : SmoothSlice φ) (hψ : SmoothSlice ψ) :
    unitTest hr χ (φ + ψ) = unitTest hr χ φ + unitTest hr χ ψ := by
  have he (x : Vec) : curlLift (density hr) ((φ+ψ) ∘ wrap) x =
      curlLift (density hr) (φ ∘ wrap) x + curlLift (density hr) (ψ ∘ wrap) x := by
    have hray (y : Vec) : rayIntegral ((φ+ψ) ∘ wrap) x y =
        rayIntegral (φ ∘ wrap) x y + rayIntegral (ψ ∘ wrap) x y := by
      have hi := (continuous_ray_time (smooth_slice_wrap hφ) x y).intervalIntegrable (μ := volume) 0 1
      have hj := (continuous_ray_time (smooth_slice_wrap hψ) x y).intervalIntegrable (μ := volume) 0 1
      rw [rayIntegral,rayIntegral,rayIntegral,← intervalIntegral.integral_add hi hj]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [ray,← crossL_apply,Function.comp_apply,Pi.add_apply,map_add,add_apply,smul_add]
    simp only [curlLift,hray,smul_add]
    exact integral_add
      (integrable_rayIntegral (density_smooth hr).continuous (density_compact hr)
        (smooth_slice_wrap hφ) x)
      (integrable_rayIntegral (density_smooth hr).continuous (density_compact hr)
        (smooth_slice_wrap hψ) x)
  funext x
  simp only [unitTest,Pi.add_apply,he,← crossL_apply,map_add,smul_add]
  abel

theorem unitTest_smul (hr : 0 < r) (χ : Torus → ℝ) (a : ℝ) (φ : Slice) :
    unitTest hr χ (a • φ) = a • unitTest hr χ φ := by
  have he (x : Vec) : curlLift (density hr) ((a • φ) ∘ wrap) x =
      a • curlLift (density hr) (φ ∘ wrap) x := by
    have hray (y : Vec) : rayIntegral ((a • φ) ∘ wrap) x y = a • rayIntegral (φ ∘ wrap) x y := by
      simp only [rayIntegral,ray,← crossL_apply,Function.comp_apply,Pi.smul_apply,
        map_smul,smul_apply,smul_comm _ a,intervalIntegral.integral_smul]
    simp only [curlLift,hray,smul_comm _ a,integral_smul]
  funext x
  simp only [unitTest,Pi.smul_apply,he,← crossL_apply,map_smul,smul_add,smul_comm _ a]

variable (hr : 0 < r) (hb : b < 1/2) (hχ : SmoothScalar χ)
  (hc : ∀ x, b < flatDist x 0 → χ x = 0)

def localizeTest : SpatialTest →ₗ[ℝ] SpatialTest where
  toFun φ := ⟨unitTest hr χ φ.val,unitTest_smooth hr hb hχ hc (test_smooth φ),
    leray_unitTest hr hb hχ hc (test_smooth φ) (test_divergence_zero φ)⟩
  map_add' φ ψ := Subtype.ext (unitTest_add hr χ (test_smooth φ) (test_smooth ψ))
  map_smul' a φ := Subtype.ext (unitTest_smul hr χ a φ.val)

def localizeResidual : Residual →ₗ[ℝ] Residual where
  toFun G := G.comp (localizeTest hr hb hχ hc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localizeTest_apply (φ : SpatialTest) :
    (localizeTest hr hb hχ hc φ).val = unitTest hr χ φ.val := rfl

theorem localizeResidual_apply (G : Residual) (φ : SpatialTest) :
    localizeResidual hr hb hχ hc G φ = G (localizeTest hr hb hχ hc φ) := rfl

theorem localizeResidual_eq_of_agree {a : ℝ} (ha : 0 < a)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1) {G : Residual}
    (hG : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ a → φ.val x = ψ.val x) → G φ = G ψ) :
    localizeResidual hr hb hχ hc G = G := by
  ext φ
  exact hG _ _ (unitTest_closed_inside hr ha hχ hi φ.val)

theorem localizeResidual_force_inside {a : ℝ} (ha : 0 < a)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    {μ : Measure Torus} (hu : Integrable u μ) (hs : ∀ᵐ x ∂μ, a < flatDist x 0 → u x = 0) :
    localizeResidual hr hb hχ hc (forceAction μ u hu) = forceAction μ u hu := by
  refine localizeResidual_eq_of_agree hr hb hχ hc ha hi (fun φ ψ he => ?_)
  change (∫ x, ⟪φ.val x,u x⟫ ∂μ) = ∫ x, ⟪ψ.val x,u x⟫ ∂μ
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  rcases le_or_gt (flatDist x 0) a with h | h
  · rw [he x h]
  · rw [hx h,inner_zero_right,inner_zero_right]

theorem localizeResidual_force (h₀ : r/16 ≤ b) (hu : SmoothSlice u) :
    localizeResidual hr hb hχ hc (forceAction dx u hu.integrable) =
      forceAction dx (unitLocal hr χ u) (unitLocal_smooth hr h₀ hb hχ hc hu).integrable := by
  ext φ
  change (∫ x, ⟪unitTest hr χ φ.val x,u x⟫ ∂dx) = ∫ x, ⟪φ.val x,unitLocal hr χ u x⟫ ∂dx
  simp_rw [real_inner_comm _ (unitTest _ _ _ _),real_inner_comm (unitLocal _ _ _ _)]
  exact (integral_unitLocal hr h₀ hb hχ hc hu (test_smooth φ)).symm

theorem localizeResidual_project (h₀ : r/16 ≤ b) (hu : SmoothSlice u) :
    localizeResidual hr hb hχ hc (forceAction dx u hu.integrable) =
      forceAction dx (leray (unitLocal hr χ u))
        (smooth_leray (unitLocal_smooth hr h₀ hb hχ hc hu)).integrable := by
  rw [localizeResidual_force hr hb hχ hc h₀ hu]
  ext φ
  change (∫ x, ⟪φ.val x,unitLocal hr χ u x⟫ ∂dx) =
    ∫ x, ⟪φ.val x,leray (unitLocal hr χ u) x⟫ ∂dx
  simp_rw [real_inner_comm _ (φ.val _)]
  exact (integral_inner_leray_eq (unitLocal_smooth hr h₀ hb hχ hc hu)
    (test_smooth φ) (test_mean_zero φ) (test_divergence_zero φ)).symm

theorem rayIntegral_push (g : Gamma) (φ : Slice) (y u : Vec) :
    rayIntegral (push g φ ∘ wrap) (rotate g y) (rotate g u) =
      rotate g (rayIntegral (φ ∘ wrap) y u) := by
  have he (t : ℝ) : ray (push g φ ∘ wrap) (rotate g y) (rotate g u) t =
      rotate g (ray (φ ∘ wrap) y u t) := by
    rw [ray,ray,Function.comp_apply,← map_smul,← map_smul,← map_add,wrap_rotate,
      push,act_inv_act,Function.comp_apply,map_smul,rotate_crossVec,map_sub]
  rw [rayIntegral,rayIntegral,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  exact (rotate g).toLinearIsometry.integral_comp_comm _

theorem curlLift_push (g : Gamma) (φ : Slice) (y : Vec) :
    curlLift (density hr) (push g φ ∘ wrap) (rotate g y) =
      rotate g (curlLift (density hr) (φ ∘ wrap) y) := by
  let R := (rotate g).toContinuousLinearEquiv
  rw [curlLift,curlLift,← (rotate g).measurePreserving.integral_comp
    (rotate g).toMeasurableEquiv.measurableEmbedding
    (fun u => density hr u • rayIntegral (push g φ ∘ wrap) (rotate g y) u)]
  change _ = R (∫ u, density hr u • rayIntegral (φ ∘ wrap) y u)
  rw [← R.integral_comp_comm]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change density hr (rotate g u) • rayIntegral _ _ (rotate g u) =
    rotate g (density hr u • rayIntegral _ _ u)
  rw [density_radial,rayIntegral_push,map_smul]

theorem rep_act_inside (g : Gamma) {x : Torus} (hx : flatDist x 0 < 1/2) :
    rep (act g x) = rotate g (rep x) := by
  have h : ‖rotate g (rep x)‖ < 1/2 := by rw [LinearIsometryEquiv.norm_map,rep_norm]; exact hx
  simpa only [wrap_rotate,wrap_rep] using rep_wrap (cube_of_norm_lt h)

include hb hχ hc in
theorem unitTest_push (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (g : Gamma) (φ : Slice) :
    unitTest hr χ (push g φ) = push g (unitTest hr χ φ) := by
  symm
  refine push_eq_of_rotate g (fun x => ?_)
  by_cases hx : b < flatDist x 0
  · have hy := flatDist_act g x 0
    rw [act_zero] at hy
    rw [unitTest_outside hr hc _ _ (by rw [hy]; exact hx),unitTest_outside hr hc _ x hx,map_zero]
  rw [unitTest,unitTest,he g,push,act_inv_act,equivariant_gradient hχ he g,
    rep_act_inside g ((le_of_not_gt hx).trans_lt hb),curlLift_push,map_add,map_smul,rotate_crossVec]

theorem localizeTest_push (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (g : Gamma) (φ : SpatialTest) :
    localizeTest hr hb hχ hc (pushTest g φ) = pushTest g (localizeTest hr hb hχ hc φ) :=
  Subtype.ext (unitTest_push hr hb hχ hc he g φ.val)

theorem localizeResidual_push (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (g : Gamma) (G : Residual) :
    localizeResidual hr hb hχ hc (pushResidual g G) =
      pushResidual g (localizeResidual hr hb hχ hc G) := by
  ext φ
  exact congrArg G (localizeTest_push hr hb hχ hc he g⁻¹ φ).symm

theorem EquivariantResidual.localize {G : Residual} (hG : EquivariantResidual G)
    (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) :
    EquivariantResidual (localizeResidual hr hb hχ hc G) := by
  intro g
  rw [← localizeResidual_push hr hb hχ hc he,hG g]
end CriticalNS.Fourier
