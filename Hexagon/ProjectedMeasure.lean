module

public import Hexagon.MeasureRepresentation

/-! 实向量、实矩阵测度取遍所有光滑测试。测试施加 Leray 投影，空间均值由投影消去。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {G : Residual} {D : ℝ}

theorem projected_forall_iff (P : SpatialTest → Prop) :
    (∀ ψ : Slice, ∀ hψ : SmoothSlice ψ, P (projectTest ψ hψ)) ↔ ∀ φ, P φ := by
  refine ⟨fun h φ => ?_,fun h ψ hψ => h (projectTest ψ hψ)⟩
  simpa only [projectTest_self] using h φ.val (test_smooth φ)

theorem force_all_tests (σ : VectorMeasure Torus Vec) (G : Residual) :
    (∀ ψ : Slice, ∀ hψ : SmoothSlice ψ, vectorPairing σ (leray ψ) = G (projectTest ψ hψ)) ↔
      ∀ φ : SpatialTest, vectorPairing σ φ.val = G φ :=
  projected_forall_iff (fun φ => vectorPairing σ φ.val = G φ)

theorem stress_all_tests (σ : VectorMeasure Torus StressSpace) (D : ℝ) (G : Residual) :
    (∀ ψ : Slice, ∀ hψ : SmoothSlice ψ,
      vectorPairing σ (fun x => -spatialGradient D (leray ψ) x) = G (projectTest ψ hψ)) ↔
    ∀ φ : SpatialTest, vectorPairing σ (fun x => -spatialGradient D φ.val x) = G φ :=
  projected_forall_iff (fun φ => vectorPairing σ (fun x => -spatialGradient D φ.val x) = G φ)

theorem forceNorm_minimum_all (h : forceNorm G ≠ ∞) :
    IsLeast {a : ℝ≥0∞ | ∃ σ : VectorMeasure Torus Vec, IsFiniteMeasure σ.variation ∧
      (∀ ψ : Slice, ∀ hψ : SmoothSlice ψ, vectorPairing σ (leray ψ) = G (projectTest ψ hψ)) ∧
      σ.variation univ = a} (forceNorm G) := by
  simp_rw [force_all_tests]
  exact forceNorm_minimum h

theorem stressNorm_minimum_all (h : stressNorm D G ≠ ∞) :
    IsLeast {a : ℝ≥0∞ | ∃ σ : VectorMeasure Torus StressSpace, IsFiniteMeasure σ.variation ∧
      (∀ ψ : Slice, ∀ hψ : SmoothSlice ψ,
        vectorPairing σ (fun x => -spatialGradient D (leray ψ) x) = G (projectTest ψ hψ)) ∧
      σ.variation univ = a} (stressNorm D G) := by
  simp_rw [stress_all_tests]
  exact stressNorm_minimum h

theorem forceNorm_le_variation_all {σ : VectorMeasure Torus Vec} [IsFiniteMeasure σ.variation]
    (h : ∀ ψ : Slice, ∀ hψ : SmoothSlice ψ, vectorPairing σ (leray ψ) = G (projectTest ψ hψ)) :
    forceNorm G ≤ σ.variation univ :=
  dualSize_le_variation (J := forceTest) ((force_all_tests σ G).mp h)

theorem stressNorm_le_variation_all {σ : VectorMeasure Torus StressSpace}
    [IsFiniteMeasure σ.variation] (h : ∀ ψ : Slice, ∀ hψ : SmoothSlice ψ,
      vectorPairing σ (fun x => -spatialGradient D (leray ψ) x) = G (projectTest ψ hψ)) :
    stressNorm D G ≤ σ.variation univ :=
  dualSize_le_variation (J := stressTest D) ((stress_all_tests σ D G).mp h)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → H}

theorem variation_density (hw : Integrable w μ) :
    (μ.withDensityᵥ w).variation univ = ENNReal.ofReal (∫ x, ‖w x‖ ∂μ) := by
  rw [Measure.variation_withDensityᵥ hw,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,ofReal_integral_norm_eq_lintegral_eNorm hw]

theorem vectorPairing_density (hw : Integrable w μ) {f : X → H}
    (hf : Integrable f (μ.withDensityᵥ w).variation) :
    vectorPairing (μ.withDensityᵥ w) f = ∫ x, ⟪f x, w x⟫ ∂μ := by
  let g := fun x => ‖w x‖ₑ
  let v := fun x => ‖w x‖⁻¹ • w x
  have hm : AEMeasurable g μ := hw.aestronglyMeasurable.eNorm
  have hlt : ∀ᵐ x ∂μ, g x < ∞ := ae_of_all _ fun x => eNorm_lt_top
  have he : (fun x => (g x).toReal • v x) = w := by
    funext x
    by_cases h : w x = 0 <;> simp [g,v,h]
  have hi : Integrable (fun x => (g x).toReal • v x) μ := he.symm ▸ hw
  have hve : μ.withDensityᵥ w = (μ.withDensity g).withDensityᵥ v :=
    (congrArg μ.withDensityᵥ he.symm).trans (withDensityᵥ_smul_eq_withDensityᵥ_withDensity'
      (g := v) hm hlt hi)
  have hv : Integrable v (μ.withDensity g) :=
    (integrable_withDensity_iff_integrable_smul₀' hm hlt).mpr hi
  have hp : ∀ᵐ x ∂μ.withDensity g, ‖v x‖ = 1 := by
    rw [ae_withDensity_iff' hm]
    refine ae_of_all _ fun x h => ?_
    have hn : 0 < ‖w x‖ := norm_pos_iff.mpr (by simpa [g] using h)
    rw [show v x = ‖w x‖⁻¹ • w x from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne']
  rw [hve,variation_polar hv hp] at hf
  rw [hve,vectorPairing_polar hv hp hf,integral_withDensity_eq_integral_toReal_smul₀ hm hlt]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (g x).toReal * ⟪f x,v x⟫ = ⟪f x,w x⟫
  rw [← real_inner_smul_right]
  exact congrArg (fun y => ⟪f x,y⟫) (congrFun he x)

end

variable {μ : Measure Torus} {w : Torus → H}

theorem vectorPairing_density_continuous (hw : Integrable w μ) {f : Torus → H}
    (hf : Continuous f) :
    vectorPairing (μ.withDensityᵥ w) f = ∫ x, ⟪f x, w x⟫ ∂μ := by
  let _ : IsFiniteMeasure (μ.withDensityᵥ w).variation :=
    ⟨(variation_density hw).trans_lt ENNReal.ofReal_lt_top⟩
  exact vectorPairing_density hw (hf.integrable_of_hasCompactSupport (.of_compactSpace _))

end Hexagon.Fourier
