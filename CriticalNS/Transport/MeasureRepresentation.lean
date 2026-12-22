module

public import CriticalNS.Transport.RieszDomination
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
第 2.1 节力和应力的等范最小值。用 Mathlib 的向量测度、变差及双线性配对积分。
先在单位密度下将向量测度积分还原为标量积分，再同时应用于两个测试映射。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
section Pairing
variable {X : Type*} [MeasurableSpace X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {σ : VectorMeasure X H} {w : X → H}

def vectorPairing (σ : VectorMeasure X H) (f : X → H) : ℝ :=
  σ.integral f (innerSL ℝ)

theorem integrable_inner_unit (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    {f : X → H} (hf : Integrable f μ) :
    Integrable (fun x => ⟪f x, w x⟫) μ := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.inner hw.aestronglyMeasurable) ?_
  filter_upwards [hp] with x hx
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hx, mul_one])

theorem continuous_inner_unit (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1) :
    Continuous (fun f : Lp H 1 μ => ∫ x, ⟪f x, w x⟫ ∂μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [NNReal.coe_one, one_mul, dist_eq_norm, L1.dist_eq_integral_dist, ← integral_sub
    (integrable_inner_unit hw hp (L1.integrable_coeFn f))
    (integrable_inner_unit hw hp (L1.integrable_coeFn g))]
  simp_rw [dist_eq_norm]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).norm ?_
  filter_upwards [hp] with x hx
  rw [← inner_sub_left]
  change ‖⟪f x - g x, w x⟫‖ ≤ ‖f x - g x‖
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hx, mul_one])

theorem continuous_vectorPairing (he : σ.variation = μ) :
    Continuous (fun f : Lp H 1 μ => vectorPairing σ f) := by
  subst μ
  exact VectorMeasure.continuous_integral

variable [CompleteSpace H]

theorem variation_polar (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1) :
    (μ.withDensityᵥ w).variation = μ := by
  rw [Measure.variation_withDensityᵥ hw]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [hp] with x hx
  rw [← ofReal_norm, hx, ENNReal.ofReal_one, Pi.one_apply]

theorem vectorPairing_polar (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    {f : X → H} (hf : Integrable f μ) :
    vectorPairing (μ.withDensityᵥ w) f = ∫ x, ⟪f x, w x⟫ ∂μ := by
  let σ := μ.withDensityᵥ w
  have he : σ.variation = μ := variation_polar hw hp
  have hi {g : X → H} (hg : Integrable g μ) : σ.Integrable g := by
    change Integrable g σ.variation
    rwa [he]
  apply hf.induction (P := fun f => vectorPairing σ f = ∫ x, ⟪f x, w x⟫ ∂μ)
  · intro c s hs hfin
    have : IsFiniteMeasure (σ.variation.restrict s) := by
      rw [he]
      exact ⟨by simpa using hfin⟩
    have hid : (fun x => ⟪s.indicator (fun _ => c) x, w x⟫) =
        s.indicator (fun x => ⟪c, w x⟫) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [vectorPairing, VectorMeasure.integral_indicator_const _ hs, hid,
      integral_indicator hs, integral_inner hw.integrableOn c]
    change ⟪c, (μ.withDensityᵥ w) s⟫ = _
    rw [withDensityᵥ_apply hw hs]
  · intro g k _ hg hk he₁ he₂
    rw [vectorPairing, VectorMeasure.integral_add (hi hg) (hi hk)]
    simp only [Pi.add_apply, inner_add_left]
    rw [integral_add (integrable_inner_unit hw hp hg) (integrable_inner_unit hw hp hk),
      ← he₁, ← he₂]
    rfl
  · exact isClosed_eq (continuous_vectorPairing he) (continuous_inner_unit hw hp)
  · intro g k hgk _ hg
    have heq : g =ᵐ[σ.variation] k := by rwa [he]
    exact (VectorMeasure.integral_congr_ae heq.symm).trans (hg.trans (integral_congr_ae
      (hgk.mono (fun x hx => congrArg (fun y => ⟪y, w x⟫) hx))))

end Pairing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure Torus} {σ : VectorMeasure Torus H}

section Minimum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {J : V →ₗ[ℝ] C(Torus, H)} {G : V →ₗ[ℝ] ℝ}

omit [CompleteSpace H] in
theorem dualSize_le_variation [IsFiniteMeasure σ.variation]
    (h : ∀ v, vectorPairing σ (J v) = G v) : dualSize J G ≤ σ.variation univ := by
  have he : σ.variation univ = ENNReal.ofReal (σ.variation.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [he, dualSize_le_iff measureReal_nonneg]
  intro v hv
  rw [← h v, ← Real.norm_eq_abs]
  have h₁ : ∀ᵐ x ∂σ.variation, ‖J v x‖ ≤ 1 :=
    ae_of_all _ fun x => ((J v).norm_coe_le_norm x).trans hv
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (B := innerSL ℝ) h₁).trans ?_
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) measureReal_nonneg).trans_eq (one_mul _)

theorem dualSize_minimum (h : dualSize J G ≠ ∞) :
    IsLeast {a : ℝ≥0∞ | ∃ σ : VectorMeasure Torus H, IsFiniteMeasure σ.variation ∧
      (∀ v, vectorPairing σ (J v) = G v) ∧ σ.variation univ = a} (dualSize J G) := by
  obtain ⟨μ, hμ, he, u, hu, hp, hi⟩ := dualSize_polar_rep h
  constructor
  · have hv := variation_polar hu hp
    refine ⟨μ.withDensityᵥ u, by rw [hv]; exact hμ, fun v => ?_, by rw [hv, he]⟩
    exact (vectorPairing_polar hu hp ((J v).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _))).trans (hi v)
  · rintro a ⟨σ, hσ, hs, rfl⟩
    exact dualSize_le_variation hs

end Minimum

/-- (2.3) 的力表示，取遍总变差有限的实向量测度。 -/
theorem forceNorm_minimum {G : Residual} (h : forceNorm G ≠ ∞) :
    IsLeast {a : ℝ≥0∞ | ∃ σ : VectorMeasure Torus Vec, IsFiniteMeasure σ.variation ∧
      (∀ φ : SpatialTest, vectorPairing σ φ.val = G φ) ∧ σ.variation univ = a} (forceNorm G) :=
  dualSize_minimum (J := forceTest) h

/-- (2.3) 的应力表示，矩阵按列打包，测试梯度前带负号，不要求应力对称。 -/
theorem stressNorm_minimum {G : Residual} {D : ℝ} (h : stressNorm D G ≠ ∞) :
    IsLeast {a : ℝ≥0∞ | ∃ σ : VectorMeasure Torus StressSpace, IsFiniteMeasure σ.variation ∧
      (∀ φ : SpatialTest, vectorPairing σ (fun x => -spatialGradient D φ.val x) = G φ) ∧
      σ.variation univ = a} (stressNorm D G) :=
  dualSize_minimum (J := stressTest D) h

theorem forceNorm_le_mass {G : Residual} {u : Slice} (hu : Integrable u μ)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ) :
    forceNorm G ≤ ENNReal.ofReal (∫ x, ‖u x‖ ∂μ) :=
  dualSize_le_density (J := forceTest) hu he

theorem stressNorm_le_mass {G : Residual} {D : ℝ} {R : TensorField}
    (hR : Integrable (tensorValue R) μ)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient D φ.val x, tensorValue R x⟫ ∂μ) = G φ) :
    stressNorm D G ≤ ENNReal.ofReal (tensorMass μ R) :=
  dualSize_le_density (J := stressTest D) hR he

theorem forceNorm_density {G : Residual} (h : forceNorm G ≠ ∞) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ univ = forceNorm G ∧
      ∃ u : Slice, Integrable u μ ∧ (∫ x, ‖u x‖ ∂μ) = (forceNorm G).toReal ∧
      ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ := by
  obtain ⟨μ, hμ, he, u, hu, hp, hi⟩ := dualSize_polar_rep (J := forceTest) h
  exact ⟨μ, hμ, he, u, hu, (polar_mass hp).trans (congrArg ENNReal.toReal he), hi⟩

theorem stressNorm_density {G : Residual} {D : ℝ} (h : stressNorm D G ≠ ∞) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ univ = stressNorm D G ∧
      ∃ R : TensorField, Integrable (tensorValue R) μ ∧ tensorMass μ R = (stressNorm D G).toReal ∧
      ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient D φ.val x, tensorValue R x⟫ ∂μ) = G φ := by
  obtain ⟨μ, hμ, he, w, hw, hp, hi⟩ := dualSize_polar_rep (J := stressTest D) h
  let R : TensorField := fun i j x => w x j i
  have hR : tensorValue R = w := by ext x j i; rfl
  refine ⟨μ, hμ, he, R, ?_, ?_, ?_⟩
  · rw [hR]
    exact hw
  · rw [tensorMass, hR]
    exact (polar_mass hp).trans (congrArg ENNReal.toReal he)
  · rw [hR]
    exact hi

end CriticalNS.Fourier
