module

public import Hexagon.MeasureRepresentation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
将有限频带作用于原始分布。先用投影核测试定义，随后证明同任何力或应力
代表的卷积一致。两种代表可独立选取，不要求它们关于时间可测。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier
open MeasureTheory UnitAddTorus
open scoped Real RealInnerProductSpace ENNReal ComplexConjugate

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {u : Slice} {R : TensorField}
  {G : Residual} {D : ℝ}

def reflectedSymbol (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ := m (-k)

theorem FiniteSymbol.reflect (hm : FiniteSymbol m) : FiniteSymbol (reflectedSymbol m) := by
  refine ⟨hm.1.subset ?_, fun k => hm.2 (-k)⟩
  intro k hk hz
  exact hk (by rw [reflectedSymbol, hm.2, hz, map_zero])

theorem mFourier_at_neg (k : Axis → ℤ) (x : Torus) :
    mFourier k (-x) = mFourier (-k) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

theorem kernel_reflect (m : (Axis → ℤ) → ℂ) (x : Torus) :
    kernel (reflectedSymbol m) x = kernel m (-x) := by
  unfold kernel realSynthesis synthesis
  congr 1
  simpa only [reflectedSymbol, Equiv.neg_apply, neg_neg, mFourier_at_neg] using
    (Equiv.neg (Axis → ℤ)).tsum_eq (fun k => m k * mFourier k (-x))

theorem kernel_neg_symbol (m : (Axis → ℤ) → ℂ) (x : Torus) : kernel (-m) x = -kernel m x := by
  simp only [kernel, realSynthesis, synthesis, Pi.neg_apply, neg_mul, tsum_neg, Complex.neg_re]

theorem deriv_reflect (j : Axis) (m : (Axis → ℤ) → ℂ) :
    derivSymbol j (reflectedSymbol m) = -reflectedSymbol (derivSymbol j m) := by
  funext k
  simp [derivSymbol, reflectedSymbol]

theorem hessian_reflect (i j : Axis) (m : (Axis → ℤ) → ℂ) :
    derivSymbol j (derivSymbol i (greenSymbol (reflectedSymbol m))) =
      reflectedSymbol (derivSymbol i (derivSymbol j (greenSymbol m))) := by
  funext k
  simp only [derivSymbol, greenSymbol, reflectedSymbol, frequencySquare_neg, Pi.neg_apply, Int.cast_neg]
  ring

def kernelTest (m : (Axis → ℤ) → ℂ) (x : Torus) (i : Axis) : Slice :=
  fun y => kernel m (x-y) • EuclideanSpace.single i 1

theorem kernelTest_eq (m : (Axis → ℤ) → ℂ) (x : Torus) (i : Axis) :
    kernelTest m x i = vectorDensity (reflectedSymbol m) (Measure.dirac x)
      (fun _ => EuclideanSpace.single i 1) := by
  funext y
  rw [kernelTest, vectorDensity_dirac, kernel_reflect, neg_sub]

theorem FiniteSymbol.smooth_kernelTest (hm : FiniteSymbol m) (x : Torus) (i : Axis) :
    SmoothSlice (kernelTest m x i) := by
  rw [kernelTest_eq]
  exact hm.reflect.smooth_vectorDensity (integrable_const _)

theorem FiniteSymbol.partial_kernelTest (hm : FiniteSymbol m) (x : Torus) (i j : Axis) :
    partialSlice j (kernelTest m x i) = -kernelTest (derivSymbol j m) x i := by
  have hi : Integrable (fun _ => EuclideanSpace.single i (1 : ℝ)) (Measure.dirac x) :=
    integrable_const _
  have h := hm.reflect.partials_vectorDensity hi [j]
  rw [partialsSlice_cons, partialsSlice_nil, derivsSymbol, derivsSymbol, deriv_reflect] at h
  rw [kernelTest_eq, h]
  funext y
  rw [vectorDensity_dirac, kernel_neg_symbol, kernel_reflect, neg_sub, neg_smul]
  rfl

theorem FiniteSymbol.leray_kernelTest (hm : FiniteSymbol m) (hz : m 0 = 0)
    (x y : Torus) (i j : Axis) :
    leray (kernelTest m x i) y j =
      kernel m (x-y) * EuclideanSpace.single i (1:ℝ) j +
      kernel (derivSymbol i (derivSymbol j (greenSymbol m))) (x-y) := by
  have hz' : reflectedSymbol m 0 = 0 := by rw [reflectedSymbol, neg_zero, hz]
  have hi : Integrable (fun _ => EuclideanSpace.single i (1:ℝ)) (Measure.dirac x) :=
    integrable_const _
  rw [kernelTest_eq, hm.reflect.leray_density_apply hz' hi]
  simp only [scalarDensity, integral_dirac, kernel_reflect, neg_sub, hessian_reflect]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro l _ hl
    simp [hl]

theorem FiniteSymbol.partial_leray_kernelTest (hm : FiniteSymbol m)
    (x : Torus) (i j : Axis) :
    partialSlice j (leray (kernelTest m x i)) = -leray (kernelTest (derivSymbol j m) x i) := by
  rw [← leray_partialSlice (hm.smooth_kernelTest _ _), hm.partial_kernelTest,
    ← neg_one_smul ℝ (kernelTest _ _ _), leray_smul ((hm.deriv j).smooth_kernelTest _ _),
    neg_one_smul]

def FiniteSymbol.residual (hm : FiniteSymbol m) (G : Residual) : Slice :=
  fun x => WithLp.toLp 2 fun i => G (projectTest (kernelTest m x i) (hm.smooth_kernelTest x i))

theorem FiniteSymbol.residual_apply (hm : FiniteSymbol m) (G : Residual) (x : Torus) (i : Axis) :
    hm.residual G x i =
      G (projectTest (kernelTest m x i) (hm.smooth_kernelTest x i)) := rfl



theorem FiniteSymbol.inner_leray_kernelTest (hm : FiniteSymbol m) (hz : m 0 = 0)
    (x y : Torus) (i : Axis) (a : Vec) :
    ⟪leray (kernelTest m x i) y, a⟫ =
      kernel m (x-y) * a i +
        ∑ j, kernel (derivSymbol i (derivSymbol j (greenSymbol m))) (x-y) * a j := by
  rw [Hill.inner_sum]
  simp_rw [hm.leray_kernelTest hz, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj]

theorem FiniteSymbol.integral_leray_kernelTest (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) (x : Torus) (i : Axis) :
    (∫ y, ⟪leray (kernelTest m x i) y, u y⟫ ∂μ) = leray (vectorDensity m μ u) x i := by
  have hi {n : (Axis → ℤ) → ℂ} (hn : FiniteSymbol n) (j : Axis) :
      Integrable (fun y => kernel n (x-y) * u y j) μ :=
    integrable_smul_convolution hn.smooth_kernel.continuous (integrable_coord hu j) x
  have hs (j : Axis) := hi ((hm.green.deriv j).deriv i) j
  simp_rw [hm.inner_leray_kernelTest hz]
  rw [integral_add (hi hm i) (integrable_finsetSum _ (fun j _ => hs j)),
    integral_finsetSum _ (fun j _ => hs j), hm.leray_density_apply hz hu]
  rfl

theorem FiniteSymbol.residual_of_force (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) (he : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ) :
    hm.residual G = leray (vectorDensity m μ u) := by
  ext x i
  rw [hm.residual_apply, ← he]
  exact hm.integral_leray_kernelTest hz hu x i

theorem FiniteSymbol.inner_stress_kernelTest (hm : FiniteSymbol m)
    (D : ℝ) (x y : Torus) (i : Axis) (R : TensorField) :
    ⟪-spatialGradient D (leray (kernelTest m x i)) y, tensorValue R y⟫ =
      ∑ j, D⁻¹ * ⟪leray (kernelTest (derivSymbol j m) x i) y, column R j y⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.neg_apply, spatialGradient_apply, hm.partial_leray_kernelTest, Pi.neg_apply,
    smul_neg, neg_neg, real_inner_smul_left]
  rfl

theorem integrable_inner_continuous {v : Slice} (hv : Continuous v) (hu : Integrable u μ) :
    Integrable (fun y => ⟪v y, u y⟫) μ := by
  let F : C(Torus, Vec) := ⟨v, hv⟩
  refine (hu.norm.const_mul ‖F‖).mono' (hv.aestronglyMeasurable.inner hu.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm y) (norm_nonneg _))

theorem FiniteSymbol.residual_of_stress (hm : FiniteSymbol m)
    (hR : Integrable (tensorValue R) μ)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient D φ.val x, tensorValue R x⟫ ∂μ) = G φ) :
    hm.residual G = ∑ j, D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j)) := by
  ext x i
  rw [hm.residual_apply, ← he]
  change (∫ y, ⟪-spatialGradient D (leray (kernelTest m x i)) y, tensorValue R y⟫ ∂μ) = _
  have hi (j : Axis) := (integrable_inner_continuous
    (smooth_leray ((hm.deriv j).smooth_kernelTest x i)).continuous (integrable_column hR j)).const_mul D⁻¹
  simp_rw [hm.inner_stress_kernelTest]
  rw [integral_finsetSum _ (fun j _ => hi j), Finset.sum_apply]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change _ = L (∑ j, (D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j))) x)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : derivSymbol j m 0 = 0 := by simp [derivSymbol]
  rw [integral_const_mul, (hm.deriv j).integral_leray_kernelTest hz (integrable_column hR j)]
  rfl

theorem FiniteSymbol.smooth_residual_of_force (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : SmoothSlice (hm.residual G) := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [hm.residual_of_force hz hu he]
  exact smooth_leray (hm.smooth_vectorDensity hu)

theorem FiniteSymbol.smooth_residual_of_stress (hm : FiniteSymbol m)
    (h : stressNorm D G ≠ ∞) : SmoothSlice (hm.residual G) := by
  obtain ⟨μ, _, _, R, hR, _, he⟩ := stressNorm_density h
  rw [hm.residual_of_stress hR he]
  exact smoothSlice_sum _ fun j _ => (smooth_leray
    ((hm.deriv j).smooth_vectorDensity (integrable_column hR j))).smul _

theorem FiniteSymbol.residual_projected (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : leray (hm.residual G) = hm.residual G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [hm.residual_of_force hz hu he, leray_idempotent (hm.smooth_vectorDensity hu)]


theorem FiniteSymbol.residual_projected_of_stress (hm : FiniteSymbol m)
    (h : stressNorm D G ≠ ∞) : leray (hm.residual G) = hm.residual G := by
  obtain ⟨μ, _, _, R, hR, _, he⟩ := stressNorm_density h
  have hs (j : Axis) := (hm.deriv j).smooth_vectorDensity (integrable_column hR j)
  rw [hm.residual_of_stress hR he, leray_sum _
    (w := fun j => D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j)))
    (fun j _ => (smooth_leray (hs j)).smul _)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [leray_smul (smooth_leray (hs j)), leray_idempotent (hs j)]

def FiniteSymbol.physicalResidual (hm : FiniteSymbol m) (D : ℝ) (G : Residual) : Slice :=
  (D^3)⁻¹ • hm.residual G

theorem FiniteSymbol.physicalL1_residual (hm : FiniteSymbol m) (hD : 0 < D) (G : Residual) :
    physicalL1 D (hm.physicalResidual D G) = ∫ x, ‖hm.residual G x‖ ∂dx := by
  rw [FiniteSymbol.physicalResidual, physicalL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hD 3)),
    mul_inv_cancel₀ (pow_ne_zero _ hD.ne'), one_mul]

theorem FiniteSymbol.physicalResidual_box (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hD : 0 < D) (hu : Integrable u dx)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂Chart.boxVolume D⁻¹) = G φ) :
    hm.physicalResidual D G = leray (vectorMultiplier m u) := by
  have hi : Integrable u (Chart.boxVolume D⁻¹) := by
    rw [Chart.boxVolume]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  rw [FiniteSymbol.physicalResidual, hm.residual_of_force hz hi he,
    vectorDensity_boxVolume hD, hm.vectorDensity_dx hu, leray_smul (hm.smooth_vector u),
    inv_smul_smul₀ (pow_ne_zero _ hD.ne')]

theorem FiniteSymbol.residual_force_L1 (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) :
    (∫ x, ‖hm.residual G x‖ ∂dx) ≤ (∫ x, lerayMajorant m x ∂dx) * (forceNorm G).toReal := by
  obtain ⟨μ, _, _, u, hu, he, hf⟩ := forceNorm_density h
  rw [hm.residual_of_force hz hu hf, ← he]
  exact hm.integral_leray hz hu

theorem FiniteSymbol.residual_stress_L1 (hm : FiniteSymbol m) (hD : 0 < D)
    (h : stressNorm D G ≠ ∞) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ j, (∫ x, lerayMajorant (derivSymbol j m) x ∂dx) ≤ C) :
    (∫ x, ‖hm.residual G x‖ ∂dx) ≤ D⁻¹ * C * (Real.sqrt 3 * (stressNorm D G).toReal) := by
  obtain ⟨μ, _, _, R, hR, he, hf⟩ := stressNorm_density h
  let V (j : Axis) := leray (vectorDensity (derivSymbol j m) μ (column R j))
  have hi (j : Axis) : Integrable (V j) dx :=
    (smooth_leray ((hm.deriv j).smooth_vectorDensity (integrable_column hR j))).integrable
  have hsum (j : Axis) : Integrable (fun x => D⁻¹ * ‖V j x‖) dx := (hi j).norm.const_mul _
  rw [hm.residual_of_stress hR hf, ← he]
  calc
    _ ≤ ∫ x, ∑ j, D⁻¹ * ‖V j x‖ ∂dx := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_finsetSum _ (fun j _ => hsum j)) (ae_of_all _ fun x => ?_)
      change ‖(∑ j, D⁻¹ • V j) x‖ ≤ _
      rw [Finset.sum_apply]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le])
    _ ≤ D⁻¹ * C * ∑ j, ∫ y, ‖column R j y‖ ∂μ := by
      rw [integral_finsetSum _ (fun j _ => hsum j), Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hz : derivSymbol j m 0 = 0 := by simp [derivSymbol]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (((hm.deriv j).integral_leray hz
        (integrable_column hR j)).trans (mul_le_mul_of_nonneg_right (hb _)
          (integral_nonneg fun _ => norm_nonneg _))) (inv_pos.mpr hD).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_integral_column_le hR) (mul_nonneg (inv_pos.mpr hD).le hc)


theorem exists_leray_band_L1 (js : List Axis) :
    ∃ C > (0:ℝ), ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (bandSymbol r)) x ∂dx) ≤ C / r^js.length := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.leray_L1 smooth_bandProfile
    (by norm_num : (0:ℝ) < 1/4) 0 js
  refine ⟨C, hC, fun r hr => ?_⟩
  simpa [mixedHeatSymbol, timeSymbol_zero, heatSymbol_zero, heatFactor, div_eq_mul_inv] using
    hb (finite_bandSymbol hr) hr (by norm_num : (0:ℝ) ≤ 1 * 0) (bandSymbol_sample r)

theorem exists_leray_band_deriv_L1 :
    ∃ C > (0:ℝ), ∀ r : ℝ, 0 < r → ∀ j,
      (∫ x, lerayMajorant (derivSymbol j (bandSymbol r)) x ∂dx) ≤ C / r := by
  choose C hC hb using fun j => exists_leray_band_L1 [j]
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_max_image C Finset.univ_nonempty
  refine ⟨C l, hC l, fun r hr j => ?_⟩
  have h := hb j r hr
  simp only [derivsSymbol, List.length_cons, List.length_nil, zero_add, pow_one] at h
  exact h.trans (div_le_div_of_nonneg_right (hl _ (Finset.mem_univ _)) hr.le)

/-- 物理频带作用于投影分布。定义不依赖任何代表测度。 -/
def residualBand {D d : ℝ} (hd : 0 < d) (hD : 0 < D) (G : Residual) : Slice :=
  (finite_bandSymbol (div_pos hd hD)).physicalResidual D G

/-- 原稿 (2.28)，允许任一范数取无穷，并保留两项各自的常数。 -/
theorem residualBand_estimates :
    ∃ C₀ > (0:ℝ), ∃ C₁ > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) (G : Residual),
      ENNReal.ofReal (physicalL1 D (residualBand hd hD G)) ≤
        min (ENNReal.ofReal C₀ * forceNorm G) (ENNReal.ofReal (C₁/d) * stressNorm D G) := by
  obtain ⟨A, hA, ha⟩ := exists_leray_band_L1 []
  obtain ⟨B, hB, hb⟩ := exists_leray_band_deriv_L1
  refine ⟨A, hA, B * Real.sqrt 3, by positivity, ?_⟩
  intro D d hd hD G
  have hr := div_pos hd hD
  have hm := finite_bandSymbol hr
  rw [residualBand, hm.physicalL1_residual hD]
  refine le_min ?_ ?_
  · by_cases hf : forceNorm G = ∞
    · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne']
      exact le_top
    have hK := ha _ hr
    simp only [derivsSymbol, List.length_nil, pow_zero, div_one] at hK
    have he := (hm.residual_force_L1 (bandSymbol_zero _) hf).trans
      (mul_le_mul_of_nonneg_right hK ENNReal.toReal_nonneg)
    exact (ENNReal.ofReal_le_ofReal he).trans_eq (by
      rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_toReal hf])
  · have hc : 0 < B * Real.sqrt 3 / d := by positivity
    by_cases hf : stressNorm D G = ∞
    · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      exact le_top
    have he := hm.residual_stress_L1 hD hf (div_pos hB hr).le (hb _ hr)
    have hs : D⁻¹ * (B / (d/D)) * (Real.sqrt 3 * (stressNorm D G).toReal) =
        B * Real.sqrt 3 / d * (stressNorm D G).toReal := by field_simp
    rw [hs] at he
    exact (ENNReal.ofReal_le_ofReal he).trans_eq (by
      rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hf])

end Hexagon.Fourier
