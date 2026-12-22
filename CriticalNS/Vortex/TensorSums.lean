module

public import CriticalNS.Vortex.TensorCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
把有限多个局域张量相加并取保向旋转群平均。
总量使用物理 W¹,¹ 范数，投影残差按线性叠加。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {V : ι → TensorField} {F H : TensorField} {D b : ℝ}

def tensorW11 (D : ℝ) (F : TensorField) : ℝ :=
  tensorMass (boxVolume D⁻¹) F + tensorGradientMass D F

theorem tensorW11_nonneg (D : ℝ) (F : TensorField) : 0 ≤ tensorW11 D F :=
  add_nonneg (tensorMass_nonneg _ _) (tensorGradientMass_nonneg _ _)

theorem smoothTensor_add (hF : SmoothTensor F) (hH : SmoothTensor H) : SmoothTensor (F+H) :=
  fun i j => ContDiff.add (hF i j) (hH i j)

theorem tensorDiv_add (hF : SmoothTensor F) (hH : SmoothTensor H) :
    tensorDiv (F+H) = tensorDiv F + tensorDiv H := by
  have he := tensorDiv_sub (smoothTensor_add hF hH) hH
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem tensorGradient_add (hF : SmoothTensor F) (hH : SmoothTensor H) (D : ℝ) (x : Torus) :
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

theorem tensorW11_add_le (D : ℝ) (hF : SmoothTensor F) (hH : SmoothTensor H) :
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

theorem tensorGradientMass_sum_le (D : ℝ) (hV : ∀ i, SmoothTensor (V i)) :
    tensorGradientMass D (∑ i, V i) ≤ ∑ i, tensorGradientMass D (V i) := by
  simp only [tensorGradientMass, tensorGradient_sum hV]
  exact integral_norm_sum_le (fun i => continuous_tensorGradient (hV i) D) _

theorem tensorW11_sum_le (D : ℝ) (hV : ∀ i, SmoothTensor (V i)) :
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

theorem stressResidual_average_sum (hD : 0 < D) (hV : ∀ i, SmoothTensor (V i)) :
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

theorem bandStress_mass_gradient :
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

theorem bandStress_cutoff_bound :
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
