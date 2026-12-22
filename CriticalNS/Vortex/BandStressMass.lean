module

public import CriticalNS.Vortex.BandStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
频带应力的物理 Frobenius 质量。力和应力代表分别给 d 与 1 的增益。
先证明每个坐标多重偏导的核界，再按阶数统一常数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real ENNReal

variable {u : Slice} {F : TensorField} {μ : Measure Torus} {D d ρ : ℝ} {G : Residual}

def partialsTensor (js : List Axis) (F : TensorField) : TensorField := fun i j => partials js (F i j)

def physicalTensorPartial (D : ℝ) (js : List Axis) (F : TensorField) : TensorField :=
  (D^js.length)⁻¹ • partialsTensor js F

theorem physicalTensorPartial_nil (D : ℝ) (F : TensorField) :
    physicalTensorPartial D [] F = F := by
  simp only [physicalTensorPartial, List.length_nil, pow_zero, inv_one, one_smul]
  rfl

theorem smooth_partialsTensor (hF : SmoothTensor F) (js : List Axis) :
    SmoothTensor (partialsTensor js F) := fun i j => (hF i j).partials js

theorem partialsTensor_smul (hF : SmoothTensor F) (a : ℝ) (js : List Axis) :
    partialsTensor js (a • F) = a • partialsTensor js F := by
  induction js with
  | nil => rfl
  | cons k js ih =>
    funext i j
    change partialX k (partialsTensor js (a • F) i j) = a • partialX k (partialsTensor js F i j)
    rw [ih]
    exact partialX_const_mul (smooth_partialsTensor hF js i j) a k

theorem partialsTensor_symGradient (hu : SmoothSlice u) (js : List Axis) :
    partialsTensor js (symGradient u) = symGradient (partialsSlice js u) := by
  induction js with
  | nil => rfl
  | cons k js ih =>
    funext i j
    change partialX k (partialsTensor js (symGradient u) i j) = _
    have hs := smooth_partialsSlice hu js
    rw [ih, symGradient, partialX_add ((hs i).partialX j) ((hs j).partialX i),
      partialX_comm (hs i) k j, partialX_comm (hs j) k i]
    rfl

theorem tensorMass_smul (μ : Measure Torus) (F : TensorField) (c : ℝ) :
    tensorMass μ (c • F) = |c| * tensorMass μ F := by
  have he (x : Torus) : tensorValue (c • F) x = c • tensorValue F x := rfl
  simp only [tensorMass, he, norm_smul, Real.norm_eq_abs, integral_const_mul]

theorem tensorMass_box (hD : 0 < D) (F : TensorField) :
    tensorMass (boxVolume D⁻¹) F = D^3 * tensorMass dx F := by
  rw [tensorMass, integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, tensorMass]

theorem norm_tensorValue_transpose (F : TensorField) (x : Torus) :
    ‖tensorValue (fun i j => F j i) x‖ = ‖tensorValue F x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [tensorValue_norm_sq, tensorValue_norm_sq, Finset.sum_comm]

theorem norm_symGradient (u : Slice) (x : Torus) :
    ‖tensorValue (symGradient u) x‖ ≤ 2 * ∑ j, ‖partialSlice j u x‖ := by
  let F : TensorField := fun i j => partialX j (fun y => u y i)
  have he : tensorValue (symGradient u) x =
      tensorValue F x + tensorValue (fun i j => F j i) x := rfl
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_tensorValue_transpose F x, ← two_mul]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (by positivity)) (by norm_num)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg (partialSlice j u x))

theorem tensorMass_symGradient (hu : SmoothSlice u) :
    tensorMass dx (symGradient u) ≤ 2 * ∑ j, ∫ x, ‖partialSlice j u x‖ ∂dx := by
  have hi (j : Axis) := (smooth_partialSlice hu j).integrable.norm
  rw [tensorMass, ← integral_finsetSum _ (fun j _ => hi j), ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((integrable_finsetSum _ fun j _ => hi j).const_mul _) (ae_of_all _ (norm_symGradient u))

theorem derivsSymbol_deriv (m : (Axis → ℤ) → ℂ) (j : Axis) (js : List Axis) :
    derivsSymbol js (derivSymbol j m) = derivSymbol j (derivsSymbol js m) := by
  induction js with
  | nil => rfl
  | cons l js ih =>
    rw [derivsSymbol, ih, derivsSymbol]
    funext k
    exact mul_left_comm _ _ _

theorem FiniteSymbol.partials_residual_of_stress {m : (Axis → ℤ) → ℂ}
    (hm : FiniteSymbol m) (h : stressNorm D G ≠ ∞) (js : List Axis) :
    partialsSlice js (hm.residual G) = (hm.derivs js).residual G := by
  obtain ⟨μ, _, _, R, hR, _, he⟩ := stressNorm_density h
  have hs (j : Axis) := (hm.deriv j).smooth_vectorDensity (integrable_column hR j)
  rw [hm.residual_of_stress hR he, (hm.derivs js).residual_of_stress hR he,
    partialsSlice_sum (V := fun j => D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j)))
      (fun j => (smooth_leray (hs j)).smul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialsSlice_smul (smooth_leray (hs j)), partialsSlice_leray (hs j),
    (hm.deriv j).partials_vectorDensity (integrable_column hR j), derivsSymbol_deriv]

theorem bandStress_mass_eq (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞ ∨ stressNorm D G ≠ ∞) (js : List Axis) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) =
      D / D^js.length * tensorMass dx
        (symGradient (partialsSlice js ((finite_bandSymbol (div_pos hd hD)).green.residual G))) := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  have hs := h.elim (hm.smooth_residual_of_force (greenSymbol_zero _)) hm.smooth_residual_of_stress
  rw [physicalTensorPartial, bandStress, partialsTensor_smul (smooth_symGradient hs),
    partialsTensor_symGradient hs, tensorMass_box hD, tensorMass_smul, tensorMass_smul,
    abs_of_pos (inv_pos.mpr (pow_pos hD _)), abs_of_pos (div_pos hD (pow_pos hD _))]
  field_simp

theorem exists_green_band_L1 (js : List Axis) :
    ∃ C > (0:ℝ), ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (greenSymbol (bandSymbol r))) x ∂dx) ≤
        C * r^2 / r^js.length := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.green.leray_L1
    (smooth_greenProfile smooth_bandProfile annularSupport_bandProfile)
    (by norm_num : (0:ℝ) < 1/4) 0 js
  refine ⟨C, hC, fun r hr => ?_⟩
  simpa [mixedHeatSymbol, timeSymbol_zero, heatSymbol_zero, heatFactor, div_eq_mul_inv,
    abs_of_nonneg (sq_nonneg r)] using hb (finite_bandSymbol hr).green hr
      (by norm_num : (0:ℝ) ≤ 1 * 0) (greenSymbol_eq hr (bandSymbol_sample r))

theorem green_band_L1_uniform (n : ℕ) :
    ∃ C > (0:ℝ), ∀ js : List Axis, js.length = n → ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (greenSymbol (bandSymbol r))) x ∂dx) ≤
        C * r^2 / r^n := by
  have hp {js : List Axis} {a b : ℝ} (hab : a ≤ b) (r : ℝ) (hr : 0 < r) :
      a * r^2 / r^js.length ≤ b * r^2 / r^js.length :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (sq_nonneg r)) (by positivity)
  obtain ⟨C, hC, hb⟩ := uniform_derivative_constants
    (P := fun _ js a => ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (greenSymbol (bandSymbol r))) x ∂dx) ≤
        a * r^2 / r^js.length)
    (fun _ js _ _ hab ha r hr => (ha r hr).trans (hp (js := js) hab r hr))
    (fun _ => exists_green_band_L1) 0 n
  refine ⟨C, hC, fun js hj r hr => ?_⟩
  simpa only [hj] using hb 0 le_rfl js hj r hr

theorem bandStress_mass_sum (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞ ∨ stressNorm D G ≠ ∞) (js : List Axis) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
      D / D^js.length * (2 * ∑ j, ∫ x,
        ‖((finite_bandSymbol (div_pos hd hD)).green.derivs (j :: js)).residual G x‖ ∂dx) := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  have hs := h.elim (hm.smooth_residual_of_force (greenSymbol_zero _)) hm.smooth_residual_of_stress
  rw [bandStress_mass_eq hd hD h]
  refine mul_le_mul_of_nonneg_left ((tensorMass_symGradient (smooth_partialsSlice hs js)).trans_eq ?_)
    (by positivity)
  rcases h with hf | ht
  · simp_rw [← hm.partials_residual (greenSymbol_zero _) hf, partialsSlice_cons]
  · simp_rw [← hm.partials_residual_of_stress ht, partialsSlice_cons]

theorem bandStress_mass_bound (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞ ∨ stressNorm D G ≠ ∞)
    (js : List Axis) {B : ℝ}
    (hb : ∀ j, (∫ x, ‖((finite_bandSymbol (div_pos hd hD)).green.derivs (j :: js)).residual G x‖ ∂dx) ≤ B) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
      D / D^js.length * (6 * B) := by
  refine (bandStress_mass_sum hd hD h js).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_) (by positivity))
  simp [Axis]
  ring

theorem bandStress_mass_force (n : ℕ) :
    ∃ C > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, forceNorm G ≠ ∞ →
      ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        C * d / d^n * (forceNorm G).toReal := by
  obtain ⟨C, hC, hb⟩ := green_band_L1_uniform (n+1)
  refine ⟨6*C, by positivity, ?_⟩
  intro D d hd hD G h js hj
  have hr := div_pos hd hD
  have hm := (finite_bandSymbol hr).green
  have he (j : Axis) := ((hm.derivs (j :: js)).residual_force_L1
    (derivsSymbol_zero_at (greenSymbol_zero _) _) h).trans
      (mul_le_mul_of_nonneg_right (hb (j :: js) (by simp [hj]) _ hr) ENNReal.toReal_nonneg)
  refine (bandStress_mass_bound hd hD (Or.inl h) js he).trans_eq ?_
  rw [hj, pow_succ _ n, div_pow _ _ n]
  field_simp

theorem bandStress_mass_stress (n : ℕ) :
    ∃ C > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual},
      stressNorm D G ≠ ∞ → ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        C / d^n * (stressNorm D G).toReal := by
  obtain ⟨C, hC, hb⟩ := green_band_L1_uniform (n+2)
  refine ⟨6*C*Real.sqrt 3, by positivity, ?_⟩
  intro D d hd hD G hs js hj
  have hr := div_pos hd hD
  have hm := (finite_bandSymbol hr).green
  have he (j : Axis) := (hm.derivs (j :: js)).residual_stress_L1 hD hs
    (show 0 ≤ C * (d/D)^2 / (d/D)^(n+2) by positivity)
    (fun l => hb (l :: j :: js) (by simp [hj]) _ hr)
  refine (bandStress_mass_bound hd hD (Or.inr hs) js he).trans_eq ?_
  rw [hj, pow_add _ n 2, div_pow _ _ n]
  field_simp

theorem bandStress_mass_estimates (n : ℕ) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual},
      forceNorm G ≠ ∞ → stressNorm D G ≠ ∞ → ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        min (A * d / d^n * (forceNorm G).toReal) (B / d^n * (stressNorm D G).toReal) := by
  obtain ⟨A, hA, ha⟩ := bandStress_mass_force n
  obtain ⟨B, hB, hb⟩ := bandStress_mass_stress n
  refine ⟨A, hA, B, hB, ?_⟩
  intro D d hd hD G hf hs js hj
  exact le_min (ha hd hD hf js hj) (hb hd hD hs js hj)

/-- 一种残差范数为无穷时，另一种估计仍然有效。 -/
theorem bandStress_mass_dual (n : ℕ) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) (G : Residual),
      ∀ js : List Axis, js.length = n →
      ENNReal.ofReal (tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G))) ≤
        min (ENNReal.ofReal (A * d / d^n) * forceNorm G)
          (ENNReal.ofReal (B / d^n) * stressNorm D G) := by
  obtain ⟨A, hA, ha⟩ := bandStress_mass_force n
  obtain ⟨B, hB, hb⟩ := bandStress_mass_stress n
  refine ⟨A, hA, B, hB, ?_⟩
  intro D d hd hD G js hj
  refine le_min ?_ ?_
  · by_cases h : forceNorm G = ∞
    · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < A * d / d^n)).ne']
      exact le_top
    exact (ENNReal.ofReal_le_ofReal (ha hd hD h js hj)).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h])
  · by_cases h : stressNorm D G = ∞
    · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < B / d^n)).ne']
      exact le_top
    exact (ENNReal.ofReal_le_ofReal (hb hd hD h js hj)).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h])

theorem bandStress_mass_cell (n : ℕ) :
    ∃ C > (0:ℝ), ∀ {D d ρ : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, 0 ≤ ρ →
      forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        C * ρ / d^n * min d 1 := by
  obtain ⟨A, hA, B, hB, hb⟩ := bandStress_mass_estimates n
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro D d ρ hd hD G hρ hf hs js hj
  have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hs' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  have hfρ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq (ENNReal.toReal_ofReal hρ)
  have hsρ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hρ)
  refine (hb hd hD hf' hs' js hj).trans ?_
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ max A B * ρ / d^n)]
  exact min_le_min
    ((mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A B)
      hd.le) (by positivity)) hfρ ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring))
    ((mul_le_mul (div_le_div_of_nonneg_right (le_max_right A B)
      (by positivity)) hsρ ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring))

theorem bandStress_mass :
    ∃ C > (0:ℝ), ∀ {D d ρ : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, 0 ≤ ρ →
      forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      tensorMass (boxVolume D⁻¹) (bandStress hd hD G) ≤ C * ρ * min d 1 := by
  obtain ⟨C, hC, hb⟩ := bandStress_mass_cell 0
  refine ⟨C, hC, ?_⟩
  intro D d ρ hd hD G hρ hf hs
  simpa only [physicalTensorPartial_nil, pow_zero, div_one] using hb hd hD hρ hf hs [] rfl

end CriticalNS.Fourier
