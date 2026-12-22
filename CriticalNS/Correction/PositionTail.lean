module

public import CriticalNS.Vortex.PositionBands
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
初始位置乘子的空间尾项。权重转移只需两集合相距至少 ρ。
对任意坐标导数与整数衰减阶保留 d⁻ᵏ 和 (1+ρ/d)⁻ᵖ。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Damped Set
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Torus} {f : Torus → E} {K w : Torus → ℝ} {B D d d₀ ρ : ℝ}
  {s : Set Torus} {F : TensorField}

theorem weighted_kernel_tail (hK : Continuous K) (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hs : MeasurableSet s) (hb : ∀ x ∈ s, B ≤ w x) :
    (∫ x in s, |K x| ∂dx) * B ≤ ∫ x, |K x| * w x ∂dx := by
  have hi := (hK.abs.mul hw).integrable_of_hasCompactSupport (μ := dx) (.of_compactSpace _)
  have hj := (hK.abs.mul continuous_const).integrable_of_hasCompactSupport
    (μ := dx.restrict s) (f := fun x => |K x| * B) (.of_compactSpace _)
  rw [← integral_mul_const]
  exact (setIntegral_mono_on hj hi.integrableOn hs (fun x hx =>
    mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _))).trans
    (setIntegral_le_integral hi (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (hp x)))

theorem weighted_convolution_tail [SFinite μ] (hK : Continuous K)
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (hf : Integrable f μ)
    (hB : 0 ≤ B) (hs : MeasurableSet s) (hb : ∀ x ∈ s, ∀ y, f y ≠ 0 → B ≤ w (x-y)) :
    (∫ x in s, ‖∫ y, K (x-y) • f y ∂μ‖ ∂dx) * B ≤
      (∫ z, |K z| * w z ∂dx) * ∫ y, ‖f y‖ ∂μ := by
  have hi := (integrable_smul_prod (hK.mul hw) hf).norm.integral_prod_left
  have he := integral_norm_smul_prod (hK.mul hw) hf
  simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (hp _)] at he
  rw [← integral_mul_const, ← he]
  refine le_trans ?_ (setIntegral_le_integral (s := s) hi
    (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _))
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) hB)
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hB).trans ?_
  rw [← integral_mul_const]
  refine integral_mono ((integrable_smul_convolution hK hf x).norm.mul_const _)
    (integrable_smul_convolution (hK.mul hw) hf x).norm fun y => ?_
  by_cases hy : f y = 0
  · simp [hy]
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp _)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb x hx y hy) (abs_nonneg _)) (norm_nonneg _)

def positionMoment (p : ℕ) (js : List Axis) : ℝ :=
  max (kernelMoment (derivsProfile js lowProfile) p) (kernelMoment (derivsProfile js bandProfile) p)

theorem positionMoment_nonneg (p : ℕ) (js : List Axis) : 0 ≤ positionMoment p js :=
  (kernelMoment_nonneg _ _).trans (le_max_left _ _)

theorem weighted_position (hD : 0 < D) (h₀ : 0 < d₀) (j p : ℕ) (js : List Axis) :
    (∫ x, |partials js (kernel (positionSymbol D d₀ j)) x| *
      (1 + flatDist x 0 / (wavelength d₀ j / D))^p ∂dx) ≤
      positionMoment p js / (wavelength d₀ j / D)^js.length := by
  cases j with
  | zero =>
    simp only [positionSymbol_zero, wavelength, pow_zero, div_one]
    exact (weighted_partialXs_low (div_pos h₀ hD) p js).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  | succ j =>
    rw [positionSymbol_succ]
    have hd := wavelength_pos h₀ (j+1)
    exact (weighted_partialXs_band (div_pos hd hD) p js).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

theorem position_weight_le (hd : 0 < d) (hρ : 0 ≤ ρ) {x : Torus}
    (hx : ρ ≤ D * flatDist x 0) (p : ℕ) :
    (1 + ρ/d)^p ≤ (1 + flatDist x 0 / (d/D))^p := by
  rw [div_div_eq_mul_div, mul_comm (flatDist x 0)]
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right hx hd.le) _) _

theorem positionKernel_derivative_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ)
    (j p : ℕ) (js : List Axis) :
    (∫ x in {x | ρ ≤ D * flatDist x 0}, |partials js (kernel (positionSymbol D d₀ j)) x| ∂dx) ≤
      positionMoment p js / (wavelength d₀ j / D)^js.length / (1 + ρ / wavelength d₀ j)^p := by
  have hd := wavelength_pos h₀ j
  have hr := div_pos hd hD
  have hm := finite_positionSymbol hD h₀ j
  have hs : MeasurableSet {x | ρ ≤ D * flatDist x 0} :=
    measurableSet_le measurable_const (measurable_const.mul (continuous_flatDist 0).measurable)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (weighted_position hD h₀ j p js)
  refine weighted_kernel_tail (hm.smooth_kernel.partials js).continuous
    ((continuous_const.add ((continuous_flatDist 0).div_const _)).pow _) ?_ hs
    (fun _ hx => position_weight_le hd hρ hx p)
  exact fun _ => pow_nonneg (add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) hr.le)) _

theorem positionKernel_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ) (j p : ℕ) :
    (∫ x in {x | ρ ≤ D * flatDist x 0}, |kernel (positionSymbol D d₀ j) x| ∂dx) ≤
      positionMoment p [] / (1 + ρ / wavelength d₀ j)^p := by
  simpa only [partials_nil, List.length_nil, pow_zero, div_one] using
    positionKernel_derivative_tail hD h₀ hρ j p []

theorem FiniteSymbol.partials_tensor {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (js : List Axis) (F : TensorField) :
    partialsTensor js (tensorMultiplier m F) = tensorMultiplier (derivsSymbol js m) F :=
  funext fun i => funext fun j => hm.partialXs_scalar js (F i j)

theorem tensorMass_restrict_box (hD : 0 < D) (s : Set Torus) (F : TensorField) :
    tensorMass ((boxVolume D⁻¹).restrict s) F = D^3 * tensorMass (dx.restrict s) F := by
  rw [tensorMass, boxVolume, inv_pow, inv_inv, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, tensorMass]

theorem positionBand_derivative_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist x y)
    (j p : ℕ) (js : List Axis) :
    tensorMass ((boxVolume D⁻¹).restrict s) (physicalTensorPartial D js (positionBand D d₀ j F)) ≤
      positionMoment p js / (wavelength d₀ j)^js.length / (1 + ρ / wavelength d₀ j)^p *
        tensorMass (boxVolume D⁻¹) F := by
  have hd := wavelength_pos h₀ j
  have hr := div_pos hd hD
  have hm := finite_positionSymbol hD h₀ j
  have hb := weighted_position hD h₀ j p js
  rw [hm.partialXs_kernel] at hb
  have hg' (x : Torus) (hx : x ∈ s) (y : Torus) (hy : tensorValue F y ≠ 0) :
      (1 + ρ / wavelength d₀ j)^p ≤ (1 + flatDist (x-y) 0 / (wavelength d₀ j/D))^p :=
    position_weight_le hd hρ (by
      have he : flatDist (x-y) 0 = flatDist x y := by simpa only [sub_self] using flatDist_sub x y y
      rw [he]
      exact hg x hx y hy) _
  have he := weighted_convolution_tail (μ := dx) ((hm.derivs js).smooth_kernel.continuous)
    ((continuous_const.add ((continuous_flatDist 0).div_const _)).pow _)
    (fun _ => pow_nonneg (add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) hr.le)) _)
    hF (by positivity) hs hg'
  have ht := (le_div_iff₀ (by positivity : 0 < (1 + ρ / wavelength d₀ j)^p)).mpr
    (he.trans (mul_le_mul_of_nonneg_right hb (tensorMass_nonneg dx F)))
  rw [tensorMass_restrict_box hD, physicalTensorPartial, tensorMass_smul, positionBand,
    hm.partials_tensor, abs_of_pos (inv_pos.mpr (pow_pos hD _)), tensorMass_box hD]
  simp only [tensorMass, (hm.derivs js).tensor_eq_integral hF]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (D^js.length)⁻¹)) (by positivity : 0 ≤ D^3)).trans_eq ?_
  rw [div_pow]
  field_simp

theorem positionBand_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist x y) (j p : ℕ) :
    tensorMass ((boxVolume D⁻¹).restrict s) (positionBand D d₀ j F) ≤
      positionMoment p [] / (1 + ρ / wavelength d₀ j)^p * tensorMass (boxVolume D⁻¹) F := by
  simpa only [physicalTensorPartial_nil, List.length_nil, pow_zero, div_one] using
    positionBand_derivative_tail hD h₀ hρ hF hs hg j p []

theorem position_decay_uniform (h₀ : 0 < d₀) (h₂ : d₀ ≤ 2) (hρ : 0 ≤ ρ) (j p : ℕ) :
    positionMoment p [] / (1 + ρ / wavelength d₀ j)^p ≤
      2^p * positionMoment p [] / (1 + ρ)^p := by
  have hd := wavelength_pos h₀ j
  have h : 1 + ρ ≤ 2 * (1 + ρ / wavelength d₀ j) := by
    linarith [div_le_div_of_nonneg_left hρ hd ((wavelength_le h₀.le j).trans h₂)]
  have hp := positionMoment_nonneg p []
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2^p * positionMoment p [])
    (by positivity) (pow_le_pow_left₀ (by positivity) h p))
  rw [mul_pow, mul_div_mul_left _ _ (by positivity : (2:ℝ)^p ≠ 0)]

theorem positionKernel_tail_uniform (hD : 0 < D) (h₀ : 0 < d₀) (h₂ : d₀ ≤ 2)
    (hρ : 0 ≤ ρ) (j p : ℕ) :
    (∫ x in {x | ρ ≤ D * flatDist x 0}, |kernel (positionSymbol D d₀ j) x| ∂dx) ≤
      2^p * positionMoment p [] / (1 + ρ)^p :=
  (positionKernel_tail hD h₀ hρ j p).trans (position_decay_uniform h₀ h₂ hρ j p)

theorem positionBand_tail_uniform (hD : 0 < D) (h₀ : 0 < d₀) (h₂ : d₀ ≤ 2)
    (hρ : 0 ≤ ρ) (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist x y) (j p : ℕ) :
    tensorMass ((boxVolume D⁻¹).restrict s) (positionBand D d₀ j F) ≤
      2^p * positionMoment p [] / (1 + ρ)^p * tensorMass (boxVolume D⁻¹) F :=
  (positionBand_tail hD h₀ hρ hF hs hg j p).trans (mul_le_mul_of_nonneg_right
    (position_decay_uniform h₀ h₂ hρ j p) (tensorMass_nonneg _ _))

end CriticalNS.Fourier
