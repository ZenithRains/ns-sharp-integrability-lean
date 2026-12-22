module

public import CriticalNS.Vortex.ShortPaths
public import CriticalNS.Transport.PositiveKernel
public import CriticalNS.Transport.HeatStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 正权重引理的共同上界。比较任意频率球的再生核，频带允许包含零模。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {h Q R : ℝ} {f : Torus → ℝ} {H : TensorField}

def lowCost (s : ℝ) := (max 1 s)^36 * lowDecay 36 / (s^3 * lowerMass)

theorem lowCost_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lowCost s :=
  div_nonneg (mul_nonneg (by positivity) (lowDecay_nonneg _))
    (mul_nonneg (pow_nonneg hs _) lowerMass_pos.le)

theorem low_vs_positive {s : ℝ} (hs : 0 < s) (z : Vec) :
    ‖𝓕⁻ lowProfile z‖ ≤ lowCost s * (s^3 * positiveKernel (s • z)) := by
  have h0 := lowerMass_pos
  have hz : 1 + ‖s • z‖ ≤ max 1 s * (1+‖z‖) := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg _))
  calc
    _ ≤ (max 1 s)^36 * lowDecay 36 / (1+‖s • z‖)^36 := by
      rw [le_div_iff₀' (by positivity)]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 36)
        (norm_nonneg _)).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (low_decay 36 z) (by positivity)
    _ = lowCost s * (s^3 * (lowerMass / (1+‖s • z‖)^36)) := by
      unfold lowCost
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (kernel_lower _) (by positivity)) (lowCost_nonneg hs.le)

def majorantRadius (Q : ℝ) := max Q (envelopeRadius 4)

theorem majorantRadius_ge (Q : ℝ) : 1 ≤ majorantRadius Q :=
  (one_le_radius _).trans (le_max_right _ _)

def positiveSymbol (h : ℝ) := envelopeSymbol positiveKernel h

theorem low_dominated_ball (hh : 0 < h) (hQ : 0 < Q) (x : Torus) :
    |kernel (lowSymbol (h/Q)) x| ≤ lowCost (2*π/Q) * kernel (positiveSymbol h) x := by
  obtain ⟨hi,hF⟩ := Kernel.inverse_kernel smooth_lowProfile compactSupport_lowProfile
  refine (finite_lowSymbol (div_pos hh hQ)).compare_scaled (actual_kernel.finite hh)
    hi kernel_integrable (a := 2*π*(h/Q)) (by positivity) hh ?_ (fun _ => rfl) ?_ x
  · intro k
    rw [hF]
    rfl
  · intro z
    rw [show 2*π*(h/Q)/h = 2*π/Q by field_simp]
    exact low_vs_positive (by positivity) z

def positiveAverage (h : ℝ) (H : TensorField) : Torus → ℝ :=
  scalarMultiplier (positiveSymbol h) (fun x => ‖tensorValue H x‖)

def majorant (h Q : ℝ) (H : TensorField) (x : Torus) :=
  4 * lowCost (2*π/Q) * positiveAverage h H x

theorem entry_le (H : TensorField) (i j : Axis) (x : Torus) :
    |H i j x| ≤ ‖tensorValue H x‖ :=
  (Hill.coord_le (column H j x) i).trans (PiLp.norm_apply_le (tensorValue H x) j)

theorem tensor_int (hH : ∀ i j, H i j ∈ band (freqBall h Q)) :
    Integrable (tensorValue H) dx :=
  integrable_tensorValue fun j =>
    (SmoothTensor.column (F := H) (fun i j => (hH i j).1) j).integrable

theorem positiveAverage_nonneg (hh : 0 < h) (hH : ∀ i j, H i j ∈ band (freqBall h Q))
    (x : Torus) : 0 ≤ positiveAverage h H x :=
  nonneg_convolution (actual_kernel.finite hh) (actual_kernel.kernel_nonneg hh)
    (tensor_int hH).norm (fun _ => norm_nonneg _) x

theorem positiveAverage_bound (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (i j : Axis) (x : Torus) :
    |H i j x| ≤ lowCost (2*π/Q) * positiveAverage h H x := by
  have hf := (mem_freq_band hh).mp (hH i j)
  have he := congrFun (reproduced_of_bound hh hQ hf.1 hf.2) x
  rw [(finite_lowSymbol (div_pos hh hQ)).scalar_eq_integral
    ((hf.1.memLp 1).integrable le_rfl)] at he
  have hK := actual_kernel.finite hh
  have hi : Integrable (fun y => kernel (positiveSymbol h) (x-y) * ‖tensorValue H y‖) dx :=
    integrable_smul_convolution hK.smooth_kernel.continuous (tensor_int hH).norm x
  rw [← he, ← Real.norm_eq_abs, positiveAverage, positiveSymbol,
    hK.scalar_eq_integral (tensor_int hH).norm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul (low_dominated_ball hh hQ _) (entry_le H _ _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (low_dominated_ball hh hQ _))

theorem majorant_slow (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) :
    Slow (majorant h Q H) h 36 := by
  intro x y
  have hs := slow_convolution (actual_kernel.finite hh) (actual_kernel.kernel_slow hh)
    (tensor_int hH).norm (fun _ => norm_nonneg _) x y
  rw [one_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (lowCost_nonneg (by positivity : 0 ≤ 2*π/Q)))).trans_eq
    (mul_left_comm _ _ _)

theorem positiveAverage_mem (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    positiveAverage h H ∈ band (freqBall h (majorantRadius Q)) := by
  have hK := actual_kernel.finite hh
  refine (mem_freq_band hh).mpr ⟨hK.smooth_scalar _, fun k hk => ?_⟩
  rw [coeff, positiveAverage, positiveSymbol, hK.coeff_scalar,
    actual_kernel.support h k ((le_max_right _ _).trans_lt hk), zero_mul]

theorem majorant_mem (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    majorant h Q H ∈ band (freqBall h (majorantRadius Q)) :=
  (band _).smul_mem (4 * lowCost (2*π/Q)) (positiveAverage_mem hh Q H)

theorem entry_bound (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (x : Torus) (i j : Axis) :
    |H i j x| ≤ majorant h Q H x / 4 :=
  (positiveAverage_bound hh hQ hH i j x).trans_eq (by rw [majorant]; ring)

theorem majorant_nonneg (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (x : Torus) : 0 ≤ majorant h Q H x :=
  mul_nonneg (mul_nonneg (by norm_num) (lowCost_nonneg (by positivity))) (positiveAverage_nonneg hh hH x)

theorem integral_positiveAverage (hh : 0 < h) (H : TensorField) :
    (∫ x, positiveAverage h H x ∂dx) = (∫ z, positiveKernel z) * tensorMass dx H := by
  have hK := actual_kernel.finite hh
  rw [← actual_kernel.kernel_mass hh]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hK.integral_kernel, ← mFourierCoeff_zero_frequency,
    tensorMass, ← mFourierCoeff_zero_frequency]
  exact hK.coeff_scalar _ _

theorem integral_majorant (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    (∫ x, majorant h Q H x ∂dx) =
      (4 * lowCost (2*π/Q) * ∫ z, positiveKernel z) * tensorMass dx H := by
  unfold majorant
  rw [integral_const_mul, integral_positiveAverage hh]
  ac_rfl


end CriticalNS.Scheme
