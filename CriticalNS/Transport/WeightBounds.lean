module

public import CriticalNS.Transport.PositiveWeight
public import CriticalNS.Foundation.LowKernel
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 以可积的正核平滑慢变权，保留上下界中不同的带权矩。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate Convolution SchwartzMap

theorem convolution_weight_comparison {p : ℕ} {w g : Vec → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hg : ∀ y, 0 ≤ g y)
    (hs : ∀ x y, w (x-y) ≤ (1+‖y‖)^p * w x)
    (hi : Integrable (fun y => g y * (1+‖y‖)^p))
    (hm : Measurable w) (hmg : Measurable g) (x : Vec) :
    Integrable (fun y => g y / (1+‖y‖)^p) ∧
    Integrable (fun y => g y * w (x-y)) ∧
    (∫ y, g y / (1+‖y‖)^p) * w x ≤ (∫ y, g y * w (x-y)) ∧
    (∫ y, g y * w (x-y)) ≤ (∫ y, g y * (1+‖y‖)^p) * w x := by
  have hpos : ∀ y : Vec, 0 < (1 + ‖y‖) ^ p := fun y => by positivity
  have hge1 : ∀ y : Vec, (1 : ℝ) ≤ (1 + ‖y‖) ^ p := fun y =>
    one_le_pow₀ (by linarith [norm_nonneg y])
  have h_upper_pt : ∀ y : Vec, g y * w (x - y) ≤ (g y * (1 + ‖y‖) ^ p) * w x := by
    intro y
    calc g y * w (x - y)
        ≤ g y * ((1 + ‖y‖) ^ p * w x) := mul_le_mul_of_nonneg_left (hs x y) (hg y)
      _ = (g y * (1 + ‖y‖) ^ p) * w x := by ring
  have h_meas_conv : Measurable (fun y => g y * w (x - y)) :=
    hmg.mul (hm.comp (measurable_const.sub measurable_id))
  have h_int_upper : Integrable (fun y => (g y * (1 + ‖y‖) ^ p) * w x) :=
    hi.mul_const (w x)
  have h_int_conv : Integrable (fun y => g y * w (x - y)) := by
    refine Integrable.mono' h_int_upper h_meas_conv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg y) (hw (x - y)))]
    exact h_upper_pt y
  have h_int_div : Integrable (fun y => g y / (1 + ‖y‖) ^ p) := by
    have h_meas_div : Measurable (fun y => g y / (1 + ‖y‖) ^ p) :=
      hmg.div ((measurable_const.add measurable_id.norm).pow_const p)
    refine Integrable.mono' hi h_meas_div.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ g y / (1 + ‖y‖) ^ p := div_nonneg (hg y) (le_of_lt (hpos y))
    rw [Real.norm_of_nonneg hnn]
    calc g y / (1 + ‖y‖) ^ p
        ≤ g y / 1 := div_le_div_of_nonneg_left (hg y) zero_lt_one (hge1 y)
      _ = g y * 1 := by ring
      _ ≤ g y * (1 + ‖y‖) ^ p := mul_le_mul_of_nonneg_left (hge1 y) (hg y)
  have h_lower_pt : ∀ y : Vec, (g y / (1 + ‖y‖) ^ p) * w x ≤ g y * w (x - y) := by
    intro y
    have h1 := hs (x - y) (-y)
    have hsub : (x - y) - (-y) = x := by abel
    rw [hsub, norm_neg] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (hpos y)]
    calc g y * w x
        ≤ g y * ((1 + ‖y‖) ^ p * w (x - y)) := mul_le_mul_of_nonneg_left h1 (hg y)
      _ = g y * w (x - y) * (1 + ‖y‖) ^ p := by ring
  refine ⟨h_int_div, h_int_conv, ?_, ?_⟩
  · rw [← integral_mul_const]
    exact integral_mono (h_int_div.mul_const (w x)) h_int_conv h_lower_pt
  · rw [← integral_mul_const]
    exact integral_mono h_int_conv h_int_upper h_upper_pt

theorem decayWeight_integrable {n : ℕ} (hn : 3 < 2*n) :
    Integrable (fun z => decayWeight z n) := by
  have hd : (Module.finrank ℝ Vec : ℝ) < ((2*n : ℕ) : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ Vec < 2*n by simpa [Vec, Axis] using hn)
  have hi : Integrable (fun x : Vec => (1 + ‖x‖) ^ (-((2*n : ℕ) : ℝ))) :=
    integrable_one_add_norm hd
  refine (hi.const_mul (2^n)).mono' (decayWeight_smooth n).continuous.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (decayWeight_pos z _).le, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv]
  exact decayWeight_norm_bound _ _

end CriticalNS.Scheme
