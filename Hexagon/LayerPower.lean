module

public import Hexagon.Profile
public import Hexagon.Peaks
public import Hexagon.Interpolation
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 对严格超水平集作分层积分。阈值以下和以上分别使用两种弱型界，先保留任意截断高度。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} {p q R A B : ℝ}

/-- 在无限体积上显式保留正阈值的分布有限性，保证转为实数时不丢失信息。 -/
def FiniteLevels (μ : Measure X) (f : X → F) : Prop :=
  ∀ r : ℝ, 0 < r → μ {x | r < ‖f x‖} ≠ ∞

theorem finiteLevels_of_memLp {P : ℝ≥0∞} (hf : MemLp f P μ) (hp : P ≠ 0) (hp' : P ≠ ∞) :
    FiniteLevels μ f := by
  intro r hr
  have h := hf.meas_ge_lt_top hp hp' (ε := ⟨r,hr.le⟩) (show 0 < (⟨r,hr.le⟩ : ℝ≥0) from hr).ne'
  refine ((measure_mono ?_).trans_lt h).ne
  intro x hx
  change r ≤ ‖f x‖
  exact le_of_lt hx

def layer (μ : Measure X) (f : X → F) (q r : ℝ) :=
  μ {x | r < ‖f x‖} * ENNReal.ofReal (q * r^(q-1))

theorem integral_power (hq : 0 < q) (x : ℝ) :
    (∫ t in (0:ℝ)..x, q * t^(q-1)) = x^q := by
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (show -1 < q-1 by linarith)),
    sub_add_cancel,Real.zero_rpow hq.ne',sub_zero,mul_div_cancel₀ _ hq.ne']

theorem layers (hf : AEStronglyMeasurable f μ) (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) μ ^ q = ∫⁻ r in Ioi (0:ℝ), layer μ f q r := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le,← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq]
  have h := lintegral_comp_eq_lintegral_meas_lt_mul (f := fun x => ‖f x‖)
    (g := fun r => q * r^(q-1)) μ (ae_of_all _ fun _ => norm_nonneg _)
    hf.norm.aemeasurable (fun t _ => (intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < q-1)).const_mul q)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact mul_nonneg hq.le (Real.rpow_nonneg hr.le _))
  refine Eq.trans (lintegral_congr (fun x => ?_)) h
  rw [integral_power hq,← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,ofReal_norm]

theorem layer_le {r : ℝ} (hμ : FiniteLevels μ f) (hr : 0 < r) (hq : 0 < q)
    (h : r^p * μ.real {x | r < ‖f x‖} ≤ A) :
    layer μ f q r ≤ ENNReal.ofReal (q*A*r^(q-p-1)) := by
  unfold layer
  rw [← ofReal_measureReal (hμ r hr),← ENNReal.ofReal_mul measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hq.le) (Real.rpow_nonneg hr.le (q-p-1)))
  rw [show q-1 = p+(q-p-1) by ring,Real.rpow_add hr]
  ring

theorem low_layers (hμ : FiniteLevels μ f) (hq : 0 < q) (hp : p < q) (hR : 0 < R) (hA : 0 ≤ A)
    (h : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ A) :
    (∫⁻ r in Ioc 0 R, layer μ f q r) ≤ ENNReal.ofReal (q*A*(R^(q-p)/(q-p))) := by
  have hd := sub_pos.mpr hp
  have he : -1 < q-p-1 := by linarith
  have hi : IntervalIntegrable (fun r : ℝ => q*A*r^(q-p-1)) volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' he).const_mul _
  refine (setLIntegral_mono' measurableSet_Ioc
    (fun r hr => layer_le hμ hr.1 hq (h r hr.1))).trans_eq ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] (fun r : ℝ => q*A*r^(q-p-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (mul_nonneg hq.le hA) (Real.rpow_nonneg hr.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl he),sub_add_cancel,
    Real.zero_rpow hd.ne',sub_zero]

theorem high_layers (hμ : FiniteLevels μ f) (hq : 0 < q) (hp : q < p) (hR : 0 < R) (hB : 0 ≤ B)
    (h : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ B) :
    (∫⁻ r in Ioi R, layer μ f q r) ≤ ENNReal.ofReal (q*B*(R^(q-p)/(p-q))) := by
  have he : q-p-1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he hR).const_mul (q*B)
  refine (setLIntegral_mono' measurableSet_Ioi
    (fun r hr => layer_le hμ (hR.trans hr) hq (h r (hR.trans hr)))).trans_eq ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioi R)] (fun r : ℝ => q*B*r^(q-p-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg hq.le hB) (Real.rpow_nonneg (hR.trans hr).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,
    integral_Ioi_rpow_of_lt he hR,sub_add_cancel,neg_div,← div_neg,neg_sub]

theorem norm_of_power_le {K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (h : eLpNorm f (ENNReal.ofReal q) μ ^ q ≤ ENNReal.ofReal K) :
    MemLp f (ENNReal.ofReal q) μ ∧ (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤ K := by
  have hh := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq.le)
  rw [ENNReal.rpow_rpow_inv hq.ne'] at hh
  have ht := ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq.le)
    (ENNReal.ofReal_ne_top (r := K))
  refine ⟨hh.trans_lt ht,?_⟩
  rw [ENNReal.toReal_rpow]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hK)

theorem split_power {s : ℝ} (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ) (hq : 0 < q) (hp : p < q)
    (hs : q < s) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r^s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        q*A*(R^(q-p)/(q-p)) + q*B*(R^(q-s)/(s-q)) := by
  have hl := sub_pos.mpr hp
  have hu := sub_pos.mpr hs
  apply norm_of_power_le hq (by positivity)
  rw [layers hf hq,← Ioc_union_Ioi_eq_Ioi hR.le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (low_layers hμ hq hp hR hA ha) (high_layers hμ hq hs hR hB hb)

theorem quadratic_bound (hf : MemLp f 2 μ) (r : ℝ) (hr : 0 < r) :
    r^(2:ℝ) * μ.real {x | r < ‖f x‖} ≤ (eLpNorm f 2 μ).toReal ^ 2 := by
  have hm : MemLp f (ENNReal.ofReal 2) μ := by simpa
  have h := integral_norm_power zero_lt_two hm
  have he := lp_rpow_eq_integral zero_lt_two hm
  rw [Real.rpow_two] at he
  simp only [ENNReal.ofReal_ofNat] at he
  rw [he]
  have htop := h.measure_norm_ge_lt_top (ε := r^(2:ℝ)) (by positivity)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at htop
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ htop.ne) (by positivity))
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun x => Real.rpow_nonneg (norm_nonneg (f x)) _) h (r^(2:ℝ)))
  exact fun _ hx => Real.rpow_le_rpow hr.le (le_of_lt hx) zero_le_two

end Hexagon.Distribution
