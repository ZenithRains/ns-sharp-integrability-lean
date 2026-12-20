module

public import Hexagon.Interpolation
public import Hexagon.Peaks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 有限测度上的严格超水平集。先保留任意矩和完整指数差，再选择靠近目标端点的矩。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Tail

open MeasureTheory Filter
open scoped ENNReal Real Topology

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} {p s ε C G R : ℝ}

theorem strict_level (hp : 0 < p) (hr : 0 < R) (hf : MemLp f (ENNReal.ofReal p) μ) :
    R^p * μ.real {x | R < ‖f x‖} ≤ (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  rw [lp_rpow_eq_integral hp hf]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.rpow_nonneg hr.le p)).trans
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun x => Real.rpow_nonneg (norm_nonneg _) p)
      (integral_norm_power hp hf) (R^p))
  intro x hx
  exact Real.rpow_le_rpow hr.le (le_of_lt hx) hp.le

theorem level_moment (hr : 0 < R) (hp : 0 < s-ε)
    (hf : MemLp f (ENNReal.ofReal (s-ε)) μ) {M : ℝ}
    (hM : (eLpNorm f (ENNReal.ofReal (s-ε)) μ).toReal ^ (s-ε) ≤ M) :
    R^s * μ.real {x | R < ‖f x‖} ≤ M * Real.exp (ε * Real.log R) := by
  have h := (strict_level hp hr hf).trans hM
  rw [mul_comm ε, ← Real.rpow_def_of_pos hr]
  exact le_trans (le_of_eq (by rw [mul_right_comm, ← Real.rpow_add hr, sub_add_cancel]))
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le ε))

theorem level_lp (hr : 0 < R) (hε : 0 ≤ ε) (hp : 0 < s-ε) (hC : 1 ≤ C) (hG : 0 ≤ G)
    (hf : MemLp f (ENNReal.ofReal (s-ε)) μ)
    (hM : (eLpNorm f (ENNReal.ofReal (s-ε)) μ).toReal ≤ C * Real.exp G) :
    R^s * μ.real {x | R < ‖f x‖} ≤ C^s * Real.exp (s*G + ε*Real.log R) := by
  have hC₀ := zero_le_one.trans hC
  have h := Real.rpow_le_rpow ENNReal.toReal_nonneg hM hp.le
  have h' := Real.rpow_le_rpow_of_exponent_le
    (one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp hG)) (sub_le_self s hε)
  refine (level_moment hr hp hf (h.trans h')).trans_eq ?_
  rw [Real.mul_rpow hC₀ (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
    ← Real.exp_add, mul_comm G]

theorem level_velocity {u : Slice} (hr : 0 < R) (hε : 0 ≤ ε) (hp : 0 < 3-ε)
    (hC : 1 ≤ C) (hG : 0 ≤ G) (hu : MemLp u (ENNReal.ofReal (3-ε)) dx)
    (hM : (eLpNorm u (ENNReal.ofReal (3-ε)) dx).toReal ≤ C * Real.exp G) :
    R^3 * superlevel u R ≤ C^3 * Real.exp (3*G + ε*Real.log R) := by
  simpa only [superlevel,Real.rpow_ofNat] using level_lp hr hε hp hC hG hu hM

end Hexagon.Tail
