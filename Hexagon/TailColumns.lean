module

public import Hexagon.TailCurl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 有限个分量的尾界传递。维数和范数换算仅产生固定乘数，
在需要纯指数形式时再吸收该乘数。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Tail

open MeasureTheory Filter Scale
open scoped ENNReal Real Topology

variable {s a B D : ℝ} {W : ℝ → ℝ} {g : Axis → Velocity}

theorem level_columns_price {R M L : ℝ} {f : Axis → Slice}
    (hr : 0 < R) (ha : 0 < a) (s : ℝ)
    (h : M ≤ ∑ j, superlevel (f j) (R/a))
    (hL : ∀ j, (R/a)^s * superlevel (f j) (R/a) ≤ L) :
    R^s * M ≤ (3*a^s) * L := by
  have h' : (R/a)^s * M ≤ 3*L := by
    apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (div_pos hr ha).le s)).trans
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => hL j).trans_eq (by simp [Axis])
  have hh := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg ha.le s)
  rw [← mul_assoc,← Real.mul_rpow ha.le (div_pos hr ha).le,mul_div_cancel₀ R ha.ne'] at hh
  exact hh.trans_eq (by ring)

theorem eventual_columns {M : ℝ → ℝ → ℝ} (ha : 1 ≤ a) (hb : 0 ≤ B) (hd : B < D)
    (ht : Tendsto W atTop atTop) (hW : ∀ᶠ R in atTop, W (R/a) ≤ W R)
    (h : ∀ R t, M R t ≤ ∑ j, superlevel (g j t) (R/a))
    (hc : ∀ j, ∀ᶠ R in atTop, ∀ t, R^s * superlevel (g j t) R ≤ Real.exp (B*W R)) :
    ∀ᶠ R in atTop, ∀ t, R^s * M R t ≤ Real.exp (D*W R) := by
  have ha₀ := zero_lt_one.trans_le ha
  have h₀ := tendsto_id.atTop_div_const ha₀
  have h₁ := eventually_all.mpr hc
  filter_upwards [eventually_gt_atTop (0:ℝ),hW,h₀.eventually h₁,
    eventual_absorb (C := 3*a^s) ht hd] with R hr hw hh hR
  exact fun t => (level_columns_price hr ha₀ s (h R t) fun j =>
    (hh j t).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hb))).trans hR

theorem powerWeight_div (ha : 1 ≤ a) :
    ∀ᶠ R in atTop, powerWeight (R/a) ≤ powerWeight R := by
  have h₀ := zero_lt_one.trans_le ha
  filter_upwards [eventually_ge_atTop a] with R hR
  apply Real.rpow_le_rpow (Real.log_nonneg ((one_le_div h₀).mpr hR)) _ (by norm_num)
  exact Real.log_le_log (div_pos (h₀.trans_le hR) h₀) (div_le_self (h₀.trans_le hR).le ha)

theorem logWeight_div (ha : 1 ≤ a) :
    ∀ᶠ R in atTop, logWeight (R/a) ≤ logWeight R := by
  have h₀ := zero_lt_one.trans_le ha
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const h₀)).eventually
    (eventually_ge_atTop 1),eventually_gt_atTop (0:ℝ)] with R hR hr
  have hr' : 1 ≤ Real.log (R/a) := hR
  have h := zero_lt_one.trans_le hr'
  have he := Real.log_le_log (div_pos hr h₀) (div_le_self hr.le ha)
  exact Real.sqrt_le_sqrt (mul_le_mul he (Real.log_le_log h he)
    (Real.log_nonneg hr') (h.trans_le he).le)

theorem standard_derivative_tails {dw : Axis → ℕ → Velocity} {N : ℕ} {d b C k : ℝ}
    (hN : 1 ≤ N) (hd : 0 < d) (hb : 0 < b) (hb' : b ≤ 2)
    (hc : 0 ≤ C) (hD : standardRate (3/2) b (3/(3/2)^2) < D)
    (hw : ∀ i, ∀ p : ℝ, 1 ≤ p → p < 3/2 → ∀ n, ContinuousLp p (dw i n))
    (ha : ∀ i, ∀ p : ℝ, 1 ≤ p → p < 3/2 → ∀ n t,
      (eLpNorm (dw i n t) (ENNReal.ofReal p) dx).toReal ≤
        C * m N n ^ k * (Scale.B N n * L d b N n ^ (3/p-2))) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      let G := fun i => limitField (dw i) t
      R^((3:ℝ)/2) * dx.real {x | R < ‖gradient G x‖} ≤ Real.exp (D * powerWeight R) ∧
      R^((3:ℝ)/2) * superlevel (vorticity G) R ≤ Real.exp (D * powerWeight R) := by
  obtain ⟨B₀,h₀,h₁⟩ := exists_between hD
  have hp : 0 ≤ B₀ := le_trans (by unfold standardRate; positivity) h₀.le
  have htail := fun i => standard_gradient_tail hN hd hb hb' hc h₀ (hw i) (ha i)
  have hg := Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 3)
  have hv := Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 6)
  let G (t : ℝ) (i : Axis) := limitField (dw i) t
  have h₂ := eventual_columns (M := fun R t => dx.real {x | R < ‖gradient (G t) x‖})
    hg hp h₁ powerWeight_tendsto (powerWeight_div hg)
    (fun R t => level_gradient (G t) R) htail
  have h₃ := eventual_columns (M := fun R t => superlevel (vorticity (G t)) R)
    hv hp h₁ powerWeight_tendsto (powerWeight_div hv)
    (fun R t => level_vorticity (G t) R) htail
  filter_upwards [h₂,h₃] with R hr hs
  exact fun t => ⟨hr t,hs t⟩

end Hexagon.Tail
