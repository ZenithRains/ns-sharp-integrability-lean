module

public import Hexagon.RateUnits
public import Hexagon.DampedPolynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 实际网格上时间修正的统一余量

对任意固定的截时参数，无截时和有截时均给出任意正系数乘 B 的 −7/100 次。
频带深度和格数只需实际网格给出的上界。速度导数前因子另保留其多项式次数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Scale

variable (pace : Pace)

open Hexagon.Damped Hexagon.Positive Set Filter
open scoped Real

variable {d g T ε ρ₀ W H J p c C cE : ℝ}

theorem eventual_time_error (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hε : 0 < ε) (hρ : 0 < ρ₀) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hH : 0 ≤ H) (hJ : 0 ≤ J) (k r : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ A U M₀ N₀ : ℝ, ∀ T₀ : Option ℝ,
      let b := pace.B N n
      let D := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop D A p hc T₀ U
      let Q₀ := potentialOne b γ₂ A hc U
      let K := errorConstant U M₀ N₀ (longConstant b D A p hc T₀ ρ₀)
      b ^ (-γ₂) ≤ ℓ → 0 ≤ A → 0 ≤ U → A+U ≤ W * m N n ^ k →
      0 ≤ M₀ → M₀ ≤ H*A → N₀ ≤ J * m N n ^ r * A * Real.log D ^ 11 →
      totalErrorPrice (1/pace.L d g N n) ℓ b ρ₀ P₀ Q₀ K ≤ ε * b^(-(7/100 : ℝ)) := by
  filter_upwards [eventual_publicError (pace := pace) hT hd hg (by norm_num : (0:ℝ) < 1/100)
    hε hρ.le hW hp hc₀ hc hH hJ k r] with N h
  intro n ℓ A U M₀ N₀ T₀ b D P₀ Q₀ K hℓ hA hU hWU hm hM hN
  have he := h n ℓ A U M₀ N₀ T₀ hℓ hA hU hWU hM hN
  have hK := errorConstant_nonneg hU hm (longConstant_nonneg (pace.B_ge_one N n)
    hA hp hc₀ hc hρ D T₀) N₀
  have hh := totalErrorPrice_margin (pace.B_ge_one N n) hℓ hρ.le
    (potentialTop_nonneg D hA hp hc T₀ hU)
    (potentialOne_nonneg (pace.B_pos N n) γ₂ hA hc₀ hc hU) hK he
  rwa [show (1/100 : ℝ)-2/25 = -(7/100) by norm_num] at hh

theorem eventual_time_uncut (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hε : 0 < ε) (hρ : 0 < ρ₀) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ A U : ℝ,
      let b := pace.B N n
      let D := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop D A p hc none U
      let Q₀ := potentialOne b γ₂ A hc U
      let K := errorConstant U 0 0 (longConstant b D A p hc none ρ₀)
      b ^ (-γ₂) ≤ ℓ → 0 ≤ A → 0 ≤ U → A+U ≤ W * m N n ^ k →
      totalErrorPrice (1/pace.L d g N n) ℓ b ρ₀ P₀ Q₀ K ≤ ε * b^(-(7/100 : ℝ)) := by
  filter_upwards [eventual_time_error (pace := pace) hT hd hg hε hρ hW hp hc₀ hc le_rfl le_rfl k 0] with N h
  intro n ℓ A U b D P₀ Q₀ K hℓ hA hU hWU
  exact h n ℓ A U 0 0 none hℓ hA hU hWU le_rfl (by simp) (by simp)

theorem eventual_time_capped (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hε : 0 < ε) (hρ : 0 < ρ₀) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hC : 0 ≤ C) (cE : ℝ) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ A U : ℝ,
      let b := pace.B N n
      let D := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop D A p hc (some 1) U
      let Q₀ := potentialOne b γ₂ A hc U
      let M₀ := prefixOneConstant b γ₂ A (cutoffVariation/2) hc 3
      let N₀ := cutoffHigh b D A p hc C cE
      let K := errorConstant U M₀ N₀ (longConstant b D A p hc (some 1) ρ₀)
      b ^ (-γ₂) ≤ ℓ → 0 ≤ A → 0 ≤ U → A+U ≤ W * m N n ^ k →
      totalErrorPrice (1/pace.L d g N n) ℓ b ρ₀ P₀ Q₀ K ≤ ε * b^(-(7/100 : ℝ)) := by
  have hv := div_nonneg cutoffVariation_nonneg zero_le_two
  have hH := prefixOneConstant_nonneg zero_lt_one zero_le_one hv hc₀ hc γ₂ 3
  have hJ := cutoffFactor_nonneg hp hc hC cE
  filter_upwards [eventual_time_error (pace := pace) hT hd hg hε hρ hW hp hc₀ hc hH hJ k 3] with N h
  intro n ℓ A U b D P₀ Q₀ M₀ N₀ K hℓ hA hU hWU
  have hb := pace.B_pos N n
  have hD : 4 ≤ D := (selectionP_bounds hb.le (one_div_pos.mpr (pace.L_pos hd g N n))
    ((Real.rpow_pos_of_pos hb _).trans_le hℓ) _).1
  refine h n ℓ A U M₀ N₀ (some 1) hℓ hA hU hWU (prefixOneConstant_nonneg hb hA hv hc₀ hc _ _)
    (prefixOne_log (pace.B_ge_one N n) hA hv hc) ?_
  refine (cutoffHigh_log (pace.B_ge_one N n) hD hA hp hc hC cE).trans ?_
  have hlog := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 4).trans hD)
  refine (mul_le_mul_of_nonneg_left (pace.log_B_le N n)
    (mul_nonneg (mul_nonneg (cutoffFactor_nonneg hp hc hC cE) hA) (pow_nonneg hlog _))).trans_eq ?_
  ring


def topScale (T d g W p : ℝ) (hc : c < 1/4) :=
  topFactor p hc * W * selectionScale T d g ^ 11

def oneScale (W : ℝ) (hc : c < 1/4) := oneFactor hc * W

def derivativeScale (T d g W : ℝ) (hc : c < 1/4) :=
  4 / Real.log 2 * selectionScale T d g * oneScale W hc

theorem eventual_time_coefficients (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hW : 0 ≤ W) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ A U : ℝ, ∀ T₀ : Option ℝ,
      let b := pace.B N n
      let D := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop D A p hc T₀ U
      let Q₀ := potentialOne b γ₂ A hc U
      b ^ (-γ₂) ≤ ℓ → 0 ≤ A → 0 ≤ U → A+U ≤ W * m N n ^ k →
      P₀ ≤ topScale T d g W p hc * m N n ^ (k+44) ∧
      Q₀ ≤ oneScale W hc * m N n ^ k ∧
      Fintype.card (Bands (1/pace.L d g N n) ℓ) * Q₀ ≤ derivativeScale T d g W hc * m N n ^ (k+4) := by
  filter_upwards [eventually_log_selection (pace := pace) hT hd hg] with N h
  intro n ℓ A U T₀ b D P₀ Q₀ hℓ hA hU hWU
  have hb := pace.B_pos N n
  have hm := m_nonneg N n
  have hS := selectionScale_pos T d hg
  have hℓ' := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hD : 4 ≤ D ∧ _ := selectionP_bounds hb.le (one_div_pos.mpr (pace.L_pos hd g N n)) hℓ'
    (timeCells (T / spacing (pace.B N n) (pace.δ d g N n))).card
  have hl : 0 ≤ Real.log D := zero_le_one.trans (log_ge_one hD.1)
  have ht := topFactor_nonneg p hc
  have ho := oneFactor_nonneg hc
  have hq : Q₀ ≤ oneScale W hc * m N n ^ k :=
    (potentialOne_log (pace.B_ge_one N n) hA hU hc).trans
      ((mul_le_mul_of_nonneg_left hWU ho).trans_eq (by rw [oneScale,mul_assoc]))
  refine ⟨?_,hq,?_⟩
  · refine (potentialTop_log hD.1 hA hU hp hc T₀).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hWU ht)
        (pow_le_pow_left₀ hl (h n ℓ hℓ) 11) (by positivity) (by positivity)).trans_eq ?_)
    unfold topScale
    rw [mul_pow,← pow_mul]
    ring
  have he := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hi := (log_band_count hℓ' hD.2.2 hD.1).trans
    (mul_le_mul_of_nonneg_left (h n ℓ hℓ) (by positivity))
  refine (mul_le_mul hi hq (potentialOne_nonneg hb _ hA hc₀ hc hU) (by positivity)).trans_eq ?_
  unfold derivativeScale
  ring

end Hexagon.Scale
