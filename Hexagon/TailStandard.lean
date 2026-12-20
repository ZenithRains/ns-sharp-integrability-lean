module

public import Hexagon.TailPower
public import Hexagon.TailQuartic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 原参数下的临界矩估计。两个端点共享 θ=3/p−3/s，
其中 p=s−ε，故 θ≥3ε/s²。任意 σ>0 用于吸收固定多项式。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Tail

open MeasureTheory Filter Scale
open scoped ENNReal Real Topology

variable {w : ℕ → Velocity} {N : ℕ} {s p ε g c d k C D : ℝ}

theorem endpoint_gap (hp : 0 < p) (hs : p ≤ s) :
    3/p-3/s = 3*(s-p)/(s*p) ∧ 3/s^2*(s-p) ≤ 3/p-3/s := by
  have hs₀ := hp.trans_le hs
  have he : 3/p-3/s = 3*(s-p)/(s*p) := by field_simp
  refine ⟨he,?_⟩
  rw [he,div_mul_eq_mul_div,sq]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hs))
    (mul_pos hs₀ hp) (mul_le_mul_of_nonneg_left hs hs₀.le)

def standardRate (s g c : ℝ) := 4 * √(√(3*(s*quarticPrice g c 0))) / 3

theorem standardRate_pow (hs : 0 < s) (hg : 0 < g) (hc : 0 < c) :
    standardRate s g c ^ 4 = 64*s/(g*c)^3 := by
  have hA := quarticPrice_pos hg hc le_rfl
  rw [standardRate,div_pow,mul_pow,show (4:ℕ) = 2*2 by decide,
    pow_mul (√(√_)),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  unfold quarticPrice
  ring

theorem standardRate_slack (hD : standardRate s g c < D) :
    ∃ σ : ℝ, 0 < σ ∧ 4 * √(√(3*(s*quarticPrice g c σ))) / 3 < D := by
  have h : Continuous (fun σ : ℝ => 4 * √(√(3*(s*quarticPrice g c σ))) / 3) := by
    unfold quarticPrice
    exact (continuous_const.mul ((continuous_const.mul (continuous_const.mul
      ((continuous_const.mul ((continuous_const.add continuous_id).pow 4)).div_const _))).sqrt.sqrt)).div_const _
  exact ((show ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    ((h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.eventually
      (gt_mem_nhds hD))).exists

theorem standard_tail (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hg' : g ≤ 2)
    (hs : 0 < s) (hC : 0 ≤ C) (hD : standardRate s g (3/s^2) < D)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let p := s-ε
      1 ≤ p ∧ 3/p-3/s ≤ 1 ∧ (∀ n, ContinuousLp p (w n)) ∧
      ∃ a : ℝ, a ≤ 1 ∧ ∀ n t, (eLpNorm (w n t) (ENNReal.ofReal p) dx).toReal ≤
        C * m N n^k * gain d g a (3/p-3/s) N n) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      R^s * superlevel (limitField w t) R ≤ Real.exp (D * powerWeight R) := by
  obtain ⟨σ,hσ,hσ'⟩ := standardRate_slack hD
  have hc : 0 < 3/s^2 := by positivity
  refine power_tail hs (quarticPrice_pos hg hc hσ.le) (show 1 ≤
    seriesCost N k σ (C*Real.exp (startCost d g N)) from le_max_left _ _) hσ' ?_
  filter_upwards [self_mem_nhdsWithin,h] with ε hε hh
  obtain ⟨hp,hθ,hw,a,ha,hb⟩ := hh
  have hε' : 0 < ε := hε
  have he := (endpoint_gap (zero_lt_one.trans_le hp) (sub_le_self s hε'.le)).2
  rw [sub_sub_cancel] at he
  exact quartic_series_bound hN hd hg hg' hc hε' hσ ha
    ((mul_pos hc hε').le.trans he) hθ he hC hp hw hb

theorem standard_velocity_rate (hg : 0 < g) :
    standardRate 3 g (3/3^2) ^ 4 = 5184 / g^3 := by
  rw [standardRate_pow (by norm_num) hg (by norm_num)]
  ring

theorem standard_gradient_rate (hg : 0 < g) :
    standardRate (3/2) g (3/(3/2)^2) ^ 4 = 81 / (2*g^3) := by
  rw [standardRate_pow (by norm_num) hg (by norm_num)]
  ring

theorem standard_velocity_tail (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hg' : g ≤ 2)
    (hc : 0 < C) (hD : standardRate 3 g (3/3^2) < D)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (δ d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * (B N n ^ 2 / L d g N n)) :
    ∀ᶠ R : ℝ in atTop, ∀ t, R^3 * superlevel (limitField w t) R ≤
      Real.exp (D * powerWeight R) := by
  suffices h : ∀ᶠ R : ℝ in atTop, ∀ t, R^(3:ℝ) * superlevel (limitField w t) R ≤
      Real.exp (D * powerWeight R) by simpa only [Real.rpow_ofNat] using h
  apply standard_tail (k := 0) hN hd hg hg' (by norm_num) hc.le hD
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with ε hε hε'
  intro p
  have hp : 2 ≤ p := by change ε < 1 at hε'; unfold p; linarith
  have hp' : p < 3 := sub_lt_self _ hε
  have h₀ := zero_lt_two.trans_le hp
  have h₁ : 3/p ≤ 2 := (div_le_iff₀ h₀).mpr (by linarith)
  have h₂ : 1 ≤ 3/p := (one_le_div h₀).mpr hp'.le
  refine ⟨by linarith,by linarith,fun n => continuousLp_of_joint (hw n) (by linarith),
    2-3/p,by linarith,fun n t => ?_⟩
  have hf : Continuous (w n t) := (hw n).comp (continuous_const.prodMk continuous_id)
  simpa only [gain,Real.rpow_zero,mul_one,div_self (by norm_num : (3:ℝ) ≠ 0)] using
    velocity_gain hf hc (B_pos N n) (L_pos hd g N n) hp
      (by rw [B_mul_L]; exact ha n t) (hs n t)

theorem standard_gradient_tail (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hg' : g ≤ 2)
    (hc : 0 ≤ C) (hD : standardRate (3/2) g (3/(3/2)^2) < D)
    (hw : ∀ p : ℝ, 1 ≤ p → p < 3/2 → ∀ n, ContinuousLp p (w n))
    (ha : ∀ p : ℝ, 1 ≤ p → p < 3/2 → ∀ n t,
      (eLpNorm (w n t) (ENNReal.ofReal p) dx).toReal ≤
        C * m N n ^ k * (B N n * L d g N n ^ (3/p-2))) :
    ∀ᶠ R : ℝ in atTop, ∀ t, R^((3:ℝ)/2) * superlevel (limitField w t) R ≤
      Real.exp (D * powerWeight R) := by
  apply standard_tail (k := k) hN hd hg hg' (by norm_num) hc hD
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ε hε hε'
  intro p
  have hp : 1 ≤ p := by change ε < 1/2 at hε'; unfold p; linarith
  have hp' : p < 3/2 := sub_lt_self _ hε
  have h₁ : 3/p ≤ 3 := (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr (by linarith)
  have he : (3:ℝ)/(3/2) = 2 := by norm_num
  refine ⟨hp,by linarith,hw p hp hp',1,le_rfl,?_⟩
  simpa only [gain,he,Real.rpow_one] using ha p hp hp'

end Hexagon.Tail
