module

public import CriticalNS.Scales.Units
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 保留旧尺度相对于当前一步的全部衰减。任意单调权重都能先按旧尺度望远镜求和，再使用最后相邻两项之比。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Real

theorem previous_sum {b : ℕ → ℝ} {q : ℝ} (hstep : ∀ i, q * b i ≤ b (i+1)) (n : ℕ) :
    (q-1) * (∑ i ∈ Finset.range n, b i) ≤ b n - b 0 := by
  rw [Finset.mul_sum,← Finset.sum_range_sub b n]
  exact Finset.sum_le_sum (fun i _ => by linarith [hstep i])

theorem weighted_earlier {b H : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hh : ∀ n, 0 ≤ H n) (hm : Monotone H)
    {q X : ℝ} (hq : 1 < q) (hX : 0 < X) (hstep : ∀ i, q * b i ≤ b (i+1)) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), H i * (b i / X)) ≤
      H n * ((q * b n - b 0) / ((q-1) * X)) := by
  have hp := sub_pos.mpr hq
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), H n * (b i / X) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (div_pos (hb i) hX).le
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.sum_div]
      apply mul_le_mul_of_nonneg_left _ (hh n)
      rw [le_div_iff₀ (mul_pos hp hX),Finset.sum_range_succ]
      have hid (y : ℝ) : y / X * ((q-1) * X) = (q-1)*y := by field_simp
      rw [hid]
      linarith [previous_sum hstep n]

theorem B_double (N n : ℕ) : 2 * B N n ≤ B N (n+1) := by
  rw [← le_div_iff₀ (B_pos N n),B_ratio]
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold step
  nlinarith [m_nonneg N n]

theorem B_monotone (N : ℕ) : Monotone (B N) :=
  monotone_nat_of_le_succ (fun n => by linarith [B_double N n,B_pos N n])

theorem δ_antitone {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (N : ℕ) :
    Antitone (δ d g N) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  rw [← div_le_one (δ_pos hd g N n),δ_ratio hd,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hg (pow_nonneg (m_nonneg N n) _))

theorem L_antitone {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (N : ℕ) :
    Antitone (L d g N) := by
  intro i j hij
  exact (div_le_div_of_nonneg_right (δ_antitone hd hg N hij) (B_pos N j).le).trans
    (div_le_div_of_nonneg_left (δ_pos hd g N i).le (B_pos N i) (B_monotone N hij))

theorem earlier_ratio_precise (N n : ℕ) :
    (∑ i ∈ Finset.range n, B N i / B N n) ≤ 1 - B N 0 / B N n := by
  have h := previous_sum (B_double N) n
  norm_num at h
  rw [← Finset.sum_div, ← div_self (B_pos N n).ne',← sub_div]
  exact div_le_div_of_nonneg_right h (B_pos N n).le

theorem earlier_ratio (N n : ℕ) :
    (∑ i ∈ Finset.range n, B N i / B N n) ≤ 1 :=
  (earlier_ratio_precise N n).trans (sub_le_self _ (div_pos (B_pos N 0) (B_pos N n)).le)

theorem earlier_weighted {H : ℕ → ℝ} (hh : ∀ n, 0 ≤ H n) (hm : Monotone H) (N n : ℕ) :
    (∑ i ∈ Finset.range (n+1), H i * (B N i / B N (n+1))) ≤
      H n * (2 * exp (-step (m N n))) := by
  have hp := B_pos N (n+1)
  refine (weighted_earlier (B_pos N) hh hm (by norm_num) hp (B_double N) n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hh n)
  rw [exp_neg,← B_ratio,inv_div,← mul_div_assoc]
  norm_num
  exact div_le_div_of_nonneg_right (sub_le_self _ (B_pos N 0).le) hp.le


theorem prior_jet_factor {b B L l : ℝ}
    (hb : 0 < b) (hbB : b ≤ B) (hl : 0 < l) (hd : B*l ≤ b*L) (k : ℕ) :
    let α := U b L / U B l
    let Λ := L / l
    α / Λ^k = (b/B)^((k:ℝ)+3/2) * (B*l/(b*L))^(k+1) ∧
    α / Λ^k ≤ (b/B)^((k:ℝ)+3/2) := by
  intro α Λ
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  have hBl : 0 < B * l := mul_pos hB hl
  have hbL : 0 < b * L := lt_of_lt_of_le hBl hd
  have hL : 0 < L := by nlinarith
  have hbB_pos : 0 < b / B := div_pos hb hB
  have hpow : (b / B) ^ ((k : ℝ) + 3 / 2) = (√b / √B) * (b / B) ^ (k + 1) := by
    have hexp : (k : ℝ) + 3 / 2 = (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, rpow_add hbB_pos, ← sqrt_eq_rpow, sqrt_div hb.le, rpow_natCast]
  have h1 : α / Λ ^ k = (b / B) ^ ((k : ℝ) + 3 / 2) * (B * l / (b * L)) ^ (k + 1) := by
    dsimp [α, Λ, U]
    rw [hpow, mul_assoc, ← mul_pow]
    have hfrac : (b / B) * (B * l / (b * L)) = l / L := by
      field_simp
    rw [hfrac, pow_succ, div_pow, div_pow]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1]
  apply mul_le_of_le_one_right (by positivity)
  apply pow_le_one₀ (by positivity)
  exact (div_le_one hbL).mpr hd

theorem earlier_amplitude {a r c E b B L l : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hb : 0 < b) (hB : 0 < B) (hL : 0 < L) (hl : 0 < l)
    (hscale : c ≤ b*r) (hE : a^2*r^3 ≤ E) :
    let α := U b L / U B l
    let s := L/l*r
    |a| * r ≤ √(E/c) * √b ∧
    |α*a| * s = (√b/√B) * (|a| * r) ∧
    |α*a| * s ≤ √(E/c) * (b/B) * √B := by
  dsimp only [U]
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  have h1 : |a| * r ≤ √(E / c) * √b := by
    have hsq : (|a| * r) ^ 2 ≤ E / c * b := by
      rw [mul_pow, sq_abs, div_mul_eq_mul_div, le_div_iff₀ hc]
      calc
        a ^ 2 * r ^ 2 * c ≤ a ^ 2 * r ^ 2 * (b * r) := by
          gcongr
        _ = a ^ 2 * r ^ 3 * b := by ring
        _ ≤ E * b := by
          exact mul_le_mul_of_nonneg_right hE hb.le
    calc
      |a| * r = √((|a| * r) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(E / c * b) := Real.sqrt_le_sqrt hsq
      _ = √(E / c) * √b := Real.sqrt_mul (by positivity) b
  have h2 : |(√b / L) / (√B / l) * a| * (L / l * r) = (√b / √B) * (|a| * r) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    field_simp
  have h3 : |(√b / L) / (√B / l) * a| * (L / l * r) ≤ √(E / c) * (b / B) * √B := by
    rw [h2]
    calc
      (√b / √B) * (|a| * r) ≤ (√b / √B) * (√(E / c) * √b) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = √(E / c) * ((√b * √b) / √B) := by ring
      _ = √(E / c) * (b / √B) := by rw [Real.mul_self_sqrt hb.le]
      _ = √(E / c) * (b / (√B * √B)) * √B := by
        field_simp
      _ = √(E / c) * (b / B) * √B := by rw [Real.mul_self_sqrt hB.le]
  exact ⟨h1, h2, h3⟩

theorem earlier_window {b B L l : ℝ}
    (hb : 0 < b) (hbB : b ≤ B) (hl : 0 < l) (hlL : l ≤ L) :
    let α := U b L / U B l
    let Λ := L/l
    Λ*(timeUnit B l / timeUnit b L) = α ∧
    τ b * timeUnit b L / timeUnit B l = τ B * (Λ * (B/b))^2 ∧
    τ B ≤ τ b * timeUnit b L / timeUnit B l ∧
    α / τ b = (b/B)^2 / Λ / τ B ∧
    α / τ b ≤ 1 / τ B := by
  intro α Λ
  have hB : 0 < B := hb.trans_le hbB
  have hL : 0 < L := hl.trans_le hlL
  have hsb : √b ^ 2 = b := sq_sqrt hb.le
  have hsB : √B ^ 2 = B := sq_sqrt hB.le
  have h1 : Λ * (timeUnit B l / timeUnit b L) = α := by
    dsimp only [U, timeUnit, α, Λ]
    field_simp
  have h2 : τ b * timeUnit b L / timeUnit B l = τ B * (Λ * (B / b)) ^ 2 := by
    dsimp only [timeUnit, U, τ, Λ]
    field_simp
    ring_nf
    rw [hsb, hsB]
  have hΛ : 1 ≤ Λ := (one_le_div hl).mpr hlL
  have hBb : 1 ≤ B / b := (one_le_div hb).mpr hbB
  have h3 : τ B ≤ τ b * timeUnit b L / timeUnit B l := by
    rw [h2]
    have hprod : 1 ≤ Λ * (B / b) := one_le_mul_of_one_le_of_one_le hΛ hBb
    have hsq := one_le_pow₀ hprod (n := 2)
    exact le_mul_of_one_le_right (τ_pos hB).le hsq
  have h4 : α / τ b = (b / B) ^ 2 / Λ / τ B := by
    dsimp only [α, U, τ, Λ]
    field_simp
    ring_nf
    rw [hsb, hsB]
    ring
  have h5 : α / τ b ≤ 1 / τ B := by
    rw [h4]
    have hbB_div : b / B ≤ 1 := (div_le_one hB).mpr hbB
    have hbB_nonneg : 0 ≤ b / B := by positivity
    have hbB_sq : (b / B) ^ 2 ≤ 1 := by nlinarith
    have hnum : (b / B) ^ 2 / Λ ≤ 1 := (div_le_one (by positivity)).mpr (hbB_sq.trans hΛ)
    exact div_le_div_of_nonneg_right hnum (τ_pos hB).le
  exact ⟨h1, h2, h3, h4, h5⟩


variable {N n i : ℕ} {d g : ℝ}

theorem earlier_jet (hd : 0 < d) (hg : 0 ≤ g) (hi : i ≤ n) (k : ℕ) :
    let b := B N i
    let β := B N n
    let α := U b (L d g N i) / U β (L d g N n)
    let Λ := L d g N i / L d g N n
    α / Λ^k = (b/β)^((k:ℝ)+3/2) * (δ d g N n / δ d g N i)^(k+1) ∧
    α / Λ^k ≤ (b/β)^((k:ℝ)+3/2) ∧ (b/β)^((k:ℝ)+3/2) ≤ b/β := by
  have hδ : B N n * L d g N n ≤ B N i * L d g N i := by
    rw [B_mul_L,B_mul_L]
    exact δ_antitone hd hg N hi
  have h := prior_jet_factor (B_pos N i) (B_monotone N hi) (L_pos hd g N n) hδ k
  rw [B_mul_L,B_mul_L] at h
  exact ⟨h.1,h.2,Real.rpow_le_self_of_le_one
    (div_pos (B_pos N i) (B_pos N n)).le ((div_le_one (B_pos N n)).mpr (B_monotone N hi))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩


end CriticalNS.Scale
