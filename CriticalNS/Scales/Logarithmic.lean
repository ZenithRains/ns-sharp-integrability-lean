module

public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Scales.Exponents
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Superlevel Scales, Prefix-Tail Balances, and Quantitative Rate Envelopes

Monograph chapter `CriticalNS.Scales.Logarithmic` consolidating 12 topological layer sections.
-/

public section
noncomputable section


namespace CriticalNS.Tail

/-!
## Tail Log

Near-critical exponent bookkeeping retaining logarithmic corrections and tunable parameter `κ`.
-/

section

open Filter
open scoped Real Topology

variable {κ x R : ℝ}

abbrev logWeight (R : ℝ) : ℝ := CriticalNS.logWeight R

end

/-!
## Tail Series

Uniform `Lᵖ` series bounds isolating polynomial losses in a summable sequence outside the `p`-dependent exponential factor.
-/

section

open MeasureTheory Filter Scale
open scoped ENNReal Real Topology

variable {w : ℕ → Velocity} {N : ℕ} {p k σ C G : ℝ}

theorem m_ge_one (hN : 1 ≤ N) (n : ℕ) : 1 ≤ m N n :=
  le_add_of_le_of_nonneg (by exact_mod_cast hN) (Nat.cast_nonneg n)

@[expose] def polyWeight (N : ℕ) (k σ : ℝ) (n : ℕ) :=
  m N n ^ k * Real.exp (-σ * m N n)

private theorem polyWeight_nonneg (N : ℕ) (k σ : ℝ) (n : ℕ) : 0 ≤ polyWeight N k σ n :=
  mul_nonneg (Real.rpow_nonneg (m_nonneg N n) _) (Real.exp_pos _).le

private theorem polyWeight_summable (hN : 1 ≤ N) (k : ℝ) (hσ : 0 < σ) :
    Summable (polyWeight N k σ) := by
  have h := (summable_nat_add_iff N).mpr (Real.summable_pow_mul_exp_neg_nat_mul ⌈k⌉₊ hσ)
  refine Summable.of_nonneg_of_le (polyWeight_nonneg N k σ) (fun n => ?_) h
  simp only [Nat.cast_add,add_comm (n:ℝ) (N:ℝ)]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (m_ge_one hN n) (Nat.le_ceil k)).trans_eq
      (Real.rpow_natCast _ _)) (Real.exp_pos _).le

end

end CriticalNS.Tail

namespace CriticalNS.Slow

/-!
## Parametric Logarithmic Stage Scales

Defines the slow logarithmic frequency growth `B_n = m_n^{K m_n}` and polynomial residual decay
`ρ_n = m_n^{-r}` for arbitrary continuous real exponents `K > 0` and `r > 0`.
-/

open Scale Filter
open scoped Real Topology

variable {r K g d : ℝ} {N n : ℕ}

@[expose] def B (K : ℝ) (N n : ℕ) := m N n ^ (K * m N n)

@[expose] def ρ (r : ℝ) (N n : ℕ) := m N n ^ (-r)

@[expose] def S (N n : ℕ) := ∑ i ∈ Finset.range n, m N i * Real.log (m N i)

@[expose] def δ (d g K : ℝ) (N n : ℕ) := d * Real.exp (-(g * K) * S N n)

@[expose] def L (d g K : ℝ) (N n : ℕ) := δ d g K N n / B K N n

theorem m_pos (hN : 1 ≤ N) (n : ℕ) : 0 < m N n :=
  zero_lt_one.trans_le (Tail.m_ge_one hN n)

theorem B_pos (hN : 1 ≤ N) (K : ℝ) (n : ℕ) : 0 < B K N n :=
  Real.rpow_pos_of_pos (m_pos hN n) _

theorem B_ge_one (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) : 1 ≤ B K N n :=
  Real.one_le_rpow (Tail.m_ge_one hN n) (mul_nonneg hK (m_nonneg _ _))

private theorem log_B (hN : 1 ≤ N) (K : ℝ) (n : ℕ) :
    Real.log (B K N n) = K * m N n * Real.log (m N n) :=
  Real.log_rpow (m_pos hN n) _

private theorem B_step (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    B K N n * m N n ^ K ≤ B K N (n + 1) := by
  rw [B, B, ← Real.rpow_add (m_pos hN n), m_succ, mul_add, mul_one]
  exact Real.rpow_le_rpow (m_nonneg _ _) (le_add_of_nonneg_right zero_le_one)
    (add_nonneg (mul_nonneg hK (m_nonneg _ _)) hK)

theorem B_ratio (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    m N n ^ K ≤ B K N (n + 1) / B K N n :=
  (le_div_iff₀ (B_pos hN K n)).mpr ((mul_comm _ _).trans_le (B_step hN hK n))

theorem B_tendsto (hN : 1 ≤ N) (hK : 0 < K) : Tendsto (B K N) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n => m N n ^ K) ?_
    ((tendsto_rpow_atTop hK).comp (m_tendsto N))
  exact fun n => Real.rpow_le_rpow_of_exponent_le (Tail.m_ge_one hN n)
    (le_mul_of_one_le_right hK.le (Tail.m_ge_one hN n))

private theorem S_succ (N n : ℕ) :
    S N (n + 1) = S N n + m N n * Real.log (m N n) := Finset.sum_range_succ _ _

theorem δ_pos (hd : 0 < d) (g K : ℝ) (N n : ℕ) : 0 < δ d g K N n :=
  mul_pos hd (Real.exp_pos _)

theorem L_pos (hd : 0 < d) (hN : 1 ≤ N) (g K : ℝ) (n : ℕ) :
    0 < L d g K N n := div_pos (δ_pos hd g K N n) (B_pos hN K n)

theorem B_mul_L (hN : 1 ≤ N) (d g K : ℝ) (n : ℕ) :
    B K N n * L d g K N n = δ d g K N n := mul_div_cancel₀ _ (B_pos hN K n).ne'

theorem δ_zero (d g K : ℝ) (N : ℕ) : δ d g K N 0 = d := by simp [δ, S]

theorem δ_succ (hN : 1 ≤ N) (d g K : ℝ) (n : ℕ) :
    δ d g K N (n + 1) = δ d g K N n * B K N n ^ (-g) := by
  rw [δ, δ, S_succ, mul_add, Real.exp_add, Real.rpow_def_of_pos (B_pos hN K n), log_B hN]
  rw [mul_assoc]
  congr 3
  ring

theorem δ_ratio_zero (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) :
    Tendsto (fun n => δ d g K N (n + 1) / δ d g K N n) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop hg).comp (B_tendsto hN hK)).congr fun n => ?_
  rw [δ_succ hN, mul_div_cancel_left₀ _ (δ_pos hd _ _ _ _).ne']
  rfl

theorem log_domain (hN : 1 ≤ N) (hd : 0 < d) (g K : ℝ) (n : ℕ) :
    Real.log (1 / L d g K N n) =
      K * m N n * Real.log (m N n) - Real.log d + g * K * S N n := by
  rw [one_div, Real.log_inv, L, Real.log_div (δ_pos hd _ _ _ _).ne' (B_pos hN _ _).ne',
    δ, Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, log_B hN]
  ring

theorem log_B_le (hN : 1 ≤ N) (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    Real.log (B K N n) ≤ m N n ^ 3 := by
  have hm := m_pos hN n
  have hk : K ≤ m N n := hKN.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  rw [log_B hN]
  refine (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hm).trans (sub_le_self _ zero_le_one))
    (mul_nonneg hK hm.le)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hm.le) hm.le).trans_eq
    (by ring)

private theorem S_le (hN : 1 ≤ N) (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    K * S N n ≤ P (m N n) - P N := by
  induction n with
  | zero => simp [S, m]
  | succ n ih =>
    rw [S_succ, mul_add, ← mul_assoc, ← log_B hN, m_succ]
    linarith [P_succ (m N n), log_B_le hN hK hKN n]

theorem log_domain_le (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    Real.log (1 / L d g K N n) ≤ Real.log (1 / Scale.L d g N n) := by
  rw [log_domain hN hd, Scale.log_domain hd, ← log_B hN, mul_assoc]
  exact add_le_add (sub_le_sub_right (log_B_le hN hK hKN n) _)
    (mul_le_mul_of_nonneg_left (S_le hN hK hKN n) hg)

theorem ρ_eq_inv (r : ℝ) (N n : ℕ) : ρ r N n = (m N n ^ r)⁻¹ :=
  Real.rpow_neg (m_nonneg N n) r


end CriticalNS.Slow

namespace CriticalNS.Tail

/-!
## Tail Growth

Increment series along a common growth scale `X` with arbitrary real exponents `k, a`, where
regularity follows from `θ > 0` and a positive limit for `log(1/L)/X`.
-/

open Scale Filter
open scoped Real Topology

variable {N : ℕ} {k a θ H : ℝ} {b l X : ℕ → ℝ}

private theorem gain_log_limit (hb : ∀ n, 0 < b n) (hl : ∀ n, 0 < l n)
    (h₁ : Tendsto (fun n => Real.log (b n)/X n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => Real.log (1/l n)/X n) atTop (𝓝 H)) (a θ : ℝ) :
    Tendsto (fun n => Real.log ((b n)^a * (l n)^θ) / X n) atTop (𝓝 (-(θ*H))) := by
  have h := (h₁.const_mul a).sub (h₂.const_mul θ)
  rw [mul_zero,zero_sub] at h
  refine h.congr fun n => ?_
  rw [Real.log_mul (Real.rpow_pos_of_pos (hb n) _).ne' (Real.rpow_pos_of_pos (hl n) _).ne',
    Real.log_rpow (hb n),Real.log_rpow (hl n),one_div,Real.log_inv,neg_div,
    mul_neg,sub_neg_eq_add,← mul_div_assoc,← mul_div_assoc,add_div]

private theorem gain_decay (hb : ∀ n, 0 < b n) (hl : ∀ n, 0 < l n)
    (hX : ∀ᶠ n in atTop, 0 < X n)
    (h₀ : Tendsto (fun n => m N n/X n) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => Real.log (b n)/X n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => Real.log (1/l n)/X n) atTop (𝓝 H))
    (hH : 0 < H) (a : ℝ) (hθ : 0 < θ) (σ : ℝ) :
    ∀ᶠ n in atTop, (b n)^a * (l n)^θ ≤ Real.exp (-σ * m N n) := by
  have hr := h₀.const_mul (-σ)
  rw [mul_zero] at hr
  have ht := (gain_log_limit hb hl h₁ h₂ a θ).eventually_lt hr
    (neg_neg_of_pos (mul_pos hθ hH))
  filter_upwards [ht,hX] with n hn hx
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hx] at hn
  have hbn := hb n
  have hln := hl n
  exact ((Real.log_lt_iff_lt_exp (by positivity)).mp hn).le

theorem growth_summable (hN : 1 ≤ N) (hb : ∀ n, 0 < b n) (hl : ∀ n, 0 < l n)
    (hX : ∀ᶠ n in atTop, 0 < X n)
    (h₀ : Tendsto (fun n => m N n/X n) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => Real.log (b n)/X n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => Real.log (1/l n)/X n) atTop (𝓝 H))
    (hH : 0 < H) (k a : ℝ) (hθ : 0 < θ) :
    Summable (fun n => m N n ^ k * ((b n)^a * (l n)^θ)) := by
  refine Summable.of_norm_bounded_eventually_nat (polyWeight_summable hN k zero_lt_one) ?_
  filter_upwards [gain_decay hb hl hX h₀ h₁ h₂ hH a hθ 1] with n hn
  have hm := m_nonneg N n
  have hbn := hb n
  have hln := hl n
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hn (by positivity)


end CriticalNS.Tail

namespace CriticalNS.Slow

/-!
## Slow Depth

True band depth `O(m² log m)` under slow logarithmic parameters; retaining the exact depth and
logarithmic factor avoids replacing it with `m⁴`, which would obstruct stress absorption via `ρ = m⁻²⁰`.
-/

section

open Scale Filter
open scoped Real Topology

variable {d g K q : ℝ} {N n k : ℕ}

@[expose] def logFactor (x : ℝ) := 1 + Real.log x

theorem logFactor_ge (hN : 1 ≤ N) (n : ℕ) : 1 ≤ logFactor (m N n) :=
  le_add_of_nonneg_right (Real.log_nonneg (Tail.m_ge_one hN n))

theorem S_nonneg (hN : 1 ≤ N) (n : ℕ) : 0 ≤ S N n :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (m_nonneg _ _) (Real.log_nonneg (Tail.m_ge_one hN i))

private theorem S_upper (hN : 1 ≤ N) (n : ℕ) : S N n ≤ m N n ^ 2 * Real.log (m N n) := by
  have hm := m_pos hN n
  have hl := Real.log_nonneg (Tail.m_ge_one hN n)
  calc
    _ ≤ ∑ _ ∈ Finset.range n, m N n * Real.log (m N n) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h : m N i ≤ m N n := add_le_add le_rfl
        (Nat.cast_le.mpr (Finset.mem_range.mp hi).le)
      exact mul_le_mul h (Real.log_le_log (m_pos hN i) h)
        (Real.log_nonneg (Tail.m_ge_one hN i)) hm.le
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg N)) hm.le) hl

@[expose] def depthScale (d g q K : ℝ) := 1 + ((1+q)*K+|Real.log d|+g*K)/Real.log 2

theorem depthScale_pos (d : ℝ) (hg : 0 ≤ g) (hq : 0 ≤ q) (hK : 0 ≤ K) :
    0 < depthScale d g q K := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold depthScale
  positivity

private theorem log_depth (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (n : ℕ) :
    Real.log ((1/L d g K N n)/η (B K N n) q) ≤
      ((1+q)*K+|Real.log d|+g*K) * (m N n^2 * logFactor (m N n)) := by
  have hm := Tail.m_ge_one hN n
  have hn := (m_pos hN n).le
  have hl := logFactor_ge hN n
  have ht : Real.log (m N n) ≤ logFactor (m N n) := le_add_of_nonneg_left zero_le_one
  have h₀ : 1 ≤ m N n^2 * logFactor (m N n) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hm) hl
  have h₁ := mul_le_mul (le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0)) ht
    (Real.log_nonneg hm) (sq_nonneg _)
  have h₂ := (S_upper hN n).trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have h₃ := (neg_le_abs (Real.log d)).trans (le_mul_of_one_le_right (abs_nonneg _) h₀)
  rw [Real.log_div (one_div_ne_zero (L_pos hd hN _ _ _).ne') (η_pos (B_pos hN _ _) _).ne',
    log_domain hN hd,η,Real.log_rpow (B_pos hN _ _),log_B hN]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1+q)*K),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hg hK)]

theorem depth_le (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hlo : η (B K N n) q ≤ (1/L d g K N n)/2^k) :
    (k:ℝ)+1 ≤ depthScale d g q K * m N n^2 * logFactor (m N n) := by
  have ha := η_pos (B_pos hN K n) q
  have hpow : (2:ℝ)^k ≤ (1/L d g K N n)/η (B K N n) q :=
    (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hlo)
  have h := (Real.log_le_log (by positivity) hpow).trans (log_depth hN hd hg hq hK n)
  rw [Real.log_pow] at h
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [depthScale,mul_assoc,add_mul,one_mul,div_mul_eq_mul_div,add_comm (k:ℝ)]
  exact add_le_add (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (Tail.m_ge_one hN n)) (logFactor_ge hN n)) ((le_div_iff₀ h₂).mpr h)

end

/-!
## Inter-Stage Transition Bounds for Parametric Logarithmic Scales
-/

section

open Scale Filter
open scoped Real Topology

variable {r K K₀ k g h C ε θ : ℝ} {N n : ℕ}

private theorem transition_powers (hN : 1 ≤ N) (r K k : ℝ) (n : ℕ) :
    m N n ^ k * m N n ^ (-K) * m N n ^ r = m N n ^ (-(K - (k + r))) := by
  rw [← Real.rpow_add (m_pos hN _), ← Real.rpow_add (m_pos hN _)]
  congr 1
  ring

theorem polynomial_rpow_lt (hK₀ : 0 < K₀) (hθ : 0 < θ) (hC : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ K : ℝ, K₀ ≤ K →
      C * m N n ^ k * B K N n ^ (-θ) < ε := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_m (eventually_ge_atTop ((k + 1) / (K₀ * θ))),
    eventually_m (eventually_gt_atTop (C / ε))] with N hN h₁ h₂
  intro n K hK
  have hm := m_pos hN n
  have he : k + (K * m N n) * (-θ) ≤ -1 := by
    have ha := (div_le_iff₀ (mul_pos hK₀ hθ)).mp (h₁ n)
    have hb := mul_le_mul_of_nonneg_right hK (mul_pos hm hθ).le
    linarith
  rw [B, ← Real.rpow_mul hm.le, mul_assoc, ← Real.rpow_add hm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Tail.m_ge_one hN n) he) hC)
  rw [Real.rpow_neg hm.le, Real.rpow_one, ← div_eq_mul_inv, div_lt_iff₀ hm, mul_comm]
  exact (div_lt_iff₀ hε).mp (h₂ n)

theorem ratio_le (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    B K N n / B K N (n + 1) ≤ m N n ^ (-K) := by
  rw [Real.rpow_neg (m_nonneg _ _), ← one_div, div_le_div_iff₀ (B_pos hN _ _)
    (Real.rpow_pos_of_pos (m_pos hN _) _), one_mul]
  exact B_step hN hK n

private theorem decay_le_ratio (hN : 1 ≤ N) (hK : 0 ≤ K) (h : 1 ≤ θ * m N n) :
    B K N n ^ (-θ) ≤ m N n ^ (-K) := by
  rw [B, ← Real.rpow_mul (m_nonneg _ _)]
  exact Real.rpow_le_rpow_of_exponent_le (Tail.m_ge_one hN n)
    (by linarith [mul_le_mul_of_nonneg_left h hK])

private theorem transition_le (hN : 1 ≤ N) (hr : 0 ≤ r) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (he : 1 ≤ θ * m N n) (k : ℝ) :
    C * m N n ^ k * (m N n ^ (-K) + B K N n ^ (-θ)) * m N (n + 1) ^ r ≤
      (2 * (2 : ℝ) ^ r * C) * m N n ^ (-(K - (k + r))) := by
  have hm := m_pos hN n
  have hu := decay_le_ratio hN hK he
  have hpow : m N (n + 1) ^ r ≤ (2 : ℝ) ^ r * m N n ^ r := by
    have h : m N (n + 1) ≤ 2 * m N n := by rw [m_succ]; linarith [Tail.m_ge_one hN n]
    have hp := Real.rpow_le_rpow (m_nonneg N (n + 1)) h hr
    rwa [Real.mul_rpow (by norm_num) hm.le] at hp
  rw [← transition_powers hN r K k]
  have hb := B_pos hN K n
  have hs := m_pos hN (n + 1)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu)
    (by positivity : 0 ≤ C * m N n ^ k)) hpow (by positivity) (by positivity)).trans_eq
  ring

theorem transition (hr : 0 ≤ r) (hK : 0 ≤ K) (hk : k + r < K) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      C * m N n ^ k * (m N n ^ (-K) + B K N n ^ (-θ)) ≤ ρ r N (n + 1) ∧
      C * m N n ^ k * (B K N n / B K N (n + 1) + B K N n ^ (-θ)) ≤ ρ r N (n + 1) ∧
      C * m N n ^ k * B K N n ≤ B K N (n + 1) := by
  have ht : Tendsto (fun x : ℝ => 2 * (2 : ℝ) ^ r * C * x ^ (-(K - (k + r)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul (2 * (2 : ℝ) ^ r * C)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_m (eventually_ge_atTop (1 / θ)),
    eventually_m (ht.eventually (gt_mem_nhds zero_lt_one))] with N hN h₁ h₂
  intro n
  have hm := m_pos hN n
  have hp := m_pos hN (n + 1)
  have hb := B_pos hN K n
  have he : 1 ≤ θ * m N n := by rw [mul_comm]; exact (div_le_iff₀ hθ).mp (h₁ n)
  have h₃ := (transition_le hN hr hK hC he k).trans (le_of_lt (h₂ n))
  have h₄ := (le_div_iff₀ (Real.rpow_pos_of_pos hp r)).mpr h₃
  rw [one_div, ← Real.rpow_neg hp.le] at h₄
  have h₅ : C * m N n ^ k * (B K N n / B K N (n + 1) + B K N n ^ (-θ)) ≤ ρ r N (n + 1) :=
    (mul_le_mul_of_nonneg_left (add_le_add (ratio_le hN hK n) le_rfl) (by positivity)).trans h₄
  have hr₁ : ρ r N (n + 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Tail.m_ge_one hN _) (neg_nonpos.mpr hr)
  refine ⟨h₄, h₅, ?_⟩
  rw [← div_le_one (B_pos hN K (n + 1)), mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)).trans (h₅.trans hr₁)

end

/-!
## Slow Sum

Logarithmic partial sums for the slow schedule; termwise application of `log(m/x) ≤ m/x - 1`
bounds the error by `n(n+1)/2` without integral comparison or Stirling's formula.
-/

section

open Scale Filter
open scoped Real Topology

variable {N n : ℕ} {x y : ℝ}

@[expose] def T (N n : ℕ) := ∑ i ∈ Finset.range n, m N i

private theorem T_eq (N n : ℕ) : T N n = ((m N n^2 - m N n) - ((N:ℝ)^2 - N))/2 := by
  induction n with
  | zero => simp [T,m]
  | succ n ih =>
    rw [T,Finset.sum_range_succ,← T,ih,m_succ]
    ring

private theorem log_gap (hx : 0 < x) (hxy : x ≤ y) :
    x * Real.log y ≤ x * Real.log x + (y-x) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (hx.trans_le hxy) hx)) hx.le
  rw [Real.log_div (hx.trans_le hxy).ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h
  linarith

private theorem S_estimate (hN : 1 ≤ N) (n : ℕ) :
    T N n * Real.log (m N n) - (n:ℝ)*(n+1)/2 ≤ S N n ∧
    S N n ≤ T N n * Real.log (m N n) := by
  have hi (i : ℕ) (h : i ∈ Finset.range n) : m N i ≤ m N n :=
    add_le_add le_rfl (Nat.cast_le.mpr (Finset.mem_range.mp h).le)
  constructor
  · have hs := Finset.sum_le_sum (s := Finset.range n) fun i h =>
      log_gap (m_pos hN i) (hi i h)
    rw [← Finset.sum_mul, Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,← T,← S] at hs
    have ht : (n:ℝ)*m N n - T N n = (n:ℝ)*(n+1)/2 := by
      rw [T_eq,m]
      ring
    rw [ht] at hs
    linarith
  · rw [T, Finset.sum_mul]
    exact Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left
      (Real.log_le_log (m_pos hN i) (hi i h)) (m_nonneg N i)

private theorem T_limit (hN : 1 ≤ N) :
    Tendsto (fun n => T N n / (m N n)^2) atTop (𝓝 (1/2)) := by
  have hx := (m_tendsto N).inv_tendsto_atTop
  have ht := (((tendsto_const_nhds (x:=(1:ℝ))).sub hx).sub
    ((hx.pow 2).const_mul ((N:ℝ)^2 - N))).div_const 2
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at ht
  refine ht.congr fun n => ?_
  have hm := m_pos hN n
  rw [T_eq, Pi.inv_apply]
  field_simp

private theorem S_squeeze (hN : 1 ≤ N) (hx : 1 < m N n) :
    T N n/(m N n)^2 - (Real.log (m N n))⁻¹/2 ≤
      S N n/((m N n)^2 * Real.log (m N n)) ∧
    S N n/((m N n)^2 * Real.log (m N n)) ≤ T N n/(m N n)^2 := by
  have hs := S_estimate hN n
  have hm := m_pos hN n
  have hl := Real.log_pos hx
  have hh : (n:ℝ)+1 ≤ m N n := by
    rw [m,add_comm]
    exact add_le_add (by exact_mod_cast hN) le_rfl
  have hb : (n:ℝ)*((n:ℝ)+1) ≤ m N n^2 := by
    rw [sq]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans hh) hh (by positivity) hm.le
  constructor
  · field_simp
    linarith only [hs.1, hb]
  · field_simp
    linarith only [hs.2]

private theorem S_limit (hN : 1 ≤ N) :
    Tendsto (fun n => S N n / ((m N n)^2 * Real.log (m N n))) atTop (𝓝 (1/2)) := by
  have h := T_limit hN
  have hl := (Real.tendsto_log_atTop.comp (m_tendsto N)).inv_tendsto_atTop
  have hs := h.sub (hl.div_const 2)
  simp only [zero_div,sub_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs h ?_ ?_
  · filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
    exact (S_squeeze hN hn).1
  · filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
    exact (S_squeeze hN hn).2

theorem linear_log (N : ℕ) :
    Tendsto (fun n => m N n * Real.log (m N n)) atTop atTop :=
  (m_tendsto N).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp (m_tendsto N))

theorem square_log (N : ℕ) :
    Tendsto (fun n => m N n^2 * Real.log (m N n)) atTop atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (m_tendsto N)).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp (m_tendsto N))

private theorem linear_limit (hN : 1 ≤ N) (a b : ℝ) :
    Tendsto (fun n => (a + b*m N n*Real.log (m N n)) /
      (m N n * Real.log (m N n))) atTop (𝓝 b) := by
  have h := ((tendsto_const_nhds (x:=a)).div_atTop (linear_log N)).add_const b
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
  have hm := m_pos hN n
  have hl := Real.log_pos hn
  field_simp

private theorem quadratic_limit (hN : 1 ≤ N) (a b c : ℝ) :
    Tendsto (fun n => (a + b*m N n*Real.log (m N n) + c*S N n) /
      (m N n^2 * Real.log (m N n))) atTop (𝓝 (c/2)) := by
  have h := ((linear_limit hN a b).div_atTop (m_tendsto N)).add ((S_limit hN).const_mul c)
  rw [zero_add,mul_one_div] at h
  refine h.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
  have hm := m_pos hN n
  have hl := Real.log_pos hn
  field_simp

theorem log_domain_m {d : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (g K : ℝ) :
    Tendsto (fun n => Real.log (1/L d g K N n) / (m N n^2 * Real.log (m N n)))
      atTop (𝓝 (g*K/2)) := by
  refine (quadratic_limit hN (-Real.log d) K (g*K)).congr fun n => ?_
  rw [log_domain hN hd, sub_eq_add_neg, add_comm (-Real.log d)]

theorem log_B_m (hN : 1 ≤ N) (K : ℝ) :
    Tendsto (fun n => Real.log (B K N n) / (m N n * Real.log (m N n)))
      atTop (𝓝 K) := by
  refine (linear_limit hN 0 K).congr fun n => ?_
  rw [log_B hN,zero_add]

private theorem m_div_n (N : ℕ) : Tendsto (fun n : ℕ => m N n / n) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=(N:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [m,add_div,div_self (by positivity)]

private theorem log_m_div_log_n (hN : 1 ≤ N) :
    Tendsto (fun n : ℕ => Real.log (m N n) / Real.log n) atTop (𝓝 1) := by
  have h := (((m_div_n N).log one_ne_zero).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hl := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  simp only [Function.comp_apply]
  rw [Real.log_div (m_pos hN n).ne' (by positivity),sub_div,div_self hl.ne']
  ring

/-! Asymptotic rates normalized by `n² log n` and `n log n` for fixed `N` and `K`, without needing `K > 22`. -/

end

/-!
## Slow Peak

Peak amplitude scales and logarithmic weights in Proposition 4.2, retaining exact multiplicative constants and leading limits.
-/

section

open Scale Filter
open scoped Real Topology

variable {N : ℕ} {A a b d g K : ℝ} {r : ℕ → ℝ}

private theorem loglog_limit (hN : 1 ≤ N) (hA : 0 < A)
    (hr : Tendsto (fun n => Real.log (r n) / (m N n^2 * Real.log (m N n)))
      atTop (𝓝 A)) :
    Tendsto (fun n => Real.log (Real.log (r n)) / Real.log (m N n)) atTop (𝓝 2) := by
  have hm := Real.tendsto_log_atTop.comp (m_tendsto N)
  have h₁ := (hr.log hA.ne').div_atTop hm
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm
  have ht := (h₁.add h₂).add_const 2
  rw [zero_add,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1),
    hr.eventually (lt_mem_nhds hA)] with n hn hx
  have hx' := m_pos hN n
  have hl := Real.log_pos hn
  have hu : 0 < Real.log (r n) := (div_pos_iff_of_pos_right (by positivity :
    0 < m N n^2 * Real.log (m N n))).mp hx
  simp only [Function.comp_apply, id]
  rw [Real.log_div hu.ne' (by positivity),Real.log_mul (by positivity) hl.ne',
    Real.log_pow, Nat.cast_ofNat]
  field_simp
  ring

private theorem weight_limit (hN : 1 ≤ N) (hA : 0 < A)
    (hr : Tendsto (fun n => Real.log (r n) / (m N n^2 * Real.log (m N n)))
      atTop (𝓝 A)) :
    Tendsto (fun n => Tail.logWeight (r n) / (m N n * Real.log (m N n)))
      atTop (𝓝 √(A*2)) := by
  refine (hr.mul (loglog_limit hN hA hr)).sqrt.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1),
    hr.eventually (lt_mem_nhds hA)] with n hn hx
  have hm := m_pos hN n
  have hl := Real.log_pos hn
  have hu : 0 < Real.log (r n) := (div_pos_iff_of_pos_right (by positivity :
    0 < m N n^2 * Real.log (m N n))).mp hx
  rw [div_mul_div_comm,show (m N n^2 * Real.log (m N n)) * Real.log (m N n) =
    (m N n * Real.log (m N n))^2 by ring,Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  rfl

@[expose] def peak (a d g K : ℝ) (N n : ℕ) := a * B K N n^2 / L d g K N n

private theorem peak_pos (hN : 1 ≤ N) (ha : 0 < a) (hd : 0 < d) (g K : ℝ) (n : ℕ) :
    0 < peak a d g K N n :=
  div_pos (mul_pos ha (pow_pos (B_pos hN K n) _)) (L_pos hd hN _ _ _)

private theorem peak_log (hN : 1 ≤ N) (ha : 0 < a) (hd : 0 < d) (g K : ℝ) :
    Tendsto (fun n => Real.log (peak a d g K N n) / (m N n^2 * Real.log (m N n)))
      atTop (𝓝 (g*K/2)) := by
  refine (quadratic_limit hN (Real.log a-Real.log d) (3*K) (g*K)).congr fun n => ?_
  have hb := B_pos hN K n
  rw [peak,div_eq_mul_one_div (a * B K N n^2),Real.log_mul (by positivity)
    (one_div_pos.mpr (L_pos hd hN _ _ _)).ne', Real.log_mul ha.ne' (by positivity),
    Real.log_pow,log_B hN,log_domain hN hd,Nat.cast_ofNat]
  ring

private theorem peak_tendsto (hN : 1 ≤ N) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) :
    Tendsto (peak a d g K N) atTop atTop := by
  have hp := (peak_log hN ha hd g K).pos_mul_atTop (by positivity) (square_log N)
  refine (Real.tendsto_exp_atTop.comp hp).congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
  have hm := m_pos hN n
  have hl := Real.log_pos hn
  simp only [Function.comp_apply,div_mul_cancel₀ _
    (by positivity : m N n ^2*Real.log (m N n) ≠ 0),Real.exp_log (peak_pos hN ha hd g K n)]

private theorem peak_weight (hN : 1 ≤ N) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) :
    Tendsto (fun n => Tail.logWeight (peak a d g K N n) / (m N n * Real.log (m N n)))
      atTop (𝓝 √(g*K)) := by
  simpa using weight_limit hN (by positivity) (peak_log hN ha hd g K)

private theorem cubic_log (hN : 1 ≤ N) (hb : 0 < b) (K : ℝ) :
    Tendsto (fun n => Real.log (b * B K N n^3) / (m N n * Real.log (m N n)))
      atTop (𝓝 (3*K)) := by
  refine (linear_limit hN (Real.log b) (3*K)).congr fun n => ?_
  have hx := B_pos hN K n
  rw [Real.log_mul hb.ne' (by positivity),Real.log_pow,Nat.cast_ofNat,log_B hN]
  ring

private theorem cubic_log_succ (hN : 1 ≤ N) (hb : 0 < b) (K : ℝ) :
    Tendsto (fun n => Real.log (b * B K N (n+1)^3) / (m N n * Real.log (m N n)))
      atTop (𝓝 (3*K)) := by
  have hs : 1 ≤ N+1 := by omega
  have hl := (m_div_n (N+1)).div (m_div_n N) one_ne_zero
  have ht := (log_m_div_log_n hs).div (log_m_div_log_n hN) one_ne_zero
  have he := ((cubic_log hs hb K).mul hl).mul ht
  rw [div_one,mul_one,mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),(m_tendsto N).eventually (eventually_gt_atTop 1)]
    with n hn hm
  have hm' : 1 < m (N+1) n := lt_trans hm (by rw [m,m,Nat.cast_add,Nat.cast_one]; linarith)
  have hl' := Real.log_pos hm'
  have hl₀ := Real.log_pos hm
  have hl₁ := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hx := m_pos hs n
  have hy := m_pos hN n
  rw [show B K N (n+1) = B K (N+1) n by
    rw [B,B,show m N (n+1)=m (N+1) n by simp [m];ring]]
  simp only [Pi.div_apply]
  field_simp

private theorem cubic_above {c : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hg : 0 < g) (hK : 0 < K) (hc : c*√(g*K) < 3*K) :
    ∀ᶠ n in atTop, Real.exp (c * Tail.logWeight (peak a d g K N n)) ≤ b * B K N n^3 := by
  have he := ((peak_weight hN ha hd hg hK).const_mul c).eventually_lt (cubic_log hN hb K) hc
  filter_upwards [(linear_log N).eventually (eventually_gt_atTop 0),he] with n hn ht
  have hm := B_pos hN K n
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn] at ht
  exact (Real.lt_log_iff_exp_lt (by positivity)).mp ht |>.le

private theorem cubic_below_succ {C : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hg : 0 < g) (hK : 0 < K) (hC : 3*K < C*√(g*K)) :
    ∀ᶠ n in atTop, b * B K N (n+1)^3 ≤ Real.exp (C * Tail.logWeight (peak a d g K N n)) := by
  have he := (cubic_log_succ hN hb K).eventually_lt ((peak_weight hN ha hd hg hK).const_mul C) hC
  filter_upwards [(linear_log N).eventually (eventually_gt_atTop 0),he] with n hn ht
  have hm := B_pos hN K (n+1)
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn] at ht
  exact (Real.log_lt_iff_lt_exp (by positivity)).mp ht |>.le

end

end CriticalNS.Slow

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Slow.B K N n ≥ 0`. -/
@[positivity CriticalNS.Slow.B _ _ _]
meta def evalSlowB : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Slow.B $K $N $n) =>
    assertInstancesCommute
    pure (.nonnegative q(Real.rpow_nonneg (CriticalNS.Scale.m_nonneg $N $n) _))
  | _, _, _ => throwError "not Slow.B"

/-- `positivity` extension: `Slow.δ d g K N n > 0` when `d > 0`. -/
@[positivity CriticalNS.Slow.δ _ _ _ _ _]
meta def evalSlowDelta : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Slow.δ $d $g $K $N $n) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(CriticalNS.Slow.δ_pos $pd $g $K $N $n))
    | _ => failure
  | _, _, _ => throwError "not Slow.δ"

end Mathlib.Meta.Positivity

namespace CriticalNS

/-!
## Slow Lower

Time-uniform error bounds from `L²` increments alone, converting positive-energy peaks into the
lower bound of Proposition 4.2 with time-dependent starting stage and subsequence.
-/

open MeasureTheory Filter
open scoped Real Topology

variable {w : ℕ → Velocity} {C A : ℝ}

private theorem SummableIn.uniform_sq_tail {δ : ℕ → ℝ} (h : SummableIn 2 w)
    (hC : 0 ≤ C) (hA : C < A) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n+1)/δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤ C * √(δ n)) :
    ∀ᶠ n in atTop, ∀ t, sqError (limitField w t) (approx w n t) ≤ A^2 * δ n := by
  have ha := hC.trans_lt hA
  have hp := sub_pos.mpr hA
  have hb : ∀ᶠ n in atTop, A * √(δ (n+1)) ≤ (A-C) * √(δ n) := by
    filter_upwards [hδ,hr.eventually (gt_mem_nhds
      (show 0 < ((A-C)/A)^2 by positivity))] with n hn hx
    rw [← le_div_iff₀' ha, ← div_mul_eq_mul_div]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hn.le]
    exact ((div_lt_iff₀ hn).mp hx).le
  filter_upwards [hδ,eventually_forall_ge_atTop.mpr (hb.and hi)] with n hn he
  intro t
  have ht := h.strong_two t
  rw [sqError_eq_dist_sq ht.2.1 (ht.1 n)]
  have hh : dist ((ht.1 n).toLp (approx w n t)) (ht.2.1.toLp (limitField w t)) ≤
      A * √(δ n) := by
    refine dist_le_remaining (n:=n) (w := fun k => A * √(δ k)) ht.tendsto
      (fun k _ => by positivity) ?_
    intro k hk
    rw [approx_dist h k t]
    linarith only [(he k hk).1,(he k hk).2 t]
  exact (pow_le_pow_left₀ dist_nonneg hh 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hn.le])

namespace Slow

variable {N : ℕ} {d g K c t : ℝ}

private theorem lower_peak (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : SummableIn 2 w) (hC : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤
      C * √(B K N n * L d g K N n))
    (hp : HasPeaks (B K N) (L d g K N) w t) (hc : c*√(g*K) < 3*K) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      let R := peak a d g K N n
      Real.exp (c * Tail.logWeight R) ≤ R^3 * superlevel (limitField w t) R := by
  obtain ⟨a,b,ha,hb,hpeak⟩ := hp
  refine ⟨a,ha,?_⟩
  simp only [B_mul_L hN] at hi
  have ht := h.relative_tail hC (Eventually.of_forall (δ_pos hd g K N))
    (δ_ratio_zero hN hd hg hK) hi t
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ) < 2*a^2*b by positivity))
  have hf := h.strong_two t
  filter_upwards [he,hpeak,cubic_above hN ha (show 0 < a^3*b/2 by positivity) hd hg hK hc]
    with n hn hp' hl
  obtain ⟨s,hm,hx⟩ := hp'
  refine hl.trans (cubic_lower ha (B_pos hN K n) (L_pos hd hN g K n)
    (hf.2.1.sub (hf.1 (n+1))) hx hm ?_)
  rw [B_mul_L hN]
  exact ((div_lt_iff₀ (δ_pos hd g K N n)).mp hn).le

theorem lower_tail (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : SummableIn 2 w) (hC : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤
      C * √(B K N n * L d g K N n))
    (hp : HasPeaks (B K N) (L d g K N) w t) (hc : c*√(g*K) < 3*K) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
      Real.exp (c * Tail.logWeight (r j)) ≤ (r j)^3 * superlevel (limitField w t) (r j) := by
  obtain ⟨a,ha,hh⟩ := lower_peak hN hd hg hK h hC hi hp hc
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hh
  exact ⟨fun j => peak a d g K N (j+n₀),
    (peak_tendsto hN ha hd hg hK).comp (tendsto_add_atTop_nat n₀),
    fun j => ⟨peak_pos hN ha hd g K _,hn₀ _ (Nat.le_add_left n₀ j)⟩⟩

end Slow


end CriticalNS

namespace CriticalNS.Slow

/-!
## Slow Prefix

Order-theoretic and finite-sum steps for the upper superlevel tail; step selection requires only
divergent thresholds without monotonicity, with explicit geometric constants under the slow schedule.
-/

section

open Scale Filter
open scoped Real Topology

variable {N : ℕ} {C d g K q : ℝ} {w : ℕ → Velocity}

private theorem eventual_between {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n) :
    ∀ᶠ R in atTop, ∃ n, P n ∧ r n ≤ R ∧ R ≤ r (n+1) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (r m)] with R hR
  by_contra hh
  have h (n : ℕ) (hn : m ≤ n) : r n ≤ R := by
    induction n,hn using Nat.le_induction with
    | base => exact hR
    | succ n hn ih => exact (not_le.mp fun hl => hh ⟨n,hm n hn,ih,hl⟩).le
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop m).and
    (hr.eventually (eventually_gt_atTop R))).exists
  exact not_lt_of_ge (h n hn) hl

private theorem weight_mono {r R : ℝ} (hr : 0 < r) (hs : 1 ≤ Real.log r) (h : r ≤ R) :
    Tail.logWeight r ≤ Tail.logWeight R := by
  have hl := Real.log_le_log hr h
  have hc := zero_lt_one.trans_le hs
  exact Real.sqrt_le_sqrt (mul_le_mul hl (Real.log_le_log hc hl)
    (Real.log_nonneg hs) (hc.le.trans hl))

@[expose] def prefixCost (q C : ℝ) := C*q/(q-1)

private theorem prefixCost_pos (hq : 1 < q) (hC : 0 < C) : 0 < prefixCost q C :=
  div_pos (mul_pos hC (zero_lt_one.trans hq)) (sub_pos.mpr hq)

private theorem prefix_geometric {r : ℕ → ℝ} (hq : 1 < q) (hC : 0 ≤ C)
    (hr : ∀ n, 0 ≤ r n) (hs : ∀ n, q * r n ≤ r (n+1))
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * r n) (n : ℕ) (t : ℝ) (x : Torus) :
    ‖approx w (n+1) t x‖ ≤ prefixCost q C * r n := by
  have hp : 0 < q-1 := sub_pos.mpr hq
  have hc : 0 ≤ C/(q-1) := div_nonneg hC hp.le
  have he : prefixCost q C = C/(q-1) + C := by
    rw [prefixCost]
    field_simp
    ring
  induction n with
  | zero =>
    rw [approx_succ,approx_zero,zero_add,he]
    exact (hw 0 t x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (hr 0))
  | succ n ih =>
    rw [approx_succ,Pi.add_apply,Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add ih (hw _ t x)).trans ?_)
    rw [he,add_mul (C/(q-1)) C (r (n+1))]
    refine add_le_add ?_ le_rfl
    rw [← he,prefixCost,mul_div_right_comm,mul_assoc _ q]
    exact mul_le_mul_of_nonneg_left (hs n) hc

private theorem B_growth (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    (2:ℝ)^K * B K N n ≤ B K N (n+1) := by
  have hm := m_pos hN n
  have hs : 2 ≤ m N (n+1) := by rw [m_succ]; linarith [Tail.m_ge_one hN n]
  rw [B,B,m_succ,mul_add,mul_one,Real.rpow_add (by positivity),mul_comm]
  rw [m_succ] at hs
  exact mul_le_mul (Real.rpow_le_rpow hm.le (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg hK hm.le)) (Real.rpow_le_rpow (by norm_num) hs hK)
      (by positivity) (by positivity)

private theorem peak_growth (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g) (hK : 0 ≤ K) (n : ℕ) :
    ((2:ℝ)^K)^3 * (B K N n^2/L d g K N n) ≤
      B K N (n+1)^2/L d g K N (n+1) := by
  have ht := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (B_pos hN _ n).le) (B_growth hN hK n) 3
  have hδ : δ d g K N (n+1) ≤ δ d g K N n := by
    rw [δ_succ hN]
    exact mul_le_of_le_one_right (δ_pos hd g K N n).le
      (Real.rpow_le_one_of_one_le_of_nonpos (B_ge_one hN hK n) (neg_nonpos.mpr hg))
  rw [L,L,div_div_eq_mul_div,div_div_eq_mul_div,← pow_succ,← pow_succ,← mul_div_assoc,
    ← mul_pow]
  refine (div_le_div_of_nonneg_right ht (δ_pos hd g K N n).le).trans ?_
  exact div_le_div_of_nonneg_left (pow_nonneg (B_pos hN _ _).le _) (δ_pos hd g K N (n+1)) hδ

private theorem peak_prefix (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g) (hK : 0 < K)
    (hC : 0 ≤ C) (hw : ∀ n t x, ‖w n t x‖ ≤ C * B K N n^2 / L d g K N n)
    (n : ℕ) (t : ℝ) (x : Torus) :
    ‖approx w (n+1) t x‖ ≤ peak (2*prefixCost (((2:ℝ)^K)^3) C) d g K N n / 2 := by
  have hq := one_lt_pow₀ (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hK)
    (by decide : (3:ℕ) ≠ 0)
  refine (prefix_geometric hq hC (fun i => div_nonneg (sq_nonneg _) (L_pos hd hN _ _ i).le)
    (peak_growth hN hd hg hK.le) (fun i s y => (hw i s y).trans_eq (mul_div_assoc _ _ _))
    n t x).trans_eq ?_
  unfold peak
  ring

end

/-!
## Slow Upper

Upper tail of Proposition 4.2 using a time-independent stage and initial threshold, retaining any
coefficient strictly above `3K / √(gK)` in the final estimate.
-/

section

open MeasureTheory Filter
open scoped Real Topology

variable {N : ℕ} {d g K C H : ℝ} {w : ℕ → Velocity}

theorem upper_tail (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : SummableIn 2 w) (hC : 0 < C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤
      C * √(B K N n * L d g K N n))
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * (B K N n^2 / L d g K N n))
    (hH : 3*K < H*√(g*K)) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      R^3 * superlevel (limitField w t) R ≤ Real.exp (H * Tail.logWeight R) := by
  let q := ((2:ℝ)^K)^3
  let a := 2*prefixCost q C
  let J := (C+1)^2
  have hq := one_lt_pow₀ (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hK)
    (by decide : (3:ℕ) ≠ 0)
  have ha : 0 < a := mul_pos (by norm_num) (prefixCost_pos hq hC)
  have hj : 0 < J := by unfold J; positivity
  have hh : 0 < H := pos_of_mul_pos_left (lt_trans (by positivity) hH) (Real.sqrt_nonneg _)
  have hr := peak_tendsto hN ha hd hg hK
  have hb := cubic_below_succ hN ha (show 0 < 4*a*J by positivity) hd hg hK hH
  have he := (Real.tendsto_log_atTop.comp hr).eventually (eventually_ge_atTop 1)
  simp only [B_mul_L hN] at hi
  have ht := h.uniform_sq_tail hC.le (show C < C+1 by linarith)
    (Eventually.of_forall (δ_pos hd g K N)) (δ_ratio_zero hN hd hg hK) hi
  have hs := (tendsto_add_atTop_nat 1).eventually ht
  filter_upwards [eventual_between hr (hb.and (he.and hs))] with R hi'
  obtain ⟨n,⟨hn,hl,ht'⟩,h₀,h₁⟩ := hi'
  have hp := peak_pos hN ha hd g K n
  have hle := hn.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (weight_mono hp hl h₀) hh.le))
  intro t
  have hu := h.strong_two t
  refine le_trans ?_ hle
  refine cubic_upper_scale (hp.trans_le h₀) (L_pos hd hN g K (n+1))
    (B_pos hN K (n+1)) hj.le (hu.2.1.sub (hu.1 (n+1))) ?_ ?_ h₁
  · intro x
    exact (peak_prefix hN hd hg.le hK hC.le
      (fun i s y => (hw i s y).trans_eq (mul_div_assoc _ _ _).symm) n t x).trans
      (div_le_div_of_nonneg_right h₀ zero_le_two)
  · rw [B_mul_L hN]
    exact ht' t

end

end CriticalNS.Slow
