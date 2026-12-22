module

public import CriticalNS.Scales.SlowScales
public import CriticalNS.Scales.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 命题 4.2 的跨步条件。将来自 K 的多项式比值和来自 B 负幂的损失分开。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Slow

open Scale Filter
open scoped Real Topology

variable {K K₀ k g h C ε θ : ℝ} {N n : ℕ}

theorem transition_powers (hN : 1 ≤ N) (K k : ℝ) (n : ℕ) :
    m N n^k * m N n^(-K) * m N n^(20:ℝ) = m N n^(-(K-(k+20))) := by
  rw [← Real.rpow_add (m_pos hN _), ← Real.rpow_add (m_pos hN _)]
  congr 1
  ring

theorem primary_loss (hN : 1 ≤ N) (n : ℕ) :
    m N n^4 * ρ N n = m N n^(-(16:ℝ)) := by
  rw [ρ,← Real.rpow_natCast,← Real.rpow_add (m_pos hN _)]
  norm_num

theorem polynomial_rpow_lt (hK₀ : 0 < K₀) (hθ : 0 < θ) (hC : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ K : ℝ, K₀ ≤ K →
      C * m N n^k * B K N n^(-θ) < ε := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_m (eventually_ge_atTop ((k+1)/(K₀*θ))),
    eventually_m (eventually_gt_atTop (C/ε))] with N hN h₁ h₂
  intro n K hK
  have hm := m_pos hN n
  have he : k + (K*m N n)*(-θ) ≤ -1 := by
    have ha := (div_le_iff₀ (mul_pos hK₀ hθ)).mp (h₁ n)
    have hb := mul_le_mul_of_nonneg_right hK (mul_pos hm hθ).le
    linarith
  rw [B,← Real.rpow_mul hm.le,mul_assoc,← Real.rpow_add hm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Tail.m_ge_one hN n) he) hC)
  rw [Real.rpow_neg hm.le, Real.rpow_one, ← div_eq_mul_inv,div_lt_iff₀ hm,mul_comm]
  exact (div_lt_iff₀ hε).mp (h₂ n)

theorem ratio_le (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    B K N n / B K N (n+1) ≤ m N n ^ (-K) := by
  rw [Real.rpow_neg (m_nonneg _ _),← one_div,div_le_div_iff₀ (B_pos hN _ _)
    (Real.rpow_pos_of_pos (m_pos hN _) _),one_mul]
  exact B_step hN hK n

theorem decay_le_ratio (hN : 1 ≤ N) (hK : 0 ≤ K) (h : 1 ≤ θ*m N n) :
    B K N n ^ (-θ) ≤ m N n ^ (-K) := by
  rw [B,← Real.rpow_mul (m_nonneg _ _)]
  exact Real.rpow_le_rpow_of_exponent_le (Tail.m_ge_one hN n)
    (by linarith [mul_le_mul_of_nonneg_left h hK])

theorem transition_le (hN : 1 ≤ N) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (he : 1 ≤ θ*m N n) (k : ℝ) :
    C*m N n^k * (m N n^(-K) + B K N n^(-θ)) * m N (n+1)^(20:ℝ) ≤
      (2^21*C) * m N n^(-(K-(k+20))) := by
  have hm := m_pos hN n
  have hu := decay_le_ratio hN hK he
  have hpow : m N (n+1)^(20:ℝ) ≤ 2^20*m N n^(20:ℝ) := by
    have h : m N (n+1) ≤ 2*m N n := by rw [m_succ]; linarith [Tail.m_ge_one hN n]
    have hp := Real.rpow_le_rpow (m_nonneg N (n+1)) h (by norm_num : (0:ℝ) ≤ 20)
    rw [Real.mul_rpow (by norm_num) hm.le] at hp
    norm_num at hp ⊢
    exact hp
  rw [← transition_powers hN K k]
  have hb := B_pos hN K n
  have hs := m_pos hN (n+1)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu)
    (by positivity : 0 ≤ C*m N n^k)) hpow (by positivity) (by positivity)).trans_eq
  ring

theorem transition (hK : 0 ≤ K) (hk : k+20 < K) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      C*m N n^k * (m N n^(-K) + B K N n^(-θ)) ≤ ρ N (n+1) ∧
      C*m N n^k * (B K N n / B K N (n+1) + B K N n^(-θ)) ≤ ρ N (n+1) ∧
      C*m N n^k * B K N n ≤ B K N (n+1) := by
  have ht : Tendsto (fun x : ℝ => 2^21*C * x^(-(K-(k+20)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul (2^21*C)
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_m (eventually_ge_atTop (1/θ)),
    eventually_m (ht.eventually (gt_mem_nhds zero_lt_one))] with N hN h₁ h₂
  intro n
  have hm := m_pos hN n
  have hp := m_pos hN (n+1)
  have he : 1 ≤ θ*m N n := by rw [mul_comm]; exact (div_le_iff₀ hθ).mp (h₁ n)
  have h₃ := (transition_le hN hK hC he k).trans (le_of_lt (h₂ n))
  have h₄ := (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr h₃
  rw [one_div,← Real.rpow_neg hp.le] at h₄
  have h₅ : C*m N n^k * (B K N n / B K N (n+1) + B K N n^(-θ)) ≤ ρ N (n+1) :=
    (mul_le_mul_of_nonneg_left (add_le_add (ratio_le hN hK n) le_rfl) (by positivity)).trans h₄
  have hr : ρ N (n+1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Tail.m_ge_one hN _) (by norm_num)
  have hb := B_pos hN K n
  refine ⟨h₄,h₅,?_⟩
  rw [← div_le_one (B_pos hN K (n+1)),mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)).trans (h₅.trans hr)

theorem transition_margin :
    (28:ℝ) - (5+20) = 3 ∧ (28:ℝ)-5 = 23 ∧ γ₂-γ₁ = 9/1000 := by
  norm_num [γ₁,γ₂]

theorem transition_28 (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      C*m N n^5 * (m N n^(-(28:ℝ)) + B 28 N n^(γ₁-γ₂)) ≤ ρ N (n+1) ∧
      C*m N n^5 * (B 28 N n / B 28 N (n+1) + B 28 N n^(γ₁-γ₂)) ≤ ρ N (n+1) ∧
      C*m N n^5 * B 28 N n ≤ B 28 N (n+1) := by
  simpa only [Real.rpow_ofNat,neg_sub] using transition
    (by norm_num : (0:ℝ) ≤ 28) (by norm_num : (5:ℝ)+20 < 28)
    (sub_pos.mpr γ₁_lt_γ₂) hC

end CriticalNS.Slow
