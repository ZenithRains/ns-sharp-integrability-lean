module

public import CriticalNS.Correction.LocalError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
在保留分阶常数的估计之外，给出三个低阶共用的上界。
截断常数只取到四阶，频带应力只取到三阶。仅输入分部积分产生对数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Bogovskii

variable {z L T M : ℝ} {K K' B B' N N' : ℕ → ℝ}

theorem cutoffCost_nonneg (hz : 0 ≤ z) (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (m n : ℕ) :
    0 ≤ cutoffCost z K B m n :=
  leibnizSum_nonneg fun a c _ => mul_nonneg (pow_nonneg hz a) (mul_nonneg (hK _) (hB c))

theorem rawSegmentCost_nonneg (hz : 0 ≤ z) (hN : ∀ k, 0 ≤ N k) (n : ℕ) :
    0 ≤ rawSegmentCost z N n :=
  leibnizSum_nonneg fun a c _ => mul_nonneg (pow_nonneg hz a)
    (mul_nonneg (mul_nonneg (by norm_num) (densityMass_nonneg a)) (hN c))

theorem logSegmentCost_nonneg (hz : 0 ≤ z) (hL : 0 ≤ L) (hN : ∀ k, 0 ≤ N k) (n : ℕ) :
    0 ≤ logSegmentCost z L N n :=
  leibnizSum_nonneg fun a c _ => mul_nonneg (pow_nonneg hz a)
    (mul_nonneg (mul_nonneg (by norm_num) (derivativeCost_nonneg a))
      (add_nonneg (mul_nonneg hL (hN c)) (hN (c+1))))

theorem localErrorCost_nonneg (hz : 0 ≤ z) (hL : 0 ≤ L)
    (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (n : ℕ) :
    0 ≤ localErrorCost z L K B n :=
  add_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (logSegmentCost_nonneg hz hL (cutoffCost_nonneg hz hK hB 1) n)
    (rawSegmentCost_nonneg hz (cutoffCost_nonneg hz hK hB 2) n)))
    (mul_nonneg (by norm_num) (cutoffCost_nonneg hz hK hB 1 n))

theorem cutoffCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1)
    (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (m n : ℕ)
    (hK' : ∀ k ≤ n+m, K k ≤ K' k * M) (hB' : ∀ k ≤ n, B k ≤ B' k) :
    cutoffCost z K B m n ≤ cutoffCost 1 K' B' m n * M := by
  rw [cutoffCost, cutoffCost, ← leibnizSum_mul]
  refine leibnizSum_mono fun a c e => ?_
  have hu := hK' (a+m) (by omega)
  have hv := hB' c (by omega)
  refine (mul_le_mul (pow_le_pow_left₀ hz hz₁ a)
    (mul_le_mul hu hv (hB c) ((hK _).trans hu)) (mul_nonneg (hK _) (hB c))
    (by positivity)).trans_eq ?_
  ring

theorem rawSegmentCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1)
    (hN : ∀ k, 0 ≤ N k) (n : ℕ) (hN' : ∀ k ≤ n, N k ≤ N' k * M) :
    rawSegmentCost z N n ≤ rawSegmentCost 1 N' n * M := by
  rw [rawSegmentCost, rawSegmentCost, ← leibnizSum_mul]
  refine leibnizSum_mono fun a c e => ?_
  have h : 0 ≤ 17/32 * densityMass a := mul_nonneg (by norm_num) (densityMass_nonneg a)
  refine (mul_le_mul (pow_le_pow_left₀ hz hz₁ a)
    (mul_le_mul_of_nonneg_left (hN' c (by omega)) h)
    (mul_nonneg h (hN c)) (by positivity)).trans_eq ?_
  ring

theorem logSegmentCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hL : 0 ≤ L)
    (hT : 1 ≤ T) (hLT : L ≤ T) (hN : ∀ k, 0 ≤ N k) (n : ℕ)
    (hN' : ∀ k ≤ n+1, N k ≤ N' k * M) :
    logSegmentCost z L N n ≤ logSegmentCost 1 1 N' n * (M*T) := by
  rw [logSegmentCost, logSegmentCost, ← leibnizSum_mul]
  refine leibnizSum_mono fun a c e => ?_
  have h : 0 ≤ 33/16 * derivativeCost a := mul_nonneg (by norm_num) (derivativeCost_nonneg a)
  have ht := zero_le_one.trans hT
  have hu : L * N c ≤ T * (N' c * M) := mul_le_mul hLT (hN' c (by omega)) (hN c) ht
  have hv : N (c+1) ≤ T * (N' (c+1) * M) := by
    exact (hN' _ (by omega)).trans (le_mul_of_one_le_left ((hN _).trans (hN' _ (by omega))) hT)
  refine (mul_le_mul (pow_le_pow_left₀ hz hz₁ a)
    (mul_le_mul_of_nonneg_left (add_le_add hu hv) h)
    (mul_nonneg h (add_nonneg (mul_nonneg hL (hN c)) (hN _))) (by positivity)).trans_eq ?_
  ring

theorem localErrorCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hL : 0 ≤ L)
    (hT : 1 ≤ T) (hLT : L ≤ T) (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (n : ℕ)
    (hK' : ∀ k ≤ n+2, K k ≤ K' k * M) (hB' : ∀ k ≤ n+1, B k ≤ B' k) :
    localErrorCost z L K B n ≤ localErrorCost 1 1 K' B' n * (M*T) := by
  have hc (m k : ℕ) (ha : k+m ≤ n+2) (hb : k ≤ n+1) :
      cutoffCost z K B m k ≤ cutoffCost 1 K' B' m k * M :=
    cutoffCost_compare hz hz₁ hK hB m k (fun j hj => hK' j (hj.trans ha))
      (fun j hj => hB' j (hj.trans hb))
  have hc' (m k : ℕ) (ha : k+m ≤ n+2) (hb : k ≤ n+1) :
      cutoffCost z K B m k ≤ cutoffCost 1 K' B' m k * (M*T) := by
    rw [← mul_assoc]
    have h := hc m k ha hb
    exact h.trans (le_mul_of_one_le_right ((cutoffCost_nonneg hz hK hB m k).trans h) hT)
  have hl := logSegmentCost_compare hz hz₁ hL hT hLT (cutoffCost_nonneg hz hK hB 1) n
    (N' := cutoffCost 1 K' B' 1) (M := M) (fun k hk => hc 1 k (by omega) hk)
  have hr := rawSegmentCost_compare hz hz₁ (cutoffCost_nonneg hz hK hB 2) n
    (N' := cutoffCost 1 K' B' 2) (M := M*T) (fun k hk => hc' 2 k (by omega) (by omega))
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num : (0:ℝ) ≤ 18))
    (mul_le_mul_of_nonneg_left (hc' 1 n (by omega) (by omega)) (by norm_num : (0:ℝ) ≤ 9))).trans_eq ?_
  unfold localErrorCost divProductCost
  ring

/-- 散度逆实际使用的三个阶数取最大值。 -/
def localErrorMax (K B : ℕ → ℝ) : ℝ :=
  max (localErrorCost 1 1 K B 0) (max (localErrorCost 1 1 K B 1) (localErrorCost 1 1 K B 2))

theorem localErrorMax_nonneg (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) :
    0 ≤ localErrorMax K B :=
  (localErrorCost_nonneg zero_le_one zero_le_one hK hB 0).trans (le_max_left _ _)

theorem localErrorCost_le_max (K B : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2) :
    localErrorCost 1 1 K B n ≤ localErrorMax K B := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem localErrorCost_uniform (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k)
    (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hB' : ∀ k ≤ 3, B k ≤ B' k)
    {n : ℕ} (hn : n ≤ 2) :
    localErrorCost z L K B n ≤ localErrorMax K' B' * (M * max 1 L) := by
  exact (localErrorCost_compare hz hz₁ hL (le_max_left _ _) (le_max_right _ _) hK hB n
    (fun k hk => hK' k (by omega)) (fun k hk => hB' k (by omega))).trans
      (mul_le_mul_of_nonneg_right (localErrorCost_le_max K' B' hn) (by positivity))

end CriticalNS.Fourier
