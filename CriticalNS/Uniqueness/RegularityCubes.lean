module

public import CriticalNS.Uniqueness.RegularityModes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 非负频率和从一个立方体到所有频率的精确几何尾界。
每步保存的余项为 C n^(−a)/(1−2^(−a))。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open CriticalNS.Fourier Filter MeasureTheory
open scoped Real Topology

variable {f : (Axis → ℤ) → ℝ} {n : ℕ} {a C : ℝ}

theorem cube_exhaust (hn : 1 ≤ n) (s : Finset (Axis → ℤ)) :
    ∃ j : ℕ, s ⊆ frequencyCube (2^j*n) := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ k ∈ s, ‖k‖ ≤ (j:ℝ) :=
    (eventually_all_finset s).mpr fun k _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨j,hj⟩ := h.exists
  exact ⟨j,fun k hk => mem_frequencyCube.mpr
    ((hj k hk).trans (Nat.cast_le.mpr (j.lt_two_pow_self.le.trans
      (le_mul_of_one_le_right (Nat.zero_le _) hn))))⟩

def tailCost (a C : ℝ) := C/(1-(2:ℝ)^(-a))

theorem tailCost_nonneg (ha : 0 < a) (hC : 0 ≤ C) : 0 ≤ tailCost a C :=
  div_nonneg hC (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr ha.le)))

theorem tailCost_step (ha : 0 < a) (C : ℝ) (n : ℕ) :
    tailCost a C * (n:ℝ)^(-a) =
      C * (n:ℝ)^(-a) + tailCost a C * ((2*n:ℕ):ℝ)^(-a) := by
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ)<2) (neg_neg_of_pos ha))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg n),tailCost]
  field_simp
  ring

theorem cube_geometric (hf : ∀ k, 0 ≤ f k) (ha : 0 < a) (hC : 0 ≤ C)
    (hs : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ frequencyCube (2*n) \ frequencyCube n, f k) ≤ C*(n:ℝ)^(-a))
    (hn : 1 ≤ n) :
    Summable f ∧ ∑' k, f k ≤ (∑ k ∈ frequencyCube n, f k) + tailCost a C * (n:ℝ)^(-a) := by
  let W (m : ℕ) := (∑ k ∈ frequencyCube m, f k) + tailCost a C * (m:ℝ)^(-a)
  have step (m : ℕ) (hm : 1 ≤ m) : W (2*m) ≤ W m := by
    have hm' := frequencyCube_mono (by omega : m ≤ 2*m)
    have h := hs m hm
    unfold W
    rw [← Finset.sum_sdiff hm',tailCost_step ha C m]
    linarith
  have bound (j : ℕ) : W (2^j*n) ≤ W n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (step _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by decide)) hn)).trans ih
  have hb (s : Finset (Axis → ℤ)) : ∑ k ∈ s, f k ≤ W n := by
    obtain ⟨j,hj⟩ := cube_exhaust hn s
    refine (Finset.sum_le_sum_of_subset_of_nonneg hj (fun k _ _ => hf k)).trans ?_
    exact (le_add_of_nonneg_right (mul_nonneg (tailCost_nonneg ha hC)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans (bound j)
  exact ⟨summable_of_sum_le hf hb,Real.tsum_le_of_sum_le hf hb⟩


def decay (p s : ℝ) := 2*(1-s-loss p)

def shellCost (p s M : ℝ) := highFactor s * (3 * ((5:ℝ)^loss p * M)^2)

theorem shellCost_nonneg (p s M : ℝ) : 0 ≤ shellCost p s M :=
  mul_nonneg (highFactor_pos _).le (mul_nonneg (by norm_num) (sq_nonneg _))

variable {p s M : ℝ} {u : Slice}

theorem shell_exact (hs : 0 ≤ s) (hs' : s ≤ 1) (hn : 1 ≤ n)
    (hu : Integrable u dx) (hp : 1 < p) (hp' : p ≤ 2) (h : gradientControl p M u) :
    (∑ k ∈ frequencyCube (2*n) \ frequencyCube n, mode s u k) ≤
       highFactor s * (n:ℝ)^(2*(s-1)) * (3 * ((4*(n:ℝ)+1)^loss p * M)^2) := by
  have ht := gradient_mass (2*n) hu hp hp' h
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (2:ℝ) 2,
    show (2:ℝ)*2 = 4 by norm_num] at ht
  refine (Finset.sum_le_sum fun k hk => mode_high hs hs' hn
    (Finset.mem_sdiff.mp hk).2 u).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ht)
    (mul_nonneg (highFactor_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun k _ _ => mul_nonneg (frequencySquare_nonneg k) (modeEnergy_nonneg _ _))

theorem shell_bound (hs : 0 ≤ s) (hs' : s ≤ 1) (hn : 1 ≤ n)
    (hu : Integrable u dx) (hp : 1 < p) (hp' : p ≤ 2) (h : gradientControl p M u) :
    (∑ k ∈ frequencyCube (2*n) \ frequencyCube n, mode s u k) ≤
      shellCost p s M * (n:ℝ)^(-decay p s) := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hy := zero_lt_one.trans_le hx
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans (h 0).choose_spec.2.2
  have hn₀ := highFactor_pos s
  refine (shell_exact hs hs' hn hu hp hp' h).trans ?_
  have ht := Real.rpow_le_rpow (by positivity)
    (show 4*(n:ℝ)+1 ≤ 5*(n:ℝ) by linarith) (loss_nonneg (zero_lt_one.trans hp) hp')
  rw [Real.mul_rpow (by norm_num) hy.le] at ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht hM) 2)
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity)).trans_eq ?_
  rw [shellCost, show -decay p s = 2*(s-1) + (loss p+loss p) by unfold decay;ring,
    Real.rpow_add hy,Real.rpow_add hy]
  ring

theorem mode_bound (hs : 0 ≤ s) (ha : 0 < decay p s) (hn : 1 ≤ n)
    (hu : Integrable u dx) (hp : 1 < p) (hp' : p ≤ 2) (h : gradientControl p M u) :
    Summable (mode s u) ∧ ∑' k, mode s u k ≤
      (∑ k ∈ frequencyCube n, mode s u k) +
      tailCost (decay p s) (shellCost p s M) * (n:ℝ)^(-decay p s) := by
  have hs' : s ≤ 1 := by
    unfold decay at ha
    linarith [loss_nonneg (zero_lt_one.trans hp) hp']
  exact cube_geometric (mode_nonneg s u) ha (shellCost_nonneg p s M)
    (fun _ hn' => shell_bound hs hs' hn' hu hp hp' h) hn

theorem hasSum_L2 (hu : MemLp u 2 dx) :
    HasSum (modeEnergy u) ((eLpNorm u 2 dx).toReal^2) := by
  have h₂ : MemLp u (ENNReal.ofReal 2) dx := by simpa using hu
  have hh := lp_rpow_eq_integral (by norm_num : (0:ℝ)<2) h₂
  simp only [ENNReal.ofReal_ofNat,Real.rpow_ofNat] at hh
  rw [hh]
  exact hasSum_modeEnergy hu

theorem mode_low_sum (hs : 0 ≤ s) (hu : MemLp u 2 dx) (n : ℕ) :
    (∑ k ∈ frequencyCube n, mode s u k) ≤
      (1+(2*π)^2 * (3*(n:ℝ)^2))^s * (eLpNorm u 2 dx).toReal^2 := by
  refine (Finset.sum_le_sum fun k hk => mode_low hs hk u).trans ?_
  rw [← Finset.mul_sum]
  have ht := hasSum_L2 hu
  exact mul_le_mul_of_nonneg_left ((ht.summable.sum_le_tsum _
    (fun k _ => modeEnergy_nonneg _ _)).trans_eq ht.tsum_eq) (by positivity)

theorem L2_tail (ha : 0 < decay p 0) (hn : 1 ≤ n)
    (hu : MemLp u 2 dx) (hp : 1 < p) (hp' : p ≤ 2) (h : gradientControl p M u) :
    (eLpNorm u 2 dx).toReal^2 ≤ squareMass n u +
      tailCost (decay p 0) (shellCost p 0 M) * (n:ℝ)^(-decay p 0) := by
  have ht := (mode_bound le_rfl ha hn (hu.integrable (by norm_num)) hp hp' h).2
  rw [mode_zero, (hasSum_L2 hu).tsum_eq] at ht
  exact ht

end CriticalNS.Regularity
