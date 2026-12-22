module

public import CriticalNS.Correction.LerayBandCost
import CriticalNS.Vortex.PositionBands
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对两个 Leray 端点共用的分频代价求和。
前两带为空，任意分界 N 后的几何和按第一个实际波长计。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Damped Filter

variable {D r U W : ℝ}

def lerayEntry (D U W : ℝ) (i : ℕ) :=
  if i < 2 then 0 else lerayBandPrice (wavelength D i) U W

def lerayPrice (D U W : ℝ) := ∑' i, lerayEntry D U W i

def lerayTail (D U W : ℝ) (N i : ℕ) :=
  ((N - max i 2 : ℕ) : ℝ) * (lerayBandCost * U) +
    2 * wavelength D (max N (max i 2)) * (curlBandCost * W)

theorem lerayEntry_nonneg (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) (i : ℕ) :
    0 ≤ lerayEntry D U W i := by
  unfold lerayEntry
  split
  · exact le_rfl
  exact lerayBandPrice_nonneg (wavelength_pos hD i).le hU hW

theorem lerayPrice_nonneg (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    0 ≤ lerayPrice D U W := tsum_nonneg (lerayEntry_nonneg hD hU hW)

theorem lerayTail_nonneg (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) (N i : ℕ) :
    0 ≤ lerayTail D U W N i := by
  have hc := lerayBandCost_nonneg
  have hb := curlBandCost_nonneg
  have hh := wavelength_pos hD (max N (max i 2))
  unfold lerayTail
  positivity

theorem lerayEntry_le_sub (D U W : ℝ) (N i : ℕ) :
    lerayEntry D U W i ≤ lerayTail D U W N i - lerayTail D U W N (i+1) := by
  unfold lerayEntry lerayTail
  by_cases hi : i < 2
  · rw [ite_eq_left hi,max_eq_right hi.le,max_eq_right (show i+1 ≤ 2 from hi),sub_self]
  rw [ite_eq_right hi,max_eq_left (le_of_not_gt hi),max_eq_left (by omega : 2 ≤ i+1)]
  by_cases h : i < N
  · rw [max_eq_left h.le,max_eq_left h,show N-i = N-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    exact (min_le_left _ _).trans_eq (by ring)
  · rw [max_eq_right (le_of_not_gt h),max_eq_right (by omega : N ≤ i+1),
      Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.sub_eq_zero_of_le (by omega : N ≤ i+1),
      wavelength_succ]
    exact (min_le_right _ _).trans_eq (by ring)

theorem lerayEntry_sum_le (D U W : ℝ) (N k : ℕ) :
    (∑ i ∈ Finset.range k, lerayEntry D U W i) ≤ lerayTail D U W N 0 - lerayTail D U W N k :=
  (Finset.sum_le_sum fun i _ => lerayEntry_le_sub D U W N i).trans_eq
    (Finset.sum_range_sub' (lerayTail D U W N) k)

theorem summable_lerayEntry (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    Summable (lerayEntry D U W) :=
  summable_of_sum_range_le (c := lerayTail D U W 0 0) (lerayEntry_nonneg hD hU hW)
    fun k => (lerayEntry_sum_le D U W 0 k).trans (sub_le_self _ (lerayTail_nonneg hD hU hW _ _))

theorem lerayPrice_le_split (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) (N : ℕ) :
    lerayPrice D U W ≤ ((N-2 : ℕ) : ℝ) * (lerayBandCost * U) +
      2 * wavelength D (max N 2) * (curlBandCost * W) := by
  apply le_of_tendsto ((summable_lerayEntry hD hU hW).hasSum.tendsto_sum_nat)
  exact Eventually.of_forall fun k =>
    (lerayEntry_sum_le D U W N k).trans (sub_le_self _ (lerayTail_nonneg hD hU hW _ _))

theorem wavelength_retained_card_lt (hD : 0 < D) (hr : 0 < r) :
    wavelength D (retained D r).card < r := by
  by_contra! h
  have hs : Finset.range ((retained D r).card+1) ⊆ retained D r := fun i hi =>
    (mem_retained hr).mpr (h.trans ((wavelength_strictAnti hD).antitone
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
  have hh := Finset.card_le_card hs
  rw [Finset.card_range] at hh
  omega

def lerayLog (D r U W : ℝ) := (1 + Real.log (D/r) / Real.log 2) * (lerayBandCost * U) +
  2 * r * (curlBandCost * W)

theorem lerayPrice_le_log (hr : 0 < r) (hrD : r ≤ D) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    lerayPrice D U W ≤ lerayLog D r U W := by
  have hD := hr.trans_le hrD
  refine (lerayPrice_le_split hD hU hW (retained D r).card).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans
      (retained_card_log hr hrD)) (mul_nonneg lerayBandCost_nonneg hU)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (((wavelength_strictAnti hD).antitone (le_max_left _ _)).trans
        (wavelength_retained_card_lt hD hr).le) (by norm_num)) (mul_nonneg curlBandCost_nonneg hW)

theorem lerayEntry_mono (hD : 0 < D) {U' W' : ℝ} (hU : U ≤ U') (hW : W ≤ W') (i : ℕ) :
    lerayEntry D U W i ≤ lerayEntry D U' W' i := by
  unfold lerayEntry
  split
  · exact le_rfl
  exact min_le_min (mul_le_mul_of_nonneg_left hU lerayBandCost_nonneg)
    (mul_le_mul_of_nonneg_left hW (mul_nonneg curlBandCost_nonneg (wavelength_pos hD i).le))

theorem lerayPrice_mono (hD : 0 < D) {U' W' : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hu : U ≤ U') (hw : W ≤ W') : lerayPrice D U W ≤ lerayPrice D U' W' :=
  (summable_lerayEntry hD hU hW).tsum_le_tsum (lerayEntry_mono hD hu hw)
    (summable_lerayEntry hD (hU.trans hu) (hW.trans hw))

theorem lerayPrice_le_curl (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    lerayPrice D U W ≤ D/2 * (curlBandCost * W) := by
  refine (lerayPrice_le_split hD hU hW 2).trans_eq ?_
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul,zero_add,max_self,wavelength]
  ring
end CriticalNS.Fourier
