module

public import Hexagon.PriorDrift
public import Hexagon.DampedPulseEndpoints
public import Hexagon.OldVelocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旧代历史只存实际速度增量及其分解。每步均从该有限和恢复当前单位中的场。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}

def increment (d g Q : ℝ) (N j : ℕ) (w : SavedWave) (Z : Velocity) :=
  restoreVelocity (B N j) (L d g N j) (Z + w.wave Q (B N j) (L d g N j))

structure History (w : Fin n → SavedWave) (Z : Fin n → Velocity) (Q d g : ℝ)
    (N : ℕ) (V : Velocity) : Prop where
  valid : Valid w Q d g N
  good : ∀ j : Fin n, GoodCorrection (1/L d g N j) (Z j)
  sum : V = ∑ j : Fin n, increment d g Q N j (w j) (Z j)

theorem empty (Q d g : ℝ) (N : ℕ) :
    History (n := 0) Fin.elim0 Fin.elim0 Q d g N 0 := by
  exact ⟨fun j => j.elim0,fun j => j.elim0,by simp⟩

theorem History.next (h : History w Z Q d g N V) {W : SavedWave} {Y V' : Velocity}
    (hw : W.Valid Q (B N n) (L d g N n)) (hy : GoodCorrection (1/L d g N n) Y)
    (hv : V' = V + increment d g Q N n W Y) :
    History (Fin.snoc w W) (Fin.snoc Z Y) Q d g N V' := by
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hw
    · simpa using h.valid i
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hy
    · simpa using h.good i
  · rw [hv,h.sum,Fin.sum_univ_castSucc]
    simp

theorem History.split (h : History w Z Q d g N V) (hd : 0 < d) (t : ℝ) :
    rescaledVelocity (B N n) (L d g N n) V t =
      drift w Z Q d g N t + smallField w Q d g N t := by
  have hu (j : Fin n) :
      rescaledVelocity (B N n) (L d g N n) (increment d g Q N j (w j) (Z j)) t =
        pullOld d g N n j (Z j) t + factor d g N n j •
          (w j).wave Q (B N j) (L d g N j) (ratio d g N n j*t) := by
    rw [increment,rescale_restore]
    exact smul_add _ _ _
  rw [h.sum,drift,add_assoc,← wave_split w Q hd g N t,corrections,← Finset.sum_add_distrib]
  simp only [rescaledVelocity,Finset.sum_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => hu j)

end Prior
namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}

def velocityCost (Q : ℝ) := 1 + SavedWave.peakCost Q

theorem velocityCost_pos (Q : ℝ) : 0 < velocityCost Q :=
  add_pos one_pos (SavedWave.peakCost_pos Q)

theorem correction_peak {Y : Velocity} (h : GoodCorrection (1/l) Y)
    (hb : 1 ≤ b) (hl : 0 < l) (t : ℝ) (x : Torus) :
    ‖restoreVelocity b l Y t x‖ ≤ U b l ∧ U b l ≤ b^2/l := by
  have hb₀ := zero_lt_one.trans_le hb
  have hu := U_pos hb₀ hl
  constructor
  · rw [restoreVelocity,pullVelocity,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hu]
    exact mul_le_of_le_one_right hu.le (h.top _ _)
  · rw [← U_peak hb₀ l,τ_rpow hb₀,Real.rpow_neg hb₀.le,inv_inv]
    exact le_mul_of_one_le_right hu.le (Real.one_le_rpow hb (by norm_num))

theorem increment_top {W : SavedWave} {Y : Velocity} (hd : 0 < d)
    (hw : W.Valid Q (B N n) (L d g N n)) (hy : GoodCorrection (1/L d g N n) Y)
    (t : ℝ) (x : Torus) :
    ‖increment d g Q N n W Y t x‖ ≤ velocityCost Q * peakLevel d g N n := by
  have hl := L_pos hd g N n
  have hc := correction_peak hy (B_ge_one N n) hl t x
  rw [increment,restore_add,Pi.add_apply,Pi.add_apply,velocityCost,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add (hc.1.trans hc.2)
    (hw.restored_top (B_pos _ _) hl t x))

theorem History.top_precise (h : History w Z Q d g N V) (hd : 0 < d) (hg : 0 ≤ g)
    (t : ℝ) (x : Torus) :
    ‖V t x‖ ≤ velocityCost Q * (peakLevel d g N n - peakLevel d g N 0) := by
  rw [h.sum,Finset.sum_apply,Finset.sum_apply,
    ← Finset.sum_range_sub (peakLevel d g N) n,
    ← Fin.sum_univ_eq_sum_range (fun i => peakLevel d g N (i+1) - peakLevel d g N i),
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum (fun i _ =>
    (increment_top hd (h.valid i) (h.good i) t x).trans
      (mul_le_mul_of_nonneg_left ?_ (velocityCost_pos Q).le))
  linarith [peakLevel_growth hd hg N i]

theorem History.top (h : History w Z Q d g N V) (hd : 0 < d) (hg : 0 ≤ g)
    (t : ℝ) (x : Torus) :
    ‖V t x‖ ≤ velocityCost Q * peakLevel d g N n :=
  (h.top_precise hd hg t x).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (peakLevel_pos hd _ _ _).le) (velocityCost_pos _).le)

end Prior

end Hexagon.Positive
