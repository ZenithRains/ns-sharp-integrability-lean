module

public import CriticalNS.Correction.WindowRate
public import CriticalNS.Transport.EnergyStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 单格主类型决定本格补偿轨道。在窗外无需延续相邻格的主权重，
在窗内由不相交性恢复整组脉冲的实际能量。e、d 的自变量以格宽为单位。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Energy
open scoped NNReal
variable {e d : ℝ → ℝ} {η W K Lₑ L₀ C τ : ℝ} {L T : ℝ≥0} {M : ℕ} {j : ℤ}

def localFill (η : ℝ) (e d : ℝ → ℝ) (j : ℤ) (W s : ℝ) :=
  fill η (e s) (d s) (W * primaryWindow (s-j)^2)

def localAmp (M : ℕ) (C τ η : ℝ) (e d : ℝ → ℝ) (j : ℤ) (W t : ℝ) :=
  compAmp M C τ (localFill η e d j W (t/τ)) window (t/τ) j

def fillCost (K Lₑ L₀ η W L : ℝ) :=
  9 * ((3*K+1)*Lₑ/(2*√η) + L₀) + W*L

theorem localFill_le (hη : 0 < η) (hw : 0 ≤ W) (e : ℝ → ℝ) (j : ℤ) {s : ℝ}
    (hd : d s ≤ 10) : |localFill η e d j W s| ≤ √10 := by
  rw [localFill,abs_of_nonneg (by unfold fill; positivity)]
  exact (fill_le (mul_nonneg hw (sq_nonneg _)) η _ _).trans (target_le hη hd _)

theorem localFill_lip (hη : 0 < η) (hs : η ≤ 1/16)
    (hk : 0 ≤ K) (hK : ∀ s t, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hL : LipschitzWith L (fun s => primaryWindow s ^ 2))
    (hw : W ∈ Icc (0:ℝ) (1/16))
    (hg : ∀ s, min (e s) 1 ≤ d s ∧ d s ≤ 10 ∧ (e s ≤ 1 → d s = e s))
    (he : ∀ s t, |e s - e t| ≤ Lₑ * |s-t|) (he' : Lₑ ≤ 1/4)
    (hd : ∀ s t, |d s - d t| ≤ L₀ * |s-t|)
    (hj : W ≠ 0 → ∃ u : ℝ, |u-j| ≤ 1/2 ∧ 2 < e u) (s t : ℝ) :
    |localFill η e d j W s - localFill η e d j W t| ≤ fillCost K Lₑ L₀ η W L * |s-t| := by
  have hp (u : ℝ) : 0 ≤ W * primaryWindow (u-j)^2 ∧ W * primaryWindow (u-j)^2 ≤ 1/16 ∧
      (W * primaryWindow (u-j)^2 = 0 ∨ 1 ≤ e u) := by
    have h := primary_conditions (J := {j}) (w := fun _ => W) (fun _ _ => hw)
      (fun s t => (he s t).trans (mul_le_mul_of_nonneg_right he' (abs_nonneg _)))
      (fun i hi => by simpa only [Finset.mem_singleton.mp hi] using hj) u
    simpa [primary] using h
  suffices hp' : ∀ u v : ℝ, |W*primaryWindow (u-j)^2 - W*primaryWindow (v-j)^2| ≤
      W*L * |u-v| from
    fill_rate (I := univ) hη hs hk hK (fun u _ => hg u) (fun u _ => hp u)
      (fun u _ v _ => he u v) (fun u _ v _ => hd u v) (fun u _ v _ => hp' u v)
      s trivial t trivial
  intro u v
  have h := hL.dist_le_mul (u-j) (v-j)
  rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right] at h
  rw [← mul_sub,abs_mul,abs_of_nonneg hw.1,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hw.1

theorem localAmp_eq_global {J : Finset ℤ} (hj : j ∈ J) (w : ℤ → ℝ)
    (M : ℕ) (C τ η : ℝ) (e d : ℝ → ℝ) (s : ℝ) :
    localAmp M C τ η e d j (w j) s =
      compAmp M C τ (fillValue η e d J w (s/τ)) window (s/τ) j := by
  rcases le_total |s/τ-j| (2/3) with h|h
  · rw [localAmp,localFill,fillValue,primary_local hj h]
  · simp only [localAmp,compAmp,window_off h,mul_zero,zero_mul]


def ampCost (M : ℕ) (C T H : ℝ) := coefficient M C * (T*√10 + H)

theorem localAmp_bound (hm : 0 < M) (hC : 0 < C) (ht : 0 < τ) (hη : 0 < η)
    (hw : 0 ≤ W) (e : ℝ → ℝ) (j : ℤ) (hd : ∀ s, d s ≤ 10) (t : ℝ) :
    0 ≤ localAmp M C τ η e d j W t ∧
    |localAmp M C τ η e d j W t| ≤ coefficient M C * √10 / τ := by
  have h := compAmp_nonneg hm hC ht
    (show 0 ≤ localFill η e d j W (t/τ) from Real.sqrt_nonneg _) window_nonneg (t/τ) j
  refine ⟨h,?_⟩
  rw [localAmp,abs_of_nonneg h,compAmp]
  have hp := coefficient_pos hm hC
  have hu := (le_abs_self _).trans (localFill_le hη hw e j (hd (t/τ)))
  convert mul_le_mul (mul_le_of_le_one_right (div_pos hp ht).le (window_le_one (t/τ-j)))
    hu (Real.sqrt_nonneg _) (div_pos hp ht).le using 1
  ring

theorem localAmp_off {t : ℝ} (h : 2/3 ≤ |t/τ-j|) :
    localAmp M C τ η e d j W t = 0 := by
  simp [localAmp,compAmp,window_off h]

theorem localAmp_off_energy {t : ℝ} (hw : 0 ≤ W) (hη : 0 < η) (h : e (t/τ) ≤ 6*η) :
    localAmp M C τ η e d j W t = 0 := by
  simp [localAmp,compAmp,localFill,fill_zero (mul_nonneg hw (sq_nonneg _)) hη h]

theorem localAmp_ends (ht : 0 < τ) (j : ℤ) :
    localAmp M C τ η e d j W (τ*j - 2*τ/3) = 0 ∧
    localAmp M C τ η e d j W (τ*j + 2*τ/3) = 0 := by
  constructor
  · apply localAmp_off
    rw [sub_div,mul_div_cancel_left₀ _ ht.ne',div_right_comm,mul_div_cancel_right₀ _ ht.ne']
    exact le_trans (by linarith) (neg_le_abs _)
  · apply localAmp_off
    rw [add_div,mul_div_cancel_left₀ _ ht.ne',div_right_comm,mul_div_cancel_right₀ _ ht.ne']
    exact le_trans (by linarith) (le_abs_self _)

theorem localAmp_lip {H : ℝ} (hm : 0 < M) (hC : 0 < C) (ht : 0 < τ) (hη : 0 < η)
    (hw : 0 ≤ W) (hT : LipschitzWith T window) (hd : ∀ s, d s ≤ 10)
    (hh : 0 ≤ H) (hfill : ∀ s t, |localFill η e d j W s - localFill η e d j W t| ≤ H * |s-t|) :
    LipschitzWith (ampCost M C T H / τ^2).toNNReal (localAmp M C τ η e d j W) := by
  have hp := coefficient_pos hm hC
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by unfold ampCost; positivity)]
  refine window_lip (ψ := window) (u := fun t => localFill η e d j W (t/τ))
    (S := univ) (j := j) ht T.coe_nonneg hh (Real.sqrt_nonneg 10) hp.le
    (fun u => by rw [abs_of_nonneg (window_nonneg u)];exact window_le_one u)
    (fun u v => by simpa only [Real.dist_eq] using hT.dist_le_mul u v)
    (fun _ hu => (hu trivial).elim) (fun t _ => localFill_le hη hw e j (hd (t/τ))) ?_ s t
  intro u _ v _
  refine (hfill (u/τ) (v/τ)).trans_eq ?_
  rw [← sub_div,abs_div,abs_of_pos ht]
  ring


end CriticalNS.Pulse
