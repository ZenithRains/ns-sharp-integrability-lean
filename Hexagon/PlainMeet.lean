module

public import Hexagon.PlainDrift
public import Hexagon.PlainAvoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 旧窗可有不同时间原点。只延拓各自窗内路径，窗外无需全局速度假设。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical

variable {n N : ℕ} {c C d b l t : ℝ} {w : Fin n → SavedWave}
    {Z : Fin n → Velocity} {V : Velocity}

variable {J : Finset ℤ} {i : GridIndex J} {p : Rep w}

def gap (d : ℝ) (N n j : ℕ) :=
  oldSpacing (B N j) (B N n) (L d γ₁ N j) (L d γ₁ N n)

theorem gap_ge (hd : 0 < d) (N : ℕ) (j : Fin n) :
    τ (B N n) ≤ gap d N n j :=
  (oldSpacing_exact (B_pos N j) (B_monotone N j.isLt.le)
    (L_pos hd γ₁ N n) (L_antitone hd γ₁_pos.le N j.isLt.le)).2

theorem old_tick (hd : 0 < d) (hp : p ∈ active w d N t) :
    |t - (w p.1).origin / Prior.ratio Pace.cubic d γ₁ N n p.1 -
      gap d N n p.1 * ((w p.1).cell p.2:ℝ)| ≤ 2*gap d N n p.1/3 := by
  let z := Prior.ratio Pace.cubic d γ₁ N n p.1
  have hz : 0 < z := clockRatio_pos (B_pos N p.1) (B_pos N n)
    (L_pos hd γ₁ N p.1) (L_pos hd γ₁ N n)
  rw [mem_active,SavedWave.window_iff,mem_tickWindow,scaledTime] at hp
  change |t - (w p.1).origin / z - τ (B N p.1)/z * ((w p.1).cell p.2:ℝ)| ≤
    2*(τ (B N p.1)/z)/3
  rw [← mul_le_mul_iff_right₀ hz, ← abs_of_pos hz, ← abs_mul, abs_of_pos hz,
    mul_sub, mul_sub, mul_div_cancel₀ _ hz.ne', ← mul_assoc z (τ (B N p.1)/z),
    mul_div_cancel₀ _ hz.ne', ← mul_div_assoc, mul_left_comm z 2, mul_div_cancel₀ _ hz.ne']
  exact hp

def meetings (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (i : GridIndex J) : Finset (Rep w) :=
  Finset.univ.sigma fun j : Fin n => (w j).around (gap d N n j)
    (τ (B N n)*i.1.val - (w j).origin / Prior.ratio Pace.cubic d γ₁ N n j)

theorem meetings_card (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (i : GridIndex J) :
    (meetings w d N i).card ≤ 192*n := by
  rw [meetings,Finset.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ => 192) (fun j _ => (w j).around_card _ _)).trans ?_
  simp [mul_comm]

theorem mem_meetings (hd : 0 < d) (hi : t ∈ gridWindow (B N n) i)
    (hp : p ∈ active w d N t) : p ∈ meetings w d N i := by
  have hs := gap_ge hd N p.1
  rw [meetings,Finset.mem_sigma]
  refine ⟨Finset.mem_univ _,SavedWave.around_mem ((τ_pos (B_pos N n)).trans_le hs) ?_⟩
  rw [gridWindow_tick,mem_tickWindow,abs_le] at hi
  have ht := abs_le.mp (old_tick hd hp)
  rw [abs_le]
  constructor <;> linarith

def frozen (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (p : Rep w) (t : ℝ) :=
  (w p.1).path p.2 (clip ((w p.1).start (B N p.1) p.2) ((w p.1).stop (B N p.1) p.2)
    (scaledTime d N n p.1 t))

theorem frozen_center (hp : p ∈ active w d N t) :
    frozen w d N p t = center w d N p t := by
  rw [mem_active,SavedWave.window_eq] at hp
  rw [frozen,clip_self hp,center]

theorem Valid.moving (h : Valid w d c C N) (hd : 0 < d) (hC : 0 < C) (p : Rep w) :
    TorusLipschitzOn (L d γ₁ N n) (C/τ (B N n)) univ (frozen w d N p) := by
  have hb₀ := B_pos N p.1
  have hB := B_monotone N p.1.isLt.le
  have hb := B_pos N n
  have hl := L_pos hd γ₁ N n
  have hL := L_antitone hd γ₁_pos.le N p.1.isLt.le
  have hl₀ := hl.trans_le hL
  have hc := clockRatio_pos hb₀ hb hl₀ hl
  have hs := (h p.1).speed p.2
  rw [SavedWave.window_eq] at hs
  have hk := clip_torus ((w p.1).window_order hb₀ p.2) hs hl₀
    (div_pos hC (τ_pos hb₀)).le
  intro s _ t _
  refine (hk (scaledTime d N n p.1 s) trivial (scaledTime d N n p.1 t) trivial).trans ?_
  simp only [scaledTime,← mul_sub]
  change _ * |clockRatio (B N p.1) (B N n) (L d γ₁ N p.1) (L d γ₁ N n) * (s-t)| ≤ _
  rw [abs_mul,abs_of_pos hc,← mul_assoc,old_speed_exact hb₀ hB hl hL]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hl.le) (abs_nonneg _)
  have hσ := (earlier_window hb₀ hB hl hL).2.2.2
  rw [← hσ.1]
  exact (mul_le_mul_of_nonneg_left hσ.2 hC.le).trans_eq (by ring)

end Hexagon.Positive.Plain
