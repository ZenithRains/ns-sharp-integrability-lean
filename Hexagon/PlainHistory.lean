module

public import Hexagon.PlainSavedWave
public import Hexagon.PriorHistory
public import Hexagon.PriorAnchor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 命题 2.1 的旧历史。只保存每个修正的空间光滑和联合一阶界。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical

variable {n N : ℕ} {c C d b l t : ℝ} {w : Fin n → SavedWave}
    {Z : Fin n → Velocity} {V : Velocity}

structure GoodCorrection (D : ℝ) (Y : Velocity) : Prop where
  smooth : ∀ t, SmoothSlice (Y t)
  bound : ∀ t x y, ‖Y t x‖ + ‖spatialGradient D (Y t) y‖ ≤ 1

def increment (d : ℝ) (N j : ℕ) (v : SavedWave) (Y : Velocity) :=
  restoreVelocity (B N j) (L d γ₁ N j) (Y + v.wave (B N j) (L d γ₁ N j))

def Valid (w : Fin n → SavedWave) (d c C : ℝ) (N : ℕ) :=
  ∀ j : Fin n, (w j).Valid c C (B N j) (L d γ₁ N j)

structure History (w : Fin n → SavedWave) (Z : Fin n → Velocity) (d c C : ℝ)
    (N : ℕ) (V : Velocity) : Prop where
  valid : Valid w d c C N
  good : ∀ j : Fin n, GoodCorrection (1/L d γ₁ N j) (Z j)
  sum : V = ∑ j : Fin n, increment d N j (w j) (Z j)

theorem empty (d c C : ℝ) (N : ℕ) :
    History (n := 0) Fin.elim0 Fin.elim0 d c C N 0 :=
  ⟨fun j => j.elim0,fun j => j.elim0,by simp⟩

theorem History.next (h : History w Z d c C N V) {W : SavedWave} {Y V' : Velocity}
    (hw : W.Valid c C (B N n) (L d γ₁ N n)) (hy : GoodCorrection (1/L d γ₁ N n) Y)
    (hv : V' = V + increment d N n W Y) :
    History (Fin.snoc w W) (Fin.snoc Z Y) d c C N V' := by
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

def Short (d C : ℝ) (N : ℕ) := ∀ j : ℕ, L d γ₁ N j * C ≤ 1/100

theorem eventual_short (hd : 0 < d) (hC : 0 < C) :
    ∀ᶠ N in atTop, Short d C N := by
  filter_upwards [eventual_length Pace.cubic hd γ₁_pos.le hC (by norm_num : (0:ℝ)<1/100)] with N h
  exact fun j => (h j).le

def waveCost (C : ℝ) := 96 * (valueTailCost greenCost * C)

def peakCost (C : ℝ) := 1 + waveCost C

theorem peakCost_pos (hC : 0 < C) : 0 < peakCost C := by
  have h := value_cost_pos
  unfold peakCost waveCost
  positivity

theorem SavedWave.Valid.top {W : SavedWave} (h : W.Valid c C b l)
    (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 < c) (hC : 0 < C) (hs : l*C ≤ 1/100)
    (t : ℝ) (x : Torus) :
    ‖W.wave b l t x‖ ≤ waveCost C * b^(3/2:ℝ) := by
  have hb' := zero_lt_one.trans_le hb
  have hv := value_cost_pos
  rw [SavedWave.wave,Finset.sum_apply]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _i ∈ W.live b t,
    valueTailCost greenCost * C * b^(3/2:ℝ)) (Finset.sum_le_sum fun i _ => ?_) ?_)
  · have he := (wave_top hl (h.radius_pos hb' hc i) (h.small hb hl hs i)
      (h.kernel i) (h.direction i) (W.path i t) (W.amp i t) x).1
    rw [abs_of_nonneg (h.nonneg i t)] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (h.height i t) hv.le)
  rw [Finset.sum_const,nsmul_eq_mul,waveCost,mul_assoc (96:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast W.live_card b t) (by positivity)

theorem increment_top {W : SavedWave} {Y : Velocity} (hd : 0 < d)
    (hc : 0 < c) (hC : 0 < C) (hs : Short d C N)
    (hw : W.Valid c C (B N n) (L d γ₁ N n)) (hy : GoodCorrection (1/L d γ₁ N n) Y)
    (t : ℝ) (x : Torus) :
    ‖increment d N n W Y t x‖ ≤ peakCost C * peakLevel d γ₁ N n := by
  have hb := B_ge_one N n
  have hb' := B_pos N n
  have hl := L_pos hd γ₁ N n
  rw [increment,restoreVelocity,pullVelocity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg
    (U_pos hb' hl).le,Pi.add_apply,Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (U_pos hb' hl).le).trans ?_
  rw [peakLevel,← U_peak hb' _,τ_rpow hb',Real.rpow_neg hb'.le,inv_inv,mul_left_comm,
    peakCost,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (U_pos hb' hl).le
  exact add_le_add ((le_add_of_nonneg_right (norm_nonneg _)).trans
    ((hy.bound _ x x).trans (Real.one_le_rpow hb (by norm_num))))
    (hw.top hb hl hc hC (hs n) _ x)

theorem History.top_precise (h : History w Z d c C N V) (hd : 0 < d)
    (hc : 0 < c) (hC : 0 < C) (hs : Short d C N) (t : ℝ) (x : Torus) :
    ‖V t x‖ ≤ peakCost C * (peakLevel d γ₁ N n - peakLevel d γ₁ N 0) := by
  rw [h.sum,Finset.sum_apply,Finset.sum_apply,
    ← Finset.sum_range_sub (peakLevel d γ₁ N) n,
    ← Fin.sum_univ_eq_sum_range (fun i => peakLevel d γ₁ N (i+1) - peakLevel d γ₁ N i),
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum (fun i _ =>
    (increment_top hd hc hC hs (h.valid i) (h.good i) t x).trans
      (mul_le_mul_of_nonneg_left ?_ (peakCost_pos hC).le))
  linarith [peakLevel_growth hd γ₁_pos.le N i]

theorem History.top (h : History w Z d c C N V) (hd : 0 < d)
    (hc : 0 < c) (hC : 0 < C) (hs : Short d C N) (t : ℝ) (x : Torus) :
    ‖V t x‖ ≤ peakCost C * peakLevel d γ₁ N n :=
  (h.top_precise hd hc hC hs t x).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (peakLevel_pos hd _ _ _).le) (peakCost_pos hC).le)

end Hexagon.Positive.Plain
