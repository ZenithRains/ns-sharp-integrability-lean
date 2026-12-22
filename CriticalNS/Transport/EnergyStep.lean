module

public import CriticalNS.Scales.Units
public import CriticalNS.Transport.PrimaryEnergy
public import CriticalNS.Foundation.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 将格点能量、归一化缺口和原环面的逐时能量归纳衔接。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Pulse Energy

variable {E : ℝ → ℝ} {g d t b a r v v' η' : ℝ} {N n : ℕ}

theorem le_supEnergy (hE : LipEnergy E) (t : ℝ) : E t ≤ supEnergy E := by
  obtain ⟨_,hl⟩ := hE.lipschitz
  obtain ⟨C,hC⟩ := hE.compact_support.exists_bound_of_continuous hl.continuous
  have hb : BddAbove (range (fun s => |E s|)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (Real.norm_eq_abs _).symm.le.trans (hC s)
  exact (le_abs_self _).trans (le_ciSup hb t)

theorem start_pos (hE : LipEnergy E) : 0 < 1 + supEnergy E := by
  linarith [le_supEnergy hE 0, hE.nonneg 0]

theorem support_bound (hE : LipEnergy E) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t, E t ≠ 0 → |t| ≤ T-1 := by
  obtain ⟨R,hR⟩ := hE.compact_support.isBounded.subset_closedBall 0
  refine ⟨1 + max R 0, by linarith [le_max_right R (0:ℝ)], ?_⟩
  intro t ht
  have hs : t ∈ tsupport E := subset_closure (show t ∈ Function.support E from ht)
  have hb := hR hs
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
  linarith [le_max_left R (0:ℝ)]

theorem active_grid {T : ℝ} (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hb : 0 < b) (ha : 0 < a) {s : ℝ} (he : 0 < energyAt E b a s) :
    adjacent s ⊆ grid (T / spacing b a) := by
  have ht := spacing_pos hb ha
  have hv : E (spacing b a * s) ≠ 0 := by
    intro h
    simp [energyAt, h] at he
  have hl := hT _ hv
  rw [abs_mul, abs_of_pos ht] at hl
  exact adjacent_grid ((le_div_iff₀ ht).mpr (by linarith))

/-- v 只记录实际速度的能量。低能区速度逐点为零需在构造中另证。 -/
def gap (r a v : ℝ) : Prop :=
  (r ≤ 2*a → v = 0) ∧ min r a ≤ r-v ∧ r-v ≤ 10*a

theorem initial_gap (hE : LipEnergy E) (t : ℝ) : gap (E t) (1 + supEnergy E) 0 := by
  exact ⟨fun _ => rfl, by simp,
    by linarith [le_supEnergy hE t, hE.nonneg t]⟩

theorem gap_scaled (ha : 0 < a) (h : gap r a v) :
    min (r/a) 1 ≤ (r-v)/a ∧ (r-v)/a ≤ 10 ∧ (r/a ≤ 2 → (r-v)/a = r/a) := by
  have hmin : min (r/a) 1 = min r a / a := by
    rw [← min_div_div_right ha.le, div_self ha.ne']
  rw [hmin]
  refine ⟨div_le_div_of_nonneg_right h.2.1 ha.le, (div_le_iff₀ ha).mpr h.2.2, ?_⟩
  intro he
  rw [h.1 ((div_le_iff₀ ha).mp he), sub_zero]

theorem gap_next (ha : 0 < a) (hη : 0 < η') (hs : η' ≤ 1/16)
    (h : gap r a v) (hz : r ≤ 2*(a*η') → v' = 0)
    (herr : 2*(a*η') < r → |(v'-v)/a - target η' (r/a) ((r-v)/a)^2| ≤ η'/10) :
    gap r (a * η') v' := by
  obtain ⟨hl, _, ho⟩ := gap_scaled ha h
  have hz' (he : r/a ≤ 2*η') : v'/a = 0 := by
    rw [hz (by linarith [(div_le_iff₀ ha).mp he]), zero_div]
  have h' := next_gap hη hs hl ho hz' (fun he => by
    rw [show v'/a - (r/a - (r-v)/a) = (v'-v)/a by ring]
    exact herr (by linarith [(lt_div_iff₀ ha).mp he]))
  rw [← sub_div, show min (r/a) η' = min r (a*η') / a by
    rw [← min_div_div_right ha.le, mul_div_cancel_left₀ _ ha.ne']] at h'
  refine ⟨hz, (div_le_div_iff_of_pos_right ha).mp h'.1, ?_⟩
  linarith [(div_le_iff₀ ha).mp h'.2]

theorem scaled_gap_all (hE : LipEnergy E) (hstart : d = 1 + supEnergy E)
    (hs : ∀ n, η (B N n) g ≤ 1/16) {A : ℕ → ℝ → ℝ}
    (h₀ : ∀ t, A 0 t = 0)
    (hz : ∀ n t, E t ≤ 2*δ d g N (n+1) → A (n+1) t = 0)
    (herr : ∀ n t, 2*δ d g N (n+1) < E t →
      |(A (n+1) t-A n t)/δ d g N n -
        target (η (B N n) g) (E t/δ d g N n) ((E t-A n t)/δ d g N n)^2| ≤
        η (B N n) g/10) (n : ℕ) (t : ℝ) : gap (E t) (δ d g N n) (A n t) := by
  have hd := hstart.symm ▸ start_pos hE
  induction n with
  | zero => rw [δ_zero, hstart, h₀]; exact initial_gap hE t
  | succ n ih =>
    rw [δ_succ]
    apply gap_next (δ_pos hd g N n) (η_pos (B_pos N n) g) (hs n) ih
    · simpa only [δ_succ, η] using hz n t
    · simpa only [δ_succ, η] using herr n t

theorem gap_to_closure (hE : LipEnergy E) (hd : 0 < d) {u : Velocity}
    (h : gap (E t) (δ d g N n) (energy u t)) :
    0 ≤ E t - energy u t ∧ E t - energy u t ≤ 10 * (B N n * L d g N n) := by
  rw [B_mul_L]
  exact ⟨(le_min (hE.nonneg t) (δ_pos hd g N n).le).trans h.2.1, h.2.2⟩


/-- 任意 s，包含保留时间区间之外的情形。主项和补偿项用同一组时间格。
    d₀ 是该时刻旧速度的实际能量，w 为每格主脉冲的能量系数。 -/
theorem cell_balance {T C d₀ s e₀ : ℝ} {M : ℕ} {w : ℤ → ℝ}
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hb : 0 < b) (ha : 0 < a)
    (hm : 0 < M) (hC : 0 < C) (hs : η b g ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : gap (E (spacing b a * s)) a d₀)
    (he₀ : e₀ = (E (spacing b a * s)-d₀)/a)
    (hw : ∀ j ∈ grid (T / spacing b a), w j ∈ Icc (0:ℝ) (1/16))
    (hj : ∀ j ∈ grid (T / spacing b a), w j ≠ 0 →
      ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < energyAt E b a t) :
    let J := grid (T / spacing b a)
    let p := primary J w s
    let u := fill (η b g) (energyAt E b a s) e₀ p
    p + ∑ j ∈ J, nominal M C b⁻¹ (compAmp M C (τ b) u window s j) =
      target (η b g) (energyAt E b a s) e₀ ^ 2 := by
  obtain ⟨hp,hp',hs'⟩ := primary_conditions hw he hj s
  have hl : min (energyAt E b a s) 1 ≤ e₀ := he₀.symm ▸ (gap_scaled ha hg).1
  exact total_nominal hm hC (τ_pos hb) (τ_sq hb)
    (fun _ ht => window_off (by linarith)) (fun _ => window_pair)
    (η_pos hb g) hs hl hp hp' hs' (fun hh => active_grid hT hb ha
      (lt_trans (mul_pos (by norm_num) (η_pos hb g)) hh))

theorem active_compensation {T C p s e₀ : ℝ} {M : ℕ}
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hb : 0 < b) (ha : 0 < a)
    (hm : 0 < M) (hC : 0 < C) (hs : η b g ≤ 1/16)
    (hl : min (energyAt E b a s) 1 ≤ e₀) (he : 1 ≤ energyAt E b a s) (hp : p ≤ 1/16) :
    ∃ j ∈ grid (T / spacing b a),
      coefficient M C / 4 * (τ b)⁻¹ ≤
        compAmp M C (τ b) (fill (η b g) (energyAt E b a s) e₀ p) window s j :=
  comp_large hm hC (τ_pos hb) window_nonneg (fun _ => window_pair)
    (η_pos hb g) hs hl he hp (active_grid hT hb ha (zero_lt_one.trans_le he))


end CriticalNS.Scale
