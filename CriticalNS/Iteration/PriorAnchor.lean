module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorPlacement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 实际网格的理想直线路径。即使格点能量为零，也按实际锚点和全窗位移控制选取时使用的欧氏提升。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
variable {ι : Type} {z : ↥J → OptionSpace ι} {e G E : ℝ → ℝ}
    {D a c ℓ M : ℝ} {u : ι → ℝ} {V : Velocity} {w : Fin n → SavedWave}

theorem length_domain (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    pace.L d g N n ≤ d / pace.B N n := by
  apply div_le_div_of_nonneg_right _ (pace.B_pos N n).le
  exact (pace.δ_antitone hd hg N (Nat.zero_le n)).trans_eq (pace.δ_zero d g N)

theorem eventual_length (hd : 0 < d) (hg : 0 ≤ g) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, pace.L d g N n * C < ε := by
  filter_upwards [pace.eventually_B (eventually_gt_atTop (d*C/ε))] with N hN
  intro n
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (length_domain (pace := pace) hd hg N n) hC.le) ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ (pace.B_pos N n)]
  exact (div_lt_iff₀' hε).mp (hN n)

theorem anchor_bound (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (he : b*l = a) (hl : 0 < l)
    (hbase : ∀ j : ↥J, (1/l) * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7) (j : ↥J) :
    l * (l⁻¹ * flatDist (anchor (z j).1) 0) ≤ 1/40 := by
  have hb' := hbase j
  rw [one_div] at hb'
  have hl' : layer n (shellRadius E c b a (midpoint b j)) 7 ≤
      shellRadius E c b a (midpoint b j) := by
    rcases (shellRadius_nonneg hc.le hb ha E (midpoint b j)).eq_or_lt with he'|hr
    · rw [← he']
      simp [layer]
    linarith [(layer_range n hr (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).2]
  refine (mul_le_mul_of_nonneg_left (hb'.trans hl') hl.le).trans ?_
  subst a
  refine (mul_le_mul_of_nonneg_left ?_ hl.le).trans_eq
    (show l * (b/(b*l)/40) = 1/40 by field_simp)
  exact (shellRadius_upper hE hc hsmall hb ha _).le

theorem grid_ideal_position (hb : 0 < b) (hl : 0 < l) (hu : ∀ k, 0 < u k)
    (hm : 0 < M) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q u b M e G z i) (gridWindow b i))
    (hbase : ∀ j : ↥J, l * (l⁻¹ * flatDist (anchor (z j).1) 0) ≤ 1/40)
    (hℓ : ℓ ≤ 2) (hsmall : l*(4*gridHeight Q/3+2) < 1/5) (i : GridIndex J)
    (ht : t ∈ gridWindow b i) :
    l * (‖gridCenter l⁻¹ Q u b M e G z i t‖ + ℓ) ≤ 1/4 := by
  have h := gridCenter_norm (inv_pos.mpr hl) hb hu hm hG (hA i) ht
  have hm' := mul_le_mul_of_nonneg_left (add_le_add h hℓ) hl.le
  linarith [hbase i.1]


theorem eventual_ideal_grid (hd : 0 < d) (hg : 0 ≤ g) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ w : Fin n → SavedWave, Prior.Valid pace w Q d g N →
      ∀ {ι : Type} {J : Finset ℤ} (z : ↥J → OptionSpace ι) {u : ι → ℝ} {M ℓ : ℝ}
        {e G : ℝ → ℝ},
      let l := pace.L d g N n
      let b := pace.B N n
      (∀ k, 0 < u k) → 0 < M → (∀ s, G s ≤ 10) →
      (∀ i, ContinuousOn (gridAmplitude Q u b M e G z i) (gridWindow b i)) →
      (∀ j : ↥J, l * (l⁻¹ * flatDist (anchor (z j).1) 0) ≤ 1/40) →
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ →
      Prior.CanPlace pace w d g N (selectedOrbits z) ℓ (3*separation b)
        (gridCenter l⁻¹ Q u b M e G z) := by
  have hQ := gridHeight_pos Q
  filter_upwards [Prior.eventual_place (pace := pace) hd hg Q,
    eventual_length (pace := pace) hd hg (show 0 < 4*gridHeight Q/3+2 by positivity)
      (by norm_num : (0:ℝ) < 1/5)] with N hP hL
  intro n w hw ι J z u M ℓ e G l b hu hm hG hA hbase hℓ hℓ'
  have hl : 0 < l := pace.L_pos hd g N n
  have hb : 0 < b := pace.B_pos N n
  have hr : ℓ ≤ 2 := by
    have h : η b γ₂ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (pace.B_ge_one N n)
      (neg_nonpos.mpr γ₂_nonneg)
    linarith
  have hs : l * ℓ < 1/2 := by
    have h : l * (4*gridHeight Q/3+2) < 1/5 := hL n
    nlinarith
  refine hP n w hw _ _ _ hℓ hs (fun i _ => (gridCenter_motion (hA i) _).straightOn)
    (fun i _ _ ht => grid_ideal_position hb hl hu hm hG hA hbase hr (hL n) i ht) ?_
  intro i _
  refine (gridCenter_motion (hA i) l⁻¹).speed_bound ?_
  intro t _
  rw [gridDir_norm,mul_one]
  exact gridAmplitude_height hb hu hm hG


end CriticalNS.Scheme
