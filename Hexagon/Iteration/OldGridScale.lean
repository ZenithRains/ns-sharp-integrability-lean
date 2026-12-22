module

public import Hexagon.Iteration.RateBudget
public import Hexagon.Iteration.GridMixScale
public import Hexagon.Scales.OldScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 旧网格在当前单位中的振幅、半径及对数。旧层间保留 Bᵢ/Bₙ，副本数只按同一时刻的活跃轨道计。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b β l l₀ M t d : ℝ} {e G : ℝ → ℝ} {w : ι → ℝ}
    {p : GridCopy J} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}
    {N n i : ℕ}

def oldPulseFactor (Q : ℝ) := √(gridEnergy Q / gridRadiusLower Q)

theorem oldPulseFactor_pos (Q : ℝ) : 0 < oldPulseFactor Q :=
  Real.sqrt_pos.mpr (div_pos (gridEnergy_pos Q) (gridRadiusLower_pos Q))

theorem old_radius_unit (hl : 0 < l) (l₀ r : ℝ) : l * (l₀/l*r) = l₀*r := by
  field_simp

theorem old_profile (hl : 0 < l) (l₀ r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y : Torus) :
    profile l (l₀/l*r) K ξ y = profile l₀ r K ξ y := by
  unfold profile
  rw [old_radius_unit hl]

theorem old_gridWave (hl : 0 < l) (hb : 0 < b) (α : ℝ) :
    α • gridWave l₀ Q w b M e G z K X t =
      ∑ p ∈ copies (activeOrbits Q w b M e G z t),
        (α * gridAmplitude Q w b M e G z p.1 t) •
          profile l (l₀/l*gridRadius Q w b z p.1) K (gridCopyDir z p) (gridCopyPos l₀ X t p) := by
  rw [gridWave_active hb,Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [smul_smul,old_profile hl]

theorem old_amplitude_bound {r a : ℝ}
    (hl : 0 < l) (hl₀ : 0 < l₀) (hb : 0 < b) (hβ : 0 < β)
    (hr : 0 < r) (hc : gridRadiusLower Q ≤ b*r) (he : a^2*r^3 ≤ gridEnergy Q) :
    |U b l₀ / U β l * a| * (l₀/l*r) ≤ oldPulseFactor Q * (b/β) * √β :=
  (earlier_amplitude hr (gridRadiusLower_pos Q) hb hβ hl₀ hl hc he).2.2

theorem old_profileLog_bound {r : ℝ}
    (hl : 0 < l) (hl₀ : 0 < l₀)
    (hr : 0 < r) (hc : gridRadiusLower Q ≤ b*r) (hs : l₀*r ≤ 1/100) :
    profileLog (l*(l₀/l*r)) ≤ gridProfileLog l₀ b Q := by
  rw [old_radius_unit hl]
  have h := mul_pos hl₀ hr
  refine (profileLog_le h (by linarith)).trans
    (add_le_add le_rfl ((Real.log_le_log (one_div_pos.mpr h) ?_).trans (le_max_right _ _)))
  rw [div_le_div_iff₀ h (mul_pos hl₀ (gridRadiusLower_pos Q)),one_mul,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left hc hl₀.le

theorem old_gridCopy (hl : 0 < l) (hl₀ : 0 < l₀) (hb : 0 < b) (hβ : 0 < β)
    (hw : ∀ k, 0 < w k) (hM : 0 < M) (hG : ∀ s, G s ≤ 10)
    (hp : p ∈ copies (activeOrbits Q w b M e G z t))
    (hs : l₀ * gridRadius Q w b z p.1 ≤ 1/100) :
    let s := l₀/l * gridRadius Q w b z p.1
    let a := U b l₀ / U β l * gridAmplitude Q w b M e G z p.1 t
    0 < s ∧ l*s ≤ 1/100 ∧ ‖gridCopyDir z p‖ = 1 ∧
      |a| * s ≤ oldPulseFactor Q * (b/β) * √β ∧
      profileLog (l*s) ≤ gridProfileLog l₀ b Q := by
  have hi := gridCopy_active_mem hp
  have hr := gridRadius_pos hb hw Q hi
  have hc := gridRadius_lower (Q := Q) hb hw hi
  exact ⟨mul_pos (div_pos hl₀ hl) hr,by rw [old_radius_unit hl]; exact hs,gridCopyDir_norm z p,
    old_amplitude_bound hl hl₀ hb hβ hr hc (gridAmplitude_energy hb hw hM hG hi),
    old_profileLog_bound hl hl₀ hr hc hs⟩

theorem old_gridProfileLog (hN : 2 ≤ N) (hd : 0 < d) (hi : i ≤ n) (Q : ℝ) :
    gridProfileLog (pace.L d γ₁ N i) (pace.B N i) Q ≤ gridProfileLogBase d γ₁ Q * m N n ^ 4 := by
  refine (pace.gridProfileLog_scale hd γ₁_pos.le (adv_m_ge_one hN i) Q).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (m_nonneg N i)
    (add_le_add_right (Nat.cast_le.mpr hi) _) 4) (gridProfileLogBase_pos d Q γ₁_pos.le).le

variable {κ : Type*} {I : Finset κ} {level : κ → Fin n}

theorem old_grid_weighted {H : ℕ → ℝ} (hH : ∀ i, 0 ≤ H i)
    (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48) (N : ℕ) :
    (∑ j ∈ I, H (level j) * (pace.B N (level j) / pace.B N n)) ≤
      48 * ∑ i ∈ Finset.range n, H i * (pace.B N i / pace.B N n) := by
  rw [← Finset.sum_fiberwise' I level (fun i => H i * (pace.B N i / pace.B N n)),
    ← Fin.sum_univ_eq_sum_range (fun i => H i * (pace.B N i / pace.B N n)), Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI i)
    (mul_nonneg (hH i) (div_pos (pace.B_pos N i) (pace.B_pos N n)).le)

theorem old_grid_weight_precise
    (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48) (Q : ℝ) (N : ℕ) :
    (∑ j ∈ I, oldPulseFactor Q * (pace.B N (level j) / pace.B N n)) ≤
      48 * oldPulseFactor Q * (1 - pace.B N 0 / pace.B N n) := by
  refine (old_grid_weighted (pace := pace) (H := fun _ => oldPulseFactor Q)
    (fun _ => (oldPulseFactor_pos Q).le) hI N).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pace.earlier_ratio_precise N n)
    (mul_nonneg (by norm_num) (oldPulseFactor_pos Q).le)

theorem old_grid_weight
    (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48) (Q : ℝ) (N : ℕ) :
    (∑ j ∈ I, oldPulseFactor Q * (pace.B N (level j) / pace.B N n)) ≤ 48 * oldPulseFactor Q :=
  (old_grid_weight_precise (pace := pace) hI Q N).trans (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (oldPulseFactor_pos Q).le)
    (sub_le_self _ (div_pos (pace.B_pos N 0) (pace.B_pos N n)).le))

theorem old_grid_weighted_succ {k : ℕ} {stepIndex : κ → Fin (k+1)}
    {H : ℕ → ℝ} (hH : ∀ i, 0 ≤ H i) (hm : Monotone H)
    (hI : ∀ i : Fin (k+1), (I.filter (fun j => stepIndex j = i)).card ≤ 48) (N : ℕ) :
    (∑ j ∈ I, H (stepIndex j) * (pace.B N (stepIndex j) / pace.B N (k+1))) ≤
      48 * (H k * ((2 * pace.B N k - pace.B N 0) / pace.B N (k+1))) := by
  refine (old_grid_weighted (pace := pace) hH hI N).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [show (2:ℝ)-1 = 1 by norm_num, one_mul] using weighted_earlier (pace.B_pos N) hH hm (by norm_num) (pace.B_pos N (k+1))
    (pace.B_double N) k

theorem old_grid_subfamily {I' : Finset κ} (h : I' ⊆ I)
    (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48) (Q : ℝ) (N : ℕ) :
    (∑ j ∈ I', oldPulseFactor Q * (pace.B N (level j) / pace.B N n)) ≤ 48 * oldPulseFactor Q :=
  old_grid_weight (pace := pace) (fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter (fun j => level j = i) h)).trans (hI i)) Q N

end Hexagon.Positive
