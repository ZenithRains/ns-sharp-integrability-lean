module

public import CriticalNS.Iteration.GridOrbitBounds
public import CriticalNS.Iteration.GridImpulseSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 固定时刻的非零脉冲至多两类。主脉冲非零时，别的单元的全窗均不含该时刻。时间正则性和安放仍使用全窗。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {U P C : ℝ}

def activeOrbits (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) :=
  open Classical in
  (openOrbits b z t).filter fun i => gridAmplitude Q d b m e G z i t ≠ 0

theorem mem_activeOrbits :
    i ∈ activeOrbits Q d b m e G z t ↔
      i ∈ openOrbits b z t ∧ gridAmplitude Q d b m e G z i t ≠ 0 := by
  simp only [activeOrbits,Finset.mem_filter]

theorem gridPrimary_exclusive (hb : 0 < b) {j : ↥J}
    (h : gridAmplitude Q d b m e G z (j,false) t ≠ 0) {k : GridIndex J}
    (hk : k ∈ openOrbits b z t) : k.1 = j := by
  have hτ := τ_pos hb
  have hj : |t/τ b - (j.val:ℝ)| ≤ 1/4 := by
    apply le_of_not_ge
    intro ha
    apply h
    rw [← mul_div_cancel₀ t hτ.ne',gridAmplitude_primary hb,primaryWindow_zero ha]
    exact mul_zero _
  have hw := (mem_openOrbits.mp hk).2
  rw [← mul_div_cancel₀ t hτ.ne',gridWindow_iff hb] at hw
  exact Subtype.ext (same_cell hw hj)

theorem gridPrimary_open (hb : 0 < b) {j : ↥J}
    (hj : gridAmplitude Q d b m e G z (j,false) t ≠ 0) :
    openOrbits b z t = {(j,false),(j,true)} := by
  have hmem : (j,false) ∈ openOrbits b z t :=
    by_contra fun hn => hj (gridAmplitude_off hb hn)
  have hs : (j,true) ∈ openOrbits b z t :=
    mem_openOrbits.mpr ⟨mem_selectedOrbits.mpr (.inl rfl),(mem_openOrbits.mp hmem).2⟩
  apply Finset.Subset.antisymm
  · intro i hi
    have hx := gridPrimary_exclusive hb hj hi
    rcases i with ⟨k,_|_⟩ <;> simp [show k = j from hx]
  · exact Finset.insert_subset_iff.mpr ⟨hmem,Finset.singleton_subset_iff.mpr hs⟩

theorem activeOrbits_subset :
    activeOrbits Q d b m e G z t ⊆ openOrbits b z t :=
  fun _ hi => (mem_activeOrbits.mp hi).1

theorem sum_activeOrbits {M : Type*} [AddCommMonoid M] {f : GridIndex J → M}
    (hf : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t = 0 → f i = 0) :
    (∑ i ∈ activeOrbits Q d b m e G z t, f i) = ∑ i ∈ openOrbits b z t, f i := by
  refine Finset.sum_subset activeOrbits_subset fun i hi hi' => ?_
  exact hf i hi (by_contra fun hn => hi' (mem_activeOrbits.mpr ⟨hi,hn⟩))

theorem activeOrbits_card (hb : 0 < b) :
    (activeOrbits Q d b m e G z t).card ≤ 2 := by
  by_cases h : ∃ j : ↥J, gridAmplitude Q d b m e G z (j,false) t ≠ 0
  · obtain ⟨j,hj⟩ := h
    refine (Finset.card_le_card activeOrbits_subset).trans ?_
    rw [gridPrimary_open hb hj]
    simp
  push Not at h
  have hc (i : GridIndex J) (hi : i ∈ activeOrbits Q d b m e G z t) : i.2 = true := by
    rcases i with ⟨j,_|_⟩
    · exact ((mem_activeOrbits.mp hi).2 (h j)).elim
    · rfl
  refine (Finset.card_le_card_of_injOn (t := adjacent (t/τ b)) (fun i : GridIndex J => i.1.val)
    ?_ ?_).trans_eq (adjacent_card _)
  · intro i hi
    have hw := (mem_openOrbits.mp (mem_activeOrbits.mp hi).1).2
    rw [← mul_div_cancel₀ t (τ_pos hb).ne',gridWindow_iff hb] at hw
    exact mem_adjacent (by dsimp; linarith)
  · intro i hi j hj he
    exact Prod.ext (Subtype.ext he) ((hc i hi).trans (hc j hj).symm)

theorem activeCopies_card (hb : 0 < b) :
    (copies (activeOrbits Q d b m e G z t)).card ≤ 48 := by
  rw [copies_card]
  exact Nat.mul_le_mul_right 24 (activeOrbits_card hb)

theorem grid_supported_sum (hb : 0 < b) (hC : 0 ≤ C)
    {f : GridIndex J → ℝ}
    (hf : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t = 0 → f i = 0)
    (hp : ∀ j : ↥J, (j,false) ∈ openOrbits b z t → f (j,false) ≤ P)
    (hc : ∀ j : ↥J, (j,true) ∈ openOrbits b z t → f (j,true) ≤ C) :
    (∑ i ∈ openOrbits b z t, f i) ≤ C + max P C := by
  by_cases h : ∃ j : ↥J, gridAmplitude Q d b m e G z (j,false) t ≠ 0
  · obtain ⟨j,hj⟩ := h
    have hj' := gridPrimary_open hb hj
    rw [hj',Finset.sum_pair (by simp),add_comm]
    exact add_le_add (hc j (by rw [hj']; simp)) ((hp j (by rw [hj']; simp)).trans (le_max_left _ _))
  rw [← sum_activeOrbits hf]
  push Not at h
  have hcard := activeOrbits_card (Q := Q) (d := d) (m := m) (e := e) (G := G) (z := z) (t := t) hb
  refine (Finset.sum_le_card_nsmul _ _ C ?_).trans ?_
  · rintro ⟨j,_|_⟩ hi
    · exact ((mem_activeOrbits.mp hi).2 (h j)).elim
    · exact hc _ (mem_activeOrbits.mp hi).1
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC).trans (by
      push_cast
      linarith [le_max_right P C])

theorem sum_activeCopies {M : Type*} [AddCommMonoid M] {f : GridCopy J → M}
    (hf : ∀ p ∈ copies (openOrbits b z t), gridAmplitude Q d b m e G z p.1 t = 0 → f p = 0) :
    (∑ p ∈ copies (activeOrbits Q d b m e G z t), f p) =
      ∑ p ∈ copies (openOrbits b z t), f p := by
  refine Finset.sum_subset (fun _ hp => copies_mem.mpr (activeOrbits_subset (copies_mem.mp hp)))
    fun p hp hp' => ?_
  exact hf p hp (by_contra fun hn =>
    hp' (copies_mem.mpr (mem_activeOrbits.mpr ⟨copies_mem.mp hp,hn⟩)))

theorem gridWave_active (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ p ∈ copies (activeOrbits Q d b m e G z t), gridAmplitude Q d b m e G z p.1 t •
        profile l (gridRadius Q d b z p.1) K (gridCopyDir z p) (gridCopyPos l X t p) := by
  rw [gridWave_copies hb]
  exact (sum_activeCopies (fun p _ h => by rw [h,zero_smul])).symm

theorem gridDerivative_sum (hb : 0 < b) (hd : ∀ k, 0 < d k) (hU : 0 ≤ U)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (t : ℝ) :
    (∑ i ∈ openOrbits b z t, |deriv (gridAmplitude Q d b m e G z i) t| *
        gridRadius Q d b z i ^ 3) ≤ U + gridDerivative U := by
  have ht := τ_pos hb
  rw [show U + gridDerivative U = U + max (gridDerivative U) U by
    rw [max_eq_left (show U ≤ gridDerivative U from le_max_right _ _)]]
  refine grid_supported_sum (Q := Q) (d := d) (m := m) (e := e) (G := G) hb hU ?_ ?_ ?_
  · intro i _ hi
    rw [gridAmplitude_deriv_zero hb hd hi,abs_zero,zero_mul]
  · exact fun j hj => gridAmplitude_derivative_mass hb hd hU hL (mem_openOrbits.mp hj).1
  · intro j _
    have h : |deriv (gridAmplitude Q d b m e G z (j,true)) t| ≤
        ((U / τ b ^ 2).toNNReal : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz (hL j)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (inv_pos.mpr hb).le _)).trans_eq
      (radius_rate_eq ht (τ_sq hb) hU)

end CriticalNS.Scheme
