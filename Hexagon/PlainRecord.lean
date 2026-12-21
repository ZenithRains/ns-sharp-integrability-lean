module

public import Hexagon.PlainSavedWave
public import Hexagon.DampedSingleRadius
public import Hexagon.PriorWindows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 普通中心的保存。选择一次半径与速度常数，速度给旧漂移预留一单位。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι} {u : ι → ℝ}
    {l b c C M Q : ℝ} {e G : ℝ → ℝ} {K : Hill.Kernel}
    {X : GridIndex J → ℝ → Vec} {V : Velocity}

structure RecordBounds (Q c C : ℝ) : Prop where
  lower : c ≤ radiusMultiplier * gridRadiusLower Q
  upper : radiusMultiplier * gridRadiusUpper Q ≤ C
  height : gridHeight Q + 1 ≤ C
  mass : 24*gridMass ≤ C
  energy : 24*gridEnergy Q ≤ C

theorem exists_recordBounds (Q : ℝ) : ∃ c C : ℝ, 0 < c ∧ c < C ∧ RecordBounds Q c C := by
  let c := radiusMultiplier * gridRadiusLower Q
  let C := max (radiusMultiplier * gridRadiusUpper Q) (gridHeight Q+1)
  let P := max (24*gridMass) (24*gridEnergy Q)
  refine ⟨c,max (c+1) (max C P),mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q),
    lt_max_of_lt_left (lt_add_one _),le_rfl,?_,?_,?_,?_⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

abbrev record (l Q : ℝ) (u : ι → ℝ) (b M : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) : SavedWave where
  Index := ↥(selectedOrbits z)
  origin := 0
  cell i := i.val.1.val
  fiber j := Finset.univ.filter (fun i => i.val.1.val = j)
  listed i j := by simp
  count j := by
    refine le_trans (b := (Finset.univ : Finset Bool).card) ?_ (by simp)
    apply Finset.card_le_card_of_injOn (fun i => i.val.2) (fun _ _ => Finset.mem_univ _)
    intro i hi k hk hik
    exact Subtype.ext (Prod.ext (Subtype.ext ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hk).2.symm)) hik)
  radius i := singleRadius Q u b z i.val
  amp i := gridAmplitude Q u b M e G z i.val
  axis i := gridDir z i.val
  K _ := K
  path i t := scaledWrap l (X i.val t)

theorem record_window (i : ↥(selectedOrbits z)) :
    (record l Q u b M e G z K X).window b i = gridWindow b i.val := by
  rw [SavedWave.window_eq]
  simp only [SavedWave.start,SavedWave.stop,zero_add]
  rfl

theorem record_wave (hb : 0 < b) :
    (record l Q u b M e G z K X).wave b l = singleWave l Q u b M e G z K X := by
  funext t
  rw [SavedWave.wave,singleWave,← Finset.sum_coe_sort (selectedOrbits z)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [SavedWave.mem_live hb,record_window] at hi
  change gridAmplitude Q u b M e G z i.val t • _ = 0
  rw [gridAmplitude_off hb (fun h => hi (mem_openOrbits.mp h).2),zero_smul]

theorem record_valid (hBC : RecordBounds Q c C) (hb : 1 ≤ b) (hl : 0 < l)
    (hd : ∀ k, b^(-γ₂) ≤ u k) (hm : 0 < M) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hA : ∀ i, ∃ R, LipschitzWith R (gridAmplitude Q u b M e G z i))
    (hX : ∀ i ∈ selectedOrbits z, CenterMotion l (gridWindow b i) V
      (gridAmplitude Q u b M e G z i) (gridDir z i) (X i))
    (hV : ∀ t x, ‖V t x‖ ≤ b^(3/2:ℝ)) :
    (record l Q u b M e G z K X).Valid c C b l := by
  have hb' := zero_lt_one.trans_le hb
  have hd₀ : ∀ k, 0 < u k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hgt := gridHeight_pos Q
  have hC := (add_pos hgt one_pos).trans_le hBC.height
  refine ⟨fun _ => hK, fun i => gridDir_norm z i.val,
    fun i => hBC.lower.trans (singleRadius_lower hb' hd₀ i.property),
    fun i => (singleRadius_upper hb (by norm_num [γ₂]) hd i.property).trans
      (mul_le_mul_of_nonneg_right hBC.upper (by positivity)),
    fun i t => gridAmplitude_nonneg hb' hd₀ _ _ _ _ _ i.val t,?_,?_,?_,fun i => hA i.val,?_,?_⟩
  · intro i t
    exact (le_abs_self _).trans ((gridAmplitude_height_rpow hb' hd₀ hm hG).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans hBC.height)
        (by positivity)))
  · intro i t
    have h := singleAmplitude_mass (Q := Q) (e := e) (t := t) hb' hd₀ hm hG i.property
    rw [abs_of_nonneg (gridAmplitude_nonneg hb' hd₀ _ _ _ _ _ _ _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hBC.mass (τ_pos hb').le)
  · exact fun i t => (singleAmplitude_energy (t := t) hb' hd₀ hm hG i.property).trans hBC.energy
  · intro i t hi
    simp only [SavedWave.start,SavedWave.stop,zero_add] at hi
    exact gridAmplitude_outside hb' hi
  intro i
  rw [record_window]
  apply torusLipschitzOn_scaledWrap hl
  intro s hs t ht
  have hx := (gridCenter_lip hb' hd₀ hm hG (hX i.val i.property)
    (fun t _ => hV t _)).dist_le_mul s hs t ht
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq] at hx
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [τ_rpow hb',Real.rpow_neg hb'.le,div_inv_eq_mul]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right hBC.height (Real.rpow_pos_of_pos hb' (3/2:ℝ)).le

end Hexagon.Positive.Plain
