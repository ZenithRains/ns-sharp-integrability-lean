module

public import CriticalNS.Iteration.GridMixStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 补偿核的选择及干扰。只对振幅非零的副本求和，删掉主核后最多剩余 47 个。
所考察的核半径不超过分离距离的四分之一，故其余各中心至少相距分离距离的四分之三。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m l t s γ r a : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {p : GridCopy J} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {x : Torus}

theorem active_compensation (hb : 0 < b) (hd : ∀ k, 0 < d k) (hη : η b γ ≤ 1/16)
    (he : 1 ≤ e s) (hg : min (e s) 1 ≤ G s) (hj : adjacent s ⊆ J)
    (Q : ℝ) (z : ↥J → OptionSpace ι) :
    ∃ j : ↥J, (j,true) ∈ activeOrbits Q d b (η b γ) e G z (τ b*s) ∧
      coreFactor * (τ b)⁻¹ ≤ gridAmplitude Q d b (η b γ) e G z (j,true) (τ b*s) ∧
      gridRadius Q d b z (j,true) = b⁻¹ := by
  have hp := primary_small (J := J) (w := fun j => cellWeight Q d e j (selectedKind z j))
    (fun j _ => cellWeight_small Q hd e _ _) s
  obtain ⟨j,hj,hA⟩ := comp_large orbitCount_pos CV_pos (τ_pos hb) window_nonneg
    (fun _ => window_pair) (η_pos hb γ) hη hg he hp.2 hj
  let i : ↥J := ⟨j,hj⟩
  have h : coreFactor * (τ b)⁻¹ ≤ gridAmplitude Q d b (η b γ) e G z (i,true) (τ b*s) := by
    rw [gridAmplitude_compensation hb]
    exact hA
  have hn := (lt_of_lt_of_le (mul_pos coreFactor_pos (inv_pos.mpr (τ_pos hb))) h).ne'
  refine ⟨i,mem_activeOrbits.mpr ⟨?_,hn⟩,h,rfl⟩
  exact by_contra fun ho => hn (gridAmplitude_off hb ho)

theorem gridCopy_core (hb : 0 < b) (hl : 0 < l) (hK : K.rOut ≤ 1/4)
    (hr : l/b ≤ 1/100) (hf : √3 * greenCost 0 * (l/b)^3 ≤ 1/4)
    (hs : gridRadius Q d b z p.1 = b⁻¹)
    (hx : flatDist x (gridCopyPos l X t p) ≤ l/b/4) (m : ℝ) (e G : ℝ → ℝ) :
    3/2 * |gridAmplitude Q d b m e G z p.1 t| ≤ ‖gridCopyWave l Q d b m e G z K X t p x‖ := by
  rw [gridCopyWave,Pi.smul_apply,norm_smul,Real.norm_eq_abs,hs,mul_comm]
  rw [div_eq_mul_inv l b] at hr hf hx
  exact mul_le_mul_of_nonneg_left
    (profile_core hl (inv_pos.mpr hb) hr hK (gridCopyDir_norm z p) hf hx) (abs_nonneg _)

theorem grid_far_radius {y z : Torus} (hb : 1 ≤ b) (hl : 0 < l)
    (hsep : l * separation b ≤ flatDist y z) (hx : flatDist x y ≤ l/b/4) :
    3/4 * separation b ≤ flatDist x z/l := by
  have ht := flatDist_triangle y x z
  rw [flatDist_comm y x] at ht
  rw [div_eq_mul_inv l b] at hx
  rw [le_div_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_left (radius_small hb) hl.le]

def gridOtherCost := (4/3:ℝ)^3 * valueTailCost greenCost * gridMass

theorem gridOtherCost_pos : 0 < gridOtherCost :=
  mul_pos (mul_pos (by norm_num) value_cost_pos) gridMass_pos

theorem gridCopy_far (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hp : p ∈ copies (activeOrbits Q d b m e G z t))
    (hr : l * gridRadius Q d b z p.1 ≤ 1/100)
    (hx : 3/4 * separation b ≤ flatDist x (gridCopyPos l X t p)/l) :
    ‖gridCopyWave l Q d b m e G z K X t p x‖ ≤ gridOtherCost * b^(-(6/5:ℝ)) := by
  have hb' := zero_lt_one.trans_le hb
  have hi := gridCopy_active_mem hp
  have hs := gridRadius_pos hb' hd Q hi
  have ha := gridAmplitude_mass (t := t) (e := e) (Q := Q) hb' hd hm hG hi
  have hv := value_cost_pos
  have hδ := separation_pos hb'
  rw [gridCopyWave,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (profile_tail hl hs hr hK (gridCopyDir_norm z p) _ _)
    (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc,mul_left_comm |gridAmplitude _ _ _ _ _ _ _ _ _|]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (3/4*separation b)^3)
    (pow_le_pow_left₀ (by positivity) (hx.trans (le_add_of_nonneg_left hs.le)) 3)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hv.le)
    (by positivity : 0 ≤ (3/4*separation b)^3)).trans_eq ?_
  rw [← far_exponent hb',gridOtherCost]
  ring

theorem grid_interference (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1/100)
    (hsep : GridSeparated l b z X t)
    (hp : p ∈ copies (activeOrbits Q d b m e G z t))
    (hx : flatDist x (gridCopyPos l X t p) ≤ l/b/4) :
    ‖gridWave l Q d b m e G z K X t x - gridCopyWave l Q d b m e G z K X t p x‖ ≤
      47 * gridOtherCost * b^(-(6/5:ℝ)) := by
  classical
  let I := copies (activeOrbits Q d b m e G z t)
  let W (i : GridCopy J) := gridCopyWave l Q d b m e G z K X t i x
  have hI : I.card ≤ 48 := activeCopies_card (zero_lt_one.trans_le hb)
  have hn : (I.erase p).card ≤ 47 := by
    rw [Finset.card_erase_of_mem hp]
    exact Nat.sub_le_sub_right hI 1
  have he : gridWave l Q d b m e G z K X t x = ∑ i ∈ I, W i := by
    rw [gridWave_active (zero_lt_one.trans_le hb),Finset.sum_apply]
    rfl
  rw [he]
  change ‖(∑ i ∈ I, W i) - W p‖ ≤ _
  rw [← Finset.sum_erase_eq_sub hp]
  have hmem {i} (hi : i ∈ I) : i ∈ copies (openOrbits b z t) :=
    copies_mem.mpr (activeOrbits_subset (copies_mem.mp hi))
  have hother (i) (hi : i ∈ I.erase p) : ‖W i‖ ≤ gridOtherCost * b^(-(6/5:ℝ)) := by
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    exact gridCopy_far hb hl hd hm hG hK hi (hr i.1 (copies_mem.mp hi))
      (grid_far_radius hb hl (hsep p (hmem hp) i (hmem hi) hne) hx)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hother).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul, mul_assoc (47:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
    (mul_pos gridOtherCost_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _)).le

theorem grid_dominant_core {u : Slice} (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1/4)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1/100)
    (hf : √3 * greenCost 0 * (l/b)^3 ≤ 1/4)
    (hsep : GridSeparated l b z X t)
    (hp : p ∈ copies (activeOrbits Q d b m e G z t)) (hs : gridRadius Q d b z p.1 = b⁻¹)
    (hx : flatDist x (gridCopyPos l X t p) ≤ l/b/4) :
    3/2 * |gridAmplitude Q d b m e G z p.1 t| - 47 * gridOtherCost * b^(-(6/5:ℝ)) - ‖u x‖ ≤
      ‖(u + gridWave l Q d b m e G z K X t) x‖ := by
  have hr' : l/b ≤ 1/100 := by
    rw [div_eq_mul_inv,← hs]
    exact hr p.1 (copies_mem.mp hp)
  have hc := gridCopy_core (zero_lt_one.trans_le hb) hl hK hr' hf hs hx m e G
  have hi := grid_interference hb hl hd hm hG (by linarith : K.rOut ≤ 1) hr hsep hp hx
  let a := gridWave l Q d b m e G z K X t x
  let w := gridCopyWave l Q d b m e G z K X t p x
  have h₁ : ‖w‖ ≤ ‖a‖ + ‖a-w‖ := by simpa using norm_sub_le a (a-w)
  have h₂ : ‖a‖ ≤ ‖u x + a‖ + ‖u x‖ := by simpa using norm_sub_le (u x + a) (u x)
  rw [Pi.add_apply]
  exact (sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mpr
    (hc.trans (h₁.trans (add_le_add le_rfl hi)))).trans h₂))

theorem grid_peak_copy {u : Slice}
    (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k) (hG : ∀ s, G s ≤ 10)
    (hK : K.rOut ≤ 1/4) (hr : ∀ i ∈ selectedOrbits z, l * gridRadius Q d b z i ≤ 1/100)
    (hf : √3 * greenCost 0 * (l/b)^3 ≤ 1/4) (hη : η b γ ≤ 1/16)
    (he : 1 ≤ e s) (hg : min (e s) 1 ≤ G s) (hj : adjacent s ⊆ J)
    (hsep : GridSeparated l b z X (τ b*s)) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hsize : 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b) :
    let w := gridWave l Q d b (η b γ) e G z K X (τ b*s)
    ∃ j : ↥J, (j,true) ∈ activeOrbits Q d b (η b γ) e G z (τ b*s) ∧
      coreFactor * (τ b)⁻¹ ≤ gridAmplitude Q d b (η b γ) e G z (j,true) (τ b*s) ∧
      ∀ x, flatDist x (scaledWrap l (X (j,true) (τ b*s))) ≤ l/b/4 →
        coreFactor * (b^2/l) ≤ ‖(U b l • (u+w)) x‖ := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨j,hj,hA,hs⟩ := active_compensation hb' hd hη he hg hj Q z
  let p : GridCopy J := ((j,true),1)
  have hp : p ∈ copies (activeOrbits Q d b (η b γ) e G z (τ b*s)) := copies_mem.mpr hj
  have hfine : 47 * gridOtherCost * b^(-(6/5:ℝ)) ≤ 47 * gridOtherCost :=
    mul_le_of_le_one_right (mul_nonneg (by norm_num) gridOtherCost_pos.le)
      (Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num))
  have hc := (div_le_iff₀' coreFactor_pos).mp (hsize.trans (inverse_τ_ge hb))
  intro w
  refine ⟨j,hj,hA,fun x hx => ?_⟩
  have hx' : flatDist x (gridCopyPos l X (τ b*s) p) ≤ l/b/4 := by
    simpa only [p,gridCopyPos,act_one] using hx
  have hm := grid_dominant_core (u := u) hb hl hd (η_pos hb' γ) hG hK
    (fun i hi => hr i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hf hsep hp hs hx'
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (U_pos hb' hl).le,← U_peak hb',mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hm) (U_pos hb' hl).le
  have ha := hA.trans (le_abs_self _)
  change coreFactor * (τ b)⁻¹ ≤
    3/2 * |gridAmplitude Q d b (η b γ) e G z (j,true) (τ b*s)| - _ - _
  linarith only [ha,hc,hfine,hu x]

end CriticalNS.Scheme
