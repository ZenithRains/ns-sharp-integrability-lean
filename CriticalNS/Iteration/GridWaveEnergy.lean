module

public import CriticalNS.Iteration.GridWave
public import CriticalNS.Iteration.GridOrbitBounds
public import CriticalNS.Iteration.GridRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 实际网格的能量交叉和补偿核心。旧场及修正只在未投影新输入的支撑上使用。 -/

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

variable {u : Slice} {F H R C : ℝ}

/-- 当前时刻所有在窗副本的分离。X 使用当前物理坐标。 -/
def GridSeparated (l b : ℝ) (z : ↥J → OptionSpace ι) (X : GridIndex J → ℝ → Vec) (t : ℝ) :=
  ∀ p ∈ copies (openOrbits b z t), ∀ q ∈ copies (openOrbits b z t), q ≠ p →
    l * separation b ≤ flatDist (act p.2 (scaledWrap l (X p.1 t)))
      (act q.2 (scaledWrap l (X q.1 t)))

theorem gridSeparated_of_placement {κ : Type*} {W : GridIndex J → Finset κ}
    {α β : GridIndex J → κ → ℝ} {Y : κ → ℝ → Torus} {r : ℝ}
    (h : FamilyApart (selectedOrbits z) W (gridWindow b) α β (l * separation b) r
      (fun i t => scaledWrap l (X i t)) Y) (t : ℝ) : GridSeparated l b z X t :=
  by
    unfold GridSeparated
    have hh (i : GridIndex J) (hi : i ∈ openOrbits b z t) :
        i ∈ selectedOrbits z ∧ t ∈ gridWindow b i := mem_openOrbits.mp hi
    have hp := copies_of_placement (U := selectedOrbits z) (J := W) (T := gridWindow b)
      (Y := fun i t => scaledWrap l (X i t)) (Z := Y)
      (a := α) (e := β) (d := l * separation b) (d' := r) h hh
    exact fun p hp' q hq hn => hp p hp' q hq hn

theorem gridRadius_small (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3)) (hi : i ∈ selectedOrbits z) :
    l*gridRadius Q d b z i ≤ 1/100 := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  exact small_profile_of_radius hl (gridRadius_pos hb' hd' Q hi) hb' hl'
    (gridRadius_upper hb hg hd hi) hs

theorem gridRadius_core (hb : 1 ≤ b) (hK : K.rOut ≤ 1) (hg : 0 ≤ γ)
    (hd : ∀ k, b^(-γ) ≤ d k) (hgap : 4*gridRadiusUpper Q ≤ b^(9/10-γ/3))
    (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i * (1+K.rOut) ≤ separation b/2 := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  exact core_gap_of_radius hb' (gridRadius_pos hb' hd' Q hi) hK
    (gridRadius_upper hb hg hd hi) hgap

theorem gridWave_energy (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(9/10-γ/3))
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hu : SmoothSlice u) (he : Equivariant u) (hud : divergenceX u = 0)
    (hF : ∀ i ∈ openOrbits b z t, ∀ x,
      flatDist x (scaledWrap l (X i t)) < l*gridRadius Q d b z i*(1+K.rOut) → ‖u x‖ ≤ F) :
    let w := gridWave l Q d b m e G z K X t
    |energyPair l u w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - ∑ i ∈ openOrbits b z t, nominal orbitCount CV
        (gridRadius Q d b z i) (gridAmplitude Q d b m e G z i t)| ≤
      familyEnergyCost ((openOrbits b z t).card*24) b gridMass F
        (selfEnergyCost b γ (gridRadiusUpper Q) D (gridEnergy Q)) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  dsimp only
  rw [gridWave_open hb']
  exact orbit_family_energy (A := fun i => gridAmplitude Q d b m e G z i t)
    (X := fun i => scaledWrap l (X i t)) hl hb hl' hK
    (fun _ hi => gridRadius_pos hb' hd' Q (mem_openOrbits.mp hi).1)
    (fun _ hi => gridRadius_upper hb hg hd (mem_openOrbits.mp hi).1)
    (fun _ hi => gridRadius_small hb hl hl' hg hd hs (mem_openOrbits.mp hi).1)
    (fun _ hi => gridRadius_core hb (kernel_radius_le_one hb hK) hg hd hgap (mem_openOrbits.mp hi).1)
    (fun i _ => gridDir_norm z i)
    (fun _ hi => gridAmplitude_mass hb' hd' hm hG (mem_openOrbits.mp hi).1)
    (fun _ hi => gridAmplitude_energy hb' hd' hm hG (mem_openOrbits.mp hi).1)
    hsep hu he hud hF

def gridEnergyConstant (Q D F H R : ℝ) :=
  familyConstant 96 gridMass F H R (gridRadiusUpper Q) D (gridEnergy Q)

theorem gridEnergyConstant_bound (hD : 0 ≤ D) (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    {n : ℕ} (hn : n ≤ 96) (Q : ℝ) :
    familyConstant n gridMass F H R (gridRadiusUpper Q) D (gridEnergy Q) ≤
      gridEnergyConstant Q D F H R := by
  have hc := crossValueCost_pos
  have hp : 0 ≤ periodicEnergyCost greenCost := by
    have h := greenCost_nonneg 0
    unfold periodicEnergyCost
    positivity
  have hs := smoothingEnergyCost_nonneg
  have hm := gridMass_pos
  have hr := gridRadiusUpper_pos Q
  have he := gridEnergy_pos Q
  unfold gridEnergyConstant familyConstant
  gcongr

theorem gridWave_energy_rate (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(9/10-γ/3))
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hu : SmoothSlice u) (he : Equivariant u) (hud : divergenceX u = 0)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤
      l*separation b/2 → ‖u x‖ ≤ F * b^((19/20:ℝ)) + H * b^(-(1/10:ℝ)) + R)
    (hγ : 11/20 ≤ 6-γ) :
    let w := gridWave l Q d b m e G z K X t
    |energyPair l u w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - ∑ i ∈ openOrbits b z t, nominal orbitCount CV
        (gridRadius Q d b z i) (gridAmplitude Q d b m e G z i t)| ≤
      gridEnergyConstant Q D F H R * b^(-(11/20:ℝ)) := by
  have hb' := zero_lt_one.trans_le hb
  have hD : 0 < D := (mul_pos hl hb').trans_le ((le_div_iff₀ hb').mp hl')
  have hn := copies_count (openOrbits_card hb' z t)
  rw [copies_card] at hn
  have h' := familyEnergyCost_le (F := F) hb gridMass_pos.le hH hR (gridEnergy_pos Q).le
    (mul_pos hD (gridRadiusUpper_pos Q)).le hγ ((openOrbits b z t).card*24)
  refine (gridWave_energy hb hl hl' hK hg hd hs hgap hm hG hsep hu he hud ?_).trans
    (h'.trans (mul_le_mul_of_nonneg_right (gridEnergyConstant_bound hD.le hF hH hR hn Q)
      (Real.rpow_pos_of_pos hb' _).le))
  intro i hi x hx
  apply hf i hi x
  have hg' := gridRadius_core hb (kernel_radius_le_one hb hK) hg hd hgap (mem_openOrbits.mp hi).1
  linarith [mul_le_mul_of_nonneg_left hg' hl.le]

theorem gridWave_packet_upper (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3))
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hc : valueTailCost greenCost ≤ C)
    (hH : gridHeight Q ≤ C) (hz : ∀ x, ‖u x‖ ≤ C) (x : Torus) :
    let w := gridWave l Q d b m e G z K X t
    ‖(Scale.U b l • (w+u)) x‖ ≤ (96*C^2+C) * (b^2/l) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  dsimp only
  rw [gridWave_open hb']
  refine orbit_packet_upper (r := gridRadius Q d b z) (ξ := gridDir z)
    (A := fun i => gridAmplitude Q d b m e G z i t) hb hl hK hc (openOrbits_card hb' z t)
    (fun i hi => ⟨gridRadius_pos hb' hd' Q (mem_openOrbits.mp hi).1,
      gridRadius_small hb hl hl' hg hd hs (mem_openOrbits.mp hi).1⟩)
    (fun i _ => gridDir_norm _ _) ?_ (fun i => scaledWrap l (X i t)) hz x
  intro i _
  refine ⟨gridAmplitude_nonneg hb' hd' _ _ _ _ _ _ _, (le_abs_self _).trans ?_⟩
  rw [← div_eq_mul_inv]
  exact (gridAmplitude_height hb' hd' hm hG).trans (div_le_div_of_nonneg_right hH (τ_pos hb').le)

theorem gridWave_packet_core {γ₀ : ℝ} (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3))
    (hη : η b γ₀ ≤ 1/16) (hG : ∀ s, G s ≤ 10) (hc : valueTailCost greenCost ≤ C)
    (hM : gridMass ≤ C) (hsize : 2*loss C/coreFactor ≤ b)
    (hfine : √3 * greenCost 0 * (l/b)^3 ≤ 1/4)
    (he : 1 ≤ e s) (hG' : min (e s) 1 ≤ G s) (hj : adjacent s ⊆ J)
    (hsep : GridSeparated l b z X (τ b*s)) (hz : ∀ x, ‖u x‖ ≤ C) :
    let w := gridWave l Q d b (η b γ₀) e G z K X (τ b*s)
    ∃ y : Torus, ∀ x, flatDist x y ≤ l/b/4 →
      coreFactor * (b^2/l) ≤ ‖(Scale.U b l • (w+u)) x‖ := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hp := primary_small (J := J) (w := fun j => cellWeight Q d e j (selectedKind z j))
    (fun j _ => cellWeight_small Q hd' e _ _) s
  dsimp only
  rw [gridWave_open hb']
  refine orbit_compensation_core (r := gridRadius Q d b z) (ξ := gridDir z)
    (X := fun i => scaledWrap l (X i (τ b*s)))
    (A := fun i => gridAmplitude Q d b (η b γ₀) e G z i (τ b*s)) hb hl hK hc hsize hfine
    (η_pos hb' γ₀) hη he hG' hp.2 hj (openOrbits_card hb' z (τ b*s))
    (fun i hi => gridRadius_small hb hl hl' hg hd hs (mem_openOrbits.mp hi).1)
    (fun i _ => gridDir_norm _ _) ?_ hsep hz
    (fun j hj => openOrbits_compensation (Q := Q) (d := d) (z := z) hb' j hj)
  intro i hi
  have hi' := (mem_openOrbits.mp hi).1
  have ha := gridAmplitude_nonneg hb' hd' Q (η b γ₀) e G z i (τ b*s)
  refine ⟨ha,gridRadius_pos hb' hd' Q hi',?_⟩
  rw [← abs_of_nonneg ha]
  exact (gridAmplitude_mass hb' hd' (η_pos hb' γ₀) hG hi').trans
    (mul_le_mul_of_nonneg_right hM (τ_pos hb').le)

end CriticalNS.Scheme
