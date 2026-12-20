module

public import Hexagon.SingleMixStress
public import Hexagon.GridSelfStress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 对任意有限脉冲族按 A²r³ 计费，再用整条轨道的名义能量标定单份脉冲。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

variable {M C c L σ : ℝ}

theorem familySelfStress_weight {κ : Type*} {I : Finset κ} {A r : κ → ℝ}
    {ξ : κ → Vec} {Y : κ → Torus}
    (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b) (hK : K.rOut ≤ 1/b^4)
    (hc : 0 < c) (hL : 1 ≤ L)
    (hr : ∀ i ∈ I, 0 < r i) (hlo : ∀ i ∈ I, c ≤ b*r i)
    (hhi : ∀ i ∈ I, r i ≤ C * b^(-1+γ/3)) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hlog : ∀ i ∈ I, profileLog (l*r i) ≤ L) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1) :
    stressWeight l 1 (c/b) (∑ i ∈ I, shiftedError l (r i) K (ξ i) (Y i) (A i)) ≤
      (∑ i ∈ I, A i ^ 2 * r i ^ 3) * profileDefectFactor b γ D C L := by
  have hb' := zero_lt_one.trans_le hb
  have hW (i) (hi : i ∈ I) : SmoothTensor (shiftedError l (r i) K (ξ i) (Y i) (A i)) :=
    smooth_shiftedError hl (hr i hi) ((mul_le_of_le_one_right (mul_pos hl (hr i hi)).le
      (kernel_radius_le_one hb hK)).trans_lt ((hs i hi).trans_lt (by norm_num))) (hξ i hi) _ _
  rw [Finset.sum_mul]
  refine (stressWeight_sum hl zero_le_one (div_pos hc hb').le hW).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have h := shifted_error_rate (A := A i) hl (hr i hi) hb (hs i hi) hl' (hhi i hi)
    hK (hξ i hi) le_rfl hL (hlog i hi) (Y i)
  rw [stressWeight,one_mul]
  refine le_trans (add_le_add le_rfl ?_) h
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hb').mpr (hlo i hi))
    (physicalL1_nonneg (inv_pos.mpr hl) _)

theorem familySelfStress_price {T : TensorField} {P : ℝ}
    (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 < c)
    (hT : SmoothTensor T) (hC : 0 ≤ D*C) (hL : 0 ≤ L)
    (hP : 0 ≤ P) (hn : P ≤ M) (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ)
    (h : stressWeight l 1 (c/b) T ≤ P * profileDefectFactor b γ D C L) :
    let E := defectPrice M D C L
    StressPrice l⁻¹ T (E * b^(-σ)) (E / c * b^(1-σ)) := by
  intro E
  have hb' := zero_lt_one.trans_le hb
  have hp := defectSmoothingCost_pos
  have hq := defectPeriodicCost_pos
  have hx := defect_rate_le hb hp.le hq.le (pow_nonneg hC 3) hL hσ hγ
  have h' : stressWeight l 1 (c/b) T ≤ E * b^(-σ) := by
    refine h.trans ?_
    unfold E defectPrice
    rw [mul_assoc]
    exact mul_le_mul hn hx (by unfold profileDefectFactor; positivity) (hP.trans hn)
  rw [show E / c * b^(1-σ) = E * b^(-σ) / c * b by
    rw [sub_eq_add_neg,Real.rpow_add hb',Real.rpow_one]; ring]
  exact stressWeight_price hl hb' hc hT h'

theorem singleSelfStress_weight (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*(radiusMultiplier * gridRadiusUpper Q)) ≤ b^(2-γ/3)) :
    let T := singleSelfStress l Q d b m e G z K X t
    let M := (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t))
    stressWeight l 1 (radiusMultiplier * gridRadiusLower Q / b) T ≤
      M / CV * profileDefectFactor b γ D (radiusMultiplier * gridRadiusUpper Q)
        (gridProfileLog l b Q) := by
  intro T M
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  let A := fun i => gridAmplitude Q d b m e G z i t
  let r := singleRadius Q d b z
  have hi (i) (h : i ∈ openOrbits b z t) := (mem_openOrbits.mp h).1
  have hsmall (i) (h : i ∈ openOrbits b z t) : l*r i ≤ 1/100 :=
    singleRadius_small hb hl hl' hg hd hs (hi i h)
  have hM : M/CV = ∑ i ∈ openOrbits b z t, A i ^ 2 * r i ^ 3 := by
    unfold M
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← single_nominal]
    have h := CV_pos
    unfold A r
    field_simp
  rw [hM]
  exact familySelfStress_weight (ξ := gridDir z) (Y := fun i => scaledWrap l (X i t))
    hb hl hl' hK (mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)) (gridProfileLog_ge _ _ _)
    (fun i h => singleRadius_pos hb' hd' _ (hi i h)) (fun i h => singleRadius_lower hb' hd' (hi i h))
    (fun i h => singleRadius_upper hb hg hd (hi i h)) hsmall
    (fun i h => singleLog_bound hb' hl hd' (hi i h) (hsmall i h)) (fun i _ => gridDir_norm z i)

theorem singleSelfStress_price (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*(radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ/3))
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ M)
    (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) :
    let T := singleSelfStress l Q d b m e G z K X t
    let E := defectPrice (M/CV) D (radiusMultiplier*gridRadiusUpper Q) (gridProfileLog l b Q)
    StressPrice l⁻¹ T (E * b^(-σ)) (E / (radiusMultiplier*gridRadiusLower Q) * b^(1-σ)) := by
  intro T E
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hT : SmoothTensor T := by
    refine singleSelfStress_smooth hb' hl hd' ?_
    intro i hi
    have hi' := (mem_openOrbits.mp hi).1
    exact (mul_le_of_le_one_right (mul_pos hl (singleRadius_pos hb' hd' Q hi')).le
      (kernel_radius_le_one hb hK)).trans_lt
      ((singleRadius_small hb hl hl' hg hd hs hi').trans_lt (by norm_num))
  have hD := (mul_pos hl hb').trans_le ((le_div_iff₀ hb').mp hl')
  refine familySelfStress_price hb hl (mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)) hT
    (mul_pos hD (mul_pos radiusMultiplier_pos (gridRadiusUpper_pos Q))).le
    (zero_le_one.trans (gridProfileLog_ge l b Q)) ?_
    (div_le_div_of_nonneg_right hn CV_pos.le) hσ hγ (singleSelfStress_weight hb hl hl' hK hg hd hs)
  refine div_nonneg (Finset.sum_nonneg fun i hi => ?_) CV_pos.le
  have h := gridRadius_pos hb' hd' Q (mem_openOrbits.mp hi).1
  have hc := CV_pos
  unfold nominal
  positivity

end Hexagon.Positive.Plain
