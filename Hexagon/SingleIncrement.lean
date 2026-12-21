module

public import Hexagon.SingleGap
public import Hexagon.SingleRestore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 单份构造的一步增量。工作单位下保留真实的修正预算和波的各个幂次。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open scoped ENNReal

variable {P C R : ℝ} {u y w : Slice}

/-- 第 2.1 节的一步增量和 Laplacian 界。P 是修正场梯度总量与 Laplacian 总量的共同系数。 -/
structure IncrementBounds (Q l b P : ℝ) (u y w : Slice) : Prop where
  correction : (∫ x, ‖spatialGradient (1/l) y x‖ ∂boxVolume (1/l)⁻¹) +
    physicalL1 (1/l) (physicalLaplace (1/l) y) ≤ P * √b
  laplace : physicalL1 (1/l) (physicalLaplace (1/l) (u+y+w)) ≤
    (1+P+2*singleLaplaceCost Q)*√b
  ltwo : eLpNorm (y+w) 2 (boxVolume l) ≤ ENNReal.ofReal 4
  top : ∀ x, ‖(y+w) x‖ ≤ (1+2*(valueTailCost greenCost*gridHeight Q)) * b^(3/2:ℝ)
  gradient : (∫ x, ‖spatialGradient (1/l) w x‖ ∂boxVolume l) ≤
    2 * (singleGradientCost Q * b^(-(1/2:ℝ)))
  gradient_top : ∀ x, ‖spatialGradient (1/l) w x‖ ≤ 2 * (gradientTailCost greenCost *
    (gridHeight Q / (radiusMultiplier*gridRadiusLower Q) * b^(5/2:ℝ)))

theorem increment_two (hy : Continuous y) (hw : Continuous w)
    (hy₂ : physicalEnergy l⁻¹ y ≤ R) (hw₂ : physicalEnergy l⁻¹ w ≤ 10+C) :
    eLpNorm (y+w) 2 (boxVolume l) ≤ ENNReal.ofReal (√R + √(10+C)) := by
  refine (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [← inv_inv l, eLpNorm_two_energy hy, eLpNorm_two_energy hw,
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hy₂))
    (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hw₂))

theorem increment_two_uniform (hy : Continuous y) (hw : Continuous w)
    (hy₂ : physicalEnergy l⁻¹ y ≤ R) (hw₂ : physicalEnergy l⁻¹ w ≤ 10+C)
    (hC : 0 ≤ C) (hb : R + 2*C ≤ 1/10) :
    eLpNorm (y+w) 2 (boxVolume l) ≤ ENNReal.ofReal 4 := by
  have hr := (physicalEnergy_nonneg _ _).trans hy₂
  have hy' : √R ≤ 1/2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have hw' : √(10+C) ≤ 7/2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  exact (increment_two hy hw hy₂ hw₂).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem single_energy_upper (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hd : ∀ k, b^(-γ₂) ≤ d k)
    (hs : 100*(D*(radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ₂/3))
    (hgap : 4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ₂/3))
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ 10) :
    physicalEnergy l⁻¹ (singleWave l Q d b m e G z K X t) ≤
      10 + singleEnergyConstant Q D 0 0 0 * b^(-(11/20:ℝ)) := by
  have h₀ : SmoothSlice (0:Slice) := fun _ => contDiff_const
  have h := singleWave_energy_rate (e := e) (u := 0) hb hl hl' hK
    (by norm_num [γ₂] : 0 ≤ γ₂) hd hs hgap hm hG hsep h₀ (by simp)
    (by ext x; simp [divergenceX,partialX]) le_rfl le_rfl le_rfl (by simp) (by norm_num [γ₂])
  rw [physicalEnergy,inv_inv,add_comm]
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans
    ((le_add_of_nonneg_left (abs_nonneg _)).trans h))).trans (add_le_add le_rfl hn)

theorem single_increment (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hd : ∀ k, b^(-γ₂) ≤ d k)
    (hs : 100*(D*(radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ₂/3))
    (hgap : 4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ₂/3))
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ 10)
    (hu : SmoothSlice u) (hy : SmoothSlice y)
    (huΔ : physicalL1 (1/l) (physicalLaplace (1/l) u) ≤ √b)
    (hyΔ : (∫ x, ‖spatialGradient (1/l) y x‖ ∂boxVolume (1/l)⁻¹) +
      physicalL1 (1/l) (physicalLaplace (1/l) y) ≤ P * √b)
    (hy₀ : ∀ x, ‖y x‖ ≤ 1) (hy₂ : physicalEnergy l⁻¹ y ≤ R)
    (hbudget : R + 2*(singleEnergyConstant Q D 0 0 0 * b^(-(11/20:ℝ))) ≤ 1/10) :
    IncrementBounds Q l b P u y (singleWave l Q d b m e G z K X t) := by
  let W := singleWave l Q d b m e G z K X t
  have hb' := zero_lt_one.trans_le hb
  have hD : 0 < D := (mul_pos hl hb').trans_le ((le_div_iff₀ hb').mp hl')
  have hw' (i) := (η_pos hb' γ₂).trans_le (hd i)
  have hk := kernel_radius_le_one hb hK
  have hr (i) (hi : i ∈ selectedOrbits z) :=
    singleRadius_small hb hl hl' (by norm_num [γ₂] : 0 ≤ γ₂) hd hs hi
  have h₀ (i) (hi : i ∈ activeOrbits Q d b m e G z t) := hr i (selected_of_active hi)
  have hw : SmoothSlice W := by
    refine singleWave_smooth hb' hl hw' ?_
    intro i hi
    have h := (mem_openOrbits.mp hi).1
    exact (mul_le_of_le_one_right (mul_pos hl (singleRadius_pos hb' hw' Q h)).le hk).trans_lt
      ((hr i h).trans_lt (by norm_num))
  have hΔ := singleWave_derivatives (X := X) hb' hl hw' hk h₀ hm hG
  have htop := singleWave_top (X := X) hb' hl hw' hk h₀ hm hG
  have he := single_energy_upper hb hl hl' hK hd hs hgap hm hG hsep hn
  have hc := singleEnergyConstant_nonneg Q hD.le (le_refl 0) (le_refl 0) (le_refl 0)
  refine ⟨hyΔ,?_,increment_two_uniform hy.continuous hw.continuous hy₂ he
    (mul_nonneg hc (Real.rpow_pos_of_pos hb' _).le) hbudget,?_,?_,?_⟩
  · have hy' := (le_add_of_nonneg_left (integral_nonneg
      (fun x => norm_nonneg (spatialGradient (1/l) y x)))).trans hyΔ
    have hw' : physicalL1 (1/l) (physicalLaplace (1/l) W) ≤
        2 * (singleLaplaceCost Q * √b) := by
      rw [physicalL1_boxVolume (one_div_pos.mpr hl),one_div,inv_inv]
      exact hΔ.2
    refine (laplace_triangle (one_div_pos.mpr hl) (hu.add hy) hw).trans
      ((add_le_add ((laplace_triangle (one_div_pos.mpr hl) hu hy).trans (add_le_add huΔ hy'))
        hw').trans_eq ?_)
    ring
  · intro x
    simp only [Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add (hy₀ x) (htop x).1).trans ?_)
    linarith [Real.one_le_rpow hb (by norm_num : (0:ℝ) ≤ 3/2)]
  · rw [one_div]
    exact hΔ.1
  · intro x
    rw [one_div]
    exact (htop x).2

theorem single_gap_scaled {E : ℝ → ℝ} {q : ℝ} (hb : 0 < b) (hl : 0 < l) (he : b*l = a)
    (hg : gap (E (timeUnit b l * t)) (a*q) (∫ x, ‖(U b l • u) x‖^2 ∂dx)) :
    gap (energyTime E b a t) q (physicalEnergy (1/l) u) := by
  subst a
  have ha := mul_pos hb hl
  rw [energyTime,mul_div_cancel_left₀ _ hb.ne',one_div,← restored_energy_slice hb hl]
  refine ⟨fun h => ?_,?_,?_⟩
  · rw [hg.1 (by linarith [(div_le_iff₀ ha).mp h]),zero_div]
  · rw [← sub_div,← show (b*l*q)/(b*l) = q from mul_div_cancel_left₀ _ ha.ne',
      min_div_div_right ha.le]
    exact div_le_div_of_nonneg_right hg.2.1 ha.le
  · rw [← sub_div,div_le_iff₀ ha]
    linarith [hg.2.2]

end Hexagon.Positive.Plain
