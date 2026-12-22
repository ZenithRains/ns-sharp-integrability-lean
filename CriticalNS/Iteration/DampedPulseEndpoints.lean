module

public import CriticalNS.Iteration.SavedWave
public import CriticalNS.Iteration.GridViscosity
public import CriticalNS.Iteration.RestoreTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 保存脉冲的速度与梯度端点

只对非零的至多 48 个副本取和。能量上界直接使用每个剖面的自能，
与各中心的相对位置无关，闭窗端点也适用。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme.SavedWave

open CriticalNS.Fourier Damped Chart Pulse Hill Rotations Scale MeasureTheory
open scoped Real

variable {w : SavedWave} {Q b l : ℝ}

def peakCost (Q : ℝ) := 48 * (valueTailCost greenCost * gridHeight Q)
def slopeCost (Q : ℝ) := 48 * (gradientTailCost greenCost * (gridHeight Q / gridRadiusLower Q))

theorem peakCost_pos (Q : ℝ) : 0 < peakCost Q :=
  mul_pos (by norm_num) (mul_pos value_cost_pos (gridHeight_pos Q))

theorem slopeCost_pos (Q : ℝ) : 0 < slopeCost Q :=
  mul_pos (by norm_num) (mul_pos gradient_cost_pos (div_pos (gridHeight_pos Q) (gridRadiusLower_pos Q)))

theorem Valid.top (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) (x : Torus) :
    ‖w.wave Q b l t x‖ ≤ peakCost Q * b^(3/2:ℝ) ∧
    ‖spatialGradient l⁻¹ (w.wave Q b l t) x‖ ≤ slopeCost Q * b^(5/2:ℝ) := by
  simpa only [wave,peakCost,slopeCost,mul_assoc] using
    gridWave_top (z := w.z) (e := w.e) (X := w.path) (Q := Q) (t := t) hb hl h.bands h.kernel
      (fun i hi => h.small i (mem_openOrbits.mp (activeOrbits_subset hi)).1) h.gate h.gap x

theorem Valid.restored_top (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) (x : Torus) :
    ‖restoreVelocity b l (w.wave Q b l) t x‖ ≤ peakCost Q * (b^2/l) := by
  rw [restoreVelocity,pullVelocity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (U_pos hb hl).le]
  refine (mul_le_mul_of_nonneg_left (h.top hb hl _ x).1 (U_pos hb hl).le).trans_eq ?_
  rw [mul_left_comm,← U_peak hb,τ_rpow hb,Real.rpow_neg hb.le,inv_inv]

theorem Valid.derivatives (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    (∫ x, ‖spatialGradient l⁻¹ (w.wave Q b l t) x‖ ∂boxVolume l) ≤
      48 * gridGradientCost Q * b^(-(1/2:ℝ)) ∧
    (∫ x, ‖physicalLaplace l⁻¹ (w.wave Q b l t) x‖ ∂boxVolume l) ≤
      48 * gridLaplaceCost Q * √b := by
  simpa only [wave,mul_assoc] using
    gridWave_derivatives (z := w.z) (e := w.e) (X := w.path) (Q := Q) (t := t) hb hl
      h.bands h.kernel (fun i hi => h.small i (mem_openOrbits.mp (activeOrbits_subset hi)).1)
      h.gate h.gap

theorem Valid.smooth (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    SmoothSlice (w.wave Q b l t) := by
  rw [wave,gridWave_active_sum hb]
  exact smoothSlice_sum _ fun p _ => gridCopy_active_smooth hb hl h.bands h.kernel
    (fun i hi => h.small i (mem_openOrbits.mp (activeOrbits_subset hi)).1) p


def energyCost (Q : ℝ) :=
  gridEnergy Q * (CV + (smoothingEnergyCost + periodicEnergyCost greenCost * (1/100)^3))

theorem energyCost_pos (Q : ℝ) : 0 < energyCost Q := by
  have h₁ := greenCost_nonneg 0
  have h₂ := smoothingEnergyCost_nonneg
  have h₃ := CV_pos
  have h₄ := gridEnergy_pos Q
  unfold energyCost periodicEnergyCost
  positivity

theorem profile_self_bound {r A : ℝ} {K : Hill.Kernel} {ξ : Vec}
    (hl : 0 < l) (hr : 0 < r) (hsmall : l*r ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ gridEnergy Q) (y : Torus) :
    physicalEnergy l⁻¹ (A • profile l r K ξ y) ≤ energyCost Q := by
  have h₀ := K.rOut_pos
  have h₁ : 0 ≤ periodicEnergyCost greenCost := by
    have h := greenCost_nonneg 0
    unfold periodicEnergyCost
    positivity
  have h₂ := smoothingEnergyCost_nonneg
  have h₃ := CV_pos
  have h₄ := le_trans (le_abs_self _) (profile_energy hl hr hsmall hK hξ y A)
  rw [physicalEnergy,inv_inv]
  refine (sub_le_iff_le_add'.mp h₄).trans ?_
  rw [show CV * r^3 * A^2 = A^2 * r^3 * CV by ring,← mul_add]
  apply mul_le_mul hA _ (by positivity) (gridEnergy_pos Q).le
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_right h₂ (pow_le_one₀ h₀.le hK)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hl hr).le hsmall _) h₁

theorem Valid.energy_bound (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    √(physicalEnergy l⁻¹ (w.wave Q b l t)) ≤ 48 * √(energyCost Q) := by
  rw [wave,gridWave_active_sum hb]
  have hs := gridCopy_active_smooth (z := w.z) (m := w.m₀) (Q := Q) (e := w.e) (G := w.G)
    (X := w.path) (t := t) hb hl h.bands h.kernel
    (fun i hi => h.small i (mem_openOrbits.mp (activeOrbits_subset hi)).1)
  apply (physicalEnergy_sum (fun i => (hs i).continuous) _).trans
  refine (Finset.sum_le_card_nsmul _ _ (√(energyCost Q)) ?_).trans ?_
  · intro i _
    have hi := gridCopy_active_mem i.property
    exact Real.sqrt_le_sqrt (profile_self_bound hl (h.radius_pos hb hi) (h.small _ hi)
      h.kernel (gridCopyDir_norm _ _) (h.energy hb hi t) _)
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast activeCopies_card hb) (Real.sqrt_nonneg _)

end CriticalNS.Scheme.SavedWave
