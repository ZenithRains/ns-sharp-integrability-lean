module

public import Hexagon.GridWaveEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 单份脉冲与名义能量

把体积乘二十四，路径、时间窗和振幅不变。单份脉冲与整轨道有完全相同的
名义能量，故全部共用一个时间窗的补偿机制。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

def radiusMultiplier := (24:ℝ) ^ (1/3:ℝ)

theorem radiusMultiplier_pos : 0 < radiusMultiplier :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem radiusMultiplier_cube : radiusMultiplier ^ 3 = 24 := by
  rw [radiusMultiplier,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 24)]
  norm_num

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a U : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

def singleRadius (Q : ℝ) (d : ι → ℝ) (b : ℝ) (z : ↥J → OptionSpace ι)
    (i : GridIndex J) :=
  radiusMultiplier * gridRadius Q d b z i

theorem singleRadius_pos (hb : 0 < b) (hd : ∀ k, 0 < d k) (Q : ℝ)
    (hi : i ∈ selectedOrbits z) : 0 < singleRadius Q d b z i :=
  mul_pos radiusMultiplier_pos (gridRadius_pos hb hd Q hi)

theorem singleRadius_cube :
    singleRadius Q d b z i ^ 3 = 24 * gridRadius Q d b z i ^ 3 := by
  rw [singleRadius,mul_pow,radiusMultiplier_cube]

theorem singleRadius_lower (hb : 0 < b) (hd : ∀ k, 0 < d k) (hi : i ∈ selectedOrbits z) :
    radiusMultiplier * gridRadiusLower Q ≤ b * singleRadius Q d b z i := by
  rw [singleRadius,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gridRadius_lower hb hd hi) radiusMultiplier_pos.le

theorem singleRadius_upper (hb : 1 ≤ b) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hi : i ∈ selectedOrbits z) :
    singleRadius Q d b z i ≤ radiusMultiplier * gridRadiusUpper Q * b^(-1+γ/3) := by
  rw [singleRadius,mul_assoc]
  exact mul_le_mul_of_nonneg_left (gridRadius_upper hb hg hd hi) radiusMultiplier_pos.le

theorem singleRadius_small (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*(radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ/3))
    (hi : i ∈ selectedOrbits z) : l*singleRadius Q d b z i ≤ 1/100 := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  exact small_profile_of_radius hl (singleRadius_pos hb' hd' Q hi) hb' hl'
    (singleRadius_upper hb hg hd hi) hs

theorem singleRadius_core (hb : 1 ≤ b) (hK : K.rOut ≤ 1) (hg : 0 ≤ γ)
    (hd : ∀ k, b^(-γ) ≤ d k) (hgap : 4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ/3))
    (hi : i ∈ selectedOrbits z) : singleRadius Q d b z i * (1+K.rOut) ≤ separation b/2 := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  exact core_gap_of_radius hb' (singleRadius_pos hb' hd' Q hi) hK
    (singleRadius_upper hb hg hd hi) hgap

theorem singleAmplitude_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| * singleRadius Q d b z i^3 ≤ 24 * gridMass * τ b := by
  rw [singleRadius_cube,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (gridAmplitude_mass hb hd hm hG hi) (by norm_num)

theorem singleAmplitude_energy (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z i t ^ 2 * singleRadius Q d b z i^3 ≤ 24 * gridEnergy Q := by
  rw [singleRadius_cube,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gridAmplitude_energy hb hd hm hG hi) (by norm_num)

theorem singleAmplitude_derivative_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (hi : i ∈ selectedOrbits z) :
    |deriv (gridAmplitude Q d b m e G z i) t| * singleRadius Q d b z i^3 ≤
      24 * gridDerivative U := by
  rw [singleRadius_cube,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gridAmplitude_derivative_mass hb hd hU hL hi) (by norm_num)

theorem single_nominal (A : ℝ) :
    CV * singleRadius Q d b z i ^ 3 * A ^ 2 =
      nominal orbitCount CV (gridRadius Q d b z i) A := by
  rw [singleRadius_cube,nominal,orbitCount_eq]
  ring

def singleWave (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (t : ℝ) : Slice :=
  ∑ i ∈ selectedOrbits z, gridAmplitude Q d b m e G z i t •
    profile l (singleRadius Q d b z i) K (gridDir z i) (scaledWrap l (X i t))

theorem singleWave_open (hb : 0 < b) :
    singleWave l Q d b m e G z K X t =
      ∑ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t •
        profile l (singleRadius Q d b z i) K (gridDir z i) (scaledWrap l (X i t)) := by
  refine (Finset.sum_subset (fun _ h => (mem_openOrbits.mp h).1) ?_).symm
  intro i _ hi
  rw [gridAmplitude_off hb hi,zero_smul]

theorem singleWave_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hs : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*K.rOut < 1/2) :
    SmoothSlice (singleWave l Q d b m e G z K X t) := by
  rw [singleWave_open hb]
  exact smoothSlice_sum _ fun i hi =>
    (smooth_profile hl (singleRadius_pos hb hd Q (mem_openOrbits.mp hi).1) (hs _ hi) _ _).smul _

theorem singleWave_low (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (he : e s ≤ 6*m)
    (hn : (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) = Energy.target m (e s) (G s)^2) :
    singleWave l Q d b m e G z K X (τ b*s) = 0 := by
  rw [Energy.target_zero hm he, sq,zero_mul] at hn
  simp [singleWave,gridAmplitude_of_zero_nominal hb hd hn]

end Hexagon.Positive
