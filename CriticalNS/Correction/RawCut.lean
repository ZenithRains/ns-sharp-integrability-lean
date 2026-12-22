module

public import CriticalNS.Correction.LocalizedBounds
public import CriticalNS.Correction.LerayJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 物理尺度 h 的二阶截断估计到投影及振幅修正。
二阶输入只用于投影后的一阶估计和无对数的拉普拉斯估计。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory Damped Chart
open scoped Real

structure RawCut (D h P M : ℝ) (u : Slice) : Prop where
  smooth : SmoothSlice u
  point : ∀ l : List Axis, l.length ≤ 2 → ∀ x, ‖physicalPartial D l u x‖ ≤ P / h^l.length
  mass : ∀ l : List Axis, l.length ≤ 2 → physicalL1 D (physicalPartial D l u) ≤ M / h^l.length

def rawPeakCost (D h : ℝ) := √3 * lerayJetLog D h (√6)
def rawMassCost (D h : ℝ) := max 9 (3 * lerayJetLog D h 3)

variable {D h P M : ℝ} {u : Slice}

theorem rawPeakCost_nonneg (hh : 0 < h) (hhD : h ≤ D) : 0 ≤ rawPeakCost D h :=
  mul_nonneg (Real.sqrt_nonneg _) (lerayJetLog_nonneg hh hhD (Real.sqrt_nonneg _))

theorem rawMassCost_nonneg (D h : ℝ) : 0 ≤ rawMassCost D h :=
  le_trans (by norm_num : (0:ℝ) ≤ 9) (le_max_left _ _)

theorem RawCut.peak_nonneg (H : RawCut D h P M u) : 0 ≤ P := by
  simpa using (norm_nonneg _).trans (H.point [] (by simp) 0)

theorem RawCut.mass_nonneg (H : RawCut D h P M u) (hD : 0 < D) : 0 ≤ M := by
  simpa using (physicalL1_nonneg hD _).trans (H.mass [] (by simp))

theorem RawCut.leray_point (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D)
    (l : List Axis) (hl : l.length ≤ 1) (x : Torus) :
    ‖physicalPartial D l (leray u) x‖ ≤ lerayJetLog D h (√6) * P / h^l.length := by
  refine (leray_jet_point (V := P / h^(l.length+1)) (hh.trans_le hhD) H.smooth l (H.point l (by omega))
    (fun i => H.point (i::l) (by simp [hl])) x).trans ?_
  exact lerayPrice_le_jetLog hh hhD (Real.sqrt_nonneg _) H.peak_nonneg l.length

theorem RawCut.leray_mass (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D)
    (l : List Axis) (hl : l.length ≤ 1) :
    physicalL1 D (physicalPartial D l (leray u)) ≤ lerayJetLog D h 3 * M / h^l.length := by
  have hD := hh.trans_le hhD
  refine (leray_jet_mass (V := M / h^(l.length+1)) hD H.smooth l (H.mass l (by omega))
    (fun i => H.mass (i::l) (by simp [hl]))).trans ?_
  exact lerayPrice_le_jetLog hh hhD (by norm_num) (H.mass_nonneg hD) l.length

theorem RawCut.leray_laplace (H : RawCut D h P M u) (hD : 0 < D) :
    physicalL1 D (physicalLaplace D (leray u)) ≤ 9 * M / h^2 := by
  rw [mul_div_assoc]
  exact laplace_leray_jet_mass hD H.smooth (fun i j => H.mass [i,j] (by simp))

theorem RawCut.project (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D) :
    LocalizedBounds D h (rawPeakCost D h * P) (rawMassCost D h * M) (leray u) := by
  have hD := hh.trans_le hhD
  have hp := H.peak_nonneg
  have hm := H.mass_nonneg hD
  have hl := lerayJetLog_nonneg hh hhD (by norm_num : (0:ℝ) ≤ 3)
  have ht := lerayJetLog_nonneg hh hhD (Real.sqrt_nonneg 6)
  have hk : 3 * lerayJetLog D h 3 * M ≤ rawMassCost D h * M :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hm
  refine ⟨smooth_leray H.smooth,integral_leray H.smooth,divergenceX_leray H.smooth,
    ?_,?_,?_,?_,?_⟩
  · intro x
    have ha : 1 ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht ha) hp)
    simpa using H.leray_point hh hhD [] (by simp) x
  · intro x
    rw [rawPeakCost,mul_assoc,mul_div_assoc]
    apply norm_spatialGradient_le_columns
    intro i
    simpa only [physicalPartial_singleton,List.length_singleton,pow_one] using
      H.leray_point hh hhD [i] (by simp) x
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hl (by norm_num : (1:ℝ) ≤ 3)) hm).trans hk)
    simpa using H.leray_mass hh hhD [] (by simp)
  · refine (integral_gradient_le D hD (smooth_leray H.smooth)).trans
      (le_trans ?_ (div_le_div_of_nonneg_right hk hh.le))
    rw [mul_assoc,mul_div_assoc]
    apply directionalMass_le_columns
    intro i
    simpa only [physicalPartial_singleton,List.length_singleton,pow_one] using
      H.leray_mass hh hhD [i] (by simp)
  · exact (H.leray_laplace hD).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) (sq_nonneg _))

theorem RawCut.project_smul (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D)
    {a : ℝ} (ha : |a| ≤ 1) :
    LocalizedBounds D h (rawPeakCost D h * P) (rawMassCost D h * M) (a • leray u) :=
  (H.project hh hhD).smul (hh.trans_le hhD) hh ha

end CriticalNS.Fourier
