module

public import CriticalNS.Correction.DampedBoxMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 零阶和一阶局部质量的共同预算

保留速度与三条方向导数在同一范数内的求和。不同交换项加权后只付
相应系数的最大值，球体积常数保留到最后一步。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory Scale
open scoped Real ENNReal

variable {D R d B P Q r : ℝ} {u : Slice}

def localBandBudget (B R d P Q : ℝ) : ℝ :=
  min (Q * bandMass B d) (π*4/3*P * (R^3 * bandPeak B d))

theorem localBandBudget_le (hB : 0 < B) (hR : 0 < R) (hd : 0 < d) (P : ℝ) (hQ : 0 ≤ Q) :
    localBandBudget B R d P Q ≤ max Q (π*4/3*P) * localMass B R d := by
  rw [localBandBudget,localMass,mul_min_of_nonneg _ _ (le_max_of_le_left hQ)]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) (bandMass_pos hB hd).le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) (bandPeak_pos hB hd).le))

theorem localBoxMass_jet (D : ℝ) (hd : 0 ≤ d) (hu : SmoothSlice u) (r : ℝ) :
    localBoxMass D r u + d * (∑ j, localBoxMass D r (physicalDiff D j u)) =
      ∫ x in {x | flatDist x 0 ≤ r}, jetMass (d/D) 1 (fun l => partialsSlice l u) x
        ∂boxVolume D⁻¹ := by
  let μ := (boxVolume D⁻¹).restrict {x | flatDist x 0 ≤ r}
  have hi (i : Axis) : Integrable (fun x => ‖physicalDiff D i u x‖) μ :=
    (smooth_integrable_finite (smooth_physicalDiff hu D i)).norm
  simp only [localBoxMass,jetMass_physical D hd]
  rw [integral_add (smooth_integrable_finite (μ := μ) hu).norm
      ((integrable_finsetSum _ fun j _ => hi j).const_mul _),
    integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]

theorem VelocityBounds.localBox_jet (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) :
    localBoxMass D (R/D) u + d * (∑ j, localBoxMass D (R/D) (physicalDiff D j u)) ≤
      localBandBudget B R d P Q := by
  refine le_min ?_ ?_
  · refine le_trans ?_ (h.one_mass hD hd hQ)
    exact add_le_add (localBoxMass_le hD h.smooth _)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        localBoxMass_le hD (smooth_physicalDiff h.smooth D j) _) hd.le)
  have ht := τ_pos hB
  have hp := jetMass_le_top hD hd.le h.smooth (by positivity)
    ((sliceNorm_mono D le_rfl (by decide : 1 ≤ 2) ∞ u).trans h.top)
  rw [localBoxMass_jet D hd.le h.smooth]
  refine (integral_mono_of_nonneg
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (integrable_const _) (.of_forall hp)).trans_eq ?_
  rw [setIntegral_const,Scheme.box_ball hD hR.le hs,smul_eq_mul,bandPeak]
  ring

theorem VelocityBounds.localBox_linear (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) {A : ℝ} (hA : 0 ≤ A) (C : ℝ) :
    A * localBoxMass D (R/D) u + C * (∑ j, localBoxMass D (R/D) (physicalDiff D j u)) ≤
      max A (C/d) * localBandBudget B R d P Q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.localBox_jet hD hd hB hP hQ hR hs)
    (le_max_of_le_left hA))
  rw [mul_add,← mul_assoc _ d]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (localBoxMass_nonneg _ _ _))
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp (le_max_right _ _))
      (Finset.sum_nonneg fun _ _ => localBoxMass_nonneg _ _ _))

end CriticalNS.Damped
