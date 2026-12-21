module

public import Hexagon.Statement
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 欧氏空间的混合范数缩放。指数用扩展非负实数表示，无穷的倒数取零。时间积分限制在缩放映射的原像。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Euclidean

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real ContDiff

variable {r : ℝ} {s q : ℝ≥0∞}

theorem norm_dilate {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [TopologicalSpace F]
    [ContinuousENorm F] (μ : Measure X) [μ.IsAddHaarMeasure] (S : Set X) (p : ℝ≥0∞)
    (f : X → F) (hl : 0 < r) :
    eLpNorm (fun x => f (r • x)) p (μ.restrict {x | r • x ∈ S}) =
      ENNReal.ofReal (r ^ (-(Module.finrank ℝ X : ℝ) / p.toReal)) *
        eLpNorm f p (μ.restrict S) := by
  let T := fun x : X => r • x
  have hT : MeasurableEmbedding T :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hl.ne').unit).toMeasurableEquiv.measurableEmbedding
  change eLpNorm (f ∘ T) p (μ.restrict (T ⁻¹' S)) = _
  rw [← hT.eLpNorm_map_measure,← hT.restrict_map]
  have he : Measure.map T μ =
      ENNReal.ofReal ((r ^ Module.finrank ℝ X)⁻¹) • μ := by
    simpa only [abs_of_pos (inv_pos.mpr (pow_pos hl (Module.finrank ℝ X)))] using
      Measure.map_addHaar_smul μ hl.ne'
  rw [he,Measure.restrict_smul,eLpNorm_smul_measure_of_ne_zero (by positivity),smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity),one_div,ENNReal.toReal_inv,Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul hl.le, ← Real.rpow_neg hl.le,neg_div,div_eq_mul_inv]

abbrev Field := ℝ → Vec → Vec

def velocity (r : ℝ) (u : Field) : Field := fun t x => r • u (r^2*t) (r • x)

def pressure (r : ℝ) (p : ℝ → Vec → ℝ) := fun t x => r^2 * p (r^2*t) (r • x)

def mixed (s q : ℝ≥0∞) (I : Set ℝ) (u : Field) :=
  eLpNorm (fun t => eLpNorm (u t) q volume) s (volume.restrict I)

theorem space_norm (hl : 0 < r) (q : ℝ≥0∞) (u : Field) (t : ℝ) :
    eLpNorm (velocity r u t) q volume =
      ENNReal.ofReal (r ^ (1-3/q.toReal)) * eLpNorm (u (r^2*t)) q volume := by
  have he := norm_dilate volume univ q (u (r^2*t)) hl
  simp only [mem_univ,ofPred_true,Measure.restrict_univ,Vec,Axis,finrank_euclideanSpace_fin] at he
  push_cast at he
  change eLpNorm (r • (fun x => u (r^2*t) (r • x))) q volume = _
  rw [eLpNorm_const_smul,he,Real.eNorm_eq_ofReal_abs,abs_of_pos hl,← mul_assoc,
    ← ENNReal.ofReal_mul hl.le,Real.rpow_sub hl,Real.rpow_one,neg_div,
    Real.rpow_neg hl.le,div_eq_mul_inv r]

theorem mixed_norm (hl : 0 < r) (hs : 0 < s) (q : ℝ≥0∞) (I : Set ℝ) (u : Field) :
    mixed s q {t | r^2*t ∈ I} (velocity r u) =
      ENNReal.ofReal (r ^ (1-2/s.toReal-3/q.toReal)) * mixed s q I u := by
  have he := norm_dilate volume I s (fun t => eLpNorm (u t) q volume) (pow_pos hl 2)
  simp only [smul_eq_mul,Module.finrank_self, Nat.cast_one] at he
  unfold mixed
  simp_rw [space_norm hl]
  rw [eLpNorm_const_mul_ennreal_of_pos hs,he,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_two r,← Real.rpow_mul hl.le,← Real.rpow_add hl]
  ring_nf

theorem critical (hl : 0 < r) (I : Set ℝ) (u : Field) :
    mixed ∞ 3 {t | r^2*t ∈ I} (velocity r u) = mixed ∞ 3 I u := by
  rw [mixed_norm hl (by simp)]
  norm_num

end Hexagon.Euclidean
