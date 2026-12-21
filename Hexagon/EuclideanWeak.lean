module

public import Hexagon.EuclideanScale
public import Hexagon.WeakSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! 欧氏空间缩放下的弱 L³ 超水平集测度与拟范数尺度不变性，以及有限时间区间上混合范数的无穷端点控制。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Euclidean

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real Pointwise

variable {r : ℝ} {s q : ℝ≥0∞}

theorem superlevel_velocity (hl : 0 < r) (u : Field) (t η : ℝ) :
    volume {x : Vec | η < ‖velocity r u t x‖} =
      ENNReal.ofReal ((r ^ 3)⁻¹) * volume {y : Vec | η / r < ‖u (r ^ 2 * t) y‖} := by
  let S : Set Vec := {y : Vec | η / r < ‖u (r ^ 2 * t) y‖}
  have hset : {x : Vec | η < ‖velocity r u t x‖} = (r⁻¹ : ℝ) • S := by
    ext x
    simp only [mem_ofPred_eq, velocity, norm_smul, Real.norm_eq_abs, abs_of_pos hl,
      ← div_lt_iff₀' hl]
    constructor
    · intro hx
      exact ⟨r • x, hx, inv_smul_smul₀ hl.ne' x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [S, mem_ofPred_eq, smul_inv_smul₀ hl.ne'] using hy
  rw [hset, Measure.addHaar_smul]
  simp only [Vec, Axis, finrank_euclideanSpace_fin, inv_pow,
    abs_of_pos (inv_pos.mpr (pow_pos hl 3)), S]

theorem weakSize_velocity (hl : 0 < r) (u : Field) (t : ℝ) :
    Distribution.weakSize volume (velocity r u t) =
      Distribution.weakSize volume (u (r ^ 2 * t)) := by
  have hterm (η : ℝ) (hη : 0 < η) :
      ENNReal.ofReal η * volume {x : Vec | η < ‖velocity r u t x‖} ^ (1 / 3 : ℝ) =
        ENNReal.ofReal (η / r) *
          volume {y : Vec | η / r < ‖u (r ^ 2 * t) y‖} ^ (1 / 3 : ℝ) := by
    rw [superlevel_velocity hl, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
    congr 1
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), inv_eq_one_div (r ^ 3),
      Real.div_rpow zero_le_one (by positivity), Real.one_rpow, ← Real.rpow_natCast r 3,
      ← Real.rpow_mul hl.le]
    norm_num
    rw [← ENNReal.ofReal_mul hη.le, ← div_eq_mul_inv]
  unfold Distribution.weakSize
  refine le_antisymm (iSup₂_le fun η hη => ?_) (iSup₂_le fun ξ hξ => ?_)
  · rw [hterm η hη]
    exact le_iSup₂_of_le (η / r) (div_pos hη hl) le_rfl
  · refine le_iSup₂_of_le (r * ξ) (mul_pos hl hξ) ?_
    rw [hterm (r * ξ) (mul_pos hl hξ), mul_div_cancel_left₀ ξ hl.ne']

theorem weak_critical (hl : 0 < r) (I : Set ℝ) (u : Field) :
    eLpNorm (fun t => Distribution.weakSize volume (velocity r u t)) ∞
      (volume.restrict {t | r ^ 2 * t ∈ I}) =
    eLpNorm (fun t => Distribution.weakSize volume (u t)) ∞ (volume.restrict I) := by
  simp_rw [weakSize_velocity hl]
  have he := norm_dilate volume I ∞ (fun t => Distribution.weakSize volume (u t)) (pow_pos hl 2)
  simp only [smul_eq_mul, Module.finrank_self, Nat.cast_one, ENNReal.toReal_top, div_zero,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul] at he
  exact he

theorem mixed_le_top (hs₀ : 0 < s) (hs : s ≠ ∞) (q : ℝ≥0∞) (I : Set ℝ) (u : Field) :
    mixed s q I u ≤ volume I ^ (1 / s.toReal) * mixed ∞ q I u := by
  let g : ℝ → ℝ≥0∞ := fun t => eLpNorm (u t) q volume
  let μ : Measure ℝ := volume.restrict I
  have hp : 0 < s.toReal := ENNReal.toReal_pos hs₀.ne' hs
  change eLpNorm g s μ ≤ volume I ^ (1 / s.toReal) * eLpNorm g ∞ μ
  by_cases hg : AEStronglyMeasurable g μ
  · simpa only [μ, ENNReal.toReal_top, div_zero, sub_zero, Measure.restrict_apply_univ,
      mul_comm] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := s) (q := ∞) le_top hg
  · have hμ : volume I ≠ 0 := by
      intro h0
      have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp (by simpa [μ] using h0)
      exact hg (hzero ▸ aestronglyMeasurable_zero_measure g)
    have hpow : volume I ^ (1 / s.toReal) ≠ 0 :=
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hμ) (one_div_nonneg.mpr hp.le)).ne'
    have htop : eLpNorm g ∞ μ = ∞ := by
      unfold eLpNorm
      exact ite_eq_right hg
    rw [htop, ENNReal.mul_top hpow]
    exact le_top

end Hexagon.Euclidean
