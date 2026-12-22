module

public import CriticalNS.Uniqueness.RegularityTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! 在单一空间方向合并扩散项与对流项。常数只含速度 L²ᵖ 范数的平方及梯度 Lᵖ 范数。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier Set
open scoped ENNReal Topology Real RealInnerProductSpace ContDiff

variable {f g w : Slice} {p q M U N : ℝ} {j : Axis}

def flux (f : Slice) (j : Axis) : Slice := (fun x => f x j) • f

theorem double_holder (hp : 0 < p) : Real.HolderTriple (2*p) (2*p) p := by
  refine ⟨?_,by positivity,by positivity⟩
  field_simp
  ring

theorem flux_mem (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal (2*p)) dx) (j : Axis) :
    MemLp (flux f j) (ENNReal.ofReal p) dx := by
  let _ := (double_holder hp).ennrealOfReal
  exact (memLp_component hf j).smul hf

theorem flux_norm (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal (2*p)) dx) (j : Axis) :
    (eLpNorm (flux f j) (ENNReal.ofReal p) dx).toReal ≤
      (eLpNorm f (ENNReal.ofReal (2*p)) dx).toReal ^ 2 := by
  let _ := (double_holder hp).ennrealOfReal
  rw [sq,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hf.eLpNorm_ne_top) ?_
  apply (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2*p)) (q := ENNReal.ofReal (2*p))
    (memLp_component hf j).aestronglyMeasurable hf.aestronglyMeasurable).trans
  exact mul_le_mul_left (eLpNorm_mono (memLp_component hf j).aestronglyMeasurable fun x => PiLp.norm_apply_le (f x) j) _

theorem pair_partial (hf : Integrable f dx) (hg : Integrable g dx)
    (hd : WeakPartial j f g) (hw : SmoothSlice w) :
    pair f (partialSlice j w) = -pair g w := by
  rw [pair_sum hf (smooth_partialSlice hw j),pair_sum hg hw,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd i _ (hw i),neg_neg]
  rfl

def directionalPair (f w : Slice) (j : Axis) : ℝ :=
  pair f (partialSlice j (partialSlice j w)) + pair (flux f j) (partialSlice j w)

theorem directional_eq (hf : Integrable f dx) (hg : Integrable g dx)
    (hi : Integrable (flux f j) dx) (hd : WeakPartial j f g) (hw : SmoothSlice w) :
    directionalPair f w j = pair (flux f j - g) (partialSlice j w) := by
  rw [directionalPair,pair_partial hf hg hd (smooth_partialSlice hw j),
    pair_sub hi hg (smooth_partialSlice hw j),sub_eq_add_neg,add_comm]

theorem directional_le (hpq : Real.HolderConjugate p q)
    (hf : MemLp f (ENNReal.ofReal (2*p)) dx) (hU : (eLpNorm f (ENNReal.ofReal (2*p)) dx).toReal ≤ U)
    (hM : gradientControl p M f) (hw : SmoothSlice w) (j : Axis) :
    |directionalPair f w j| ≤
      (U^2+M) * (eLpNorm (partialSlice j w) (ENNReal.ofReal q) dx).toReal := by
  have hp := hpq.lt
  have h₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have h₂ : 1 ≤ ENNReal.ofReal (2*p) := by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ 2*p by linarith)
  obtain ⟨g,hd,hg,hb⟩ := hM j
  have hF := flux_mem hpq.pos hf j
  rw [directional_eq (hf.integrable h₂) (hg.integrable h₁) (hF.integrable h₁) hd hw]
  apply (integral_inner_le hpq (hF.sub hg) ((smooth_partialSlice hw j).memLp _)).trans
  exact mul_le_mul_of_nonneg_right ((sub_lp hF hg hp.le).trans
    (add_le_add ((flux_norm hpq.pos hf j).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hU _)) hb))
    ENNReal.toReal_nonneg

theorem directions_le (hpq : Real.HolderConjugate p q)
    (hf : MemLp f (ENNReal.ofReal (2*p)) dx) (hU : (eLpNorm f (ENNReal.ofReal (2*p)) dx).toReal ≤ U)
    (hM : gradientControl p M f) (hw : SmoothSlice w)
    (hN : ∀ j, (eLpNorm (partialSlice j w) (ENNReal.ofReal q) dx).toReal ≤ N) :
    |∑ j, directionalPair f w j| ≤ 3*(U^2+M)*N := by
  obtain ⟨g,_,_,hb⟩ := hM 0
  have hm : 0 ≤ M := ENNReal.toReal_nonneg.trans hb
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _j : Axis, (U^2+M)*N)
    (Finset.sum_le_sum fun j _ => (directional_le hpq hf hU hM hw j).trans
      (mul_le_mul_of_nonneg_left (hN j) (by positivity))) ?_)
  simp [Axis,mul_assoc]

end CriticalNS.Regularity
