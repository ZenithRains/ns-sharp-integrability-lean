module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorCorrection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 跨代修正场的重标度与求和。先合并单位界，再同旧代宽核组成特征流的实际漂移。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}

def corrections (Z : Fin n → Velocity) (d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ j : Fin n, pullOld pace d g N n j (Z j) t

theorem correction_sum_bound {F : Type*} [NormedAddCommGroup F] {v : Fin n → F}
    (h : ∀ j, ‖v j‖ ≤ pace.B N j / pace.B N n) :
    ‖∑ j, v j‖ ≤ 1 - pace.B N 0 / pace.B N n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => h j)).trans ?_)
  rw [Fin.sum_univ_eq_sum_range (fun i => pace.B N i / pace.B N n)]
  exact pace.earlier_ratio_precise _ _

theorem corrections_good (h : ∀ j : Fin n, GoodCorrection (1/pace.L d g N j) (Z j))
    (hd : 0 < d) (hg : 0 ≤ g) :
    GoodCorrection (1/pace.L d g N n) (corrections pace Z d g N) := by
  have hs (t : ℝ) (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
      SmoothSlice (pullOld pace d g N n j (Z j) t) :=
    ((h j).smooth _).smul _
  have he : 1 - pace.B N 0 / pace.B N n ≤ 1 := sub_le_self _ (div_pos (pace.B_pos _ _) (pace.B_pos _ _)).le
  constructor
  · exact fun t => smoothSlice_sum _ (hs t)
  · intro x
    simp only [corrections,Finset.sum_apply,pullOld,pullVelocity,Pi.smul_apply]
    exact continuous_finsetSum _ fun j _ =>
      (((h j).continuous x).comp ((continuous_const (y := ratio pace d g N n j)).mul continuous_id)).const_smul
        (factor pace d g N n j)
  · intro t
    rw [corrections,equivariant_iff_push]
    intro a
    rw [push_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (equivariant_iff_push _).mp (equivariant_scale ((h j).equivariant _) _) a
  · intro t
    rw [corrections,divergenceX_finset (hs t)]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [pullOld,pullVelocity,divergenceX_smul ((h j).smooth _),(h j).div]
    funext x
    simp
  · intro t x
    rw [corrections,Finset.sum_apply]
    exact (correction_sum_bound (pace := pace) (fun j => ((h j).pull_ratio hd hg j.isLt.le t x).1)).trans he
  · intro t x
    rw [corrections,spatialGradient_finset (hs t),Finset.sum_apply]
    exact (correction_sum_bound (pace := pace) (fun j => ((h j).pull_ratio hd hg j.isLt.le t x).2)).trans he

end Prior
namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}

def drift (w : Fin n → SavedWave) (Z : Fin n → Velocity)
    (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  corrections pace Z d g N t + broadField pace w Q d g N t

theorem grad_add {v u : Slice} (hv : SmoothSlice v) (hu : SmoothSlice u)
    (D : ℝ) (x : Torus) :
    spatialGradient D (v + u) x = spatialGradient D v x + spatialGradient D u x := by
  ext j
  simp only [spatialGradient_apply,partialSlice_add hv hu,Pi.add_apply,PiLp.add_apply,smul_add]

theorem drift_good (hw : Valid pace w Q d g N)
    (hz : ∀ j : Fin n, GoodCorrection (1/pace.L d g N j) (Z j))
    (hd : 0 < d) (hg : 0 ≤ g) :
    let v := drift pace w Z Q d g N
    (∀ p, Continuous (fun t => v t p)) ∧ (∀ t, SmoothSlice (v t) ∧ divergenceX (v t) = 0) ∧
    (∀ t, Equivariant (v t)) ∧
    (∀ t x, ‖v t x‖ ≤ (1 + wideValue Q) * pace.B N n^((19/20:ℝ))) ∧
    (∀ t x, ‖spatialGradient (1/pace.L d g N n) (v t) x‖ ≤
      (1 + wideGradient Q) * pace.B N n^((7/5:ℝ))) := by
  have h := corrections_good (pace := pace) hz hd hg
  refine ⟨fun x => (h.continuous x).add (hw.broad_continuous hd x),?_,
    fun t => gridEquivariant_add (h.equivariant t) (hw.broad_equivariant hd t),?_,?_⟩
  · intro t
    obtain ⟨hs,h₀,_⟩ := hw.broad hd t
    exact ⟨(h.smooth t).add hs,gridSolenoidal_add (h.smooth t) hs (h.div t) h₀⟩
  · intro t x
    rw [drift,Pi.add_apply,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h.top t x).trans (Real.one_le_rpow (pace.B_ge_one _ _) (by norm_num)))
      ((hw.broad hd t).2.2 x).1)
  · intro t x
    rw [drift,grad_add (h.smooth t) (hw.broad hd t).1,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h.grad t x).trans (Real.one_le_rpow (pace.B_ge_one _ _) (by norm_num)))
      ((hw.broad hd t).2.2 x).2)

end Prior

end CriticalNS.Scheme
