module

public import CriticalNS.Iteration.GridOrbits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 固定全窗编组的扰动及每个时刻的有限表示。名义能量直接在实际选中、仍处于全窗的轨道上精确求和。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

/-- 全部选中脉冲在当前单位时间 t 的实际速度，中心是物理坐标，l 为周期的倒数。 -/
def gridWave (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (t : ℝ) : Slice :=
  ∑ i ∈ selectedOrbits z, pulseOrbit (periodVelocity (l*gridRadius Q d b z i) K)
    (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t)

theorem sum_openOrbits {F : Type*} [AddCommMonoid F] (hb : 0 < b)
    {f : GridIndex J → F} (hf : ∀ i, gridAmplitude Q d b m e G z i t = 0 → f i = 0) :
    (∑ i ∈ openOrbits b z t, f i) = ∑ j : ↥J, (f (j,false) + f (j,true)) := by
  rw [Finset.sum_subset (Finset.subset_univ (openOrbits b z t))
    (fun i _ hi => hf i (gridAmplitude_off hb hi)),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (Fintype.sum_bool _).trans (add_comm _ _)

theorem gridWave_open (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ i ∈ openOrbits b z t, pulseOrbit (periodVelocity (l*gridRadius Q d b z i) K)
        (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t) := by
  refine (Finset.sum_subset (fun _ h => (mem_openOrbits.mp h).1) ?_).symm
  intro i _ hi
  funext x
  simp [pulseOrbit,gridAmplitude_off hb hi]

theorem gridWave_copies (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ p ∈ copies (openOrbits b z t), gridAmplitude Q d b m e G z p.1 t •
        profile l (gridRadius Q d b z p.1) K (rotate p.2 (gridDir z p.1))
          (act p.2 (scaledWrap l (X p.1 t))) := by
  rw [gridWave_open hb]
  exact orbit_sum_profiles _ _ _ (fun i => gridAmplitude Q d b m e G z i t) _ _
    (fun i => scaledWrap l (X i t))

theorem gridWave_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hs : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    SmoothSlice (gridWave l Q d b m e G z K X t) := by
  rw [gridWave_copies hb]
  refine smoothSlice_sum _ (fun p hp => ?_)
  have hi := copies_mem.mp hp
  exact (smooth_profile hl (gridRadius_pos hb hd Q (mem_openOrbits.mp hi).1)
    (hs _ hi) _ _).smul _

theorem openOrbits_nominal_sum (hb : 0 < b) :
    (∑ i ∈ openOrbits b z (τ b * s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b (η b γ) (energyAt E b a) G z i (τ b * s))) =
    ∑ j : ↥J, (primaryNominal Q d b s j (kind (z j).1) +
      compensationNominal Q d b a γ E G s j (kind (z j).1)) := by
  rw [sum_openOrbits (Q := Q) (d := d) (m := η b γ) (e := energyAt E b a) (G := G) hb
    (by intro i hi; simp [hi,nominal])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gridAmplitude_primary hb]
  rfl

theorem openOrbits_nominal [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] (hb : 0 < b) (ha : 0 < a) (hd : ∀ k, 0 < d k)
    (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hs : η b γ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    {v : ℝ} (hg : gap (E (spacing b a * s)) a v)
    (hG : G s = (E (spacing b a * s)-v)/a)
    {μ : ↥(timeCells (T/spacing b a)) → Measure (Primary ι)}
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace ι}
    (hblank : ∀ j : ↥(timeCells (T/spacing b a)),
      ¬activeCell (energyAt E b a) j → μ j = Measure.dirac blank)
    (hz : ∀ j, z j ∈ (optionLaw (μ j)).support) :
    (∑ i ∈ openOrbits b z (τ b * s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b (η b γ) (energyAt E b a) G z i (τ b * s))) =
    Energy.target (η b γ) (energyAt E b a s) (G s) ^ 2 :=
  (openOrbits_nominal_sum hb).trans (grid_nominal hb ha hd Q hT hs he hg hG hblank hz)

theorem gridAmplitude_of_zero_nominal (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) = 0) (i : GridIndex J) :
    gridAmplitude Q d b m e G z i t = 0 := by
  by_cases hi : i ∈ openOrbits b z t
  · have hpos (j : GridIndex J) (hj : j ∈ openOrbits b z t) :
        0 < (orbitCount : ℝ) * CV * gridRadius Q d b z j ^ 3 :=
      mul_pos (mul_pos (by exact_mod_cast orbitCount_pos) CV_pos)
        (pow_pos (gridRadius_pos hb hd Q (mem_openOrbits.mp hj).1) _)
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (hpos j hj).le (sq_nonneg _))).mp hn i hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hpos i hi).ne')
  · exact gridAmplitude_off hb hi

theorem gridWave_of_zero (ha : ∀ i, gridAmplitude Q d b m e G z i t = 0) :
    gridWave l Q d b m e G z K X t = 0 := by
  funext x
  simp [gridWave,Finset.sum_apply,pulseOrbit,ha]

theorem gridWave_low (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (he : e s ≤ 6*m)
    (hn : (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) = Energy.target m (e s) (G s)^2) :
    gridWave l Q d b m e G z K X (τ b*s) = 0 := by
  rw [Energy.target_zero hm he, sq,zero_mul] at hn
  exact gridWave_of_zero (gridAmplitude_of_zero_nominal hb hd hn)

/-- 补偿脉冲一旦非零就出现在实际有限表示中，半径为 b⁻¹。 -/
theorem openOrbits_compensation (hb : 0 < b) (j : ℤ) (hj : j ∈ J) :
    let w := fun k => cellWeight Q d e k (selectedKind z k)
    let A := compAmp orbitCount CV (τ b) (fillValue (η b γ) e G J w s) window s j
    0 < A → ∃ i ∈ openOrbits b z (τ b*s),
      gridAmplitude Q d b (η b γ) e G z i (τ b*s) = A ∧ gridRadius Q d b z i = b⁻¹ := by
  intro w A hA
  have heq : gridAmplitude Q d b (η b γ) e G z (⟨j,hj⟩,true) (τ b*s) = A :=
    gridAmplitude_compensation hb _
  refine ⟨(⟨j,hj⟩,true),?_,heq,rfl⟩
  by_contra ho
  exact hA.ne' (heq.symm.trans (gridAmplitude_off hb ho))

end CriticalNS.Scheme
