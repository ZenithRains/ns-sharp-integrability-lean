module

public import CriticalNS.Vortex.WeightMajorant
public import CriticalNS.Transport.TorusTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 九个短平移平均的精确分解。只用概率归一化与位移上界，输出留在共同频率球。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {h Q : ℝ} {H : TensorField} {μ : Dir → Measure Torus} [∀ d, IsProbabilityMeasure (μ d)]

def travel (Q : ℝ) := allowedShift (majorantRadius Q) 36

theorem travel_pos (Q : ℝ) : 0 < travel Q := allowedShift_pos (majorantRadius_ge Q) _

def atPoint (H : TensorField) (x : Torus) : Mat := fun i j => H i j x

def densityCost (Q : ℝ) := 39 * lowCost (2*π/Q) * ∫ z, positiveKernel z

theorem exists_starts (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q))
    (hs : ∀ x i j, H i j x = H j i x)
    (hμ : ∀ d, ∀ᵐ y ∂μ d, flatDist y 0 ≤ travel Q * h) :
    ∃ m : Dir → Torus → ℝ,
      (∀ d, m d ∈ band (freqBall h (majorantRadius Q))) ∧
      (∀ d x, pathMean (μ d) (m d) x = target (majorant h Q H x) (atPoint H x) d) ∧
      (∀ d x, majorant h Q H x / 2 ≤ m d x ∧ m d x ≤ 3 * majorant h Q H x / 2) ∧
      (∀ x i j, ∑ d, pathMean (μ d) (m d) x * dyad d i j =
        H i j x + 3 * majorant h Q H x * Hill.axis i j) := by
  have hb (i j : Axis) : H i j ∈ band (freqBall h (majorantRadius Q)) := by
    refine band_mono (fun k hk => (mem_freqBall hh).mpr ?_) (hH i j)
    exact ((mem_freqBall hh).mp hk).trans (le_max_left _ _)
  have ht (d : Dir) := short_path_close hh (majorantRadius_ge Q) (majorant_nonneg hh hQ hH)
    (majorant_slow hh hQ hH) (hμ d)
  obtain ⟨m,hm,hb',he⟩ := exists_positive_weights (H := atPoint H)
    (fun d => pathMap _ (μ d)) ht (majorant_mem hh Q H) hb hs (entry_bound hh hQ hH)
  exact ⟨fun d => (m d).val, fun d => (m d).property, hm, hb', he⟩

variable {m : Dir → Torus → ℝ} {A : Torus → ℝ} {S : Finset Freq}

/-- 平移平均保持零模。非对角项在九个方向上的积分完全抵消。 -/
theorem starts_mass (hm : ∀ d, m d ∈ band S) (hs : ∀ x i j, H i j x = H j i x)
    (he : ∀ d x, pathMean (μ d) (m d) x = target (A x) (atPoint H x) d) :
    (∑ d, ∫ x, m d x ∂dx) = ∫ x, 9 * A x + ∑ i, H i i x ∂dx := by
  have hi (d : Dir) : Integrable (pathMean (μ d) (m d)) dx :=
    ((pathMean_mem_band (μ d) (hm d)).1.memLp 1).integrable le_rfl
  calc
    _ = ∑ d, ∫ x, pathMean (μ d) (m d) x ∂dx :=
      Finset.sum_congr rfl fun d _ => (pathMean_integral (μ d) (hm d)).symm
    _ = _ := by
      rw [← integral_finsetSum _ (fun d _ => hi d)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp_rw [he]
      exact target_mass (H := atPoint H x) (hs x) _

theorem starts_mass_bound (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (hs : ∀ x i j, H i j x = H j i x)
    (hm : ∀ d, m d ∈ band S) (hp : ∀ d x, 0 ≤ m d x)
    (he : ∀ d x, pathMean (μ d) (m d) x = target (majorant h Q H x) (atPoint H x) d) :
    (∑ d, ∫ x, |m d x| ∂dx) ≤ densityCost Q * tensorMass dx H := by
  have hi := ((majorant_mem hh Q H).1.memLp 1).integrable le_rfl
  have hi' : Integrable (fun x => ∑ i, H i i x) dx :=
    integrable_finsetSum _ fun i _ => ((hH i i).1.memLp 1).integrable le_rfl
  simp_rw [abs_of_nonneg (hp _ _)]
  rw [starts_mass hm hs he]
  calc
    _ ≤ ∫ x, 39/4 * majorant h Q H x ∂dx := by
      refine integral_mono ((hi.const_mul 9).add hi') (hi.const_mul _) fun x => ?_
      have htrace := target_mass_bounds (H := atPoint H x) (A := majorant h Q H x) (hs x)
        (fun i => entry_bound hh hQ hH x i i)
      rw [target_mass (H := atPoint H x) (hs x)] at htrace
      change 9 * majorant h Q H x + (∑ i, atPoint H x i i) ≤ 39/4 * majorant h Q H x
      linarith [(abs_le.mp htrace).2]
    _ = _ := by rw [integral_const_mul, integral_majorant hh, densityCost]; ring

end CriticalNS.Scheme
