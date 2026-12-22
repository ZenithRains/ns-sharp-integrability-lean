module

public import CriticalNS.Uniqueness.RegularityControl
public import CriticalNS.Uniqueness.RegularityAverage
public import CriticalNS.Foundation.SliceDivergence
public import CriticalNS.Foundation.KernelTest
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith

/-! 时间和空间张量积测试。先用时间连续性恢复每个时刻的无散条件。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier Set
open scoped ENNReal Topology Real RealInnerProductSpace ContDiff

variable {u : Velocity} {f g w : Slice} {ψ : ℝ → ℝ} {a : Torus → ℝ}

def pair (f w : Slice) : ℝ := ∫ x, ⟪f x,w x⟫ ∂dx

theorem inner_coords (f w : Vec) : ⟪f,w⟫ = ∑ i : Axis, f i * w i := by
  simp only [PiLp.inner_apply,Real.inner_apply]

theorem integrable_pair (hf : Integrable f dx) (hw : SmoothSlice w) :
    Integrable (fun x => ⟪f x,w x⟫) dx := by
  simp_rw [inner_coords]
  exact integrable_finsetSum _ fun i _ => integrable_test hf i (hw i)

theorem pair_sum (hf : Integrable f dx) (hw : SmoothSlice w) :
    pair f w = ∑ i, ∫ x, f x i * w x i ∂dx := by
  unfold pair
  simp_rw [inner_coords]
  exact integral_finsetSum _ fun i _ => integrable_test hf i (hw i)

theorem pair_sub (hf : Integrable f dx) (hg : Integrable g dx) (hw : SmoothSlice w) :
    pair (f-g) w = pair f w - pair g w := by
  unfold pair
  simp_rw [Pi.sub_apply,inner_sub_left]
  exact integral_sub (integrable_pair hf hw) (integrable_pair hg hw)

theorem continuous_pair {p : ℝ} (h : ContinuousLp p u) (hp : 1 ≤ p) (hw : SmoothSlice w) :
    Continuous (fun t => pair (u t) w) := by
  have hu (t : ℝ) := (h.memLp t).integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  simp_rw [pair_sum (hu _) hw]
  exact continuous_finsetSum _ fun i _ => h.scalar_pair hp (hw i) i

theorem average.test_vector (h : average ψ) (hw : SmoothSlice w) :
    Test univ (fun t x => ψ t • w x) := by
  have hs : ContDiff ℝ ∞ (fun y => w (CriticalNS.project y)) := (contDiff_piLp 2).mpr hw
  refine ⟨(h.1.comp contDiff_fst).smul (hs.comp contDiff_snd),
    tsupport ψ,h.2.1,subset_univ _,fun t ht x => ?_⟩
  simp [image_eq_zero_of_notMem_tsupport ht]

theorem test_solenoidal (ψ : ℝ → ℝ) (hw : SmoothSlice w) (hd : divergenceX w = 0) :
    SolenoidalTest (fun t x => ψ t • w x) := by
  intro t x
  simp only [PiLp.smul_apply,smul_eq_mul,partialX_const_mul (hw _),← Finset.mul_sum]
  change ψ t * divergenceX w x = 0
  rw [hd,Pi.zero_apply,mul_zero]

theorem divergence_pair {p : ℝ} (hu : SolvesOn univ u) (hc : ContinuousLp p u)
    (hp : 1 ≤ p) (ha : SmoothScalar a) (t : ℝ) : pair (u t) (gradientX a) = 0 := by
  unfold pair
  simp_rw [inner_coords]
  exact hu.solenoidal_slice hc hp t ha

theorem solenoidal_multiplier {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hf : Integrable f dx) (hd : ∀ b : Torus → ℝ, SmoothScalar b → pair f (gradientX b) = 0) :
    divergenceX (vectorMultiplier m f) = 0 := by
  funext x
  let b (y : Torus) := kernelTest m x 0 y 0
  have hb : SmoothScalar b := hm.smooth_kernelTest x 0 0
  have hder (i : Axis) (y : Torus) : partialX i b y = -kernel (derivSymbol i m) (x-y) := by
    change partialSlice i (kernelTest m x 0) y 0 = _
    rw [hm.partial_kernelTest]
    simp [kernelTest]
  rw [Pi.zero_apply,← neg_zero,← hd b hb,pair_sum hf (smooth_gradientX hb),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change partialSlice i (vectorMultiplier m f) x i = -(∫ y, f y i * partialX i b y ∂dx)
  rw [hm.partialSlice_vector,vectorMultiplier_apply,
    (hm.deriv i).scalar_eq_integral (integrable_coord hf i),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [hder,mul_neg,neg_neg,mul_comm])

theorem solenoidal_project_sub {p : ℝ} (hu : SolvesOn univ u) (hc : ContinuousLp p u)
    (hp : 1 ≤ p) (n : ℕ) (x y : ℝ) : divergenceX (project n (u y - u x)) = 0 := by
  have hi (t : ℝ) := (hc.memLp t).integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  apply solenoidal_multiplier (cube_finite n) ((hi y).sub (hi x))
  intro b hb
  rw [pair_sub (hi y) (hi x) (smooth_gradientX hb),divergence_pair hu hc hp hb,
    divergence_pair hu hc hp hb,sub_zero]

end CriticalNS.Regularity
