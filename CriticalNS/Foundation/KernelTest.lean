module

public import CriticalNS.Foundation.MeasureMultiplier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 有限 Fourier 符号的反射核测试函数、空间偏导及 Leray 投影核表示。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real RealInnerProductSpace ENNReal ComplexConjugate

variable {m : (Axis → ℤ) → ℂ}

def reflectedSymbol (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ := m (-k)

theorem FiniteSymbol.reflect (hm : FiniteSymbol m) : FiniteSymbol (reflectedSymbol m) := by
  refine ⟨hm.1.subset ?_, fun k => hm.2 (-k)⟩
  intro k hk hz
  exact hk (by rw [reflectedSymbol, hm.2, hz, map_zero])

theorem mFourier_at_neg (k : Axis → ℤ) (x : Torus) :
    mFourier k (-x) = mFourier (-k) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

theorem kernel_reflect (m : (Axis → ℤ) → ℂ) (x : Torus) :
    kernel (reflectedSymbol m) x = kernel m (-x) := by
  unfold kernel realSynthesis synthesis
  congr 1
  simpa only [reflectedSymbol, Equiv.neg_apply, neg_neg, mFourier_at_neg] using
    (Equiv.neg (Axis → ℤ)).tsum_eq (fun k => m k * mFourier k (-x))

theorem kernel_neg_symbol (m : (Axis → ℤ) → ℂ) (x : Torus) : kernel (-m) x = -kernel m x := by
  simp only [kernel, realSynthesis, synthesis, Pi.neg_apply, neg_mul, tsum_neg, Complex.neg_re]

theorem deriv_reflect (j : Axis) (m : (Axis → ℤ) → ℂ) :
    derivSymbol j (reflectedSymbol m) = -reflectedSymbol (derivSymbol j m) := by
  funext k
  simp [derivSymbol, reflectedSymbol]

theorem hessian_reflect (i j : Axis) (m : (Axis → ℤ) → ℂ) :
    derivSymbol j (derivSymbol i (greenSymbol (reflectedSymbol m))) =
      reflectedSymbol (derivSymbol i (derivSymbol j (greenSymbol m))) := by
  funext k
  simp only [derivSymbol, greenSymbol, reflectedSymbol, frequencySquare_neg, Pi.neg_apply, Int.cast_neg]
  ring

def kernelTest (m : (Axis → ℤ) → ℂ) (x : Torus) (i : Axis) : Slice :=
  fun y => kernel m (x-y) • EuclideanSpace.single i 1

theorem kernelTest_eq (m : (Axis → ℤ) → ℂ) (x : Torus) (i : Axis) :
    kernelTest m x i = vectorDensity (reflectedSymbol m) (Measure.dirac x)
      (fun _ => EuclideanSpace.single i 1) := by
  funext y
  rw [kernelTest, vectorDensity_dirac, kernel_reflect, neg_sub]

theorem FiniteSymbol.smooth_kernelTest (hm : FiniteSymbol m) (x : Torus) (i : Axis) :
    SmoothSlice (kernelTest m x i) := by
  rw [kernelTest_eq]
  exact hm.reflect.smooth_vectorDensity (integrable_const _)

theorem FiniteSymbol.partial_kernelTest (hm : FiniteSymbol m) (x : Torus) (i j : Axis) :
    partialSlice j (kernelTest m x i) = -kernelTest (derivSymbol j m) x i := by
  have hi : Integrable (fun _ => EuclideanSpace.single i (1 : ℝ)) (Measure.dirac x) :=
    integrable_const _
  have h := hm.reflect.partials_vectorDensity hi [j]
  rw [partialsSlice_cons, partialsSlice_nil, derivsSymbol, derivsSymbol, deriv_reflect] at h
  rw [kernelTest_eq, h]
  funext y
  rw [vectorDensity_dirac, kernel_neg_symbol, kernel_reflect, neg_sub, neg_smul]
  rfl

theorem FiniteSymbol.leray_kernelTest (hm : FiniteSymbol m) (hz : m 0 = 0)
    (x y : Torus) (i j : Axis) :
    leray (kernelTest m x i) y j =
      kernel m (x-y) * EuclideanSpace.single i (1:ℝ) j +
      kernel (derivSymbol i (derivSymbol j (greenSymbol m))) (x-y) := by
  have hz' : reflectedSymbol m 0 = 0 := by rw [reflectedSymbol, neg_zero, hz]
  have hi : Integrable (fun _ => EuclideanSpace.single i (1:ℝ)) (Measure.dirac x) :=
    integrable_const _
  rw [kernelTest_eq, hm.reflect.leray_density_apply hz' hi]
  simp only [scalarDensity, integral_dirac, kernel_reflect, neg_sub, hessian_reflect]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro l _ hl
    simp [hl]

theorem FiniteSymbol.partial_leray_kernelTest (hm : FiniteSymbol m)
    (x : Torus) (i j : Axis) :
    partialSlice j (leray (kernelTest m x i)) = -leray (kernelTest (derivSymbol j m) x i) := by
  rw [← leray_partialSlice (hm.smooth_kernelTest _ _), hm.partial_kernelTest,
    ← neg_one_smul ℝ (kernelTest _ _ _), leray_smul ((hm.deriv j).smooth_kernelTest _ _),
    neg_one_smul]

end CriticalNS.Fourier
