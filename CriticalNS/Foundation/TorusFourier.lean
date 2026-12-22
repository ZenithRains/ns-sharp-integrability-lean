module

public import CriticalNS.Foundation.Statement
public import CriticalNS.Foundation.Tests
import CriticalNS.Foundation.LineIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-!
单位环面的 Fourier 系数。频率用整数三元组标记，微分因子含 2π。
通过实线性泛函同时处理实部与虚部，保留实值测试函数的弱导数定义。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Set
open scoped Real ContDiff

theorem mFourier_translation (k : Axis → ℤ) (x y : Torus) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem mFourier_project (k : Axis → ℤ) (y : Axis → ℝ) :
    mFourier k (project y) =
      Complex.exp (∑ j, 2 * (π : ℂ) * Complex.I * k j * y j) := by
  simp only [mFourier, ContinuousMap.coe_mk, project, fourier_coe_apply,
    Complex.ofReal_one, div_one, Complex.exp_sum]

theorem mFourier_project_single (k : Axis → ℤ) (j : Axis) (t : ℝ) :
    mFourier k (project (Pi.single j t)) =
      Complex.exp (2 * (π : ℂ) * Complex.I * k j * t) := by
  rw [mFourier_project, Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
    Pi.single_eq_same]
  intro i _ hi
  simp [Pi.single_eq_of_ne hi]

theorem hasDerivAt_mFourier (k : Axis → ℤ) (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mFourier k (x + project (Pi.single j s)))
      (2 * (π : ℂ) * Complex.I * k j * mFourier k (x + project (Pi.single j t))) t := by
  simp_rw [mFourier_translation, mFourier_project_single]
  have h := (((hasDerivAt_id' t).ofReal_comp.const_mul
    (2 * (π : ℂ) * Complex.I * k j)).cexp).const_mul (mFourier k x)
  convert h using 1
  simp only [Complex.ofReal_one, mul_one]
  ring

theorem smooth_mFourier (k : Axis → ℤ) (L : ℂ →L[ℝ] ℝ) :
    SmoothScalar (fun x => L (mFourier k x)) := by
  unfold SmoothScalar
  simp_rw [mFourier_project]
  refine L.contDiff.comp (ContDiff.cexp (ContDiff.sum ?_))
  intro j _
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) j))

theorem partialX_mFourier (k : Axis → ℤ) (j : Axis) (L : ℂ →L[ℝ] ℝ) (x : Torus) :
    partialX j (fun y => L (mFourier k y)) x =
      L (2 * (π : ℂ) * Complex.I * k j * mFourier k x) := by
  have h := (L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_mFourier k j x 0)).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [partialX, Function.comp_def, Pi.single_zero, hzero, add_zero] using h

theorem hasDerivAt_shift {f : Torus → ℝ} (hf : SmoothScalar f)
    (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + project (Pi.single j s)))
      (partialX j f (x + project (Pi.single j t))) t := by
  have hd : Differentiable ℝ (fun s : ℝ => f (x + project (Pi.single j s))) := by
    obtain ⟨y, rfl⟩ := project_surjective x
    have hline : Differentiable ℝ (fun s : ℝ => y + s • (Pi.single j 1 : Axis → ℝ)) := by
      fun_prop
    simpa only [Function.comp_def, single_direction, project_add] using
      (ContDiff.differentiable hf (by simp)).comp hline
  have h := deriv_comp_const_add (fun s : ℝ => f (x + project (Pi.single j s))) t 0
  simp only [Pi.single_add, project_add, ← add_assoc, add_zero] at h
  rw [partialX, h]
  exact (hd t).hasDerivAt

theorem integral_partialX_zero {f : Torus → ℝ} (hf : SmoothScalar f) (j : Axis) :
    (∫ x, partialX j f x ∂dx) = 0 := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have hp : Continuous (fun t : ℝ => project (Pi.single j t)) := by
    simpa only [Function.comp_def, single_direction] using
      project_continuous.comp (show Continuous (fun t : ℝ => t • (Pi.single j 1 : Axis → ℝ))
        from continuous_id.smul continuous_const)
  exact integral_translation_deriv_zero hp.measurable ((hf.memLp 1).integrable le_rfl)
    (((hf.partialX j).memLp 1).integrable le_rfl) (hf.partialX j).continuous.measurable
    (fun x => hf.continuous.comp (continuous_const.add hp))
    (fun x => ⟨∅, finite_empty, fun t _ => hasDerivAt_shift hf j x t⟩)

theorem partialX_mul {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g)
    (j : Axis) (x : Torus) :
    partialX j (fun y => f y * g y) x = partialX j f x * g x + f x * partialX j g x := by
  have hzero : project 0 = 0 := by ext i; rfl
  have h := ((hasDerivAt_shift hf j x 0).mul (hasDerivAt_shift hg j x 0)).deriv
  simpa only [Pi.single_zero, hzero, add_zero] using! h

theorem integral_partialX_mul {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g)
    (j : Axis) :
    (∫ x, partialX j f x * g x ∂dx) = -(∫ x, f x * partialX j g x ∂dx) := by
  have hfg : SmoothScalar (fun x => f x * g x) := ContDiff.mul hf hg
  have h₁ : SmoothScalar (fun x => partialX j f x * g x) := ContDiff.mul (hf.partialX j) hg
  have h₂ : SmoothScalar (fun x => f x * partialX j g x) := ContDiff.mul hf (hg.partialX j)
  have h := integral_partialX_zero hfg j
  simp_rw [partialX_mul hf hg] at h
  rw [integral_add ((h₁.memLp 1).integrable le_rfl) ((h₂.memLp 1).integrable le_rfl)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem mFourierCoeff_eq_integral_dx (f : Torus → ℂ) (k : Axis → ℤ) :
    mFourierCoeff f k = ∫ x, f x * mFourier (-k) x ∂dx := by
  change (∫ x, mFourier (-k) x * f x ∂dx) = _
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem integrable_mul_mFourier {f : Torus → ℝ} (hf : Integrable f dx) (k : Axis → ℤ) :
    Integrable (fun x => (f x : ℂ) * mFourier k x) dx := by
  exact (Complex.ofRealCLM.integrable_comp hf).mul_bdd
    (mFourier k).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (mFourier k).norm_coe_le_norm x)

/-- 只用实标量分部积分，因此也适用于逐分量给出的弱导数。 -/
theorem integral_mul_mFourier_of_ibp {f g : Torus → ℝ} (hf : Integrable f dx)
    (hg : Integrable g dx) (j : Axis)
    (hd : ∀ ψ : Torus → ℝ, SmoothScalar ψ →
      (∫ x, g x * ψ x ∂dx) = -(∫ x, f x * partialX j ψ x ∂dx)) (k : Axis → ℤ) :
    (∫ x, (g x : ℂ) * mFourier (-k) x ∂dx) =
      (2 * (π : ℂ) * Complex.I * k j) * ∫ x, (f x : ℂ) * mFourier (-k) x ∂dx := by
  let c := 2 * (π : ℂ) * Complex.I * k j
  have h (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, (g x : ℂ) * mFourier (-k) x ∂dx) =
        L (c * ∫ x, (f x : ℂ) * mFourier (-k) x ∂dx) := by
    rw [← L.integral_comp_comm (integrable_mul_mFourier hg (-k)), ← integral_const_mul,
      ← L.integral_comp_comm ((integrable_mul_mFourier hf (-k)).const_mul c)]
    have hψ := hd _ (smooth_mFourier (-k) L)
    simp_rw [partialX_mFourier, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, map_neg,
      mul_neg, integral_neg, neg_neg] at hψ
    simp_rw [mul_left_comm c, ← Complex.real_smul, map_smul, smul_eq_mul]
    exact hψ
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem integral_partialX_mul_mFourier {f : Torus → ℝ} (hf : SmoothScalar f)
    (k : Axis → ℤ) (j : Axis) :
    (∫ x, (partialX j f x : ℂ) * mFourier (-k) x ∂dx) =
      (2 * (π : ℂ) * Complex.I * k j) * ∫ x, (f x : ℂ) * mFourier (-k) x ∂dx :=
  integral_mul_mFourier_of_ibp ((hf.memLp 1).integrable le_rfl)
    (((hf.partialX j).memLp 1).integrable le_rfl) j
    (fun _ hψ => integral_partialX_mul hf hψ j) k

theorem mFourierCoeff_partialX {f : Torus → ℝ} (hf : SmoothScalar f)
    (k : Axis → ℤ) (j : Axis) :
    mFourierCoeff (fun x => (partialX j f x : ℂ)) k =
      (2 * (π : ℂ) * Complex.I * k j) * mFourierCoeff (fun x => (f x : ℂ)) k := by
  rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx]
  exact integral_partialX_mul_mFourier hf k j

theorem mFourierCoeff_weakPartial {f g : Slice} (hf : Integrable f dx)
    (hg : Integrable g dx) {j : Axis} (hd : WeakPartial j f g) (k : Axis → ℤ) (i : Axis) :
    mFourierCoeff (fun x => (g x i : ℂ)) k =
      (2 * (π : ℂ) * Complex.I * k j) * mFourierCoeff (fun x => (f x i : ℂ)) k := by
  rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  exact integral_mul_mFourier_of_ibp (L.integrable_comp hf) (L.integrable_comp hg) j (hd i) k

theorem mFourierCoeff_sum_real {ι : Type*} [Fintype ι] {f : ι → Torus → ℝ}
    (hf : ∀ i, Integrable (f i) dx) (k : Axis → ℤ) :
    mFourierCoeff (fun x => ((∑ i, f i x : ℝ) : ℂ)) k =
      ∑ i, mFourierCoeff (fun x => (f i x : ℂ)) k := by
  simp_rw [mFourierCoeff_eq_integral_dx, Complex.ofReal_sum, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => integrable_mul_mFourier (hf i) (-k)

theorem mFourierCoeff_laplacianX {f : Torus → ℝ} (hf : SmoothScalar f) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (laplacianX f x : ℂ)) k =
      -((∑ j, (2 * π * (k j : ℝ)) ^ 2 : ℝ) : ℂ) *
        mFourierCoeff (fun x => (f x : ℂ)) k := by
  unfold laplacianX
  rw [mFourierCoeff_sum_real (f := fun j => partialX j (partialX j f))
    (fun j => (((hf.partialX j).partialX j).memLp 1).integrable le_rfl),
    Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mFourierCoeff_partialX (hf.partialX j), mFourierCoeff_partialX hf, ← mul_assoc, ← sq,
    mul_pow, mul_pow, Complex.I_sq]
  push_cast
  ring

theorem mFourierCoeff_divergence {u : Slice}
    (hu : ∀ j, SmoothScalar (fun x => u x j)) (k : Axis → ℤ) :
    mFourierCoeff (fun x => ((∑ j, partialX j (fun y => u y j) x : ℝ) : ℂ)) k =
      (2 * (π : ℂ) * Complex.I) * ∑ j, (k j : ℂ) *
        mFourierCoeff (fun x => (u x j : ℂ)) k := by
  rw [mFourierCoeff_sum_real (f := fun j => partialX j (fun y => u y j))
    (fun j => (((hu j).partialX j).memLp 1).integrable le_rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mFourierCoeff_partialX (hu j), mul_assoc]

/-- 全部系数为零时，零级数已绝对可和，故可直接调用逐点反演。 -/
theorem eq_zero_of_mFourierCoeff_eq_zero {f : Torus → ℂ} (hf : Continuous f)
    (hz : ∀ k : Axis → ℤ, mFourierCoeff f k = 0) : ∀ x, f x = 0 := by
  let F : C(Torus, ℂ) := ⟨f, hf⟩
  have h : mFourierCoeff F = 0 := funext hz
  have hs : Summable (mFourierCoeff F) := by rw [h]; exact summable_zero
  intro x
  have ht := (hasSum_mFourier_series_apply_of_summable hs x).tsum_eq.symm
  simpa only [h, Pi.zero_apply, zero_smul, tsum_zero] using! ht

theorem divergence_free_iff {u : Slice} (hu : ∀ j, SmoothScalar (fun x => u x j)) :
    (∀ x, ∑ j, partialX j (fun y => u y j) x = 0) ↔
      ∀ k : Axis → ℤ, ∑ j, (k j : ℂ) * mFourierCoeff (fun x => (u x j : ℂ)) k = 0 := by
  have hc : 2 * (π : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro hd k
    have h := (mFourierCoeff_divergence hu k).symm
    simp_rw [hd] at h
    exact (mul_eq_zero.mp (by simpa [mFourierCoeff_eq_integral_dx] using h)).resolve_left hc
  · intro hz x
    have hd : Continuous (fun x => ((∑ j, partialX j (fun y => u y j) x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun j _ => ((hu j).partialX j).continuous)
    apply Complex.ofReal_eq_zero.mp
    apply eq_zero_of_mFourierCoeff_eq_zero hd _ x
    intro k
    rw [mFourierCoeff_divergence hu, hz k, mul_zero]

theorem solenoidalTest_iff {I : Set ℝ} {φ : Velocity} (hφ : Test I φ) :
    SolenoidalTest φ ↔
      ∀ t (k : Axis → ℤ), ∑ j, (k j : ℂ) * mFourierCoeff (fun x => (φ t x j : ℂ)) k = 0 := by
  apply forall_congr'
  intro t
  apply divergence_free_iff
  exact fun j => (hφ.component j).1.comp (contDiff_const.prodMk contDiff_id)

theorem hasDerivAt_vec {F : ℝ → Vec} {v : Vec} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => F s i) (v i) t) : HasDerivAt F v t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
  have hp : HasDerivAt (fun s => (F s).ofLp) v.ofLp t := hasDerivAt_pi.mpr h
  exact L.hasFDerivAt.comp_hasDerivAt t hp

end CriticalNS.Fourier
