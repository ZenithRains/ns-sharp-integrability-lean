module

public import CriticalNS.Foundation.KernelYoung
public import CriticalNS.Foundation.BandPotential

/-!
在任意底测度上用可积密度表示源。平滑输入、单点力及混合测度具有同一核公式。
积分在单位环面上，无须测度为概率测度。卷积后空间导数只作用在核上。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ComplexConjugate

def densityCoeff (μ : Measure Torus) (f : Torus → ℝ) (k : Axis → ℤ) : ℂ :=
  ∫ y, (f y : ℂ) * mFourier (-k) y ∂μ

def densitySymbol (μ : Measure Torus) (f : Torus → ℝ) (m : (Axis → ℤ) → ℂ)
    (k : Axis → ℤ) : ℂ := m k * densityCoeff μ f k

def scalarDensity (m : (Axis → ℤ) → ℂ) (μ : Measure Torus) (f : Torus → ℝ)
    (x : Torus) : ℝ := ∫ y, kernel m (x-y) * f y ∂μ

def vectorDensity (m : (Axis → ℤ) → ℂ) (μ : Measure Torus) (u : Slice) (x : Torus) : Vec :=
  ∫ y, kernel m (x-y) • u y ∂μ

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {f : Torus → ℝ} {u : Slice}

theorem densityCoeff_dx (f : Torus → ℝ) (k : Axis → ℤ) :
    densityCoeff dx f k = mFourierCoeff (fun x => (f x : ℂ)) k :=
  (mFourierCoeff_eq_integral_dx _ _).symm

theorem densityCoeff_neg (μ : Measure Torus) (f : Torus → ℝ) (k : Axis → ℤ) :
    densityCoeff μ f (-k) = conj (densityCoeff μ f k) := by
  rw [densityCoeff, densityCoeff, ← integral_conj]
  simp only [neg_neg, mFourier_neg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

theorem densitySymbol_derivs (μ : Measure Torus) (f : Torus → ℝ)
    (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    densitySymbol μ f (derivsSymbol js m) = derivsSymbol js (densitySymbol μ f m) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [derivsSymbol, derivsSymbol, ← ih]
    funext k
    rw [densitySymbol, derivSymbol, derivSymbol, densitySymbol, mul_assoc]

theorem FiniteSymbol.density (hm : FiniteSymbol m) (μ : Measure Torus) (f : Torus → ℝ) :
    FiniteSymbol (densitySymbol μ f m) :=
  ⟨hm.1.subset (Function.support_mul_subset_left _ _), fun k => by
    rw [densitySymbol, densitySymbol, hm.2, densityCoeff_neg, map_mul]⟩

theorem FiniteSymbol.scalarDensity_eq (hm : FiniteSymbol m) (hf : Integrable f μ) :
    scalarDensity m μ f = kernel (densitySymbol μ f m) := by
  funext x
  apply Complex.ofReal_inj.mp
  rw [scalarDensity, hm.integral_eq_synthesis hf, (hm.density μ f).ofReal_kernel]
  rfl

theorem FiniteSymbol.scalarDensity_dx (hm : FiniteSymbol m) (hf : Integrable f dx) :
    scalarDensity m dx f = scalarMultiplier m f :=
  funext fun x => (hm.scalar_eq_integral hf x).symm

theorem FiniteSymbol.vectorDensity_dx (hm : FiniteSymbol m) (hu : Integrable u dx) :
    vectorDensity m dx u = vectorMultiplier m u :=
  funext fun x => (hm.vector_eq_integral hu x).symm

theorem vectorDensity_dirac (m : (Axis → ℤ) → ℂ) (a : Torus) (u : Slice) (x : Torus) :
    vectorDensity m (Measure.dirac a) u x = kernel m (x-a) • u a := by
  rw [vectorDensity, integral_dirac]

theorem integrable_coord (hu : Integrable u μ) (j : Axis) :
    Integrable (fun y => u y j) μ :=
  (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp hu

theorem FiniteSymbol.vectorDensity_apply (hm : FiniteSymbol m) (hu : Integrable u μ)
    (x : Torus) (j : Axis) :
    vectorDensity m μ u x j = scalarDensity m μ (fun y => u y j) x := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  change L (∫ y, kernel m (x-y) • u y ∂μ) = ∫ y, kernel m (x-y) * L (u y) ∂μ
  rw [← L.integral_comp_comm (integrable_smul_convolution hm.smooth_kernel.continuous hu x)]
  simp only [map_smul, smul_eq_mul]

theorem FiniteSymbol.smooth_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ) :
    SmoothScalar (scalarDensity m μ f) := by
  rw [hm.scalarDensity_eq hf]
  exact (hm.density μ f).smooth_kernel

theorem FiniteSymbol.smooth_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ) :
    SmoothSlice (vectorDensity m μ u) := by
  intro j
  simp_rw [hm.vectorDensity_apply hu]
  exact hm.smooth_scalarDensity (integrable_coord hu j)

theorem FiniteSymbol.coeff_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (k : Axis → ℤ) :
    mFourierCoeff (fun x => (scalarDensity m μ f x : ℂ)) k = m k * densityCoeff μ f k := by
  rw [hm.scalarDensity_eq hf, (hm.density μ f).coeff_kernel]
  rfl

theorem FiniteSymbol.coeff_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (k : Axis → ℤ) :
    sliceCoeff (vectorDensity m μ u) k = m k • fun i => densityCoeff μ (fun y => u y i) k := by
  funext i
  simp only [sliceCoeff, hm.vectorDensity_apply hu, hm.coeff_scalarDensity (integrable_coord hu i),
    Pi.smul_apply, smul_eq_mul]

theorem FiniteSymbol.partials_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (js : List Axis) :
    partials js (scalarDensity m μ f) = scalarDensity (derivsSymbol js m) μ f := by
  rw [hm.scalarDensity_eq hf, (hm.density μ f).partialXs_kernel,
    (hm.derivs js).scalarDensity_eq hf, densitySymbol_derivs]

theorem FiniteSymbol.partials_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (js : List Axis) :
    partialsSlice js (vectorDensity m μ u) = vectorDensity (derivsSymbol js m) μ u := by
  ext x i
  simp only [partialsSlice_apply, hm.vectorDensity_apply hu, (hm.derivs js).vectorDensity_apply hu,
    hm.partials_scalarDensity (integrable_coord hu i)]

theorem FiniteSymbol.integral_norm_density [SFinite μ] (hm : FiniteSymbol m) (hu : Integrable u μ) :
    (∫ x, ‖vectorDensity m μ u x‖ ∂dx) ≤ (∫ x, |kernel m x| ∂dx) * ∫ y, ‖u y‖ ∂μ :=
  integral_norm_convolution_le hm.smooth_kernel.continuous hu

theorem norm_density_of_bound (hu : Integrable u μ) {C : ℝ} (hb : ∀ x, |kernel m x| ≤ C) (x : Torus) :
    ‖vectorDensity m μ u x‖ ≤ C * ∫ y, ‖u y‖ ∂μ :=
  norm_convolution_le_of_bound hu hb x

/-- 只保留 m 所需的频率，便于对一般测度复用光滑场恒等式。 -/
def supportSymbol (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ := if m k = 0 then 0 else 1

theorem FiniteSymbol.support (hm : FiniteSymbol m) : FiniteSymbol (supportSymbol m) := by
  refine ⟨hm.1.subset (fun k hk hz => hk (by rw [supportSymbol, ite_eq_left hz])), ?_⟩
  intro k
  by_cases hk : m k = 0 <;> simp [supportSymbol, hm.2, hk]

theorem FiniteSymbol.realize_density (hm : FiniteSymbol m) (hu : Integrable u μ)
    {n : (Axis → ℤ) → ℂ} (hn : FiniteSymbol n) (hs : ∀ k, m k = 0 → n k = 0) :
    vectorDensity n μ u = vectorMultiplier n (vectorDensity (supportSymbol m) μ u) := by
  refine smoothSlice_ext_of_coeff (hn.smooth_vectorDensity hu) (hn.smooth_vector _) ?_
  intro k
  rw [hn.coeff_vectorDensity hu, hn.coeff_vector, hm.support.coeff_vectorDensity hu, supportSymbol]
  by_cases hk : m k = 0
  · rw [hs k hk, zero_smul, zero_smul]
  rw [ite_eq_right hk, one_smul]

theorem FiniteSymbol.potential_density (hm : FiniteSymbol m) (hu : Integrable u μ) :
    vectorPotential (vectorDensity m μ u) = curlX (vectorDensity (greenSymbol m) μ u) := by
  rw [hm.realize_density hu hm (fun _ h => h), hm.potential_eq_curl,
    hm.realize_density hu hm.green (fun k hk => by rw [greenSymbol, hk, zero_div])]

theorem FiniteSymbol.leray_density_apply (hm : FiniteSymbol m) (hz : m 0 = 0) (hu : Integrable u μ)
    (x : Torus) (i : Axis) :
    leray (vectorDensity m μ u) x i =
      scalarDensity m μ (fun y => u y i) x +
      ∑ j, scalarDensity (derivSymbol i (derivSymbol j (greenSymbol m))) μ (fun y => u y j) x := by
  rw [← hm.vectorDensity_apply hu, hm.realize_density hu hm (fun _ h => h),
    hm.leray_apply hz, vectorMultiplier_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (hm.green.deriv j).deriv i
  rw [← h.vectorDensity_apply hu, hm.realize_density hu h (fun k hk => by
    simp only [derivSymbol, greenSymbol, hk, zero_div, mul_zero])]
  rfl

theorem FiniteSymbol.potential_density_apply (hm : FiniteSymbol m) (hu : Integrable u μ)
    (x : Torus) (i : Axis) :
    vectorPotential (vectorDensity m μ u) x i =
      scalarDensity (derivSymbol (i+1) (greenSymbol m)) μ (fun y => u y (i+2)) x -
      scalarDensity (derivSymbol (i+2) (greenSymbol m)) μ (fun y => u y (i+1)) x := by
  rw [hm.potential_density hu, curlX_apply]
  have h (j : Axis) (k : Axis) :
      partialX j (fun y => vectorDensity (greenSymbol m) μ u y k) =
        scalarDensity (derivSymbol j (greenSymbol m)) μ (fun y => u y k) := by
    simp_rw [hm.green.vectorDensity_apply hu]
    exact hm.green.partials_scalarDensity (integrable_coord hu k) [j]
  rw [h, h]


theorem FiniteSymbol.integral_abs_density [SFinite μ] (hm : FiniteSymbol m) (hf : Integrable f μ) :
    (∫ x, |scalarDensity m μ f x| ∂dx) ≤ (∫ x, |kernel m x| ∂dx) * ∫ y, |f y| ∂μ := by
  simpa only [scalarDensity, smul_eq_mul, Real.norm_eq_abs] using
    integral_norm_convolution_le hm.smooth_kernel.continuous hf

theorem abs_density_of_bound (hf : Integrable f μ) {C : ℝ} (hb : ∀ x, |kernel m x| ≤ C) (x : Torus) :
    |scalarDensity m μ f x| ≤ C * ∫ y, |f y| ∂μ := by
  simpa only [scalarDensity, smul_eq_mul, Real.norm_eq_abs] using
    norm_convolution_le_of_bound hf hb x

theorem integral_abs_coord_le (hu : Integrable u μ) (j : Axis) :
    (∫ y, |u y j| ∂μ) ≤ ∫ y, ‖u y‖ ∂μ :=
  integral_mono (integrable_coord hu j).abs hu.norm fun y => by
    change |u y j| ≤ ‖u y‖
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _

theorem FiniteSymbol.integrable_density (hm : FiniteSymbol m) (hu : Integrable u μ) :
    Integrable (vectorDensity m μ u) dx :=
  (hm.smooth_vectorDensity hu).integrable

theorem FiniteSymbol.integral_density_zero (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) : (∫ x, vectorDensity m μ u x ∂dx) = 0 := by
  rw [hm.realize_density hu hm (fun _ h => h)]
  exact hm.integral_vector_zero hz _


end CriticalNS.Fourier
