module

public import CriticalNS.Transport.HeatProjection

/-!
投影及向量势的非负核上界。对任意可积密度的逐点卷积估计，同时给出
L¹、L∞ 两个端点，亦可转移到测试场。Leray 行估计只要求符号在零频消失。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {u v : Slice} {K : Torus → ℝ}

def potentialMajorant (m : (Axis → ℤ) → ℂ) (x : Torus) : ℝ :=
  ∑ j, |kernel (derivSymbol j (greenSymbol m)) x|

def lerayMajorant (m : (Axis → ℤ) → ℂ) (x : Torus) : ℝ :=
  |kernel m x| + ∑ j, ∑ l, |kernel (derivSymbol j (derivSymbol l (greenSymbol m))) x|

theorem potentialMajorant_nonneg (m : (Axis → ℤ) → ℂ) (x : Torus) : 0 ≤ potentialMajorant m x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lerayMajorant_nonneg (m : (Axis → ℤ) → ℂ) (x : Torus) : 0 ≤ lerayMajorant m x :=
  add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem FiniteSymbol.continuous_potentialMajorant (hm : FiniteSymbol m) :
    Continuous (potentialMajorant m) :=
  continuous_finsetSum _ fun j _ => (hm.green.deriv j).smooth_kernel.continuous.abs

theorem FiniteSymbol.continuous_lerayMajorant (hm : FiniteSymbol m) :
    Continuous (lerayMajorant m) :=
  hm.smooth_kernel.continuous.abs.add (continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun l _ => ((hm.green.deriv l).deriv j).smooth_kernel.continuous.abs)

theorem FiniteSymbol.integrable_abs_smul (hm : FiniteSymbol m) (hu : Integrable u μ) (x : Torus) :
    Integrable (fun y => |kernel m (x-y)| * ‖u y‖) μ := by
  simpa only [norm_smul, Real.norm_eq_abs] using
    (integrable_smul_convolution hm.smooth_kernel.continuous hu x).norm

theorem norm_vectorDensity_le (m : (Axis → ℤ) → ℂ) (μ : Measure Torus) (u : Slice) (x : Torus) :
    ‖vectorDensity m μ u x‖ ≤ ∫ y, |kernel m (x-y)| * ‖u y‖ ∂μ := by
  simpa only [norm_smul, Real.norm_eq_abs, vectorDensity] using
    norm_integral_le_integral_norm (μ := μ) fun y => kernel m (x-y) • u y

theorem FiniteSymbol.potential_majorized (hm : FiniteSymbol m) (hu : Integrable u μ) (x : Torus) :
    ‖vectorPotential (vectorDensity m μ u) x‖ ≤ ∫ y, potentialMajorant m (x-y) * ‖u y‖ ∂μ := by
  have h := hm.norm_mixed_potential hu 0 0 0 0 [] x
  simp only [mixedHeatSymbol, derivsSymbol, timeSymbol_zero, zero_mul, heatSymbol_zero] at h
  simp_rw [potentialMajorant, Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => (hm.green.deriv j).integrable_abs_smul hu x)]
  exact h.trans (Finset.sum_le_sum fun j _ => norm_vectorDensity_le _ _ _ _)

theorem FiniteSymbol.leray_majorized (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) (x : Torus) :
    ‖leray (vectorDensity m μ u) x‖ ≤ ∫ y, lerayMajorant m (x-y) * ‖u y‖ ∂μ := by
  have h := hm.norm_mixed_leray hz hu 0 0 0 0 [] x
  simp only [mixedHeatSymbol, derivsSymbol, timeSymbol_zero, zero_mul, heatSymbol_zero] at h
  simp_rw [lerayMajorant, add_mul, Finset.sum_mul]
  have hi (j l : Axis) := ((hm.green.deriv l).deriv j).integrable_abs_smul hu x
  have hs (j) := integrable_finsetSum (Finset.univ : Finset Axis) fun l _ => hi j l
  rw [integral_add (hm.integrable_abs_smul hu x) (integrable_finsetSum _ fun j _ => hs j),
    integral_finsetSum _ (fun j _ => hs j)]
  refine h.trans (add_le_add (norm_vectorDensity_le _ _ _ _) (Finset.sum_le_sum fun j _ => ?_))
  rw [integral_finsetSum _ (fun l _ => hi j l)]
  exact Finset.sum_le_sum fun l _ => norm_vectorDensity_le _ _ _ _

theorem integral_norm_majorized [SFinite μ] (hK : Continuous K) (hp : ∀ x, 0 ≤ K x)
    (hu : Integrable u μ) (hv : ∀ x, ‖v x‖ ≤ ∫ y, K (x-y) * ‖u y‖ ∂μ) :
    (∫ x, ‖v x‖ ∂dx) ≤ (∫ z, K z ∂dx) * ∫ y, ‖u y‖ ∂μ := by
  have hi := (integrable_smul_prod hK hu).norm.integral_prod_left
  have he := integral_norm_smul_prod hK hu
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp _)] at hi he
  rw [← he]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi (ae_of_all _ hv)

theorem norm_majorized_of_bound (hK : Continuous K) (hp : ∀ x, 0 ≤ K x)
    (hv : ∀ x, ‖v x‖ ≤ ∫ y, K (x-y) * ‖u y‖ ∂dx)
    {C : ℝ} (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖v x‖ ≤ (∫ z, K z ∂dx) * C := by
  have hb' : ∀ᵐ y ∂dx, ‖‖u y‖‖ ≤ C := by simpa only [norm_norm] using hb
  have h := norm_convolution_le hK hb' x
  simp only [abs_of_nonneg (hp _), smul_eq_mul, Real.norm_eq_abs] at h
  exact (hv x).trans ((le_abs_self _).trans h)

theorem norm_majorized_of_kernel (hu : Integrable u μ)
    (hv : ∀ x, ‖v x‖ ≤ ∫ y, K (x-y) * ‖u y‖ ∂μ)
    (hK : Continuous K) {C : ℝ} (hb : ∀ z, K z ≤ C) (x : Torus) :
    ‖v x‖ ≤ C * ∫ y, ‖u y‖ ∂μ := by
  rw [← integral_const_mul]
  exact (hv x).trans (integral_mono (integrable_smul_convolution hK hu.norm x)
    (hu.norm.const_mul _) fun y => mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))




theorem FiniteSymbol.integral_potential [SFinite μ] (hm : FiniteSymbol m) (hu : Integrable u μ) :
    (∫ x, ‖vectorPotential (vectorDensity m μ u) x‖ ∂dx) ≤
      (∫ z, potentialMajorant m z ∂dx) * ∫ y, ‖u y‖ ∂μ :=
  integral_norm_majorized hm.continuous_potentialMajorant (potentialMajorant_nonneg m) hu
    (hm.potential_majorized hu)

theorem FiniteSymbol.integral_leray [SFinite μ] (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) :
    (∫ x, ‖leray (vectorDensity m μ u) x‖ ∂dx) ≤
      (∫ z, lerayMajorant m z ∂dx) * ∫ y, ‖u y‖ ∂μ :=
  integral_norm_majorized hm.continuous_lerayMajorant (lerayMajorant_nonneg m) hu
    (hm.leray_majorized hz hu)

theorem FiniteSymbol.norm_potential_of_kernel (hm : FiniteSymbol m) (hu : Integrable u μ)
    {C : ℝ} (hb : ∀ z, potentialMajorant m z ≤ C) (x : Torus) :
    ‖vectorPotential (vectorDensity m μ u) x‖ ≤ C * ∫ y, ‖u y‖ ∂μ :=
  norm_majorized_of_kernel hu (hm.potential_majorized hu) hm.continuous_potentialMajorant hb x

theorem FiniteSymbol.norm_leray_of_kernel (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) {C : ℝ} (hb : ∀ z, lerayMajorant m z ≤ C) (x : Torus) :
    ‖leray (vectorDensity m μ u) x‖ ≤ C * ∫ y, ‖u y‖ ∂μ :=
  norm_majorized_of_kernel hu (hm.leray_majorized hz hu) hm.continuous_lerayMajorant hb x

theorem FiniteSymbol.norm_potential_of_bound (hm : FiniteSymbol m) (hu : Integrable u dx)
    {C : ℝ} (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖vectorPotential (vectorMultiplier m u) x‖ ≤ (∫ z, potentialMajorant m z ∂dx) * C := by
  rw [← hm.vectorDensity_dx hu]
  exact norm_majorized_of_bound hm.continuous_potentialMajorant (potentialMajorant_nonneg m)
    (hm.potential_majorized hu) hb x

theorem FiniteSymbol.norm_leray_of_bound (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u dx) {C : ℝ} (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖leray (vectorMultiplier m u) x‖ ≤ (∫ z, lerayMajorant m z ∂dx) * C := by
  rw [← hm.vectorDensity_dx hu]
  exact norm_majorized_of_bound hm.continuous_lerayMajorant (lerayMajorant_nonneg m)
    (hm.leray_majorized hz hu) hb x

theorem potentialMajorant_mixed (r b t : ℝ) (i : ℕ) (js : List Axis)
    (m : (Axis → ℤ) → ℂ) (x : Torus) :
    potentialMajorant (mixedHeatSymbol r b t i js m) x =
      ∑ j, |kernel (mixedHeatSymbol r b t i (j :: js) (greenSymbol m)) x| := by
  rw [potentialMajorant, ← mixedHeatSymbol_green]
  rfl

theorem lerayMajorant_mixed (r b t : ℝ) (i : ℕ) (js : List Axis)
    (m : (Axis → ℤ) → ℂ) (x : Torus) :
    lerayMajorant (mixedHeatSymbol r b t i js m) x =
      |kernel (mixedHeatSymbol r b t i js m) x| +
      ∑ j, ∑ l, |kernel (mixedHeatSymbol r b t i (j :: l :: js) (greenSymbol m)) x| := by
  rw [lerayMajorant, ← mixedHeatSymbol_green]
  rfl

theorem FiniteSymbol.integrable_abs_kernel (hm : FiniteSymbol m) :
    Integrable (fun x => |kernel m x|) dx :=
  ((hm.smooth_kernel.memLp 1).integrable le_rfl).abs

theorem FiniteSymbol.integral_potentialMajorant (hm : FiniteSymbol m)
    (r b t : ℝ) (i : ℕ) (js : List Axis) :
    (∫ x, potentialMajorant (mixedHeatSymbol r b t i js m) x ∂dx) =
      ∑ j, ∫ x, |kernel (mixedHeatSymbol r b t i (j :: js) (greenSymbol m)) x| ∂dx := by
  simp_rw [potentialMajorant_mixed]
  exact integral_finsetSum _ fun _ _ => (hm.green.mixed _ _ _ _ _).integrable_abs_kernel

theorem FiniteSymbol.integral_lerayMajorant (hm : FiniteSymbol m)
    (r b t : ℝ) (i : ℕ) (js : List Axis) :
    (∫ x, lerayMajorant (mixedHeatSymbol r b t i js m) x ∂dx) =
      (∫ x, |kernel (mixedHeatSymbol r b t i js m) x| ∂dx) +
      ∑ j, ∑ l, ∫ x, |kernel (mixedHeatSymbol r b t i (j :: l :: js) (greenSymbol m)) x| ∂dx := by
  have hi (j l : Axis) := (hm.green.mixed r b t i (j :: l :: js)).integrable_abs_kernel
  have hs (j) := integrable_finsetSum (Finset.univ : Finset Axis) fun l _ => hi j l
  simp_rw [lerayMajorant_mixed]
  rw [integral_add (hm.mixed _ _ _ _ _).integrable_abs_kernel
    (integrable_finsetSum _ fun j _ => hs j), integral_finsetSum _ (fun j _ => hs j)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun l _ => hi j l)


end CriticalNS.Fourier
