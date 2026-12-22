module

public import CriticalNS.Transport.AnnularEstimates
public import CriticalNS.Transport.TorusTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
物理周期 D 的热演化。底测度 μ 是原测度沿物理坐标除以 D 后的推前，
密度 u 与质量保持不变。单位体积 Fourier 核需乘 D⁻³，向量势再乘 D。
物理 L¹ 范数乘 D³，每个空间偏导乘 D⁻¹。时间变量沿用物理单位。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real

def physicalL1 (D : ℝ) (u : Slice) : ℝ := D^3 * ∫ x, ‖u x‖ ∂dx

def physicalMixed (D : ℝ) (i : ℕ) (js : List Axis) (U : ℝ → Slice) (t : ℝ) : Slice :=
  fun x => (D^js.length)⁻¹ • iteratedDeriv i (fun s => partialsSlice js (U s) x) t

def heatBandSymbol (D d ν t : ℝ) : (Axis → ℤ) → ℂ :=
  heatSymbol (d/D) (ν/d^2*t) (bandSymbol (d/D))

def mixedBandSymbol (D d ν t : ℝ) (i : ℕ) (js : List Axis) : (Axis → ℤ) → ℂ :=
  mixedHeatSymbol (d/D) (ν/d^2) t i js (bandSymbol (d/D))

def physicalBand (D d ν : ℝ) (μ : Measure Torus) (u : Slice) (t : ℝ) : Slice :=
  (D^3)⁻¹ • vectorDensity (heatBandSymbol D d ν t) μ u

def physicalProjected (D d ν : ℝ) (μ : Measure Torus) (u : Slice) (t : ℝ) : Slice :=
  (D^3)⁻¹ • leray (vectorDensity (heatBandSymbol D d ν t) μ u)

def physicalPotential (D d ν : ℝ) (μ : Measure Torus) (u : Slice) (t : ℝ) : Slice :=
  (D/D^3) • vectorPotential (vectorDensity (heatBandSymbol D d ν t) μ u)

variable {μ : Measure Torus} {u : Slice} {D d ν t : ℝ}

theorem physicalMixed_zero (D : ℝ) (U : ℝ → Slice) (t : ℝ) :
    physicalMixed D 0 [] U t = U t := by
  funext x
  simp [physicalMixed]

theorem finite_heatBandSymbol (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) :
    FiniteSymbol (heatBandSymbol D d ν t) :=
  (finite_bandSymbol (div_pos hd hD)).heat _ _

theorem finite_mixedBandSymbol (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (i : ℕ) (js : List Axis) :
    FiniteSymbol (mixedBandSymbol D d ν t i js) :=
  (finite_bandSymbol (div_pos hd hD)).mixed _ _ _ _ _

theorem mixedBandSymbol_zero (D d ν t : ℝ) (i : ℕ) (js : List Axis) :
    mixedBandSymbol D d ν t i js 0 = 0 :=
  mixedHeatSymbol_zero_at (bandSymbol_zero _) _ _ _ _ _

theorem heatBandSymbol_zero (D d ν t : ℝ) : heatBandSymbol D d ν t 0 = 0 := by
  rw [heatBandSymbol, heatSymbol, bandSymbol_zero, smul_zero]

theorem heatBandSymbol_initial (D d ν : ℝ) : heatBandSymbol D d ν 0 = bandSymbol (d/D) := by
  rw [heatBandSymbol, mul_zero, heatSymbol_zero]

theorem heatBandSymbol_eq (hd : 0 < d) (D ν t : ℝ) (k : Axis → ℤ) :
    heatBandSymbol D d ν t k =
      Real.exp (-(frequencySquare k * (ν*t/D^2))) • bandSymbol (d/D) k := by
  rw [heatBandSymbol, div_mul_eq_mul_div, heatSymbol_physical _ _ _ _ _ hd.ne']

theorem physicalL1_smul (D a : ℝ) (u : Slice) :
    physicalL1 D (a • u) = D^3 * |a| * ∫ x, ‖u x‖ ∂dx := by
  simp only [physicalL1, Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul, mul_assoc]

theorem physicalPotential_initial (hd : 0 < d) (hD : 0 < D) (ν : ℝ) (hu : Integrable u dx) :
    physicalPotential D d ν dx u 0 = (D^3)⁻¹ • bandPotential D d u := by
  rw [physicalPotential, heatBandSymbol_initial, (finite_bandSymbol (div_pos hd hD)).vectorDensity_dx hu,
    bandPotential, smul_smul, div_eq_mul_inv D, mul_comm D]

theorem physicalPotential_curl (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ) :
    D⁻¹ • curlX (physicalPotential D d ν μ u t) = physicalProjected D d ν μ u t := by
  have h := (finite_heatBandSymbol hd hD ν t).smooth_vectorDensity hu
  rw [physicalPotential, curlX_smul (smooth_vectorPotential h), curlX_vectorPotential h,
    physicalProjected, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hD.ne']

theorem physicalPotential_coeff (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ)
    (k : Axis → ℤ) :
    sliceCoeff (physicalPotential D d ν μ u t) k =
      Real.exp (-(frequencySquare k * (ν*t/D^2))) •
        sliceCoeff (physicalPotential D d ν μ u 0) k := by
  have h := finite_heatBandSymbol hd hD ν t
  have h₀ := finite_bandSymbol (div_pos hd hD)
  rw [physicalPotential, physicalPotential, heatBandSymbol_initial, sliceCoeff_smul, sliceCoeff_smul,
    sliceCoeff_vectorPotential (h.smooth_vectorDensity hu),
    sliceCoeff_vectorPotential (h₀.smooth_vectorDensity hu), h.coeff_vectorDensity hu,
    h₀.coeff_vectorDensity hu, heatBandSymbol_eq hd, map_smul, map_smul]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem physicalMixed_band (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ)
    (i : ℕ) (js : List Axis) :
    physicalMixed D i js (physicalBand D d ν μ u) t =
      ((D^js.length)⁻¹ * (D^3)⁻¹) • vectorDensity (mixedBandSymbol D d ν t i js) μ u := by
  funext x
  simp only [physicalMixed, physicalBand, heatBandSymbol]
  rw [(finite_bandSymbol (div_pos hd hD)).mixed_smul_density hu, ← mul_smul]
  rfl

theorem physicalMixed_projected (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ)
    (i : ℕ) (js : List Axis) :
    physicalMixed D i js (physicalProjected D d ν μ u) t =
      ((D^js.length)⁻¹ * (D^3)⁻¹) • leray (vectorDensity (mixedBandSymbol D d ν t i js) μ u) := by
  funext x
  simp only [physicalMixed, physicalProjected, heatBandSymbol]
  rw [(finite_bandSymbol (div_pos hd hD)).mixed_smul_leray (bandSymbol_zero _) hu, ← mul_smul]
  rfl

theorem physicalMixed_potential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ)
    (i : ℕ) (js : List Axis) :
    physicalMixed D i js (physicalPotential D d ν μ u) t =
      ((D^js.length)⁻¹ * (D/D^3)) • vectorPotential (vectorDensity (mixedBandSymbol D d ν t i js) μ u) := by
  funext x
  simp only [physicalMixed, physicalPotential, heatBandSymbol]
  rw [(finite_bandSymbol (div_pos hd hD)).mixed_smul_potential hu, ← mul_smul]
  rfl

theorem smooth_physicalPotential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ) :
    SmoothSlice (physicalPotential D d ν μ u t) :=
  (smooth_vectorPotential ((finite_heatBandSymbol hd hD ν t).smooth_vectorDensity hu)).smul _

theorem leray_physicalPotential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ) :
    leray (physicalPotential D d ν μ u t) = physicalPotential D d ν μ u t := by
  have h := (finite_heatBandSymbol hd hD ν t).smooth_vectorDensity hu
  rw [physicalPotential, leray_smul (smooth_vectorPotential h), leray_vectorPotential h]

theorem smooth_physicalMixed_potential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ)
    (hu : Integrable u μ) (i : ℕ) (js : List Axis) :
    SmoothSlice (physicalMixed D i js (physicalPotential D d ν μ u) t) := by
  rw [physicalMixed_potential hd hD ν t hu]
  exact (smooth_vectorPotential ((finite_mixedBandSymbol hd hD ν t i js).smooth_vectorDensity hu)).smul _

theorem vectorPotential_smul (hu : SmoothSlice u) (a : ℝ) :
    vectorPotential (a • u) = a • vectorPotential u := by
  refine smoothSlice_ext_of_coeff (smooth_vectorPotential (hu.smul a))
    ((smooth_vectorPotential hu).smul a) ?_
  intro k
  rw [sliceCoeff_vectorPotential (hu.smul a), sliceCoeff_smul, sliceCoeff_smul,
    sliceCoeff_vectorPotential hu, map_smul, smul_comm]

theorem physicalL1_boxVolume (hD : 0 < D) (u : Slice) :
    physicalL1 D u = ∫ x, ‖u x‖ ∂Chart.boxVolume D⁻¹ := by
  rw [physicalL1, Chart.integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv]

theorem vectorDensity_boxVolume (hD : 0 < D) (m : (Axis → ℤ) → ℂ) (u : Slice) :
    vectorDensity m (Chart.boxVolume D⁻¹) u = D^3 • vectorDensity m dx u := by
  funext x
  rw [vectorDensity, Chart.boxVolume, inv_pow, inv_inv, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Pi.smul_apply]
  rfl

theorem physicalBand_boxVolume (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u dx) :
    physicalBand D d ν (Chart.boxVolume D⁻¹) u t = vectorMultiplier (heatBandSymbol D d ν t) u := by
  rw [physicalBand, vectorDensity_boxVolume hD, inv_smul_smul₀ (pow_ne_zero _ hD.ne'),
    (finite_heatBandSymbol hd hD ν t).vectorDensity_dx hu]

theorem physicalProjected_boxVolume (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u dx) :
    physicalProjected D d ν (Chart.boxVolume D⁻¹) u t =
      leray (vectorMultiplier (heatBandSymbol D d ν t) u) := by
  have h := finite_heatBandSymbol hd hD ν t
  rw [physicalProjected, vectorDensity_boxVolume hD, leray_smul (h.smooth_vectorDensity hu),
    inv_smul_smul₀ (pow_ne_zero _ hD.ne'), h.vectorDensity_dx hu]

theorem physicalPotential_boxVolume (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u dx) :
    physicalPotential D d ν (Chart.boxVolume D⁻¹) u t =
      D • vectorPotential (vectorMultiplier (heatBandSymbol D d ν t) u) := by
  have h := finite_heatBandSymbol hd hD ν t
  rw [physicalPotential, vectorDensity_boxVolume hD, vectorPotential_smul (h.smooth_vectorDensity hu),
    smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hD.ne'), h.vectorDensity_dx hu]

theorem physicalPotential_initial_box (hd : 0 < d) (hD : 0 < D) (ν : ℝ) (hu : Integrable u dx) :
    physicalPotential D d ν (Chart.boxVolume D⁻¹) u 0 = bandPotential D d u := by
  rw [physicalPotential_boxVolume hd hD ν 0 hu, heatBandSymbol_initial, bandPotential]


theorem sliceCoeff_sum {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ l, SmoothSlice (V l))
    (k : Axis → ℤ) : sliceCoeff (∑ l, V l) k = ∑ l, sliceCoeff (V l) k := by
  funext i
  have he (y : Torus) : (∑ l, V l y) i = ∑ l, V l y i := by
    exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun l => V l y) _
  simp only [sliceCoeff, he, Finset.sum_apply]
  exact mFourierCoeff_sum_real (f := fun l y => V l y i)
    (fun l => ((hV l i).memLp 1).integrable le_rfl) k

theorem vectorPotential_sum {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ l, SmoothSlice (V l)) :
    vectorPotential (∑ l, V l) = ∑ l, vectorPotential (V l) := by
  have hs := smoothSlice_sum Finset.univ (w := V) (fun l _ => hV l)
  have hp (l) := smooth_vectorPotential (hV l)
  refine smoothSlice_ext_of_coeff (smooth_vectorPotential hs)
    (smoothSlice_sum _ (fun l _ => hp l)) ?_
  intro k
  rw [sliceCoeff_vectorPotential hs, sliceCoeff_sum hV, map_sum, Finset.smul_sum,
    sliceCoeff_sum hp]
  exact Finset.sum_congr rfl fun l _ => (sliceCoeff_vectorPotential (hV l) k).symm

theorem vectorPotential_laplacian (hu : SmoothSlice u) :
    vectorPotential (laplacianSlice u) = laplacianSlice (vectorPotential u) := by
  rw [laplacianSlice, vectorPotential_sum (V := fun j => partialSlice j (partialSlice j u))
    (fun j => smooth_partialSlice (smooth_partialSlice hu j) j), laplacianSlice]
  exact Finset.sum_congr rfl fun j _ => by
    rw [vectorPotential_partialSlice (smooth_partialSlice hu j), vectorPotential_partialSlice hu]

theorem laplacianSlice_smul (hu : SmoothSlice u) (a : ℝ) :
    laplacianSlice (a • u) = a • laplacianSlice u := by
  rw [laplacianSlice, laplacianSlice, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [partialSlice_smul hu, partialSlice_smul (smooth_partialSlice hu j)]

theorem FiniteSymbol.timeDensity_laplacian {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hu : Integrable u μ) (r b t : ℝ) :
    vectorDensity (heatSymbol r (b*t) (timeSymbol r b 1 m)) μ u =
      (r^2*b) • laplacianSlice (vectorDensity (heatSymbol r (b*t) m) μ u) := by
  funext x
  have h := hm.hasDerivAt_vectorDensity hu r b t 0 x
  rw [timeSymbol_zero, zero_add] at h
  exact h.unique (hm.heat_equation_vectorDensity hu r b t x)

theorem physicalPotential_heat_equation (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hu : Integrable u μ) (x : Torus) :
    HasDerivAt (fun s => physicalPotential D d ν μ u s x)
      ((ν/D^2) • laplacianSlice (physicalPotential D d ν μ u t) x) t := by
  have hm := finite_bandSymbol (div_pos hd hD)
  have ht := hm.hasDerivAt_heat_potential hu (d/D) (ν/d^2) t 0 x
  have hs := (hm.heat (d/D) (ν/d^2*t)).smooth_vectorDensity hu
  have he : (d/D)^2 * (ν/d^2) = ν/D^2 := by
    rw [div_pow, div_mul_div_comm, mul_comm (D^2), mul_div_mul_left _ _ (pow_ne_zero _ hd.ne')]
  rw [timeSymbol_zero, zero_add, hm.timeDensity_laplacian hu, he,
    vectorPotential_smul (smooth_laplacianSlice hs), vectorPotential_laplacian hs,
    Pi.smul_apply] at ht
  simp only [physicalPotential, heatBandSymbol, laplacianSlice_smul (smooth_vectorPotential hs),
    Pi.smul_apply]
  rw [smul_comm]
  exact ht.const_smul (D/D^3)

end CriticalNS.Fourier
