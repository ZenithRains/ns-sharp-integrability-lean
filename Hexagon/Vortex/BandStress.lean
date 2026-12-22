module

public import Hexagon.Transport.ResidualBands
public import Hexagon.Vortex.ShortPaths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
在单位环面上对残差先作投影与频带限制，再逐分量求负 Laplace 算子的逆。
物理周期 D 的散度多一个 D⁻¹，故对称梯度前的系数为 D / D³。
行散度的第二项由无散性消失。频率支撑沿用原来的开环带。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ENNReal

variable {m : (Axis → ℤ) → ℂ} {u : Slice} {F : TensorField} {μ : Measure Torus}
  {D d : ℝ} {G : Residual}

theorem partialX_add {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) (j : Axis) :
    partialX j (f+g) = partialX j f + partialX j g := by
  funext x
  have h := ((hasDerivAt_shift hf j x 0).add (hasDerivAt_shift hg j x 0)).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [Pi.single_zero, hzero, add_zero] using! h

theorem smoothTensor_smul (hF : SmoothTensor F) (c : ℝ) : SmoothTensor (c • F) :=
  fun i j => (hF i j).const_smul c

theorem tensorDiv_smul (hF : SmoothTensor F) (c : ℝ) :
    tensorDiv (c • F) = c • tensorDiv F := by
  rw [tensorDiv, tensorDiv, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => partialSlice_smul (hF.column j) c j

def symGradient (u : Slice) : TensorField :=
  fun i j => partialX j (fun x => u x i) + partialX i (fun x => u x j)

theorem smooth_symGradient (hu : SmoothSlice u) : SmoothTensor (symGradient u) :=
  fun i j => ContDiff.add ((hu i).partialX j) ((hu j).partialX i)

theorem symGradient_symmetric (u : Slice) (i j : Axis) :
    symGradient u i j = symGradient u j i := add_comm _ _

theorem symGradient_trace (u : Slice) (x : Torus) :
    (∑ i, symGradient u i i x) = 2 * divergenceX u x := by
  simp only [symGradient, Pi.add_apply, Finset.sum_add_distrib, two_mul, divergenceX]

theorem tensorDiv_symGradient (hu : SmoothSlice u) :
    tensorDiv (symGradient u) = laplacianSlice u + gradientX (divergenceX u) := by
  ext x i
  change tensorDiv (symGradient u) x i = laplacianSlice u x i + partialX i (divergenceX u) x
  rw [tensorDiv_apply, laplacianSlice_apply]
  unfold divergenceX laplacianX
  rw [partialX_sum _ (g := fun j => partialX j (fun y => u y j))
    (fun j _ => (hu j).partialX j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symGradient, partialX_add ((hu i).partialX j) ((hu j).partialX i), Pi.add_apply,
    partialX_comm (hu j) j i]

theorem FiniteSymbol.laplacian_green_density (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) :
    laplacianSlice (vectorDensity (greenSymbol m) μ u) = -vectorDensity m μ u := by
  rw [hm.realize_density hu hm.green (fun _ hk => by rw [greenSymbol, hk, zero_div]),
    hm.laplacian_green hz, ← hm.realize_density hu hm (fun _ hk => hk)]

theorem greenSymbol_zero (m : (Axis → ℤ) → ℂ) : greenSymbol m 0 = 0 := by
  simp [greenSymbol, frequencySquare]

theorem FiniteSymbol.laplacian_green_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : laplacianSlice (hm.green.residual G) = -hm.residual G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [hm.green.residual_of_force (greenSymbol_zero _) hu he, hm.residual_of_force hz hu he,
    ← leray_laplacianSlice (hm.green.smooth_vectorDensity hu), hm.laplacian_green_density hz hu,
    ← neg_one_smul ℝ (vectorDensity m μ u), leray_smul (hm.smooth_vectorDensity hu), neg_one_smul]

theorem FiniteSymbol.divergence_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : divergenceX (hm.residual G) = 0 := by
  rw [← hm.residual_projected hz h, divergenceX_leray (hm.smooth_residual_of_force hz h)]

theorem FiniteSymbol.partials_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) (js : List Axis) :
    partialsSlice js (hm.residual G) = (hm.derivs js).residual G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [hm.residual_of_force hz hu he, (hm.derivs js).residual_of_force (derivsSymbol_zero_at hz _) hu he,
    partialsSlice_leray (hm.smooth_vectorDensity hu), hm.partials_vectorDensity hu]

theorem symGradient_smul (hu : SmoothSlice u) (a : ℝ) :
    symGradient (a • u) = a • symGradient u := by
  funext i j x
  simp only [symGradient, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply,
    partialX_const_mul (hu _), mul_add]

theorem poissonSlice_smul (hu : SmoothSlice u) (a : ℝ) :
    poissonSlice (a • u) = a • poissonSlice u := by
  ext x i
  exact congrFun (solvePoisson_const_mul (hu i) a) x

theorem poissonSlice_laplacianSlice (hu : SmoothSlice u) :
    poissonSlice (laplacianSlice u) = u - fun _ => ∫ y, u y ∂dx := by
  ext x i
  simp only [poissonSlice_apply, laplacianSlice_apply, solvePoisson_laplacianX (hu i),
    Pi.sub_apply, PiLp.sub_apply]
  rw [show (∫ y, u y ∂dx) i = ∫ y, u y i ∂dx from
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hu.integrable).symm]

theorem FiniteSymbol.green_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : hm.green.residual G = -poissonSlice (hm.residual G) := by
  have hg := hm.green.smooth_residual_of_force (greenSymbol_zero _) h
  have hi : (∫ x, hm.green.residual G x ∂dx) = 0 := by
    rw [← hm.green.residual_projected (greenSymbol_zero _) h, Hexagon.Fourier.integral_leray hg]
  have he := poissonSlice_laplacianSlice hg
  rw [hm.laplacian_green_residual hz h, hi, ← neg_one_smul ℝ (hm.residual G),
    poissonSlice_smul (hm.smooth_residual_of_force hz h), neg_one_smul] at he
  exact (sub_zero _).symm.trans he.symm

def bandStress (hd : 0 < d) (hD : 0 < D) (G : Residual) : TensorField :=
  (D/D^3) • symGradient ((finite_bandSymbol (div_pos hd hD)).green.residual G)

theorem bandStress_eq (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    bandStress hd hD G = (-D) • symGradient (poissonSlice (residualBand hd hD G)) := by
  have hm := finite_bandSymbol (div_pos hd hD)
  have hs := hm.smooth_residual_of_force (bandSymbol_zero _) h
  rw [bandStress, hm.green_residual (bandSymbol_zero _) h, ← neg_one_smul ℝ,
    symGradient_smul (smooth_poissonSlice hs), residualBand, FiniteSymbol.physicalResidual,
    poissonSlice_smul hs, symGradient_smul (smooth_poissonSlice hs), smul_smul, smul_smul]
  congr 1
  ring

theorem smooth_bandStress (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    SmoothTensor (bandStress hd hD G) :=
  smoothTensor_smul (smooth_symGradient
    ((finite_bandSymbol (div_pos hd hD)).green.smooth_residual_of_force (greenSymbol_zero _) h)) _

theorem bandStress_symmetric (hd : 0 < d) (hD : 0 < D) (G : Residual)
    (x : Torus) (i j : Axis) :
    bandStress hd hD G i j x = bandStress hd hD G j i x := by
  simp only [bandStress, Pi.smul_apply]
  rw [symGradient_symmetric _ i j]

theorem bandStress_trace (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) (x : Torus) :
    (∑ i, bandStress hd hD G i i x) = 0 := by
  have hm := finite_bandSymbol (div_pos hd hD)
  simp only [bandStress, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, symGradient_trace,
    hm.green.divergence_residual (greenSymbol_zero _) h, Pi.zero_apply, mul_zero]

theorem bandStress_div (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    D⁻¹ • tensorDiv (bandStress hd hD G) = -residualBand hd hD G := by
  have hm := finite_bandSymbol (div_pos hd hD)
  have hs := hm.green.smooth_residual_of_force (greenSymbol_zero _) h
  rw [bandStress, tensorDiv_smul (smooth_symGradient hs), tensorDiv_symGradient hs,
    hm.green.divergence_residual (greenSymbol_zero _) h, gradientX_zero, add_zero,
    hm.laplacian_green_residual (bandSymbol_zero _) h, smul_smul, div_eq_mul_inv,
    inv_mul_cancel_left₀ hD.ne', smul_neg]
  rfl

theorem FiniteSymbol.coeff_residual_zero (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) {k : Axis → ℤ} (hk : m k = 0) :
    sliceCoeff (hm.residual G) k = 0 := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  have hc : sliceCoeff (vectorDensity m μ u) k = 0 := by
    rw [hm.coeff_vectorDensity hu, hk, zero_smul]
  have h0 (i : Axis) : mFourierCoeff (fun x => (vectorDensity m μ u x i : ℂ)) k = 0 :=
    congrFun hc i
  rw [hm.residual_of_force hz hu he]
  funext i
  simp [sliceCoeff, mFourierCoeff_leray (hm.smooth_vectorDensity hu), h0]

theorem symGradient_coeff (hu : SmoothSlice u) (i j : Axis) (k : Axis → ℤ) :
    Positive.coeff (symGradient u i j) k =
      2 * (π : ℂ) * Complex.I * (k j * sliceCoeff u k i + k i * sliceCoeff u k j) := by
  rw [symGradient, Positive.coeff_add ((hu i).partialX j) ((hu j).partialX i)]
  simp only [Positive.coeff, mFourierCoeff_partialX (hu _), sliceCoeff, mul_add, mul_assoc]

theorem bandStress_coeff_zero (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞)
    {k : Axis → ℤ} (hk : bandSymbol (d/D) k = 0) (i j : Axis) :
    Positive.coeff (bandStress hd hD G i j) k = 0 := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  have hs := hm.smooth_residual_of_force (greenSymbol_zero _) h
  have hc := hm.coeff_residual_zero (greenSymbol_zero _) h
    (show greenSymbol (bandSymbol (d/D)) k = 0 by rw [greenSymbol, hk, zero_div])
  simp only [bandStress, Pi.smul_apply, Positive.coeff_smul, symGradient_coeff hs, hc,
    Pi.zero_apply, mul_zero, add_zero, smul_zero]

theorem bandStress_support (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞)
    {k : Axis → ℤ} {i j : Axis} (hk : Positive.coeff (bandStress hd hD G i j) k ≠ 0) :
    1/2 < ‖scaledFrequency (d/D) k‖ ∧ ‖scaledFrequency (d/D) k‖ < 2 :=
  (bandSymbol_ne_zero_iff _ _).mp fun he => hk (bandStress_coeff_zero hd hD h he i j)

theorem bandStress_mem (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) (i j : Axis) :
    bandStress hd hD G i j ∈ Positive.band (Positive.freqBall (d/D) 2) := by
  refine (Positive.mem_freq_band (div_pos hd hD)).mpr ⟨smooth_bandStress hd hD h i j, ?_⟩
  exact fun _ hk => by_contra fun hc => (bandStress_support hd hD h hc).2.not_ge hk.le

end Hexagon.Fourier
