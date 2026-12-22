module

public import CriticalNS.Foundation.DyadicBands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
第 2.2 节的频带向量势。物理周期为 D，波长为 d，核在单位环面坐标下表示。
物理旋度为 D⁻¹ • curlX，故向量势需要乘 D。先带限再取向量势允许任意输入。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ComplexConjugate

def greenSymbol (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ :=
  m k / (frequencySquare k : ℂ)

variable {m : (Axis → ℤ) → ℂ} {u : Slice} {D d : ℝ}

theorem FiniteSymbol.green (hm : FiniteSymbol m) : FiniteSymbol (greenSymbol m) := by
  refine ⟨hm.1.subset (fun k hk => ?_), fun k => by
    simp only [greenSymbol, hm.2, frequencySquare_neg, map_div₀, Complex.conj_ofReal]⟩
  exact fun hz => hk (by rw [greenSymbol, hz, zero_div])

theorem FiniteSymbol.potential_eq_curl (hm : FiniteSymbol m) (u : Slice) :
    vectorPotential (vectorMultiplier m u) = curlX (vectorMultiplier (greenSymbol m) u) := by
  refine smoothSlice_ext_of_coeff (smooth_vectorPotential (hm.smooth_vector u))
    (smooth_curlX (hm.green.smooth_vector u)) ?_
  intro k
  rw [sliceCoeff_vectorPotential (hm.smooth_vector u), sliceCoeff_curlX (hm.green.smooth_vector u),
    hm.coeff_vector, hm.green.coeff_vector, map_smul, map_smul, smul_smul, smul_smul, greenSymbol,
    div_mul_eq_mul_div, mul_div_assoc]

theorem FiniteSymbol.potential_apply (hm : FiniteSymbol m) (u : Slice) (x : Torus) (i : Axis) :
    vectorPotential (vectorMultiplier m u) x i =
      scalarMultiplier (derivSymbol (i+1) (greenSymbol m)) (fun y => u y (i+2)) x -
      scalarMultiplier (derivSymbol (i+2) (greenSymbol m)) (fun y => u y (i+1)) x := by
  rw [hm.potential_eq_curl, curlX_apply]
  simp only [vectorMultiplier_apply, hm.green.partialX_scalar]

def bandPotential (D d : ℝ) (u : Slice) : Slice :=
  D • vectorPotential (vectorMultiplier (bandSymbol (d/D)) u)

theorem smooth_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    SmoothSlice (bandPotential D d u) :=
  (smooth_vectorPotential ((finite_bandSymbol (div_pos hd hD)).smooth_vector u)).smul D

theorem integral_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    (∫ x, bandPotential D d u x ∂dx) = 0 := by
  simp only [bandPotential, Pi.smul_apply, integral_smul,
    integral_vectorPotential ((finite_bandSymbol (div_pos hd hD)).smooth_vector u), smul_zero]

theorem divergenceX_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    divergenceX (bandPotential D d u) = 0 := by
  have h := (finite_bandSymbol (div_pos hd hD)).smooth_vector u
  rw [bandPotential, divergenceX_smul (smooth_vectorPotential h), divergenceX_vectorPotential h]
  funext x
  exact mul_zero D

theorem leray_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    leray (bandPotential D d u) = bandPotential D d u :=
  leray_eq_self (integral_bandPotential hd hD u) (divergenceX_bandPotential hd hD u)

/-- 第 2.2 节中的 K_d P = K_d，投影使用零均值约定。 -/
theorem bandPotential_leray (hd : 0 < d) (hD : 0 < D) (hu : SmoothSlice u) :
    bandPotential D d (leray u) = bandPotential D d u := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, ← h.leray_vector hu, vectorPotential_leray (h.smooth_vector _)]
  rfl

/-- 物理旋度作用在 K_d 上给 P P_d。 -/
theorem curlX_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    D⁻¹ • curlX (bandPotential D d u) = leray (vectorMultiplier (bandSymbol (d/D)) u) := by
  have h := (finite_bandSymbol (div_pos hd hD)).smooth_vector u
  rw [bandPotential, curlX_smul (smooth_vectorPotential h), curlX_vectorPotential h,
    inv_smul_smul₀ hD.ne']

theorem bandPotential_curlX (hd : 0 < d) (hD : 0 < D) (hu : SmoothSlice u) :
    D⁻¹ • bandPotential D d (curlX u) = leray (vectorMultiplier (bandSymbol (d/D)) u) := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, ← h.curlX_vector hu, vectorPotential_curlX (h.smooth_vector _),
    inv_smul_smul₀ hD.ne']

theorem bandPotential_push (hd : 0 < d) (hD : 0 < D) (g : Gamma) (u : Slice) :
    bandPotential D d (push g u) = push g (bandPotential D d u) := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, h.vector_push g (bandSymbol_act _ _), vectorPotential_push (h.smooth_vector _)]
  funext x
  simp only [push, bandPotential, Pi.smul_apply, map_smul]

theorem bandPotential_translate (hd : 0 < d) (hD : 0 < D) (u : Slice) (a : Torus) :
    bandPotential D d (fun x => u (x+a)) = fun x => bandPotential D d u (x+a) := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, h.vector_translate u, vectorPotential_translate (h.smooth_vector _)]
  rfl

theorem partialSlice_smul (hu : SmoothSlice u) (c : ℝ) (j : Axis) :
    partialSlice j (c • u) = c • partialSlice j u := by
  ext x i
  simp only [partialSlice_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    partialX_const_mul (hu _)]

theorem bandPotential_partialSlice (hd : 0 < d) (hD : 0 < D) (hu : SmoothSlice u) (j : Axis) :
    bandPotential D d (partialSlice j u) = partialSlice j (bandPotential D d u) := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, h.vector_partialSlice hu, vectorPotential_partialSlice (h.smooth_vector _),
    bandPotential, partialSlice_smul (smooth_vectorPotential (h.smooth_vector _))]

theorem modeEnergy_smul (u : Slice) (c : ℝ) (k : Axis → ℤ) :
    modeEnergy (c • u) k = c^2 * modeEnergy u k := by
  simp only [modeEnergy, sliceCoeff_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem modeEnergy_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) (k : Axis → ℤ) :
    modeEnergy (bandPotential D d u) k =
      D^2 / frequencySquare k * modeEnergy (leray (vectorMultiplier (bandSymbol (d/D)) u)) k := by
  rw [bandPotential, modeEnergy_smul, modeEnergy_vectorPotential
    ((finite_bandSymbol (div_pos hd hD)).smooth_vector _), norm_poissonSymbol, div_eq_mul_inv (D^2) (frequencySquare k),
    mul_assoc]


theorem band_frequency_gap {k : Axis → ℤ}
    (hk : bandSymbol (d/D) k ≠ 0) :
    D^2 / frequencySquare k < (2*d)^2 := by
  have hD : D ≠ 0 := fun he => hk (by rw [he, div_zero, bandSymbol, mul_zero, sub_self])
  have hne : k ≠ 0 := fun h => hk (by rw [h, bandSymbol_zero])
  have h := ((bandSymbol_ne_zero_iff _ _).mp hk).1
  have hs := pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)
  rw [norm_scaledFrequency_sq] at hs
  rw [div_lt_iff₀ (frequencySquare_pos hne)]
  have hD2 := sq_pos_of_ne_zero hD
  field_simp at hs
  rw [one_lt_div hD2] at hs
  linarith

theorem modeEnergy_bandPotential_le (hd : 0 < d) (hD : 0 < D) (u : Slice) (k : Axis → ℤ) :
    modeEnergy (bandPotential D d u) k ≤
      (2*d)^2 * modeEnergy (vectorMultiplier (bandSymbol (d/D)) u) k := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [modeEnergy_bandPotential hd hD]
  refine (mul_le_mul_of_nonneg_left (modeEnergy_leray_le (h.smooth_vector u) k)
    (div_nonneg (sq_nonneg D) (frequencySquare_nonneg k))).trans ?_
  by_cases hk : bandSymbol (d/D) k = 0
  · simp only [h.modeEnergy_vector, hk, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul, mul_zero, le_refl]
  exact mul_le_mul_of_nonneg_right (band_frequency_gap hk).le (modeEnergy_nonneg _ _)

theorem integral_bandPotential_sq_le_band (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    (∫ x, ‖bandPotential D d u x‖ ^ 2 ∂dx) ≤
      (2*d)^2 * ∫ x, ‖vectorMultiplier (bandSymbol (d/D)) u x‖ ^ 2 ∂dx :=
  hasSum_le (modeEnergy_bandPotential_le hd hD u)
    (hasSum_modeEnergy ((smooth_bandPotential hd hD u).memLp 2))
    ((hasSum_modeEnergy (((finite_bandSymbol (div_pos hd hD)).smooth_vector u).memLp 2)).mul_left _)

theorem integral_bandPotential_sq_le (hd : 0 < d) (hD : 0 < D) (hu : MemLp u 2 dx) :
    (∫ x, ‖bandPotential D d u x‖ ^ 2 ∂dx) ≤ (2*d)^2 * ∫ x, ‖u x‖ ^ 2 ∂dx := by
  refine (integral_bandPotential_sq_le_band hd hD u).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  simpa only [one_pow, one_mul] using
    (finite_bandSymbol (div_pos hd hD)).integral_vector_sq_le hu (norm_bandSymbol_le _)



theorem smooth_laplacianSlice (hu : SmoothSlice u) : SmoothSlice (laplacianSlice u) :=
  smoothSlice_sum _ (w := fun j => partialSlice j (partialSlice j u))
    (fun j _ => smooth_partialSlice (smooth_partialSlice hu j) j)

theorem FiniteSymbol.laplacian_green (hm : FiniteSymbol m) (hz : m 0 = 0) (u : Slice) :
    laplacianSlice (vectorMultiplier (greenSymbol m) u) = -vectorMultiplier m u := by
  have h := hm.green.smooth_vector u
  refine smoothSlice_ext_of_coeff (smooth_laplacianSlice h)
    (fun i => ContDiff.neg (hm.smooth_vector u i)) ?_
  intro k
  rw [← neg_one_smul ℝ (vectorMultiplier m u), sliceCoeff_smul, hm.coeff_vector]
  funext i
  simp only [sliceCoeff, laplacianSlice_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_one]
  rw [mFourierCoeff_laplacianX (h i), ← frequencySquare]
  simp only [vectorMultiplier_apply, hm.green.coeff_scalar, greenSymbol]
  by_cases hk : k = 0
  · simp [hk, hz]
  have hne := Complex.ofReal_ne_zero.mpr (frequencySquare_pos hk).ne'
  field_simp

theorem FiniteSymbol.leray_apply (hm : FiniteSymbol m) (hz : m 0 = 0)
    (u : Slice) (x : Torus) (i : Axis) :
    leray (vectorMultiplier m u) x i =
      scalarMultiplier m (fun y => u y i) x +
      ∑ j, scalarMultiplier (derivSymbol i (derivSymbol j (greenSymbol m))) (fun y => u y j) x := by
  rw [← curlX_vectorPotential (hm.smooth_vector u), hm.potential_eq_curl,
    curlX_curlX (hm.green.smooth_vector u), hm.laplacian_green hz u, sub_neg_eq_add, add_comm]
  have h := hm.green.smooth_vector u
  simp only [Pi.add_apply, PiLp.add_apply, gradientX]
  unfold divergenceX
  rw [partialX_sum _ (g := fun j => partialX j (fun y => vectorMultiplier (greenSymbol m) u y j))
    (fun j _ => (h j).partialX j)]
  simp only [vectorMultiplier_apply, hm.green.partialX_scalar, (hm.green.deriv _).partialX_scalar]


end CriticalNS.Fourier
