module

public import Hexagon.FiniteMultiplier
public import Hexagon.Interpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 频率立方体上的正交投影。先对任意 L¹ 实输入建立配对恒等式，
使弱梯度的频带估计不预设 L² 可积。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Regularity

open Hexagon.Fourier MeasureTheory UnitAddTorus
open scoped Real RealInnerProductSpace ComplexConjugate

variable {f : Torus → ℝ} {u : Slice}

def cubeSymbol (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ frequencyCube n then 1 else 0

theorem cube_finite (n : ℕ) : FiniteSymbol (cubeSymbol n) := by
  refine ⟨(frequencyCube n).finite_toSet.subset ?_,?_⟩
  · intro k hk
    by_contra h
    exact hk (ite_eq_right h)
  intro k
  simp [cubeSymbol,mem_frequencyCube]

def project (n : ℕ) := vectorMultiplier (cubeSymbol n)

theorem smooth_project (n : ℕ) (u : Slice) : SmoothSlice (project n u) :=
  (cube_finite n).smooth_vector _

theorem coeff_project (n : ℕ) (u : Slice) (k : Axis → ℤ) :
    sliceCoeff (project n u) k = if k ∈ frequencyCube n then sliceCoeff u k else 0 := by
  rw [project,(cube_finite n).coeff_vector,cubeSymbol]
  split <;> simp

theorem scalar_sum (n : ℕ) (f : Torus → ℝ) (x : Torus) :
    (scalarMultiplier (cubeSymbol n) f x : ℂ) =
      ∑ k ∈ frequencyCube n, mFourierCoeff (fun z => (f z : ℂ)) k * mFourier k x := by
  refine (((cube_finite n).apply_real f).kernel_sum (s := frequencyCube n) ?_ x).trans ?_
  · exact fun k hk => by simp [cubeSymbol,hk]
  exact Finset.sum_congr rfl fun k hk => by simp [cubeSymbol,hk]

theorem scalar_inner (n : ℕ) (hf : Integrable f dx) :
    (∫ x, scalarMultiplier (cubeSymbol n) f x * f x ∂dx) =
      ∑ k ∈ frequencyCube n, ‖mFourierCoeff (fun z => (f z : ℂ)) k‖^2 := by
  let a := mFourierCoeff (fun z => (f z : ℂ))
  have h (x : Torus) :
      ((scalarMultiplier (cubeSymbol n) f x * f x : ℝ) : ℂ) =
      ∑ k ∈ frequencyCube n, a k * ((f x : ℂ) * mFourier k x) := by
    rw [Complex.ofReal_mul, scalar_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by unfold a; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [h]
  rw [integral_finsetSum _ (fun k _ => (integrable_mul_mFourier hf k).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  have hj := mFourierCoeff_eq_integral_dx (fun z => (f z : ℂ)) (-k)
  rw [neg_neg, mFourierCoeff_real_neg] at hj
  rw [← hj,Complex.sq_norm, ← Complex.mul_conj]

theorem scalar_point (n : ℕ) (f : Torus → ℝ) (x : Torus) :
    (scalarMultiplier (cubeSymbol n) f x)^2 ≤ (frequencyCube n).card *
      ∑ k ∈ frequencyCube n, ‖mFourierCoeff (fun z => (f z : ℂ)) k‖^2 := by
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, scalar_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,norm_mFourier_apply,mul_one]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (frequencyCube n) (fun _ => (1:ℝ))
    (fun k => ‖mFourierCoeff (fun z => (f z : ℂ)) k‖)


def squareMass (n : ℕ) (u : Slice) := ∑ k ∈ frequencyCube n, modeEnergy u k

theorem squareMass_nonneg (n : ℕ) (u : Slice) : 0 ≤ squareMass n u :=
  Finset.sum_nonneg fun _ _ => modeEnergy_nonneg _ _

theorem mass_inner (n : ℕ) (hu : Integrable u dx) :
    (∫ x, ⟪u x, project n u x⟫ ∂dx) = squareMass n u := by
  have hi (i : Axis) : Integrable (fun x => u x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hu
  have hh (i : Axis) : Integrable (fun x => project n u x i * u x i) dx :=
    (hi i).smul_of_top_right ((smooth_project n u i).memLp ⊤)
  simp_rw [fun x => real_inner_comm (project n u x) (u x)]
  simp only [PiLp.inner_apply,Real.inner_apply,squareMass,modeEnergy]
  rw [integral_finsetSum _ (fun i _ => hh i),Finset.sum_comm (s:=frequencyCube n)]
  exact Finset.sum_congr rfl fun i _ => scalar_inner n (hi i)

theorem mass_project (n : ℕ) (u : Slice) :
    (∫ x, ‖project n u x‖^2 ∂dx) = squareMass n u := by
  have hs := hasSum_modeEnergy ((smooth_project n u).memLp 2)
  rw [← hs.tsum_eq, tsum_eq_sum (s:= frequencyCube n)]
  · exact Finset.sum_congr rfl fun k hk => by rw [modeEnergy, coeff_project,ite_eq_left hk]; rfl
  · exact fun k hk => by simp [modeEnergy,coeff_project,hk]

theorem mass_point (n : ℕ) (u : Slice) (x : Torus) :
    ‖project n u x‖^2 ≤ (frequencyCube n).card * squareMass n u := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,squareMass,modeEnergy]
  rw [Finset.sum_comm (s:=frequencyCube n), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => scalar_point n (fun y => u y i) x


theorem project_L2 (n : ℕ) (u : Slice) :
    (eLpNorm (project n u) 2 dx).toReal = √(squareMass n u) := by
  have h := lp_rpow_eq_integral (by norm_num : (0:ℝ) < 2)
    ((smooth_project n u).memLp (ENNReal.ofReal 2))
  simp only [ENNReal.ofReal_ofNat,Real.rpow_ofNat,mass_project] at h
  rw [← h, Real.sqrt_sq ENNReal.toReal_nonneg]

theorem project_sup (n : ℕ) (u : Slice) (x : Torus) :
    ‖project n u x‖ ≤ √((frequencyCube n).card:ℝ) * √(squareMass n u) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le (mass_point n u x)

end Hexagon.Regularity
