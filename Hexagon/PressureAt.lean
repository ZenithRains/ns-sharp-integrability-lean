module

public import Hexagon.PressureDistribution
public import Hexagon.Pairing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 逐时刻零均值空间压力。把 −Δ 的逆放在标量测试上，保留动量配对中的符号与单位环面的体积。 -/
@[expose] public section
noncomputable section
namespace Hexagon

open Hexagon.Fourier MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {v w : Slice} {φ η : Torus → ℝ} {A : ℝ}
  {I : Set ℝ} {u : Velocity} {ψ : ℝ → Torus → ℝ}

def doubleDivAt (v : Slice) (φ : Torus → ℝ) (x : Torus) : ℝ :=
  ∑ i, ∑ j, v x i * v x j * partialX j (partialX i φ) x

def pressureAt (v : Slice) (φ : Torus → ℝ) : ℝ :=
  -(∫ x, doubleDivAt v (solvePoisson φ) x ∂dx)

theorem pressureAt_eq (u : Velocity) (ψ : ℝ → Torus → ℝ) (t : ℝ) :
    pressureAt (u t) (ψ t) = ∫ x, pressurePair u ψ (t,x) ∂dx := by
  simp only [pressureAt,pressurePair,doubleDivAt,doubleDivPair,integral_neg]

theorem pressureAt_congr (hv : v =ᵐ[dx] w) (φ : Torus → ℝ) :
    pressureAt v φ = pressureAt w φ := by
  unfold pressureAt
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hv] with x hx
  simp only [doubleDivAt, hx]

theorem pressureAt_rest (hv : AtRest v) (φ : Torus → ℝ) : pressureAt v φ = 0 := by
  rw [pressureAt_congr hv]
  simp [pressureAt,doubleDivAt]

theorem pressureAt_const (v : Slice) (c : ℝ) : pressureAt v (fun _ => c) = 0 := by
  have he (x : Torus) : solvePoisson (fun _ => c) x = 0 := by
    rw [solvePoisson_kernel (show SmoothScalar (fun _ => c) from contDiff_const)]
    simp [laplacianX,partialX]
  simp [pressureAt,doubleDivAt,partialX,he]

theorem pressureAt_laplacian (v : Slice) (hφ : SmoothScalar φ) :
    pressureAt v (laplacianX φ) = -(∫ x, doubleDivAt v φ x ∂dx) := by
  simp only [pressureAt,doubleDivAt,solvePoisson_laplacianX hφ,partialX_sub_const]

theorem pressureAt_unique (p : (Torus → ℝ) → ℝ)
    (hsub : ∀ f g, SmoothScalar f → SmoothScalar g → p (fun x => f x - g x) = p f - p g)
    (hz : ∀ c, p (fun _ => c) = 0)
    (he : ∀ f, SmoothScalar f → p (laplacianX f) = -(∫ x, doubleDivAt v f x ∂dx))
    (hφ : SmoothScalar φ) : p φ = pressureAt v φ := by
  have hp := he _ (smooth_solvePoisson hφ)
  rw [laplacianX_solvePoisson hφ,hsub _ _ hφ
    (show SmoothScalar (fun _ => ∫ y, φ y ∂dx) from contDiff_const),
    hz,sub_zero] at hp
  exact hp

theorem integrable_doubleDivAt (hv : MemLp v 2 dx) (hφ : SmoothScalar φ) :
    Integrable (doubleDivAt v φ) dx :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((memLp_component hv i).mul (r := 1) (memLp_component hv j)).integrable_mul
      (((hφ.partialX i).partialX j).memLp ∞)

theorem pressureAt_sub (hv : MemLp v 2 dx) (hφ : SmoothScalar φ) (hη : SmoothScalar η) :
    pressureAt v (fun x => φ x - η x) = pressureAt v φ - pressureAt v η := by
  rw [pressureAt,pressureAt,pressureAt,← neg_sub',
    ← integral_sub (integrable_doubleDivAt hv (smooth_solvePoisson hφ))
      (integrable_doubleDivAt hv (smooth_solvePoisson hη))]
  simp only [doubleDivAt,solvePoisson_sub hφ hη,
    partialX_sub (smooth_solvePoisson hφ) (smooth_solvePoisson hη),
    partialX_sub ((smooth_solvePoisson hφ).partialX _) ((smooth_solvePoisson hη).partialX _),
    mul_sub, Finset.sum_sub_distrib]

theorem pressureAt_add (hv : MemLp v 2 dx) (hφ : SmoothScalar φ) (hη : SmoothScalar η) :
    pressureAt v (fun x => φ x + η x) = pressureAt v φ + pressureAt v η := by
  have ha : SmoothScalar (fun x => φ x + η x) := hφ.add hη
  have he := pressureAt_sub hv ha hη
  simp only [add_sub_cancel_right] at he
  exact sub_eq_iff_eq_add.mp he.symm

theorem pressureAt_const_mul (v : Slice) (hφ : SmoothScalar φ) (c : ℝ) :
    pressureAt v (fun x => c * φ x) = c * pressureAt v φ := by
  have hs := smooth_solvePoisson hφ
  simp only [pressureAt,doubleDivAt,solvePoisson_const_mul hφ,partialX_const_mul hs,
    partialX_const_mul (hs.partialX _),mul_neg,← integral_const_mul,Finset.mul_sum]
  exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _))

theorem pressureAt_abs (hv : MemLp v 2 dx) (hφ : SmoothScalar φ) (hA : 0 ≤ A)
    (hb : ∀ i j y, |laplacianX (partialX j (partialX i φ)) y| ≤ A) :
    |pressureAt v φ| ≤ (3 * ((π ^ 2)⁻¹)^2 * 25 * A) * ∫ x, ‖v x‖ ^ 2 ∂dx := by
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have he := pressureAt_eq (fun _ => v) (fun _ => φ) 0
  rw [he, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact pressurePair_abs (ψ := fun _ => φ) (fun _ => v) (t := 0) hφ hA hb x

theorem pressureAt_repr (hv : MemLp v 2 dx) (hφ : SmoothScalar φ) :
    pressureAt v φ =
      -∑ i, ∑ j, ∫ x, v x i * v x j * partialX j (partialX i (solvePoisson φ)) x ∂dx := by
  have hji i j : Integrable
      (fun x => v x i * v x j * partialX j (partialX i (solvePoisson φ)) x) dx :=
    ((memLp_component hv i).mul (r := 1) (memLp_component hv j)).integrable_mul
      ((((smooth_solvePoisson hφ).partialX i).partialX j).memLp ∞)
  unfold pressureAt doubleDivAt
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hji i j]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hji i j)

theorem LocalL2.integrable_pressureAt (hu : LocalL2 I u) (hψ : Test I ψ) :
    IntegrableOn (fun t => pressureAt (u t) (ψ t)) I := by
  simp_rw [pressureAt_eq u ψ]
  exact (hu.integrable_pressurePair hψ).integral_prod_left

theorem LocalL2.pressure_eq_integral (hu : LocalL2 I u) (hψ : Test I ψ) :
    pressure I u ψ = ∫ t in I, pressureAt (u t) (ψ t) := by
  simp_rw [pressureAt_eq u ψ]
  exact integral_prod _ (hu.integrable_pressurePair hψ)

theorem SolvesOn.with_pressureAt (hu : SolvesOn I u) {Φ : Velocity} (hΦ : Test I Φ) :
    (∫ z, momentumPair u Φ z ∂timeSpace I) +
      (∫ t in I, pressureAt (u t) (divergenceX (Φ t))) = 0 := by
  have he := (hu.with_pressure hΦ).2.2
  rw [hu.1.pressure_eq_integral hΦ.divergenceX] at he
  exact he

end Hexagon
