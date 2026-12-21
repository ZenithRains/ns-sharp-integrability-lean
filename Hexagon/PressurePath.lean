module

public import Hexagon.PressureAt
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic.NormNum

/-! 连续 L² 速度的逐时压力。允许空间测试族也随时间变动，连续性只需 Poisson 势的 Hessian 联合连续。 -/
@[expose] public section
noncomputable section
namespace Hexagon

open Hexagon.Fourier MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {u : Velocity} {E : ℝ → ℝ} {I : Set ℝ}
  {ψ : ℝ → Torus → ℝ} {φ : Torus → ℝ}

theorem ContinuousLp.quadratic_pair (hu : ContinuousLp 2 u)
    (hψ : Continuous (Function.uncurry ψ)) (i j : Axis) :
    Continuous (fun t => ∫ x, u t x i * u t x j * ψ t x ∂dx) := by
  unfold ContinuousLp at hu
  rw [ENNReal.ofReal_ofNat] at hu
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing dx 1 ∞
  let F : C(ℝ × Torus, ℝ) := ⟨_, hψ⟩
  have hv t : MemLp (ψ t) ∞ dx :=
    (F.curry t).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hc : Continuous (fun t => (hv t).toLp (ψ t)) :=
    (ContinuousMap.toLp (E := ℝ) ∞ dx ℝ).continuous.comp F.curry.continuous
  apply continuous_iff_seqContinuous.mpr
  intro r t hr
  have hs : StrongLimit dx 2 (fun n => u (r n)) (u t) :=
    ⟨fun n => hu.1 _, hu.1 t, (hu.2 t).comp hr⟩
  have h := ((B.continuous₂.tendsto _).comp
    ((hs.product i j).prodMk_nhds ((hc.tendsto t).comp hr)))
  simp only [Function.comp_def, Function.uncurry, B, pairing_eq] at h
  exact h

theorem ContinuousLp.pressureAt_family (hu : ContinuousLp 2 u)
    (hs : ∀ t, SmoothScalar (ψ t))
    (hh : ∀ i j, Continuous (Function.uncurry
      (fun t => partialX j (partialX i (solvePoisson (ψ t)))))) :
    Continuous (fun t => pressureAt (u t) (ψ t)) := by
  have hm t : MemLp (u t) 2 dx := by simpa using hu.1 t
  simp_rw [fun t => pressureAt_repr (hm t) (hs t)]
  exact (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => hu.quadratic_pair (hh i j) i j).neg

theorem ContinuousLp.pressureAt_test (hu : ContinuousLp 2 u) (hψ : Test I ψ) :
    Continuous (fun t => pressureAt (u t) (ψ t)) :=
  hu.pressureAt_family hψ.smoothScalar fun i j =>
    ((hψ.poisson.partialX i).partialX j).continuous

theorem ContinuousLp.pressureAt (hu : ContinuousLp 2 u) (hφ : SmoothScalar φ) :
    Continuous (fun t => Hexagon.pressureAt (u t) φ) :=
  hu.pressureAt_family (ψ := fun _ => φ) (fun _ => hφ) fun i j =>
    (((smooth_solvePoisson hφ).partialX i).partialX j).continuous.comp continuous_snd

theorem Profile.pressureAt_continuous (hu : Profile E u) (hφ : SmoothScalar φ) :
    Continuous (fun t => pressureAt (u t) φ) :=
  (hu.2.2.2.2.1 2 (by norm_num) (by norm_num)).pressureAt hφ

theorem Profile.pressureAt_abs (hu : Profile E u) {A : ℝ} (hφ : SmoothScalar φ)
    (hA : 0 ≤ A) (hb : ∀ i j y, |laplacianX (partialX j (partialX i φ)) y| ≤ A) (t : ℝ) :
    |pressureAt (u t) φ| ≤ (3 * ((π ^ 2)⁻¹)^2 * 25 * A) * E t := by
  have h : MemLp (u t) 2 dx := by simpa using (hu.2.2.2.2.1 2 (by norm_num) (by norm_num)).1 t
  rw [← hu.2.2.1 t]
  exact Hexagon.pressureAt_abs h hφ hA hb

theorem Profile.pressureAt_zero (hu : Profile E u) {t : ℝ} (ht : E t = 0)
    (φ : Torus → ℝ) : pressureAt (u t) φ = 0 :=
  pressureAt_rest ((hu.rest_iff t).mpr ht) φ

theorem Profile.pressureAt_support (hu : Profile E u) (ψ : ℝ → Torus → ℝ) :
    tsupport (fun t => pressureAt (u t) (ψ t)) ⊆ tsupport E :=
  closure_mono (fun _ ht hz => ht (hu.pressureAt_zero hz _))

end Hexagon
