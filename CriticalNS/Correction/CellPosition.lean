module

public import CriticalNS.Correction.FiniteJoint
public import CriticalNS.Vortex.ShellScale
public import CriticalNS.Vortex.TensorSums
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 5 节在实际球壳上选取主律。第 4 层至第 6 层恰好容纳两次尾估计，
概率支撑内的每个非空起点都在闭的第 7 层。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Radial ChoiceSpace Directions
open scoped ENNReal
variable {D d₀ γ R M : ℝ} {n k : ℕ} {F : TensorField}

theorem cell_position_law (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hg : 0 < γ) (hF : SmoothTensor F)
    (hsym : ∀ x i j, F i j x = F j i x) (hm : tensorW11 D F ≤ M)
    (hout : ∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0)
    (hsmall : positionBudget γ M k ≤ 1) :
    ∃ m : Fin (k+1) → Dir → Torus → ℝ,
      let d := gridBand d₀ k
      let μ := primaryLaw D γ 2 d m
      let B := lossRate d₀ (zeta n*R) * tensorMass (boxVolume D⁻¹) F
      IsProbabilityMeasure μ ∧ (∀ b e, Continuous (m b e)) ∧ (∀ b e x, 0 ≤ m b e x) ∧
      (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
      (tensorMass (boxVolume D⁻¹) F = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ → ∃ E : Residual,
        forceNorm E ≤ ENNReal.ofReal (variationRate 2 * B) ∧
        stressNorm D E ≤ ENNReal.ofReal B ∧
        ∀ φ : SpatialTest, τ⁻¹ * (∫ o, primarySource D γ 2 τ d o φ ∂μ) =
          (lowResidual (div_pos (wavelength_pos (zero_lt_one.trans_le h₀) k) (by linarith : 0 < D))
            (stressResidual D hF) - E) φ := by
  have h : 0 < D := by linarith
  have hM := (le_add_of_nonneg_right (a := tensorMass (boxVolume D⁻¹) F)
    (tensorGradientMass_nonneg D F)).trans hm
  have hG := (le_add_of_nonneg_left (a := tensorGradientMass D F)
    (tensorMass_nonneg (boxVolume D⁻¹) F)).trans hm
  let s := {x : Torus | layer n R 6 ≤ D * flatDist x 0}
  have hs : MeasurableSet s := (isClosed_le continuous_const
    (continuous_const.mul (continuous_flatDist 0))).measurableSet
  have hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*(zeta n*R) ≤ D*flatDist x y := by
    intro x hx y hy
    have hy' : D * flatDist y 0 ≤ layer n R 4 := by
      rw [mul_comm, ← le_div_iff₀ h]
      exact le_of_not_gt fun hgt => hy (hout _ hgt)
    convert layer_distance (i := 4) (j := 6) n h hx hy' using 1
    ring
  have hχ := (layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 6)
    (by norm_num : (6:ℝ) < 7) (by norm_num)).continuous
  obtain ⟨m,hμ,hw,hp,hz,hempty,he⟩ :=
    position_law h h₀ h₂ (mul_pos (zeta_pos n) hR) hg hF hsym hM hG hsmall hχ
      (cutoff_mem _ _ _) hs (fun _ hx => layerCut_one n hR (by norm_num : (6:ℝ) < 7)
        (le_of_not_ge hx)) hsep
  refine ⟨m,hμ,hw,hp,?_,hempty,he⟩
  let S := {x : Torus | D * flatDist x 0 ≤ layer n R 7}
  have hS : IsClosed S := isClosed_le (continuous_const.mul (continuous_flatDist 0)) continuous_const
  have h0 : (0:Torus) ∈ S := by
    change D * flatDist 0 0 ≤ _
    rw [flatDist_self,mul_zero]
    exact (half_pos hR).le.trans (layer_range n hR (by norm_num) (by norm_num)).1
  intro o ho
  exact option_support D γ 2 (gridBand d₀ k) hS h0 hw (fun b e y hy =>
    hz b e y (layerCut_zero n hR (by norm_num : (6:ℝ) < 7) (le_of_not_ge hy))) ho


end CriticalNS.Scheme
