module

public import CriticalNS.Correction.OrbitAmplitude
public import CriticalNS.Correction.Misfit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 实际补偿振幅与同一组选项的逐时、积分、期望界。窗口闭端的振幅为零，
时间积分用左开右闭区间，中心时刻为 τj。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale
open scoped ENNReal NNReal

variable {ι : Type*} {D B Q η U : ℝ} {d : ι → ℝ} {e g : ℝ → ℝ} {j : ℤ}

def midpoint (B : ℝ) (j : ℤ) := τ B * (j:ℝ)

theorem edge_order (hb : 0 < B) (s : ℝ) : lowerEdge B s ≤ upperEdge B s := by
  unfold lowerEdge upperEdge
  linarith [τ_pos hb]

def rawCell (D B Q η : ℝ) (d : ι → ℝ) (e g : ℝ → ℝ) (j : ℤ) :=
  rawOption (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j))
    (midpoint B j) D amplitudeFactor Q (τ B) B⁻¹ (cellAmp Q d (τ B) η e g j) d

def idealCell (D : ℝ) (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i)) :=
  orbitOption (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    D amplitudeFactor Q (τ B) B⁻¹ d

def rawBudget (U : ℝ) := 24 * (2*π*(amplitudeFactor*primaryPeak) + 2*π*U)

theorem rawCell_bound (hb : 0 < B) (hd : ∀ i, 0 < d i)
    (hU : 0 ≤ U)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) (o : OptionSpace ι) :
    RawImpulse (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j)) (rawBudget U)
      (rawCell D B Q η d e g j o) (idealCell D hb hl o) := by
  have ht := τ_pos hb
  exact option_raw_scaled (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval) amplitudeFactor_pos ht
    (inv_pos.mpr hb).le hd (by unfold lowerEdge; linarith) (by unfold upperEdge; linarith)
    D Q o (hl _) (radius_rate_eq ht (τ_sq hb) hU).le

theorem idealCell_bound (hD : 0 < D) (hb : 0 < B) (hd : ∀ i, 0 < d i)
    (hη : 0 < η) (hg : ∀ s, g s ≤ 10) (hU : 0 ≤ U)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (o : OptionSpace ι) :
    forceNorm (idealCell D hb hl o) ≤ ENNReal.ofReal (orbitForce amplitudeFactor U * τ B) ∧
    stressNorm D (idealCell D hb hl o) ≤
      ENNReal.ofReal (orbitStress amplitudeFactor Q orbitHeight * τ B) := by
  have ht := τ_pos hb
  have hab := edge_order hb (midpoint B j)
  have he := cellAmp_ends ht Q η d e g j
  have hw : upperEdge B (midpoint B j) - lowerEdge B (midpoint B j) ≤ 4*τ B/3 := by
    unfold upperEdge lowerEdge
    linarith
  have hm := window_price ht hab hw (τ_sq hb) hU (hl (kind o.1))
    (fun t _ => (cellAmp_size ht hη hd hg Q e j _ t).2) amplitudeFactor Q
  have h := option_bounds hab (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i => (he i).1) (fun i => (he i).2) hD amplitudeFactor_pos Q ht (inv_pos.mpr hb).le hd o
  exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal hm.1),h.2.trans (ENNReal.ofReal_le_ofReal hm.2)⟩


variable [TopologicalSpace ι] [DiscreteTopology ι]

theorem idealCell_continuous (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) (φ : SpatialTest) : Continuous fun o => idealCell D hb hl o φ := by
  have he := cellAmp_ends (τ_pos hb) Q η d e g j
  exact option_continuous (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i => (he i).1) (fun i => (he i).2) D amplitudeFactor Q (τ B) B⁻¹ d φ

open ChoiceSpace
variable [Fintype ι] [MeasurableSpace ι] [BorelSpace ι]

theorem idealCell_mean (μ : Measure (Primary ι)) [IsProbabilityMeasure μ] (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) :
    meanResidual (optionLaw μ) (idealCell D hb hl) (idealCell_continuous hb hl D) =
    residualAverage (meanResidual μ (primarySource D amplitudeFactor Q (τ B) d)
      (primarySource_continuous D amplitudeFactor Q (τ B) d)) := by
  have he := cellAmp_ends (τ_pos hb) Q η d e g j
  exact option_mean_residual (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i => (he i).1) (fun i => (he i).2) μ D amplitudeFactor Q (τ B) B⁻¹ d


end CriticalNS.Scheme
