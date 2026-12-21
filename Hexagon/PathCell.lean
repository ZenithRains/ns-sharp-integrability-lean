module

public import Hexagon.PathFiller
public import Hexagon.DampedSingleOption
public import Hexagon.GridRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 格点填充轨道的两份代表。以单位方向参数化，在乘旋转数或放大体积之前给出单项预算。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped Pulse ChoiceSpace Directions Scale
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Topology Real

variable {ι : Type*} {B Q U δ : ℝ} {d : ι → ℝ} {e g : ℝ → ℝ} {j : ℤ}

theorem cell_measures (D : ℝ) (hb : 0 < B) (hd : ∀ i, 0 < d i)
    (hδ : 0 < δ) (hg : ∀ s, g s ≤ 10) (hU : 0 ≤ U)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) δ e g j i))
    (o : OptionSpace ι) :
    let a := lowerEdge B (midpoint B j)
    let hab := edge_order hb (midpoint B j)
    let A := cellAmp Q d (τ B) δ e g j (kind o.1)
    let X := orbitPath D 0 (idealPath a 0 o.2.val A)
    let F := impulseMeasure hab X A o.2.val (2*π*(B⁻¹)^3)
    let S := pathStress hab X A o.2.val (2*π*(B⁻¹)^3)
    let R := compensation hab (fun i => (hl i).continuous)
      (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval) D B⁻¹ o
    F.variation univ ≤ ENNReal.ofReal (2*π*(4*τ B/3)*U) ∧
      S.variation univ ≤ ENNReal.ofReal (2*π*(4*τ B/3)*orbitHeight^2) ∧
      ∀ φ : SpatialTest, vectorPairing F φ.val = R φ ∧ vectorPairing S (stressTest D φ) = R φ := by
  have ht := τ_pos hb
  have hab := edge_order hb (midpoint B j)
  have he := cellAmp_ends ht Q δ d e g j (kind o.1)
  have hX := idealPath_motion (a := lowerEdge B (midpoint B j)) (b := upperEdge B (midpoint B j))
    (hl (kind o.1)).continuous.continuousOn 0 o.2.val
  have hw : upperEdge B (midpoint B j) - lowerEdge B (midpoint B j) = 4*τ B/3 := by
    unfold upperEdge lowerEdge
    ring
  have hv := filler_variation hab hX (vector_norm o.2) ht (τ_sq hb) hU (hl _)
    (fun t _ => (cellAmp_size ht hδ hd hg Q e j _ t).2) D 0
  rw [hw] at hv
  have hac := (hl (kind o.1)).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := lowerEdge B (midpoint B j)) (b := upperEdge B (midpoint B j))
  exact ⟨hv.1,hv.2,fun φ => ⟨orbitPath_force hab hX hac D B⁻¹ 0 φ,
    orbitPath_stress hab hX hac he.1 he.2 D B⁻¹ 0 φ⟩⟩

end Hexagon.Positive
