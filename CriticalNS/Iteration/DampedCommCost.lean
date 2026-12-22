module

public import CriticalNS.Iteration.DampedTimeDual
public import CriticalNS.Correction.LayerCutJet
public import CriticalNS.Iteration.MovingStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 单次与双次空间交换的显式代价

归一化只用 r 和局部质量。原密度总质量为一，空间导数统一采用单位
尺度的张量质量。代价依次使用截止函数的二阶与三阶导数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric
open scoped ContDiff

variable {D r : ℝ} {ρ : Vec → ℝ} {u : Slice} {χ : Torus → ℝ} {K : ℕ → ℝ}

def cutSingleCost (K : ℕ → ℝ) : ℝ :=
  K 1 + 17/32 * (K 2 + densityMass 1 * K 1)

def cutDoubleCost (K : ℕ → ℝ) : ℝ :=
  K 2 + 17/32 * (K 3 + 2*densityMass 1 * K 2 + densityMass 2 * K 1)

def cutMotionCost (n : ℕ) : ℝ :=
  Scale.movingCost n 0 + 17/32 *
    (Scale.movingCost n 1 + (1/2)*densityRateMass * layerCutCost n 13 17 1)

theorem cutMotionCost_nonneg (n : ℕ) : 0 ≤ cutMotionCost n := by
  have h₀ := Scale.movingCost_nonneg n 0
  have h₁ := Scale.movingCost_nonneg n 1
  have h₂ := densityRateMass_nonneg
  have h₃ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) 1
  unfold cutMotionCost
  positivity

theorem cutSingleCost_nonneg (hK : ∀ k, 0 ≤ K k) : 0 ≤ cutSingleCost K := by
  have h₁ := densityMass_nonneg 1
  have hc := hK 1
  have hd := hK 2
  unfold cutSingleCost
  positivity

theorem cutDoubleCost_nonneg (hK : ∀ k, 0 ≤ K k) : 0 ≤ cutDoubleCost K := by
  have h₁ := densityMass_nonneg 1
  have h₂ := densityMass_nonneg 2
  have hc := hK 1
  have hd := hK 2
  have he := hK 3
  unfold cutDoubleCost
  positivity

theorem AdjKernel.cross_bound (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (hb : r < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, r < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) {G M : ℝ} (hg : ∀ x, ‖gradientX χ x‖ ≤ G) (hm : mass ρ ≤ M) :
    physicalL1 D (unitAdj ρ (cutoffCross χ u)) ≤
      17/32*r*M*G * localBoxMass D r u := by
  have hG := (norm_nonneg _).trans (hg 0)
  have h₀ : r/16 ≤ r := div_le_self hr.le (by norm_num)
  refine (h.cross_mass hD hr h₀ hb hχ hc hu hg).trans ?_
  rw [show (1:ℝ)/2 * (r/16+r) = 17/32*r by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hG)
      (localBoxMass_nonneg _ _ _)

namespace CutJet

theorem commutator_mass (h : CutJet r K χ) (hD : 0 < D) (hr : 0 < r) (hb : r < 1/2)
    (hu : SmoothSlice u) (j : Axis) :
    physicalL1 D (cutCommutator hr χ j u) ≤ cutSingleCost K / r * localBoxMass D r u := by
  have h₀ : r/16 ≤ r := div_le_self hr.le (by norm_num)
  have hp x (hx : r < flatDist x 0) := partialX_outside h.outside hx j
  have hk := (AdjKernel.center hr).deriv j
  have h₁ := physicalL1_unitLocal hD hr h₀ hb (h.smooth.partialX j) hp hu
    (h.value [j]) (h.grad [j])
  have h₂ := hk.cross_bound hD hr hb h.smooth h.outside hu (h.grad [])
    (mass_density_dir hr (Hill.axis_norm j).le)
  refine (physicalL1_add hD (unitLocal_smooth hr h₀ hb (h.smooth.partialX j) hp hu)
    (hk.output h₀ hb (cutoffCross_smooth h.smooth hu) (cutoffCross_outside h.outside u))).trans
      ((add_le_add h₁ h₂).trans_eq ?_)
  simp only [List.length_cons,List.length_nil,cutSingleCost]
  field_simp
  ring

theorem double_mass (h : CutJet r K χ) (hD : 0 < D) (hr : 0 < r) (hb : r < 1/2)
    (hu : SmoothSlice u) (j : Axis) :
    physicalL1 D (cutDouble hr χ j u) ≤ cutDoubleCost K / r^2 * localBoxMass D r u := by
  have h₀ : r/16 ≤ r := div_le_self hr.le (by norm_num)
  have hp x (hx : r < flatDist x 0) := partialX_outside h.outside hx j
  have hq x (hx : r < flatDist x 0) := partialX_outside hp hx j
  have hk := (AdjKernel.center hr).deriv j
  have hx := (h.smooth.partialX j).partialX j
  have ha := unitLocal_smooth hr h₀ hb hx hq hu
  have he := hk.output h₀ hb (cutoffCross_smooth (h.smooth.partialX j) hu) (cutoffCross_outside hp u)
  have hf := (hk.deriv j).output h₀ hb (cutoffCross_smooth h.smooth hu) (cutoffCross_outside h.outside u)
  have h₁ := physicalL1_unitLocal hD hr h₀ hb hx hq hu (h.value [j,j]) (h.grad [j,j])
  have h₂ := hk.cross_bound hD hr hb (h.smooth.partialX j) hp hu (h.grad [j])
    (mass_density_dir hr (Hill.axis_norm j).le)
  have h₃ := (hk.deriv j).cross_bound hD hr hb h.smooth h.outside hu (h.grad [])
    (mass_density_dir_dir hr (Hill.axis_norm j).le (Hill.axis_norm j).le)
  refine (physicalL1_add hD (ha.add (he.smul 2)) hf).trans
    ((add_le_add (physicalL1_add hD ha (he.smul 2)) h₃).trans ?_)
  rw [physicalL1_smul_eq,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))) le_rfl).trans_eq ?_
  simp only [List.length_cons,List.length_nil,cutDoubleCost]
  field_simp
  ring

end CutJet
end CriticalNS.Fourier
