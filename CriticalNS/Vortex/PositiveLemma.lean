module

public import CriticalNS.Vortex.PrimaryPaths
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 公开版引理 2.5。以归一化坐标表示物理边长 D 的环面，h=d/D。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse

variable {D d Q : ℝ} {H : TensorField}

def averagePath (D ℓ : ℝ) (e : Dir) (f : Torus → ℝ) (x : Torus) :=
  c₂⁻¹ * ∫ s, primaryWindow s ^ 2 * f (x - shift D ℓ e s)

def pressurePart (h Q : ℝ) (H : TensorField) (x : Torus) := 3 * majorant h Q H x

theorem pressure_mem {h : ℝ} (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    pressurePart h Q H ∈ band (freqBall h (majorantRadius Q)) :=
  (band _).smul_mem (3 : ℝ) (majorant_mem hh Q H)

theorem pressure_zero {h : ℝ} (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    leray (tensorDiv (isotropic (pressurePart h Q H))) = 0 := by
  have hp := (pressure_mem hh Q H).1
  rw [tensorDiv_isotropic hp, leray_gradientX hp]

theorem mass_physical {m : Dir → Torus → ℝ} {C : ℝ}
    (hD : 0 < D) (hb : (∑ e, ∫ x, |m e x| ∂dx) ≤ C * tensorMass dx H) :
    (∑ e, ∫ x, |m e x| ∂boxVolume D⁻¹) ≤ C * tensorMass (boxVolume D⁻¹) H := by
  simp_rw [tensorMass, integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, ← Finset.mul_sum]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- 零模可用。空间频率半径 Q 对应物理 Q/d。结论甚至不需要 d ≤ D。 -/
theorem lemma_2_5 (hQ : 0 < Q) (hd : 0 < d) (hD : 0 < D)
    (hH : ∀ i j, H i j ∈ band (freqBall (d/D) Q))
    (hs : ∀ x i j, H i j x = H j i x) :
    let h := d/D
    let ℓ := travelLength Q d
    let ρ := pressurePart h Q H
    0 < travel Q ∧ ρ ∈ band (freqBall h (majorantRadius Q)) ∧
    ∃ m : Dir → Torus → ℝ,
      (∀ e, m e ∈ band (freqBall h (majorantRadius Q))) ∧
      (∀ e x, 0 ≤ m e x ∧ m e x ≤ 6 * lowCost (2*π/Q) * positiveAverage h H x) ∧
      (∀ x i j, ∑ e, averagePath D ℓ e (m e) x * dyad e i j =
        H i j x + ρ x * Hill.axis i j) ∧
      (∑ e, ∫ x, |m e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) H ∧
      (∑ e, ∫ x, m e x ∂dx) = ∫ x, 3 * ρ x + ∑ i, H i i x ∂dx := by
  have hh := div_pos hd hD
  obtain ⟨m,hm,he,hb,hrep⟩ := exists_starts hh hQ hH hs (pathLaw_short hD hd Q)
  have hp (e x) : 0 ≤ m e x := (div_nonneg (majorant_nonneg hh hQ hH x) (by norm_num : (0:ℝ) ≤ 2)).trans (hb e x).1
  refine ⟨travel_pos Q,pressure_mem hh Q H,m,hm,fun e x => ⟨hp e x,?_⟩,?_,
    mass_physical hD (starts_mass_bound hh hQ hH hs hm hp he),?_⟩
  · exact (hb e x).2.trans_eq (by unfold majorant; ring)
  · intro x i j
    have he' (e : Dir) := pathMean_eq D (travelLength Q d) e (hm e).1.continuous x
    have hr := hrep x i j
    simp_rw [he'] at hr
    exact hr
  · apply (starts_mass hm hs he).trans
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold pressurePart
    ring

end CriticalNS.Scheme
