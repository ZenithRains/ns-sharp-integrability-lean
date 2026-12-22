module

public import CriticalNS.Vortex.PrimaryLaw
public import CriticalNS.Vortex.ChoiceLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 在有限波长族上同时选择主脉冲类型与起点。空族和零质量的频带都允许。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse ChoiceSpace
open scoped ENNReal

abbrev Primary (ι : Type*) := ChoiceSpace (ι × Dir) Torus

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]
  {D γ Q τ ρ : ℝ} {d : ι → ℝ} {w : ι → Dir → Torus → ℝ} {H : ι → TensorField}

def starts (D γ Q : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ) (a : ι × Dir) :=
  startWeight D γ (travelLength Q (d a.1)) (w a.1 a.2)

def primaryLaw (D γ Q : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ) :=
  law (starts D γ Q d w)

omit [MeasurableSpace ι] in
theorem totalWeight (D : ℝ) (hg : 0 < γ) (hQ : 0 < Q) (hd : ∀ b, 0 < d b) (hr : 0 ≤ ρ)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hm : ∀ b, (∑ e, ∫ x, |w b e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) (H b))
    (hH : ∀ b, tensorMass (boxVolume D⁻¹) (H b) ≤ ρ * min (d b) 1) :
    (∑ a, starts D γ Q d w a univ) ≤ ENNReal.ofReal (Fintype.card ι * (bandCost Q γ * ρ)) := by
  rw [Fintype.sum_prod_type]
  apply (Finset.sum_le_sum fun b _ => bandMass_le D hg hQ (hd b) (hw b) (hp b) (hm b) (hH b)).trans_eq
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (bandCost_nonneg hQ hg) hr)]
  simp

theorem primaryLaw_probability (D : ℝ) (hg : 0 < γ) (hQ : 0 < Q) (hd : ∀ b, 0 < d b)
    (hr : 0 ≤ ρ) (hsmall : Fintype.card ι * (bandCost Q γ * ρ) ≤ 1)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hm : ∀ b, (∑ e, ∫ x, |w b e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) (H b))
    (hH : ∀ b, tensorMass (boxVolume D⁻¹) (H b) ≤ ρ * min (d b) 1) :
    IsProbabilityMeasure (primaryLaw D γ Q d w) :=
  law_probability ((totalWeight D hg hQ hd hr hw hp hm hH).trans
    ((ENNReal.ofReal_le_ofReal hsmall).trans_eq ENNReal.ofReal_one))

def primaryImpulse (D γ Q τ : ℝ) (d : ι → ℝ) (i j : Axis) (f : Torus → ℝ) : Primary ι → ℝ :=
  value 0 (fun a => impulse D γ (travelLength Q (d a.1)) τ a.2 i j f)

variable [TopologicalSpace ι] [DiscreteTopology ι]

omit [Fintype ι] [MeasurableSpace ι] in
theorem primaryImpulse_continuous (D γ Q τ : ℝ) (d : ι → ℝ) (i j : Axis)
    {f : Torus → ℝ} (hf : Continuous f) : Continuous (primaryImpulse D γ Q τ d i j f) :=
  value_continuous _ fun _ => impulse_continuous _ _ _ _ _ _ _ hf

variable [BorelSpace ι]

theorem primaryImpulse_mean {S : ι → Finset Freq} {p : ι → Torus → ℝ}
    (hD : 0 < D) (hg : 0 < γ) (Q τ : ℝ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, w b e ∈ band (S b)) (hp : ∀ b e x, 0 ≤ w b e x)
    (he : ∀ b x i j, ∑ e, averagePath D (travelLength Q (d b)) e (w b e) x * dyad e i j =
      H b i j x + p b x * Hill.axis i j)
    (i j : Axis) {f : Torus → ℝ} (hf : Continuous f) :
    (∫ o, primaryImpulse D γ Q τ d i j f o ∂primaryLaw D γ Q d w) =
      τ * ∑ b, ∫ z, (H b i j z + p b z * Hill.axis i j) * f z ∂boxVolume D⁻¹ := by
  have hi (a : ι × Dir) : Integrable (fun x => primaryImpulse D γ Q τ d i j f (place a x))
      (starts D γ Q d w a) := by
    let _ : IsFiniteMeasure (starts D γ Q d w a) :=
      startWeight_finite _ hg (travelLength_pos _ (hd _)) (hw _ _).1.continuous (hp _ _)
    exact (impulse_continuous D γ (travelLength Q (d a.1)) τ a.2 i j hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [primaryLaw, law_integral (primaryImpulse_continuous _ _ _ _ _ _ _ hf).stronglyMeasurable hi,
    show primaryImpulse D γ Q τ d i j f blank = 0 from rfl, smul_zero, add_zero,
    Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ =>
    bandImpulse_eq hD hg (travelLength_pos _ (hd b)) τ (hw b) (hp b) (he b) i j hf

end CriticalNS.Scheme
