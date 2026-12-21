module

public import Hexagon.HeatMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 任意阶偏导组成 Frobenius 张量。空间 L¹ 的逐项合并常数为 3ʲ，逐点常数为其平方根。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology Real

abbrev OrderedAxes (j : ℕ) := Fin j → Axis

def physicalJet (D : ℝ) (i j : ℕ) (U : ℝ → Slice) (t : ℝ) (x : Torus) :
    PiLp 2 (fun _ : OrderedAxes j => Vec) :=
  WithLp.toLp 2 fun a => physicalMixed D i (List.ofFn a) U t x

theorem count_axes (j : ℕ) : Fintype.card (OrderedAxes j) = 3^j := by
  simp [OrderedAxes,Axis]

variable {D d ν t A M c : ℝ} {i j : ℕ} {U : ℝ → Slice}

theorem physicalJet_le_sum (D : ℝ) (i j : ℕ) (U : ℝ → Slice) (t : ℝ) (x : Torus) :
    ‖physicalJet D i j U t x‖ ≤ ∑ a : OrderedAxes j, ‖physicalMixed D i (List.ofFn a) U t x‖ := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem physicalJet_top (h : ∀ js : List Axis, js.length = j →
    ∀ x, ‖physicalMixed D i js U t x‖ ≤ M) (x : Torus) :
    ‖physicalJet D i j U t x‖ ≤ Real.sqrt (3^j)*M := by
  have hM := (norm_nonneg _).trans (h (List.replicate j 0) (by simp) x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _)
    (h (List.ofFn a) (by simp) x) 2)).trans_eq ?_
  simp

theorem physicalJet_mass (hD : 0 < D)
    (hi : ∀ js : List Axis, js.length = j → Integrable (physicalMixed D i js U t) dx)
    (h : ∀ js : List Axis, js.length = j → physicalL1 D (physicalMixed D i js U t) ≤ A) :
    D^3 * (∫ x, ‖physicalJet D i j U t x‖ ∂dx) ≤ 3^j*A := by
  have ha (a : OrderedAxes j) := (hi (List.ofFn a) (by simp)).norm
  calc
    _ ≤ ∑ a : OrderedAxes j, physicalL1 D (physicalMixed D i (List.ofFn a) U t) := by
      simp only [physicalL1]
      rw [← Finset.mul_sum,← integral_finsetSum _ (fun a _ => ha a)]
      exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
        (ae_of_all _ fun _ => norm_nonneg _) (integrable_finsetSum _ (fun a _ => ha a))
        (ae_of_all _ (physicalJet_le_sum D i j U t))) (by positivity)
    _ ≤ ∑ _a : OrderedAxes j, A := Finset.sum_le_sum fun a _ => h _ (by simp)
    _ = _ := by simp

theorem physicalJet_bounds (hD : 0 < D)
    (hi : ∀ js : List Axis, js.length = j → Continuous (physicalMixed D i js U t))
    (h : ∀ js : List Axis, js.length = j →
      physicalL1 D (physicalMixed D i js U t) ≤ A ∧ ∀ x, ‖physicalMixed D i js U t x‖ ≤ M) :
    Continuous (physicalJet D i j U t) ∧
    D^3 * (∫ x, ‖physicalJet D i j U t x‖ ∂dx) ≤ 3^j*A ∧
    ∀ x, ‖physicalJet D i j U t x‖ ≤ Real.sqrt (3^j)*M := by
  constructor
  · exact (PiLp.continuous_toLp 2 (fun _ : OrderedAxes j => Vec)).comp
      (continuous_pi fun a => hi (List.ofFn a) (by simp))
  exact ⟨physicalJet_mass hD (fun js hj => (hi js hj).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (fun js hj => (h js hj).1),
    physicalJet_top (fun js hj => (h js hj).2)⟩

theorem heat_vector_measure (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ (σ : VectorMeasure Torus Vec) [IsFiniteMeasure σ.variation],
        let X := physicalJet D i j (measurePotential D d ν σ) t
        Continuous X ∧
        D^3 * (∫ x, ‖X x‖ ∂dx) ≤ 3^j*(C * d * heatFactor d (ν/d^2) t c i j *
          σ.variation.real univ) ∧
        ∀ x, ‖X x‖ ≤ Real.sqrt (3^j)*(C * (d/d^3) * heatFactor d (ν/d^2) t c i j *
          σ.variation.real univ) := by
  obtain ⟨C,hC,h⟩ := measurePotential_estimates hc n j
  refine ⟨C,hC,?_⟩
  intro i hi D d ν t hd hD ht σ hσ
  exact physicalJet_bounds hD (fun js _ => (smooth_physicalMixed_potential hd hD ν t
    (polarField_integrable σ) i js).continuous) (fun js hj => h i hi js hj hd hD ht σ)

theorem heat_stress_measure (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ (σ : VectorMeasure Torus StressSpace) [IsFiniteMeasure σ.variation],
        let X := physicalJet D i j (measureStressPotential D d ν σ) t
        Continuous X ∧
        D^3 * (∫ x, ‖X x‖ ∂dx) ≤ 3^j*(C * heatFactor d (ν/d^2) t c i j *
          σ.variation.real univ) ∧
        ∀ x, ‖X x‖ ≤ Real.sqrt (3^j)*(C / d^3 * heatFactor d (ν/d^2) t c i j *
          σ.variation.real univ) := by
  obtain ⟨C,hC,h⟩ := measureStress_estimates hc n j
  refine ⟨C,hC,?_⟩
  intro i hi D d ν t hd hD ht σ hσ
  refine physicalJet_bounds hD ?_ (fun js hj => h i hi js hj hd hD ht σ)
  intro js _
  have hR : Integrable (tensorValue (measureTensor σ)) σ.variation := by
    rw [tensorValue_measureTensor]
    exact polarField_integrable σ
  rw [measureStressPotential,physicalMixed_stress hd hD ν t hR]
  have hcont := continuous_finsetSum Finset.univ fun k _ =>
    (smooth_physicalMixed_potential hd hD ν t (integrable_column hR k) i (js ++ [k])).continuous
  exact hcont.congr (fun x => (Finset.sum_apply x _ _).symm)

end Hexagon.Fourier
