module

public import Hexagon.PrimarySource
public import Hexagon.BandStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 2 节的应力无迹，九方向总质量有精确公式。第 5 节的截断应力仍用一般界。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse ChoiceSpace
open scoped RealInnerProductSpace ENNReal

variable {D d Q γ : ℝ} {H : TensorField} {w : Dir → Torus → ℝ}

def traceCost (Q : ℝ) := 36 * lowCost (2*π/Q) * ∫ z, positiveKernel z

def traceRate (Q γ : ℝ) := traceCost Q / (2*π*γ*c₂*travel Q)

theorem traceRate_eq (Q γ : ℝ) : traceRate Q γ = (12/13) * bandCost Q γ := by
  unfold traceRate traceCost bandCost densityCost
  ring

theorem traceRate_nonneg (hQ : 0 < Q) (hg : 0 < γ) : 0 ≤ traceRate Q γ := by
  rw [traceRate_eq]
  exact mul_nonneg (by norm_num) (bandCost_nonneg hQ hg)

theorem traceMass_eq (hD : 0 < D) (hd : 0 < d) (Q : ℝ)
    (hp : ∀ e x, 0 ≤ w e x) (htr : ∀ x, ∑ i, H i i x = 0)
    (hm : (∑ e, ∫ x, w e x ∂dx) =
      ∫ x, 3 * pressurePart (d/D) Q H x + ∑ i, H i i x ∂dx) :
    (∑ e, ∫ x, |w e x| ∂boxVolume D⁻¹) = traceCost Q * tensorMass (boxVolume D⁻¹) H := by
  simp_rw [abs_of_nonneg (hp _ _), tensorMass, integral_boxVolume (inv_pos.mpr hD),
    ← Finset.mul_sum, hm, htr, add_zero, pressurePart, integral_const_mul,
    integral_majorant (div_pos hd hD)]
  unfold traceCost tensorMass
  ring

theorem traceBand_weight (hD : 0 < D) (hd : 0 < d) (Q : ℝ) (hg : 0 < γ)
    (hw : ∀ e, Continuous (w e)) (hp : ∀ e x, 0 ≤ w e x) (htr : ∀ x, ∑ i, H i i x = 0)
    (hm : (∑ e, ∫ x, w e x ∂dx) =
      ∫ x, 3 * pressurePart (d/D) Q H x + ∑ i, H i i x ∂dx) :
    (∑ e, startWeight D γ (travelLength Q d) (w e) univ) =
      ENNReal.ofReal (traceRate Q γ * (tensorMass (boxVolume D⁻¹) H / min d 1)) := by
  rw [bandMass_eq D hg (travelLength_pos _ hd) hw hp, traceMass_eq hD hd Q hp htr hm]
  unfold traceRate travelLength
  simp only [div_eq_mul_inv, mul_inv_rev]
  congr 1
  ring

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] {v : ι → ℝ} {m : ι → Dir → Torus → ℝ}

def activeRate (D γ Q : ℝ) (v : ι → ℝ) (F : ι → TensorField) :=
  traceRate Q γ * ∑ b, tensorMass (boxVolume D⁻¹) (F b) / min (v b) 1

omit [MeasurableSpace ι] in
theorem traceTotal_weight {F : ι → TensorField} (hD : 0 < D) (hv : ∀ b, 0 < v b)
    (hQ : 0 < Q) (hg : 0 < γ)
    (hw : ∀ b e, Continuous (m b e)) (hp : ∀ b e x, 0 ≤ m b e x)
    (htr : ∀ b x, ∑ i, F b i i x = 0)
    (hm : ∀ b, (∑ e, ∫ x, m b e x ∂dx) =
      ∫ x, 3 * pressurePart (v b/D) Q (F b) x + ∑ i, F b i i x ∂dx) :
    (∑ a, starts D γ Q v m a univ) = ENNReal.ofReal (activeRate D γ Q v F) := by
  rw [Fintype.sum_prod_type, activeRate, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun b _ => traceBand_weight hD (hv b) Q hg (hw b) (hp b) (htr b) (hm b)
  · intro b _
    exact mul_nonneg (traceRate_nonneg hQ hg) (div_nonneg
      (integral_nonneg fun _ => norm_nonneg _) (lt_min (hv b) zero_lt_one).le)

omit [MeasurableSpace ι] in
theorem activeRate_le {F : ι → TensorField} {ρ : ℝ} (D : ℝ) (hv : ∀ b, 0 < v b)
    (hQ : 0 < Q) (hg : 0 < γ)
    (hH : ∀ b, tensorMass (boxVolume D⁻¹) (F b) ≤ ρ * min (v b) 1) :
    activeRate D γ Q v F ≤ Fintype.card ι * (traceRate Q γ * ρ) := by
  rw [activeRate, Finset.mul_sum]
  apply (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (lt_min (hv b) zero_lt_one)).mpr (hH b)) (traceRate_nonneg hQ hg)).trans_eq
  simp

variable [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι] {G : Residual}

/-- 这里只要求实际占用率不超过一，无需将全部频带换成最坏上界。 -/
theorem primaryBand_law (hD : 0 < D) (hv : ∀ b, 0 < v b) (hg : 0 < γ)
    (hG : forceNorm G ≠ ⊤)
    (hr : activeRate D γ 2 v (fun b => bandStress (hv b) hD G) ≤ 1) :
    ∃ w : ι → Dir → Torus → ℝ,
      (∀ b e, w b e ∈ band (freqBall (v b/D) (majorantRadius 2))) ∧
      (∀ b e x, 0 ≤ w b e x ∧ w b e x ≤ 6 * lowCost (2*π/2) *
        positiveAverage (v b/D) (bandStress (hv b) hD G) x) ∧
      (∑ a, starts D γ 2 v w a univ) =
        ENNReal.ofReal (activeRate D γ 2 v (fun b => bandStress (hv b) hD G)) ∧
      IsProbabilityMeasure (primaryLaw D γ 2 v w) ∧
      ∀ (τ : ℝ) (φ : SpatialTest), (∫ o, primarySource D γ 2 τ v o φ ∂primaryLaw D γ 2 v w) =
        -τ * ∑ b, ∫ x, ⟪φ.val x, residualBand (hv b) hD G x⟫ ∂boxVolume D⁻¹ := by
  have hQ : (0:ℝ) < 2 := by norm_num
  have h (b : ι) := lemma_2_5 hQ (hv b) hD (bandStress_mem (hv b) hD hG)
    (bandStress_symmetric (hv b) hD G)
  choose w hw hp he hm ht using fun b => (h b).2.2
  have hn (b e x) := (hp b e x).1
  have heq := traceTotal_weight hD hv hQ hg (fun b e => (hw b e).1.continuous)
    hn (fun b => bandStress_trace (hv b) hD hG) ht
  have hμ : IsProbabilityMeasure (primaryLaw D γ 2 v w) :=
    law_probability (heq.le.trans ((ENNReal.ofReal_le_ofReal hr).trans_eq ENNReal.ofReal_one))
  refine ⟨w, hw, hp, heq, hμ, fun τ φ => ?_⟩
  rw [primarySource_mean hD hg 2 τ hv hw hn he (fun b => smooth_bandStress (hv b) hD hG)
    (fun b => (h b).2.1.1) φ]
  have hdiv (b : ι) (x : Torus) :
      D⁻¹ • tensorDiv (bandStress (hv b) hD G) x = -residualBand (hv b) hD G x :=
    congrFun (bandStress_div (hv b) hD hG) x
  simp only [hdiv, inner_neg_right, integral_neg, Finset.sum_neg_distrib, mul_neg, neg_mul]

end Hexagon.Positive
