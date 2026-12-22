module

public import CriticalNS.Correction.PositionLoss
public import CriticalNS.Vortex.PrimaryImpulse
public import CriticalNS.Vortex.MeanResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 改变起点密度后，整窗期望差由被移除的质量控制。空选项取值为零。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse ChoiceSpace
open scoped ENNReal

variable {D γ Q ℓ τ A : ℝ}

theorem startWeight_diff (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ) {u v f : Torus → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hp : ∀ x, 0 ≤ u x) (hq : ∀ x, 0 ≤ v x)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ A * (2*π*γ*c₂*ℓ)) :
    |(∫ y, f y ∂startWeight D γ ℓ u) - (∫ y, f y ∂startWeight D γ ℓ v)| ≤
      A * ∫ y, |u y - v y| ∂boxVolume D⁻¹ := by
  let C := 2*π*γ*c₂*ℓ
  have hc : 0 < C := by have := c₂_pos; unfold C; positivity
  have hi {w : Torus → ℝ} (hw : Continuous w) :
      Integrable (fun x => w x / C * f x) (boxVolume D⁻¹) :=
    ((hw.div_const C).mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [startWeight,startWeight,integral_weightedLaw (hu.div_const _).measurable
    (fun x => div_nonneg (hp x) hc.le),integral_weightedLaw (hv.div_const _).measurable
    (fun x => div_nonneg (hq x) hc.le)]
  simp only [smul_eq_mul]
  rw [← integral_sub (hi hu) (hi hv),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi hu).sub (hi hv)).abs
    (((hu.sub hv).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul A)
    fun x => ?_)
  change |u x / C * f x - v x / C * f x| ≤ A * |u x - v x|
  rw [← sub_mul,← sub_div,abs_mul,abs_div,abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left (show |f x| ≤ A*C from hb x) (by positivity :
    0 ≤ |u x-v x|/C)).trans_eq ?_
  field_simp

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {d : ι → ℝ} {w : ι → Dir → Torus → ℝ} {χ : Torus → ℝ}

theorem start_expand (D : ℝ) (hg : 0 < γ) (Q : ℝ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    {f : Primary ι → ℝ} (hf : Continuous f) (hz : f blank = 0) :
    (∫ o, f o ∂primaryLaw D γ Q d w) =
      ∑ b, ∑ e, ∫ y, f (place (b,e) y) ∂startWeight D γ (travelLength Q (d b)) (w b e) := by
  have hi (a : ι × Dir) : Integrable (fun y => f (place a y)) (starts D γ Q d w a) := by
    let _ : IsFiniteMeasure (starts D γ Q d w a) :=
      startWeight_finite D hg (travelLength_pos Q (hd _)) (hw _ _) (hp _ _)
    exact (hf.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [primaryLaw,law_integral hf.stronglyMeasurable hi,hz,smul_zero,add_zero,Fintype.sum_prod_type]
  rfl

theorem expectation_diff (D : ℝ) (hg : 0 < γ) (Q : ℝ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hχ : Continuous χ) (hc : ∀ x, 0 ≤ χ x) {f : Primary ι → ℝ} (hf : Continuous f)
    (hz : f blank = 0) (C : ι → ℝ)
    (hb : ∀ b e y, |f (place (b,e) y)| ≤ C b * (2*π*γ*c₂*travelLength Q (d b))) :
    |(∫ o, f o ∂primaryLaw D γ Q d w) -
      (∫ o, f o ∂primaryLaw D γ Q d (fun b => clip χ (w b)))| ≤
        ∑ b, C b * removed D χ (w b) := by
  rw [start_expand D hg Q hd hw hp hf hz, start_expand (w := fun b => clip χ (w b)) D hg Q hd
    (fun b e => hχ.mul (hw b e)) (fun b e x => mul_nonneg (hc x) (hp b e x)) hf hz,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← Finset.sum_sub_distrib,removed,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  exact startWeight_diff D hg (travelLength_pos Q (hd b)) (hw b e) (hχ.mul (hw b e))
    (hp b e) (fun x => mul_nonneg (hc x) (hp b e x))
    (hf.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))) (hb b e)


def primaryMean (D γ Q τ : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ)
    [IsFiniteMeasure (primaryLaw D γ Q d w)] : Residual :=
  meanResidual (primaryLaw D γ Q d w) (primarySource D γ Q τ d)
    (primarySource_continuous D γ Q τ d)

theorem primaryMean_apply (D γ Q τ : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ)
    [IsFiniteMeasure (primaryLaw D γ Q d w)] (φ : SpatialTest) :
    primaryMean D γ Q τ d w φ = ∫ o, primarySource D γ Q τ d o φ ∂primaryLaw D γ Q d w := rfl

def variationRate (Q : ℝ) := primaryVariation / (c₂ * travel Q)

theorem variationRate_nonneg (Q : ℝ) : 0 ≤ variationRate Q :=
  div_nonneg primaryVariation_nonneg (mul_nonneg c₂_pos.le (travel_pos Q).le)

omit [MeasurableSpace ι] [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι] in
theorem weightedLoss_nonneg (D : ℝ) (hd : ∀ b, 0 < d b)
    (χ : Torus → ℝ) (w : ι → Dir → Torus → ℝ) : 0 ≤ weightedLoss D d χ w :=
  Finset.sum_nonneg fun b _ => div_nonneg (removed_nonneg _ _ _) (lt_min (hd b) zero_lt_one).le

variable [IsFiniteMeasure (primaryLaw D γ Q d w)]
  [IsFiniteMeasure (primaryLaw D γ Q d (fun b => clip χ (w b)))]

def removedResidual (D γ Q τ : ℝ) (d : ι → ℝ) (χ : Torus → ℝ) (w : ι → Dir → Torus → ℝ)
    [IsFiniteMeasure (primaryLaw D γ Q d w)]
    [IsFiniteMeasure (primaryLaw D γ Q d (fun b => clip χ (w b)))] : Residual :=
  τ⁻¹ • (primaryMean D γ Q τ d w - primaryMean D γ Q τ d (fun b => clip χ (w b)))

theorem removedResidual_bound (hγ : 0 < γ) (hτ : 0 < τ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hχ : Continuous χ) (hc : ∀ x, 0 ≤ χ x) (φ : SpatialTest) (C : ι → ℝ)
    (hb : ∀ b e y, |singleSource D γ (travelLength Q (d b)) τ e y φ| ≤
      τ * C b * (2*π*γ*c₂*travelLength Q (d b))) :
    |removedResidual D γ Q τ d χ w φ| ≤ ∑ b, C b * removed D χ (w b) := by
  rw [removedResidual, LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hτ),
    inv_mul_le_iff₀ hτ,LinearMap.sub_apply,primaryMean_apply,primaryMean_apply]
  simp_rw [Finset.mul_sum,← mul_assoc]
  exact expectation_diff D hγ Q hd hw hp hχ hc (primarySource_continuous D γ Q τ d φ)
    rfl (fun b => τ*C b) hb

theorem removedResidual_bounds (hD : 0 < D) (hγ : 0 < γ) (hτ : 0 < τ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hχ : Continuous χ) (hc : ∀ x, 0 ≤ χ x) :
    forceNorm (removedResidual D γ Q τ d χ w) ≤
      ENNReal.ofReal (variationRate Q * weightedLoss D d χ w) ∧
    stressNorm D (removedResidual D γ Q τ d χ w) ≤
      ENNReal.ofReal (∑ b, removed D χ (w b)) := by
  have h₁ := primaryVariation_nonneg
  have h₂ := c₂_pos
  have h₃ := travel_pos Q
  constructor
  · refine (forceNorm_le_iff (mul_nonneg (variationRate_nonneg Q)
      (weightedLoss_nonneg D hd χ w))).mpr fun φ hφ => ?_
    rw [weightedLoss,Finset.mul_sum]
    simp_rw [← mul_div_assoc, mul_div_right_comm]
    refine removedResidual_bound hγ hτ hd hw hp hχ hc φ
      (fun b => variationRate Q / min (d b) 1) ?_
    intro b e y
    have hl := lt_min (hd b) zero_lt_one
    refine ((forceNorm_le_iff (by positivity : 0 ≤ 2*π*γ*τ*primaryVariation)).mp
      (single_bounds hD hγ (travelLength_pos Q (hd b)) hτ e y).1 φ hφ).trans_eq ?_
    unfold travelLength variationRate
    field_simp
  · refine (stressNorm_le_iff (Finset.sum_nonneg fun b _ => removed_nonneg _ _ _)).mpr
      fun φ hφ => ?_
    refine (removedResidual_bound (D := D) (Q := Q) hγ hτ hd hw hp hχ hc φ
      (fun _ => 1) ?_).trans_eq (by simp)
    intro b e y
    have hl := travelLength_pos Q (hd b)
    refine ((stressNorm_le_iff (by positivity : 0 ≤ 2*π*γ*travelLength Q (d b)*τ*c₂)).mp
      (single_bounds hD hγ hl hτ e y).2 φ hφ).trans_eq ?_
    ring

end CriticalNS.Scheme
