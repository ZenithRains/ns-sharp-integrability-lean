module

public import Hexagon.CellIdeal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 两条脉冲的共同选项

保留已有补偿振幅。主选项按二十四分之一的概率出现，盈余概率归给空选项。
每条理想脉冲的体积放大二十四倍。补偿项在每个主选项上单独中心化，
主项的两项常数恰好相消。此处不要求源有任何空间对称性。
-/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real Topology ContDiff ENNReal NNReal

theorem Damped.RawImpulse.smul_nonneg {a b K c : ℝ} {U : ℝ → RawForce} {q : Residual}
    (h : RawImpulse a b K U q) (hc : 0 ≤ c) :
    RawImpulse a b (c*K) (fun t => c • U t) (c • q) := by
  refine ⟨mul_nonneg hc h.nonneg,fun t ht => ?_,fun t f hf => ?_,fun φ => ?_,fun φ => ?_⟩
  · rw [h.supported t ht,smul_zero]
  · rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (h.mass t f hf) hc
  · exact (h.integrable φ).const_mul c
  · simp only [LinearMap.smul_apply,smul_eq_mul,integral_const_mul,h.moment]

namespace Positive
open Pulse Directions ChoiceSpace Scale

theorem dual_smul_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E} {F : Residual} {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hf : dualSize J F ≤ ENNReal.ofReal x) :
    dualSize J (c • F) ≤ ENNReal.ofReal (c*x) := by
  refine (dualSize_le_iff (mul_nonneg hc hx)).mpr fun φ hφ => ?_
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left ((dualSize_le_iff hx).mp hf φ hφ) hc

variable {ι : Type*} {D B Q η U : ℝ} {d : ι → ℝ} {e g : ℝ → ℝ} {j : ℤ}

def singleRaw (D B Q η : ℝ) (d : ι → ℝ) (e g : ℝ → ℝ) (j : ℤ)
    (o : OptionSpace ι) (t : ℝ) : RawForce :=
  let a := lowerEdge B (midpoint B j)
  let b := upperEdge B (midpoint B j)
  (24:ℝ) • (rawPrimary a b (midpoint B j) D amplitudeFactor Q (τ B) d o.1 t +
    rawCompensation a b D B⁻¹ (cellAmp Q d (τ B) η e g j) o t)

def singleIdeal (D : ℝ) (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (o : OptionSpace ι) : Residual :=
  (24:ℝ) • (primarySource D amplitudeFactor Q (τ B) d o.1 +
    compensation (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
      (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval) D B⁻¹ o)

theorem singleRaw_bound (hb : 0 < B) (hd : ∀ i, 0 < d i) (hU : 0 ≤ U)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) (o : OptionSpace ι) :
    RawImpulse (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j)) (rawBudget U)
      (singleRaw D B Q η d e g j o) (singleIdeal D hb hl o) := by
  have ht := τ_pos hb
  have hab := edge_order hb (midpoint B j)
  have ha : lowerEdge B (midpoint B j) ≤ midpoint B j - τ B/4 := by unfold lowerEdge; linarith
  have hz : midpoint B j + τ B/4 ≤ upperEdge B (midpoint B j) := by unfold upperEdge; linarith
  have h₁ := primary_raw amplitudeFactor_pos ht hd ha hz D Q o.1
  have h₂ := pointImpulse_lipschitz hab
    (idealPath_motion (hl (kind o.1)).continuous.continuousOn 0 o.2.val)
    (hl _).lipschitzOnWith.absolutelyContinuousOnInterval (inv_pos.mpr hb).le
    (vector_norm o.2) (hl _) D 0
  exact ((h₁.add h₂).smul_nonneg (by norm_num : (0:ℝ) ≤ 24)).mono
    (optionRate_le (radius_rate_eq ht (τ_sq hb) hU).le amplitudeFactor)

theorem singleIdeal_bound (hD : 0 < D) (hb : 0 < B) (hd : ∀ i, 0 < d i)
    (hη : 0 < η) (hg : ∀ s, g s ≤ 10) (hU : 0 ≤ U)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (o : OptionSpace ι) :
    forceNorm (singleIdeal D hb hl o) ≤ ENNReal.ofReal (orbitForce amplitudeFactor U * τ B) ∧
    stressNorm D (singleIdeal D hb hl o) ≤
      ENNReal.ofReal (orbitStress amplitudeFactor Q orbitHeight * τ B) := by
  have ht := τ_pos hb
  have hab := edge_order hb (midpoint B j)
  have he := cellAmp_ends ht Q η d e g j
  have hw : upperEdge B (midpoint B j) - lowerEdge B (midpoint B j) ≤ 4*τ B/3 := by
    unfold upperEdge lowerEdge
    linarith
  have hm := window_price ht hab hw (τ_sq hb) hU (hl (kind o.1))
    (fun t _ => (cellAmp_size ht hη hd hg Q e j _ t).2) amplitudeFactor Q
  have ht' := travel_pos Q
  have hp := primaryVariation_nonneg
  have hc := c₂_pos
  have hγ := amplitudeFactor_pos
  have hx := idealPath_motion (a := lowerEdge B (midpoint B j)) (b := upperEdge B (midpoint B j))
    (hl (kind o.1)).continuous.continuousOn 0 o.2.val
  have hac := (hl (kind o.1)).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := lowerEdge B (midpoint B j)) (b := upperEdge B (midpoint B j))
  obtain ⟨hf,hs⟩ := primary_bounds hD hγ ht Q hd o.1
  have hf' := windowImpulse_force_le hab hx hac (inv_pos.mpr hb).le (vector_norm o.2) D 0
  have hs' := windowImpulse_stress_le hab hx hac (he _).1 (he _).2 hD
    (inv_pos.mpr hb).le (vector_norm o.2) 0
  have hV : 0 ≤ ∫ t in Ioc (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j)),
      |deriv (cellAmp Q d (τ B) η e g j (kind o.1)) t| := integral_nonneg fun _ => abs_nonneg _
  have hM : 0 ≤ ∫ t in Ioc (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j)),
      cellAmp Q d (τ B) η e g j (kind o.1) t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨le_trans ?_ (ENNReal.ofReal_le_ofReal hm.1), le_trans ?_ (ENNReal.ofReal_le_ofReal hm.2)⟩
  · exact dual_smul_nonneg (by positivity) (by norm_num) (dual_add (by positivity) (by positivity) hf hf')
  · exact dual_smul_nonneg (by positivity) (by norm_num) (dual_add (by positivity) (by positivity) hs hs')

variable [TopologicalSpace ι] [DiscreteTopology ι]

theorem singleIdeal_continuous (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) (φ : SpatialTest) : Continuous fun o => singleIdeal D hb hl o φ := by
  have he := cellAmp_ends (τ_pos hb) Q η d e g j
  have hu := compensation_continuous (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i => (he i).1) (fun i => (he i).2) D B⁻¹ φ
  exact continuous_const.mul (((primarySource_continuous D amplitudeFactor Q (τ B) d φ).comp
    continuous_fst).add hu)

variable [Fintype ι] [MeasurableSpace ι] [BorelSpace ι]

theorem singleIdeal_mean (μ : Measure (Primary ι)) [IsProbabilityMeasure μ] (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) :
    meanResidual (optionLaw μ) (singleIdeal D hb hl) (singleIdeal_continuous hb hl D) =
    meanResidual μ (primarySource D amplitudeFactor Q (τ B) d)
      (primarySource_continuous D amplitudeFactor Q (τ B) d) := by
  ext φ
  have he := cellAmp_ends (τ_pos hb) Q η d e g j
  have hab := edge_order hb (midpoint B j)
  let hA := fun i => (hl i).continuous
  let hac : ∀ i, AbsolutelyContinuousOnInterval (cellAmp Q d (τ B) η e g j i)
      (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j)) :=
    fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval
  have hc := primarySource_continuous D amplitudeFactor Q (τ B) d
  have hu := compensation_continuous hab hA hac (fun i => (he i).1) (fun i => (he i).2) D B⁻¹
  have hz (o : Primary ι) (ψ : SpatialTest) :
      (∫ y, compensation hab hA hac D B⁻¹ (o,y) ψ ∂sphereLaw) = 0 :=
    radialImpulse_zero hab (hA (kind o)) (hac (kind o)) D B⁻¹ ψ
  have hi : Integrable (fun x => primarySource D amplitudeFactor Q (τ B) d x φ) μ :=
    (hc φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hblank : primarySource D amplitudeFactor Q (τ B) d blank φ = 0 := rfl
  simp only [mean_apply,singleIdeal,LinearMap.smul_apply,smul_eq_mul,optionLaw,integral_const_mul]
  rw [attach_mean hc hu hz φ, orbitLaw,completeLaw_integral blank (hc φ).stronglyMeasurable
    (hi.smul_measure (by simp)),hblank,smul_zero,add_zero,integral_smul_measure,ENNReal.toReal_inv]
  norm_num [smul_eq_mul]
  ring

end Positive
end Hexagon
