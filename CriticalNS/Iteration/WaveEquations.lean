module

public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Iteration.AdvectionBands
public import CriticalNS.Iteration.AdvectionPrices
public import CriticalNS.Iteration.DampedBudgets
public import CriticalNS.Iteration.DampedLinear
public import CriticalNS.Iteration.EnergySwitches
public import CriticalNS.Iteration.GlobalTraces
public import CriticalNS.Iteration.GridOrbits
public import CriticalNS.Iteration.InnerAdvection
public import CriticalNS.Iteration.PulseFamilies
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Regimes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer Commutator Prices, Grid Wave Equations, Modulations, and Gated Layers

Monograph chapter `CriticalNS.Iteration.WaveEquations` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_LayerCommutatorPrice

/-! Differentiation losses of single and double spatial commutators and time terms.
Zeroth- and first-order time terms require one and two inverse widths, respectively. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Scale Bogovskii Radial
open scoped Real

variable {i j : ℝ} {N n k p : ℕ}

private theorem layerCutCost_power (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hkp : k ≤ p) :
    layerCutCost n i j k ≤ cost k * layerFactor n i j ^ p :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (layerFactor_ge_one n hi hij hj) hkp)
    (cost_nonneg _)

private theorem cutSingleCost_layer (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    cutSingleCost (layerCutCost n i j) ≤ cutSingleCost cost * layerFactor n i j ^ 2 := by
  have h₁ := layerCutCost_power n hi hij hj (by decide : 1 ≤ 2)
  have h₂ := densityMass_nonneg 1
  rw [cutSingleCost,cutSingleCost]
  calc
    _ ≤ cost 1 * layerFactor n i j ^ 2 +
        17/32 * (layerCutCost n i j 2 + densityMass 1 * (cost 1 * layerFactor n i j ^ 2)) := by
      gcongr
    _ = _ := by rw [layerCutCost]; ring

private theorem cutDoubleCost_layer (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    cutDoubleCost (layerCutCost n i j) ≤ cutDoubleCost cost * layerFactor n i j ^ 3 := by
  have h₁ := layerCutCost_power n hi hij hj (by decide : 1 ≤ 3)
  have h₂ := layerCutCost_power n hi hij hj (by decide : 2 ≤ 3)
  have hc := densityMass_nonneg 1
  have hd := densityMass_nonneg 2
  rw [cutDoubleCost,cutDoubleCost]
  calc
    _ ≤ cost 2 * layerFactor n i j ^ 3 +
        17/32 * (layerCutCost n i j 3 + 2*densityMass 1 * (cost 2 * layerFactor n i j ^ 3) +
          densityMass 2 * (cost 1 * layerFactor n i j ^ 3)) := by
      gcongr
    _ = _ := by rw [layerCutCost]; ring

@[expose] def movingCostBase (k : ℕ) :=
  5/3 * transition_bound.choose * cost k +
    (1/2) * (3/4 * cost (k+1) + k * cost k)

private theorem movingCostBase_nonneg (k : ℕ) : 0 ≤ movingCostBase k := by
  have h₁ := transition_bound.choose_spec.1
  have h₂ := cost_nonneg k
  have h₃ := cost_nonneg (k+1)
  unfold movingCostBase
  positivity

private theorem movingCost_layer (n k : ℕ) :
    movingCost n k ≤ movingCostBase k * layerFactor n 13 17 ^ (k+1) := by
  have ht := transition_bound.choose_spec.1
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have hj : (17:ℝ) ≤ 20 := by norm_num
  have hL := (layerRatio_mem n (hi.trans hij.le) hj).2.le
  have h₁ := layerCutCost_power n hi hij hj (Nat.le_succ k)
  have h₂ := layerCutCost_nonneg n hij (k+1)
  rw [movingCost,movingCostBase,layerMotionCost]
  calc
    _ ≤ 5/3 * transition_bound.choose * (cost k * layerFactor n 13 17 ^ (k+1)) +
        1/2 * (3/4 * layerCutCost n 13 17 (k+1) +
          k * (cost k * layerFactor n 13 17 ^ (k+1))) := by gcongr
    _ = _ := by rw [layerCutCost]; ring

@[expose] def cutMotionBase :=
  movingCostBase 0 + 17/32 * (movingCostBase 1 + (1/2)*densityRateMass * cost 1)

private theorem cutMotionBase_nonneg : 0 ≤ cutMotionBase := by
  have h₁ := movingCostBase_nonneg 0
  have h₂ := movingCostBase_nonneg 1
  have h₃ := densityRateMass_nonneg
  have h₄ := cost_nonneg 1
  unfold cutMotionBase
  positivity

private theorem cutMotionCost_layer (n : ℕ) :
    cutMotionCost n ≤ cutMotionBase * layerFactor n 13 17 ^ 2 := by
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have hj : (17:ℝ) ≤ 20 := by norm_num
  have h₀ := (movingCost_layer n 0).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (layerFactor_ge_one n hi hij hj) (by decide : 0+1 ≤ 2))
    (movingCostBase_nonneg 0))
  have h₁ : movingCost n 1 ≤ movingCostBase 1 * layerFactor n 13 17 ^ 2 :=
    movingCost_layer n 1
  have h₂ := layerCutCost_power n hi hij hj (by decide : 1 ≤ 2)
  have h₃ := densityRateMass_nonneg
  rw [cutMotionCost,cutMotionBase]
  calc
    _ ≤ movingCostBase 0 * layerFactor n 13 17 ^ 2 +
        17/32 * (movingCostBase 1 * layerFactor n 13 17 ^ 2 +
          (1/2)*densityRateMass * (cost 1 * layerFactor n 13 17 ^ 2)) := by gcongr
    _ = _ := by ring

private theorem cutSingleCost_scale (hN : 2 ≤ N) (n : ℕ) :
    cutSingleCost (layerCutCost n 13 17) ≤ cutSingleCost cost * refLayerScale^2 * m N n ^ 4 := by
  refine (cutSingleCost_layer n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 2)
      (cutSingleCost_nonneg cost_nonneg)).trans_eq (by ring)

private theorem cutDoubleCost_scale (hN : 2 ≤ N) (n : ℕ) :
    cutDoubleCost (layerCutCost n 13 17) ≤ cutDoubleCost cost * refLayerScale^3 * m N n ^ 6 := by
  refine (cutDoubleCost_layer n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 3)
      (cutDoubleCost_nonneg cost_nonneg)).trans_eq (by ring)

private theorem cutMotionCost_scale (hN : 2 ≤ N) (n : ℕ) :
    cutMotionCost n ≤ cutMotionBase * refLayerScale^2 * m N n ^ 4 :=
  (cutMotionCost_layer n).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 2)
      cutMotionBase_nonneg).trans_eq (by ring))

end CriticalNS.Fourier

end Shard_LayerCommutatorPrice

section Shard_TestStress

/-! Uniform spatial bounds for test fields and the stress part of the error; test fields may have nonzero spatial mean. -/

namespace CriticalNS

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Topology ENNReal ContDiff

variable {I : Set ℝ} {φ : Velocity}

theorem Test.smoothScalar {ψ : ℝ → Torus → ℝ} (h : Test I ψ) (t : ℝ) :
    SmoothScalar (ψ t) :=
  h.smooth.comp (f := fun x : Axis → ℝ => (t,x)) (contDiff_const.prodMk contDiff_id)

theorem Test.smoothSlice (h : Test I φ) (t : ℝ) : SmoothSlice (φ t) :=
  fun i => (h.component i).smoothScalar t

theorem SolenoidalTest.divergence (h : SolenoidalTest φ) (t : ℝ) :
    divergenceX (φ t) = 0 := funext (h t)

theorem Test.gradient (h : Test I φ) (D : ℝ) :
    Test I (fun t => spatialGradient D (φ t)) := by
  constructor
  · refine (contDiff_piLp 2).mpr (fun j => ?_)
    simp only [spatialGradient_apply]
    have hp : ContDiff ℝ ∞ (fun z : ℝ × (Axis → ℝ) => partialSlice j (φ z.1) (project z.2)) :=
      (contDiff_piLp 2).mpr fun i => ((h.component i).partialX j).smooth
    exact (contDiff_const (c := D⁻¹)).smul hp
  obtain ⟨K,hK,hI,hz⟩ := h.compact_time
  refine ⟨K,hK,hI,fun t ht x => ?_⟩
  ext j i
  simp only [spatialGradient_apply,PiLp.smul_apply,partialSlice_apply,CriticalNS.partialX,hz t ht,
    PiLp.zero_apply,deriv_const,smul_zero]

private theorem Test.gradient_bound (h : Test I φ) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, ‖spatialGradient D (φ t) x‖ ≤ C := by
  have hg := h.gradient D
  obtain ⟨C,hC⟩ := hg.compact.exists_bound_of_continuous hg.continuous
  exact ⟨C,(norm_nonneg _).trans (hC (0,0)),fun t x => hC (t,x)⟩

variable [Scale.Exponents] {b a C r : ℝ}

private theorem Scheme.stressNorm_of_budget {F : Residual} (ha : 0 < a)
    (h : Scheme.residualBudget b a F ≤ ENNReal.ofReal r) :
    stressNorm 1 F ≤ ENNReal.ofReal (a*r) := by
  have hh : ENNReal.ofReal a⁻¹ * stressNorm 1 F ≤ ENNReal.ofReal r :=
    le_add_self.trans h
  rw [ENNReal.ofReal_mul ha.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hh (ENNReal.ofReal a))
  rw [← mul_assoc,← ENNReal.ofReal_mul ha.le,mul_inv_cancel₀ ha.ne',ENNReal.ofReal_one,one_mul]

private theorem Scheme.residual_test_bound {F : Residual} {ψ : Slice} (ha : 0 < a) (hr : 0 ≤ r)
    (h : Scheme.residualBudget b a F ≤ ENNReal.ofReal r) (hs : SmoothSlice ψ)
    (hd : divergenceX ψ = 0) (hC : ∀ x, ‖spatialGradient 1 ψ x‖ ≤ C) :
    |F (projectTest ψ hs)| ≤ C * a * r := by
  refine (stressNorm_bound (mul_nonneg ha.le hr) (Scheme.stressNorm_of_budget ha h)
    (projectTest ψ hs) (by rw [Scheme.spatialGradient_project_solenoidal hs hd]; exact hC)).trans_eq ?_
  rw [mul_comm _ C,← mul_assoc]

variable {E : ℝ → ℝ} {W Y : Velocity} {G : ℝ → Residual}

private theorem Scheme.PhysicalBounds.test_bound
    (h : Scheme.PhysicalBounds E b a r W Y G) (ha : 0 < a) (hr : 0 ≤ r)
    (hφ : Test I φ) (hd : SolenoidalTest φ)
    (hC : ∀ t x, ‖spatialGradient 1 (φ t) x‖ ≤ C) :
    ∀ᵐ t, |G t (projectTest (φ t) (hφ.smoothSlice t))| ≤ C * a * r := by
  filter_upwards [h.residual] with t ht
  exact Scheme.residual_test_bound ha hr ht (hφ.smoothSlice t) (hd.divergence t) (hC t)

theorem Test.residual_budget (hφ : Test I φ) (hd : SolenoidalTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : ℝ → ℝ} {W Y : Velocity} {G : ℝ → Residual} {b a r : ℝ},
      Scheme.PhysicalBounds E b a r W Y G → 0 < a → 0 ≤ r →
      ∀ᵐ t, |G t (projectTest (φ t) (hφ.smoothSlice t))| ≤ C * a * r := by
  obtain ⟨C,hC,hg⟩ := hφ.gradient_bound 1
  exact ⟨C,hC,fun h ha hr => h.test_bound ha hr hφ hd hg⟩

open Scale

private theorem Test.step_budget (hφ : Test I φ) (hd : SolenoidalTest φ) (hE : LipEnergy E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N n : ℕ) {W Y : Velocity} {G : ℝ → Residual},
      let a := δ (1+supEnergy E) γ₁ N n
      Scheme.PhysicalBounds E (B N n) a (ρ N n) W Y G →
      ∀ᵐ t, |G t (projectTest (φ t) (hφ.smoothSlice t))| ≤ C * a * ρ N n ∧
        C * a * ρ N n ≤ C * a := by
  obtain ⟨C,hC,h⟩ := hφ.residual_budget hd
  refine ⟨C,hC,?_⟩
  intro N n W Y G a hg
  have ha : 0 < a := δ_pos (start_pos hE) γ₁ N n
  filter_upwards [h hg ha (ρ_pos N n).le] with t ht
  exact ⟨ht,mul_le_of_le_one_right (mul_nonneg hC ha.le) (ρ_le_one N n)⟩

end CriticalNS

end Shard_TestStress

section Shard_GridWaveEquation

/-! Single terms and finite sums on the grid. Amplitude-derivative sources and time derivatives along orbits are kept separate, and displacement errors are paired along each ideal orbit. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {V : Velocity} {u v y U Y : Slice} {F F₀ Ry : Residual} {ℓ ν : ℝ}

@[expose] def gridCopyWave (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (p : GridCopy J) : Slice :=
  gridAmplitude Q d b m e G z p.1 t •
    profile l (gridRadius Q d b z p.1) K (gridCopyDir z p) (gridCopyPos l X t p)

@[expose] def gridCopySource (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (p : GridCopy J) : Slice :=
  deriv (gridAmplitude Q d b m e G z p.1) t •
    inputProfile l (gridRadius Q d b z p.1) K (gridCopyDir z p) (gridCopyPos l X t p)

@[expose] def gridMixStress (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (u v y : Slice) : TensorField :=
  mixStress (copies (openOrbits b z t)) u v y (gridCopyPos l X t)
    (gridCopyWave l Q d b m e G z K X t)

@[expose] def gridSelfStress (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) : TensorField :=
  ∑ p ∈ copies (openOrbits b z t), shiftedError l (gridRadius Q d b z p.1) K
    (gridCopyDir z p) (gridCopyPos l X t p) (gridAmplitude Q d b m e G z p.1 t)

private theorem gridCopyWave_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2)
    (p : GridCopy J) (hp : p ∈ copies (openOrbits b z t)) :
    SmoothSlice (gridCopyWave l Q d b m e G z K X t p) :=
  (smooth_profile hl (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
    (hk _ (copies_mem.mp hp)) _ _).smul _

theorem gridCopySource_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2)
    (p : GridCopy J) (hp : p ∈ copies (openOrbits b z t)) :
    SmoothSlice (gridCopySource l Q d b m e G z K X t p) :=
  (inputProfile_smooth hl (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
    (hk _ (copies_mem.mp hp)) _ _).smul _

private theorem gridWaveRate_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    SmoothSlice (gridWaveRate l Q d b m e G z K X V t) :=
  smoothSlice_sum _ (fun _ hp =>
    smooth_inputSlope hl (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
      (hk _ (copies_mem.mp hp)) _ _ _ _ _)

theorem gridMixStress_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hy : SmoothSlice y) :
    SmoothTensor (gridMixStress l Q d b m e G z K X t u v y) :=
  smooth_mixStress hu hv hy _ (gridCopyWave_smooth hb hl hd hk)

theorem gridSelfStress_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    SmoothTensor (gridSelfStress l Q d b m e G z K X t) :=
  smoothTensor_finset (fun _ hp => smooth_shiftedError hl
    (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
    (hk _ (copies_mem.mp hp)) (gridCopyDir_norm _ _) _ _)

/-! Real-space amplitude switching of a single pulse minus the low-pass ideal point force. -/
@[expose] def gridModulation (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (hℓ : 0 < ℓ) (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p)) : Residual :=
  ∑ p : ↥(copies (openOrbits b z t)), (sliceResidual l⁻¹ (hS p.val p.property) -
    lowResidual hℓ (projectForce (gridPointSource l⁻¹ Q d b m e G z t p.val)))

private theorem gridModulation_eq (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hℓ : 0 < ℓ) (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p)) :
    gridModulation l Q d b m e G z K X t hℓ hS =
      sliceResidual l⁻¹ (smoothSlice_sum _ hS) -
      lowResidual hℓ (impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t) :=
  (source_minus_low_sum hS l⁻¹ hℓ (fun p =>
    projectForce (gridPointSource l⁻¹ Q d b m e G z t p))
      (impulseSum_copies (inv_pos.mpr hl) hb hd)).symm

theorem gridWave_assemble
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) (hℓ : 0 < ℓ)
    (hu : SmoothSlice (V t)) (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hU : SmoothSlice U) (hY : SmoothSlice Y)
    (hF : StepEquation l⁻¹ ν (V t + v) U F)
    (hR : ∀ φ : SpatialTest, boxPair l⁻¹ φ (rawMomentum l⁻¹ ν (V t + v) y Y) =
      -lowResidual hℓ F₀ φ -
      lowResidual hℓ (impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t) φ + Ry φ) :
    let w := gridWave l Q d b m e G z K X t
    let hW : SmoothSlice w := gridWave_smooth hb hl hd hk
    let hS : ∀ p ∈ copies (openOrbits b z t), SmoothSlice (gridCopySource l Q d b m e G z K X t p) :=
      gridCopySource_smooth hb hl hd hk
    let hM : SmoothTensor (gridMixStress l Q d b m e G z K X t (V t) v y) :=
      gridMixStress_smooth hb hl hd hk hu hv hy
    let hT : SmoothTensor (gridSelfStress l Q d b m e G z K X t) := gridSelfStress_smooth hb hl hd hk
    StepEquation l⁻¹ ν (V t + v + y + w)
      (U + Y + leray (gridWaveRate l Q d b m e G z K X V t))
      (F - lowResidual hℓ F₀ + Ry + stressResidual l⁻¹ hM +
        gridModulation l Q d b m e G z K X t hℓ hS -
        ν • sliceResidual l⁻¹ (smooth_physicalLaplace hW l⁻¹) + stressResidual l⁻¹ hT) := by
  intro w hW hS hM hT φ
  have hr (p : GridCopy J) (hp : p ∈ copies (openOrbits b z t)) :
      0 < gridRadius Q d b z p.1 :=
    gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1
  have hk' (p : GridCopy J) (hp : p ∈ copies (openOrbits b z t)) :
      l*gridRadius Q d b z p.1*K.rOut < 1/2 := hk _ (copies_mem.mp hp)
  have h := assemble (K := fun _ => K) (r := fun p : GridCopy J => gridRadius Q d b z p.1)
    (ξ := gridCopyDir z) hu hv hy hU hY hl hℓ hr hk' (fun p _ => gridCopyDir_norm z p)
    (gridCopyPos l X t) (fun p => gridAmplitude Q d b m e G z p.1 t)
    (fun p => deriv (gridAmplitude Q d b m e G z p.1) t) hF hR φ
  rw [gridModulation_eq hb hl hd]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,sliceResidual_apply] at h ⊢
  unfold w
  rw [gridWave_copies hb,gridWaveRate,leray_sum _ (fun p hp =>
    smooth_inputSlope hl (hr p hp) (hk' p hp) _ _ _ _ _)]
  exact h

private theorem gridWave_pulse_equation
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    let I := copies (openOrbits b z t)
    let W := gridCopyWave l Q d b m e G z K X t
    let T := ∑ p ∈ I, pulseTransport (W p) (V t (gridCopyPos l X t p))
    leray (gridWaveRate l Q d b m e G z K X V t) + leray (physicalDiv l⁻¹ T) =
      leray (∑ p ∈ I, gridCopySource l Q d b m e G z K X t p) +
      leray (physicalDiv l⁻¹ (gridSelfStress l Q d b m e G z K X t)) := by
  intro I W T
  have hr (p : GridCopy J) (hp : p ∈ I) : 0 < gridRadius Q d b z p.1 :=
    gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1
  have hk' (p : GridCopy J) (hp : p ∈ I) : l*gridRadius Q d b z p.1*K.rOut < 1/2 :=
    hk _ (copies_mem.mp hp)
  have hT (p) (hp : p ∈ I) := smooth_pulseTransport
    (show SmoothSlice (W p) from gridCopyWave_smooth hb hl hd hk p hp) (V t (gridCopyPos l X t p))
  have hQ (p) (hp : p ∈ I) := smooth_shiftedError hl (hr p hp) (hk' p hp)
    (gridCopyDir_norm z p) (gridCopyPos l X t p) (gridAmplitude Q d b m e G z p.1 t)
  have hDiv {R : TensorField} (h : SmoothTensor R) : SmoothSlice (physicalDiv l⁻¹ R) := h.div.smul _
  unfold T gridWaveRate gridSelfStress
  rw [physicalDiv_finset hT,physicalDiv_finset hQ,
    leray_sum _ (fun p hp => smooth_inputSlope hl (hr p hp) (hk' p hp) _ _ _ _ _),
    leray_sum _ (fun p hp => hDiv (hT p hp)),
    leray_sum _ (gridCopySource_smooth hb hl hd hk),
    leray_sum _ (fun p hp => hDiv (hQ p hp))]
  unfold I
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp => pulse_equation hl (hr p hp) (hk' p hp)
    (gridCopyDir_norm z p) (gridCopyPos l X t p) (gridAmplitude Q d b m e G z p.1 t)
    (deriv (gridAmplitude Q d b m e G z p.1) t) (V t)

end CriticalNS.Scheme

end Shard_GridWaveEquation

section Shard_GridModulation

/-! Compute switching force and stress costs along realized orbits. Retain exact displacements of individual centers first before applying the uniform placement bound. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

open scoped ENNReal

variable {U h R : ℝ}

@[expose] def switchWeight (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (i : GridIndex J) :=
  impulseMass (gridRadius Q d b z i) (deriv (gridAmplitude Q d b m e G z i) t)

@[expose] def switchRadius (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (i : GridIndex J) :=
  modulationRadius l (gridRadius Q d b z i) K (scaledWrap l (X i t))
    (scaledWrap l (gridCenter l⁻¹ Q d b m e G z i t))

@[expose] def switchBudget (U : ℝ) := 24 * (2*π * (U + gridDerivative U))

theorem switchWeight_nonneg (hb : 0 < b) (hd : ∀ k, 0 < d k) (hi : i ∈ selectedOrbits z) :
    0 ≤ switchWeight Q d b m e G z t i := by
  have hr := gridRadius_pos hb hd Q hi
  unfold switchWeight impulseMass
  positivity

theorem switchWeight_total (hb : 0 < b) (hd : ∀ k, 0 < d k) (hU : 0 ≤ U)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (t : ℝ) :
    24 * (∑ i ∈ openOrbits b z t, switchWeight Q d b m e G z t i) ≤ switchBudget U := by
  simp only [switchWeight,impulseMass,← Finset.mul_sum,switchBudget]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (gridDerivative_sum hb hd hU hL t) (by positivity)) (by norm_num)

theorem dualSize_copies {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : SpatialTest →ₗ[ℝ] E} {I : Finset (GridIndex J)}
    {f : ↥(copies I) → Residual} {W : GridIndex J → ℝ} (hW : ∀ i ∈ I, 0 ≤ W i)
    (h : ∀ p, dualSize T (f p) ≤ ENNReal.ofReal (W p.val.1)) :
    dualSize T (∑ p, f p) ≤ ENNReal.ofReal (24*(∑ i ∈ I, W i)) := by
  refine dualSize_sum_bound (K := fun p : ↥(copies I) => W p.val.1)
    (fun p _ => hW _ (copies_mem.mp p.property)) (fun p _ => h p) ?_
  have he : (∑ p : ↥(copies I), W p.val.1) = ∑ p ∈ copies I, W p.1 :=
    (copies I).sum_attach (fun p => W p.1)
  rw [he,copies,Finset.sum_product,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Finset.sum_const,Finset.card_univ,card_gamma,nsmul_eq_mul]
    norm_num

private theorem gridCopy_modulation (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*(1+K.rOut) < 1/2)
    (hh : 0 < h) {p : GridCopy J} (hp : p ∈ copies (openOrbits b z t))
    (hu : SmoothSlice (gridCopySource l Q d b m e G z K X t p)) :
    let f := sliceResidual l⁻¹ hu -
      lowResidual hh (projectForce (gridPointSource l⁻¹ Q d b m e G z t p))
    let w := switchWeight Q d b m e G z t p.1
    let R := switchRadius l Q d b m e G z K X t p.1
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*w) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal ((R + lowMoment*h*l⁻¹)*w) := by
  have hi := copies_mem.mp hp
  have hr := gridRadius_pos hb hd Q (mem_openOrbits.mp hi).1
  have H := profile_modulation (p := gridCopyPos l X t p) (A := deriv (gridAmplitude Q d b m e G z p.1) t)
    hl hr (hk _ hi) (gridCopyDir_norm z p) hh (gridCopyPos l (gridCenter l⁻¹ Q d b m e G z) t p) hu
  dsimp only [gridPointSource,switchRadius,switchWeight,modulationRadius,gridCopyPos] at H ⊢
  rw [flatDist_act] at H
  rw [inv_inv]
  exact H

private theorem gridModulation_total (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*(1+K.rOut) < 1/2)
    (hh : 0 < h) (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p)) :
    let f := gridModulation l Q d b m e G z K X t hh hS
    let w := switchWeight Q d b m e G z t
    let R := switchRadius l Q d b m e G z K X t
    forceNorm f ≤ ENNReal.ofReal (24*∑ i ∈ openOrbits b z t, (1+lowMass)*w i) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal
      (24*∑ i ∈ openOrbits b z t, (R i + lowMoment*h*l⁻¹)*w i) := by
  intro f w R
  have hw (i) (hi : i ∈ openOrbits b z t) : 0 ≤ w i :=
    switchWeight_nonneg hb hd (mem_openOrbits.mp hi).1
  have hR (i) (hi : i ∈ openOrbits b z t) : 0 ≤ R i :=
    modulationRadius_nonneg hl (gridRadius_pos hb hd Q (mem_openOrbits.mp hi).1) K _ _
  have H (p : ↥(copies (openOrbits b z t))) :=
    gridCopy_modulation hb hl hd hk hh p.property (hS p.val p.property)
  have hc := lowMoment_pos
  constructor
  · exact dualSize_copies (T := forceTest) (W := fun i => (1+lowMass)*w i)
      (fun i hi => mul_nonneg (add_nonneg zero_le_one lowMass_pos.le) (hw _ hi))
      (fun p => (H p).1)
  · exact dualSize_copies (T := stressTest l⁻¹) (W := fun i => (R i + lowMoment*h*l⁻¹)*w i)
      (fun i hi => mul_nonneg (add_nonneg (hR _ hi) (by positivity)) (hw _ hi))
      (fun p => (H p).2)

private theorem gridModulation_bounds (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*(1+K.rOut) < 1/2)
    (hh : 0 < h) (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p))
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (hR : 0 ≤ R)
    (hs : ∀ i ∈ openOrbits b z t, switchRadius l Q d b m e G z K X t i ≤ R) :
    let f := gridModulation l Q d b m e G z K X t hh hS
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*switchBudget U) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal ((R + lowMoment*h*l⁻¹)*switchBudget U) := by
  have he := switchWeight_total hb hd hU hL t
  obtain ⟨hf,hg⟩ := gridModulation_total hb hl hd hk hh hS
  have hp := lowMoment_pos
  intro f
  constructor
  · refine hf.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one lowMass_pos.le)
  · refine hg.trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ R + lowMoment*h*l⁻¹))
    rw [mul_left_comm _ 24,Finset.mul_sum (a := R+_)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (add_le_add (hs i hi) le_rfl)
        (switchWeight_nonneg hb hd (mem_openOrbits.mp hi).1)) (by norm_num)

private theorem switchRadius_le (hl : 0 < l) (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (i : GridIndex J) :
    switchRadius l Q d b m e G z K X t i ≤ gridRadius Q d b z i * (1+K.rOut) +
      dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) := by
  unfold switchRadius modulationRadius
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (flatDist_scaledWrap_le hl _ _)
    (inv_pos.mpr hl).le).trans_eq (inv_mul_cancel_left₀ hl.ne' _))

theorem gridCenter_displacement {V : Velocity} {w : Vec} {M : ℝ}
    (hX : CenterMotion l (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (h₀ : X i (gridStart b i) = gridCenter l⁻¹ Q d b m e G z i (gridStart b i) + w)
    (hV : ∀ s ∈ gridWindow b i, ‖V s (scaledWrap l (X i s))‖ ≤ M)
    (ht : t ∈ gridWindow b i) :
    dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) ≤ ‖w‖ + 4 * τ b / 3 * M := by
  have hh := hX.drift_le (gridCenter_motion hA l⁻¹) h₀ hV ht
  have he : M * (gridStop b i - gridStart b i) = 4 * τ b / 3 * M := by
    unfold gridStart gridStop lowerEdge upperEdge
    ring
  rw [he] at hh
  exact (dist_triangle _ _ _).trans (add_le_add
    (le_of_eq (by rw [dist_comm,dist_eq_norm,add_sub_cancel_left])) hh)

theorem gridModulation_placement {ℓ : ℝ} (hb : 1 ≤ b) (hl : 0 < l)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hK : K.rOut ≤ 1)
    (hgap : 4*gridRadiusUpper Q ≤ b^(1-separationExp-γ₂/3))
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*(1+K.rOut) < 1/2)
    (hℓ : b^(-γ₂) ≤ ℓ) (hh : 0 < ℓ/l⁻¹)
    (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p))
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1)))
    (hm : ∀ i ∈ openOrbits b z t,
      dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) ≤ ℓ + separation b) :
    let f := gridModulation l Q d b m e G z K X t hh hS
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*switchBudget U) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal
      (((1+lowMoment)*ℓ + 3/2*separation b)*switchBudget U) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ i, 0 < d i := fun i => (Real.rpow_pos_of_pos hb' _).trans_le (hd i)
  have hs := separation_pos hb'
  have hℓ' := (Real.rpow_pos_of_pos hb' _).trans_le hℓ
  have hR : ∀ i ∈ openOrbits b z t,
      switchRadius l Q d b m e G z K X t i ≤ ℓ + 3/2*separation b := by
    intro i hi
    refine (switchRadius_le hl Q d b m e G z K X t i).trans ?_
    have hc := gridRadius_core hb hK γ₂_nonneg hd hgap
      (mem_openOrbits.mp hi).1
    linarith [hm i hi]
  have h := gridModulation_bounds hb' hl hd' hk hh hS hU hL (by positivity) hR
  rwa [show ℓ + 3/2*separation b + lowMoment*(ℓ/l⁻¹)*l⁻¹ =
    (1+lowMoment)*ℓ + 3/2*separation b by field_simp; ring] at h

theorem switchBudget_nonneg (hU : 0 ≤ U) : 0 ≤ switchBudget U :=
  mul_nonneg (by norm_num) (mul_nonneg (by positivity) (add_nonneg hU (hU.trans (le_max_right _ _))))

theorem gridModulation_price {ℓ : ℝ} (hb : 1 ≤ b) (hℓ : b^(-γ₂) ≤ ℓ) (hU : 0 ≤ U) :
    ((1+lowMoment)*ℓ + 3/2*separation b)*switchBudget U ≤
      (5/2+lowMoment)*switchBudget U * ℓ := by
  have hs : separation b ≤ ℓ :=
    (Real.rpow_le_rpow_of_exponent_le hb
      (by unfold separationExp; linarith [γ₂_lt_σ] : -separationExp ≤ -γ₂)).trans hℓ
  rw [mul_right_comm (5/2+_)]
  exact mul_le_mul_of_nonneg_right (by linarith) (switchBudget_nonneg hU)

end CriticalNS.Scheme

end Shard_GridModulation

section Shard_DampedGatedLayer

/-!
# Uniform Action of Moving Switches on Fields and Test Distributions

Preserve pressure projections and finite band sums first before factoring out the scalar factor of the time window.
Low-pass filtering does not cross localization, and mixed terms are linear in both pre- and post-cutoff corrections.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Radial Pulse Rotations CriticalNS.Scheme MeasureTheory Set
open scoped Real RealInnerProductSpace

variable {D R r b g : ℝ} {u v z w : Slice} {χ : Torus → ℝ}

private theorem cutoffCross_const_mul (hχ : SmoothScalar χ) (c : ℝ) (u : Slice) :
    cutoffCross (fun x => c * χ x) u = c • cutoffCross χ u := by
  ext x i
  simp only [cutoffCross_apply,partialX_const_mul hχ,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem unitLocal_const_mul (hr : 0 < r) (hχ : SmoothScalar χ) (c : ℝ) (u : Slice) :
    unitLocal hr (fun x => c * χ x) u = c • unitLocal hr χ u := by
  funext x
  simp only [unitLocal,cutoffCross_const_mul hχ,unitCurlAdj_smul,Pi.smul_apply,mul_smul,smul_add]

private theorem projected_const_mul (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (c : ℝ) :
    leray (unitLocal hr (fun x => c * χ x) u) = c • leray (unitLocal hr χ u) := by
  rw [unitLocal_const_mul hr hχ,leray_smul (unitLocal_smooth hr h₀ hb hχ hc hu)]

private theorem boxPair_unitLocal (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (φ : SpatialTest) :
    boxPair D φ (unitLocal hr χ u) = boxPair D (localizeTest hr hb hχ hc φ) u := by
  rw [boxPair,boxPair,integral_boxVolume (inv_pos.mpr hD),integral_boxVolume (inv_pos.mpr hD)]
  refine congrArg (fun x : ℝ => ((D⁻¹)^3)⁻¹ * x) ?_
  exact congrArg (fun L : Residual => L φ) (localizeResidual_force hr hb hχ hc h₀ hu).symm

@[expose] def gatedLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (g : ℝ) : Residual →ₗ[ℝ] Residual :=
  g • activeLayer n hR hD

private theorem gatedLayer_apply (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (g : ℝ)
    (F : Residual) (φ : SpatialTest) :
    gatedLayer n hR hD g F φ = g * F
      (layerTest n hR hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num) φ) := rfl

theorem gatedLayer_projected (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (g : ℝ)
    (hu : SmoothSlice u) (φ : SpatialTest) :
    let hr := div_pos hR (by linarith : 0 < D)
    boxPair D φ (leray (unitLocal hr (fun x => g * layerCut n D R 13 17 x) u)) =
      gatedLayer n hR hD g (sliceResidual D hu) φ := by
  intro hr
  have hd : 0 < D := by linarith
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have hχ := layerCut_smooth n hR hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num)
  have hc := layerCut_outside n hR hd (by norm_num : (13:ℝ) < 17)
  rw [projected_const_mul hr h₀ hb hχ hc hu,boxPair_smul,
    boxPair_leray hd φ (unitLocal_smooth hr h₀ hb hχ hc hu),
    boxPair_unitLocal hd hr h₀ hb hχ hc hu]
  rfl

private theorem advectiveResidual_sum {ι : Type} [Fintype ι] {Z : ι → Slice} (hD : 0 < D)
    (hv : SmoothSlice v) (hz : ∀ i, SmoothSlice (Z i)) :
    stressResidual D (smooth_advectiveStress hv (smoothSlice_sum Finset.univ (fun i _ => hz i))) =
      ∑ i, stressResidual D (smooth_advectiveStress hv (hz i)) :=
  (stressResidual_sum_of_eq hD (fun i => smooth_advectiveStress hv (hz i))
    (smooth_advectiveStress hv (smoothSlice_sum Finset.univ (fun i _ => hz i)))
    (advectiveStress_sum v Z).symm).symm

theorem advectionCommutator_sum {ι : Type} [Fintype ι] {Z W : ι → Slice}
    (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hv : SmoothSlice v)
    (hz : ∀ i, SmoothSlice (Z i)) (hw : ∀ i, SmoothSlice (W i)) :
    advectionCommutator n hR hD hv (smoothSlice_sum Finset.univ (fun i _ => hz i))
      (smoothSlice_sum Finset.univ (fun i _ => hw i)) =
        ∑ i, advectionCommutator n hR hD hv (hz i) (hw i) := by
  have hd : 0 < D := by linarith
  unfold advectionCommutator
  rw [advectiveResidual_sum hd hv hw,advectiveResidual_sum hd hv hz,map_sum,
    Finset.sum_sub_distrib]

theorem advectiveResidual_zero (hD : 0 < D) (hv : SmoothSlice v)
    (hz : SmoothSlice z) (he : v = 0) :
    stressResidual D (smooth_advectiveStress hv hz) = 0 := by
  ext φ
  rw [stressResidual_entries hD]
  simp [advectiveStress,outerTensor,he]

theorem advection_gated (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hg : g = 1 ∨ v = 0) :
    stressResidual D (smooth_advectiveStress hv hw) =
      gatedLayer n hR hD g (stressResidual D (smooth_advectiveStress hv hz)) +
        advectionCommutator n hR hD hv hz hw := by
  rw [advectionCommutator,gatedLayer,LinearMap.smul_apply]
  rcases hg with rfl | he
  · rw [one_smul]
    abel
  rw [advectiveResidual_zero (by linarith : 0 < D) hv hz he,map_zero,smul_zero,zero_add,sub_zero]

namespace MovingCut

variable {α β σ : ℝ} {n : ℕ} {G S S' : ℝ → ℝ} {ψ : ℝ → Torus → ℝ}

theorem localInput_layer (m : MovingCut α β σ (relativeRadius D S) S'
    (layerGate n D 13 17 S G) ψ) (V : Velocity) {t : ℝ} (hr : 0 < S t) (hD : S t ≤ D/40) :
    m.localInput V t = G t • unitLocal (m.pos t) (layerCut n D (S t) 13 17) (V t) :=
  unitLocal_const_mul (m.pos t)
    (layerCut_smooth n hr hD (by norm_num) (by norm_num) (by norm_num)) _ _

private theorem projected_layer (m : MovingCut α β σ (relativeRadius D S) S'
    (layerGate n D 13 17 S G) ψ) {V : Velocity} {t : ℝ} (hr : 0 < S t) (hD : S t ≤ D/40)
    (hv : SmoothSlice (V t)) :
    m.projected V t = G t • leray (unitLocal (m.pos t) (layerCut n D (S t) 13 17) (V t)) := by
  have hd : 0 < D := by linarith
  exact projected_const_mul (m.pos t)
    (layer_bounds n hr hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
    (layer_small n hr hD (by norm_num) (by norm_num))
    (layerCut_smooth n hr hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num))
    (layerCut_outside n hr hd (by norm_num)) hv (G t)

private theorem projected_boxPair (m : MovingCut α β σ (relativeRadius D S) S'
    (layerGate n D 13 17 S G) ψ) {V : Velocity} {t : ℝ} (hr : 0 < S t) (hD : S t ≤ D/40)
    (hv : SmoothSlice (V t)) (φ : SpatialTest) :
    boxPair D φ (m.projected V t) = gatedLayer n hr hD (G t) (sliceResidual D hv) φ :=
  gatedLayer_projected n hr hD (G t) hv φ

end MovingCut
end CriticalNS.Fourier

namespace CriticalNS.Scale

open Damped CriticalNS.Fourier Chart Radial MeasureTheory Set Filter
open scoped Real

variable {E : ℝ → ℝ} {b a c q t : ℝ}

theorem moving_projected (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (α β : ℝ) {Z : Velocity}
    (hz : SmoothSlice (Z t)) :
    let D := b/a
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    m.projected Z t = gateTime E b a q t •
      leray (unitLocal (m.pos t) (layerCut n D (R t) 13 17) (Z t)) := by
  intro D R m
  have hp := extendedRadius_floor hc hb ha hq E t
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  exact m.projected_layer (V := Z) (t := t) (hp.1.trans_le hp.2) (hd.1.trans hd.2.le) hz

end CriticalNS.Scale

end Shard_DampedGatedLayer

section Shard_DampedLinearScale

/-!
# Scale Substitution for the Linear Commutator

A radius lower bound C Bᵖ gives stress exponent 1/2 + p/4. The force retains both summation upper bounds,
achieving the full p when band depth is bounded. The realized extended radius satisfies the lower bound together with the inactive region.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Radial MeasureTheory Set Filter
open scoped Real ENNReal NNReal

variable {E : ℝ → ℝ} {N n k : ℕ} {b a d g p c C R : ℝ}

private theorem extended_power (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (had : a ≤ d)
    (E : ℝ → ℝ) (t g : ℝ) :
    c / √d * b^(1-g/2) ≤ extendedRadius E c b a (η b g) t := by
  have hd := ha.trans_le had
  refine le_trans ?_ (extendedRadius_floor hc hb ha (η_pos hb g) E t).2
  calc
    _ ≤ c / √a * b^(1-g/2) := by gcongr
    _ = c*(b/a)*√(a * η b g) := by
      rw [η,Real.sqrt_mul ha.le,Real.sqrt_eq_rpow (b^(-g)),
        ← Real.rpow_mul hb.le,Real.rpow_sub hb,Real.rpow_one,neg_mul,
        show g*(1/2) = g/2 by ring,Real.rpow_neg hb.le]
      have hp := Real.sqrt_pos.mpr ha
      field_simp
      rw [Real.sq_sqrt ha.le]

theorem extended_power_step (hE : LipEnergy E) (hc : 0 < c) (N n : ℕ) (t : ℝ) :
    let d := 1 + supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    c / √d * b ^ radiusExp ≤ extendedRadius E c b a (η b γ₁) t := by
  intro d b a
  exact extended_power hc (pace.B_pos N n) (pace.δ_pos (start_pos hE) γ₁ N n)
    (pace.δ_le_start (start_pos hE) γ₁_pos.le N n) E t γ₁

private theorem linear_decay (hb : 0 < b) (hc : 0 < C) (hr : C*b^p ≤ R) :
    (√b)⁻¹ * R^(-(1/4:ℝ)) ≤ C^(-(1/4:ℝ)) * b^(-(1/2+p/4)) := by
  have hp := mul_pos hc (Real.rpow_pos_of_pos hb p)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hr (by norm_num : -(1/4:ℝ) ≤ 0))
      (by positivity : 0 ≤ (√b)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos hb p).le,← Real.rpow_mul hb.le,
    Real.sqrt_eq_rpow,← Real.rpow_neg hb.le,mul_left_comm,← Real.rpow_add hb,
    show -(1/2:ℝ)+p * -(1/4) = -(1/2+p/4) by ring]

private theorem linearStressSeries_power (hb : 0 < b) (hc : 0 < C) (hr : C*b^p ≤ R) :
    linearStressSeries b R ≤ (22/7 * C^(-(1/4:ℝ))) * b^(-(1/2+p/4)) :=
  (mul_le_mul_of_nonneg_left (linear_decay hb hc hr) (by norm_num : (0:ℝ) ≤ 22/7)).trans_eq
    (mul_assoc _ _ _).symm

private theorem linearForceSeries_power (hb : 0 < b) (hc : 0 < C) (hr : C*b^p ≤ R) (k : ℕ) :
    let s := 1/2+p/4
    let U := C^(-(1/4:ℝ)) / C
    linearForceSeries b R k ≤ 22/7 * U * b^(-(s+p)) +
      min ((((k:ℝ)+1)/C) * b^(-p)) (4 * √U * b^(-(s+p)/2)) := by
  intro s U
  have hv : 0 < U := by unfold U; positivity
  have hx : ((√b)⁻¹ * R^(-(1/4:ℝ))) / R ≤ U * b^(-(s+p)) := by
    refine (div_le_div₀ (by positivity) (linear_decay hb hc hr) (by positivity) hr).trans_eq ?_
    rw [neg_add s p,Real.rpow_add hb,Real.rpow_neg hb.le p]
    unfold U s
    ring
  unfold linearForceSeries linearStressSeries
  rw [mul_div_assoc, mul_assoc (22/7) U]
  refine add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) (min_le_min ?_ ?_)
  · refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < C*b^p) hr).trans_eq ?_
    rw [Real.rpow_neg hb.le]
    ring
  rw [mul_assoc 4]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hx).trans_eq ?_) (by norm_num)
  rw [Real.sqrt_mul hv.le,Real.sqrt_eq_rpow (b^(-(s+p))),← Real.rpow_mul hb.le,
    show -(s+p)*(1/2) = -(s+p)/2 by ring]

private theorem linearForceSeries_count (hb : 1 ≤ b) (hc : 0 < C) (hp : 0 ≤ p) (hr : C*b^p ≤ R)
    (k : ℕ) :
    linearForceSeries b R k ≤ ((22/7*C^(-(1/4:ℝ)) + (k+1))/C) * b^(-p) := by
  have hb₀ := zero_lt_one.trans_le hb
  have he := linearForceSeries_power hb₀ hc hr k
  refine he.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
    (by linarith : -(1/2+p/4+p) ≤ -p)) (by positivity)) (min_le_left _ _)).trans_eq ?_
  ring

variable {K V W A : ℝ} {j : ℕ}

@[expose] def linearBudget (c K A : ℝ) :=
  (cutMotionBase * refLayerScale^2 * (c^2*K) +
    3 * (2*(cutSingleCost cost * refLayerScale^2) + cutDoubleCost cost * refLayerScale^3)) * A

private theorem linearBudget_nonneg (c : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) : 0 ≤ linearBudget c K A := by
  have ha := cutMotionBase_nonneg
  have hb := cutSingleCost_nonneg cost_nonneg
  have hd := cutDoubleCost_nonneg cost_nonneg
  have hr := refLayerScale_pos
  unfold linearBudget
  positivity

private theorem linearFactor_polynomial (hN : 2 ≤ N) (hm : 1 ≤ m N n) (c : ℝ)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hA : max W (π*4/3*V) ≤ A * m N n ^ j) :
    linearForceFactor n c K V W ≤ linearBudget c K A * m N n ^ (j+6) ∧
    linearStressFactor n c K V W ≤ linearBudget c K A * m N n ^ (j+6) := by
  have hk := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have h₀ := motionFactor_nonneg n c hK
  have h₁ := cutSingleCost_nonneg hk
  have h₂ := cutDoubleCost_nonneg hk
  have h₃ := cutMotionBase_nonneg
  have h₄ := cutSingleCost_nonneg cost_nonneg
  have h₅ := cutDoubleCost_nonneg cost_nonneg
  have hr := refLayerScale_pos
  have h₆ : m N n ^ 4 ≤ m N n ^ 6 := pow_le_pow_right₀ hm (by decide)
  have hm' := zero_le_one.trans hm
  have hi := (cutMotionCost_scale hN n).trans
    (mul_le_mul_of_nonneg_left h₆ (by positivity))
  have hj := (cutSingleCost_scale hN n).trans
    (mul_le_mul_of_nonneg_left h₆ (by positivity))
  have hq : 0 ≤ max W (π*4/3*V) := le_max_of_le_left hW
  have hle : linearForceFactor n c K V W ≤ linearStressFactor n c K V W := by
    unfold linearForceFactor linearStressFactor
    refine mul_le_mul_of_nonneg_right ?_ hq
    unfold linearForceCost linearStressCost
    exact max_le (by linarith) (by linarith)
  suffices hs : linearStressFactor n c K V W ≤ linearBudget c K A * m N n ^ (j+6) from
    ⟨hle.trans hs,hs⟩
  refine (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ c^2*K))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2))
      (cutDoubleCost_scale hN n)) (by norm_num : (0:ℝ) ≤ 3))) hA hq (by positivity)).trans_eq ?_
  rw [linearBudget,pow_add]
  ring

@[expose] def linearStressBudget (c K A C : ℝ) :=
  linearBudget c K A * (22/7 * C^(-(1/4:ℝ)))

@[expose] def linearForceBudget (c K A C d : ℝ) :=
  linearBudget c K A * ((22/7 * C^(-(1/4:ℝ)) + depthCost d γ₁ γ₂) / C)

private theorem linear_polynomial (hN : 2 ≤ N) (hm : 1 ≤ m N n)
    (hd : 0 < d) (hc : 0 < C) (hR : C * pace.B N n ^ radiusExp ≤ R)
    (hℓ : η (pace.B N n) γ₂ ≤ (1 / pace.L d γ₁ N n) / 2 ^ k)
    (c : ℝ) (hK : 0 ≤ K) (hW : 0 ≤ W) (hA₀ : 0 ≤ A)
    (hA : max W (π * 4 / 3 * V) ≤ A * m N n ^ j) :
    linearForceFactor n c K V W * linearForceSeries (pace.B N n) R k ≤
      linearForceBudget c K A C d * m N n ^ (j + 10) * pace.B N n ^ (-radiusExp) ∧
    linearStressFactor n c K V W * linearStressSeries (pace.B N n) R ≤
      linearStressBudget c K A C * m N n ^ (j + 6) * pace.B N n ^ (-linearStressDecay) := by
  have hb := pace.B_pos N n
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hm₀ := m_nonneg N n
  have hL := linearBudget_nonneg c hK hA₀
  obtain ⟨hF, hS⟩ := linearFactor_polynomial hN hm c hK hW hA
  constructor
  · have h₁ := linearForceSeries_count (pace.B_ge_one N n) hc radiusExp_pos.le hR k
    have h₂ := pace.depth_le hd γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le hm hℓ
    have h₃ : 22 / 7 * C ^ (-(1 / 4 : ℝ)) ≤ 22 / 7 * C ^ (-(1 / 4 : ℝ)) * m N n ^ 4 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
    have h₄ := h₁.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add h₃ h₂) hc.le) (by positivity))
    refine (mul_le_mul hF h₄ (linearForceSeries_nonneg hb hR₀ k) (by positivity)).trans_eq ?_
    rw [linearForceBudget, pow_add, pow_add]
    ring
  have h₁ := linearStressSeries_power hb hc hR
  refine (mul_le_mul hS h₁ (linearStressSeries_nonneg hb hR₀) (by positivity)).trans_eq ?_
  rw [linearStressBudget, linearStressDecay]
  ring

theorem eventually_polynomial_decay {θ ε C p : ℝ} (hθ : θ < p)
    (hC : 0 ≤ C) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ j * pace.B N n^(-p) < ε * pace.B N n^(-θ) := by
  filter_upwards [pace.polynomial_rpow_lt (sub_pos.mpr hθ) hC (j : ℝ) hε] with N h
  intro n
  have hb := pace.B_pos N n
  have hh := h n
  rw [Real.rpow_natCast] at hh
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hb (-θ)))
  rw [mul_assoc _ (pace.B N n ^ (-(p-θ))),← Real.rpow_add hb,show -(p-θ) + -θ = -p by ring]

private theorem eventual_linear {θ η₀ ε : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (j : ℕ)
    (hθ : θ < radiusExp) (hη : η₀ < linearStressDecay) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ V W t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let R := extendedRadius E c b a (η b γ₁) t
      η b γ₂ ≤ (1/pace.L d γ₁ N n)/2^k → 0 ≤ W → max W (π*4/3*V) ≤ A*m N n^j →
      linearForceFactor n c K V W * linearForceSeries b R k < ε * b^(-θ) ∧
      linearStressFactor n c K V W * linearStressSeries b R < ε * b^(-η₀) := by
  let d := 1+supEnergy E
  let C := c / √d
  have hd : 0 < d := start_pos hE
  have hC : 0 < C := by unfold C; positivity
  have hL := linearBudget_nonneg c hK hA
  have hdepth := depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le
  have hF : 0 ≤ linearForceBudget c K A C d := by unfold linearForceBudget; positivity
  have hS : 0 ≤ linearStressBudget c K A C := by unfold linearStressBudget; positivity
  filter_upwards [eventually_polynomial_decay (pace := pace) hθ hF hε (j+10),
    eventually_polynomial_decay (pace := pace) hη hS hε (j+6),eventually_ge_atTop (2:ℕ),
    eventually_m (eventually_ge_atTop (1:ℝ))] with N h₁ h₂ hN hm
  intro n k V W t _ _ _ _ hℓ hW hh
  obtain ⟨hf,hs⟩ := linear_polynomial (pace := pace) hN (hm n) hd hC
    (extended_power_step (pace := pace) hE hc N n t) hℓ c hK hW hA hh
  exact ⟨hf.trans_lt (h₁ n),hs.trans_lt (h₂ n)⟩

open CriticalNS.Scheme

theorem eventual_linear_grid {T U₀ M₀ κ θ η₀ ε : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (i j : ℕ)
    (hθ : θ < radiusExp) (hη : η₀ < linearStressDecay) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ, ∀ H : Option ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let ℓ := (1/pace.L d γ₁ N n)/2^k
      let R := extendedRadius E c b a (η b γ₁) t
      let S := gridSelection pace T d γ₁ N n ℓ
      let P₀ := potentialTop S (2*orbitBudget U) p hκ H (M+rawBudget U)
      let Q₀ := potentialOne b γ₂ (2*orbitBudget U) hκ (M+rawBudget U)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      linearForceFactor n c K P₀ Q₀ * linearForceSeries b R k < ε * b^(-θ) ∧
      linearStressFactor n c K P₀ Q₀ * linearStressSeries b R < ε * b^(-η₀) := by
  let d := 1+supEnergy E
  let W := timeInputCost U₀ M₀
  let A := max (oneScale W hκ) (π*4/3*topScale T d γ₁ W p hκ)
  have hw : 0 ≤ W := timeInputCost_nonneg hu hm
  have ho : 0 ≤ oneScale W hκ := mul_nonneg (oneFactor_nonneg hκ) hw
  have hA : 0 ≤ A := le_max_of_le_left ho
  filter_upwards [eventual_linear (pace := pace) hE hc hK hA (max i j + 44) hθ hη hε,
    eventual_time_coefficients (pace := pace) hT (start_pos hE) γ₁_pos.le hw hp hκ₀ hκ (max i j),
    eventually_m (eventually_ge_atTop (1:ℝ))] with N h hprice hN
  intro n k U M t H _ b _ ℓ _ _ P₀ Q₀ hℓ hU hM h₁ h₂
  have hA₀ := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  have hB₀ := add_nonneg hM (rawBudget_nonneg hU)
  have hh := hprice n ℓ _ _ H hℓ hA₀ hB₀ (timeInput_polynomial (hN n) hU hu hm h₁ h₂)
  have hQ₀ : 0 ≤ Q₀ := potentialOne_nonneg (pace.B_pos N n) _ hA₀ hκ₀ hκ hB₀
  refine h n k P₀ Q₀ t hℓ hQ₀ (max_le ?_ ?_)
  · exact hh.2.1.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (hN n)
      (Nat.le_add_right _ _)) (pow_nonneg (m_nonneg N n) _) hA)
  exact (mul_le_mul_of_nonneg_left hh.1 (by positivity : (0:ℝ) ≤ π*4/3)).trans
    ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (m_nonneg N n) _)))

end CriticalNS.Scale

end Shard_DampedLinearScale

section Shard_ActiveRadius

/-! Convert activity conditions into a uniform radius comparison. Direct comparison between wavelength and radius is used only for the lowest wavelength with an upper cutoff. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Set Filter
open scoped Real

variable {E : ℝ → ℝ} {N n : ℕ} {c b R κ ℓ : ℝ}

@[expose] def activeSlope (E : ℝ → ℝ) (c : ℝ) := √(2*c^2 / (1+supEnergy E))

theorem activeSlope_pos (hE : LipEnergy E) (hc : 0 < c) : 0 < activeSlope E c :=
  Real.sqrt_pos.mpr (div_pos (by positivity) (start_pos hE))

theorem active_radius_step (hE : LipEnergy E) (hc : 0 < c) (N n : ℕ) (t : ℝ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    2 ≤ energyTime E b a t → activeSlope E c * b ≤ shellRadius E c b a t := by
  intro d b a ht
  have hd := start_pos hE
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 2*c^2) ha (pace.δ_le_start hd γ₁_pos.le N n))) hb.le).trans
    (radius_active hE.nonneg hc hb ha ht)

private theorem two_sqrt_le_active (hb : 0 < b) (hκ : 0 < κ) (hk : (2/κ)^2 ≤ b)
    (hr : κ*b ≤ R) : 2*√b ≤ R := by
  have h : 2 ≤ κ * √b := by
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp (Real.le_sqrt_of_sq_le hk)
  exact ((mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg b)).trans_eq
    (by rw [mul_assoc,Real.mul_self_sqrt hb.le])).trans hr

private theorem eta_le_sqrt (hb : 1 ≤ b) : η b γ₂ ≤ √b :=
  (η_le_one hb (γ₁_pos.trans γ₁_lt_γ₂).le).trans (Real.one_le_sqrt.mpr hb)

private theorem wavelength_le_active (hb : 1 ≤ b) (hℓ : ℓ ≤ 2*η b γ₂)
    (hr : 2*√b ≤ R) : ℓ ≤ R :=
  hℓ.trans ((mul_le_mul_of_nonneg_left (eta_le_sqrt hb) zero_le_two).trans hr)

theorem eventual_active_radius (hE : LipEnergy E) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let R := shellRadius E c b a t
      2 ≤ energyTime E b a t → activeSlope E c*b ≤ R ∧ 2*√b ≤ R ∧ η b γ₂ ≤ R := by
  have hk := activeSlope_pos hE hc
  filter_upwards [pace.eventually_B (eventually_ge_atTop ((2 / activeSlope E c)^2))]
    with N hN
  intro n t _ b _ R ht
  have h := active_radius_step (pace := pace) hE hc N n t ht
  have hr := two_sqrt_le_active (pace.B_pos N n) hk (hN n) h
  exact ⟨h,hr,(eta_le_sqrt (pace.B_ge_one N n)).trans ((le_mul_of_one_le_left
    (Real.sqrt_nonneg b) (by norm_num : (1:ℝ) ≤ 2)).trans hr)⟩

end CriticalNS.Scale

end Shard_ActiveRadius

section Shard_GridPair

/-!
# Time Coefficients from Simultaneous Selection

Keep the two endpoints and the first-order price carrying the band count separate,
merging with the ball-volume factor only at the end so local energy and advection can share them.
-/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Filter
open scoped Real

variable {T d g W p κ : ℝ}

@[expose] def gridPairScale (T d g W p : ℝ) (hκ : κ < 1/4) :=
  max (oneScale W hκ) (π*4/3*topScale T d g W p hκ)

theorem gridPairScale_nonneg (T d g : ℝ) (hW : 0 ≤ W) (p : ℝ) (hκ : κ < 1/4) :
    0 ≤ gridPairScale T d g W p hκ :=
  le_max_of_le_left (mul_nonneg (oneFactor_nonneg hκ) hW)

private theorem peak_le_localPair {P : ℝ} (hP : 0 ≤ P) (Q : ℝ) : P ≤ max Q (π*4/3*P) :=
  le_max_of_le_right (le_mul_of_one_le_left hP (by linarith [Real.two_le_pi]))

private theorem gridPair_polynomial {x P Q : ℝ} {j : ℕ} (hx : 1 ≤ x) (hW : 0 ≤ W)
    {hκ : κ < 1/4} (hP : P ≤ topScale T d g W p hκ * x^(j+44))
    (hQ : Q ≤ oneScale W hκ * x^j) :
    max Q (π*4/3*P) ≤ gridPairScale T d g W p hκ * x^(j+44) := by
  have hA := gridPairScale_nonneg T d g hW p hκ
  have hx₀ := zero_le_one.trans hx
  refine max_le (hQ.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hx
    (Nat.le_add_right _ _)) (pow_nonneg hx₀ _) hA)) ?_
  exact (mul_le_mul_of_nonneg_left hP (by positivity : (0:ℝ) ≤ π*4/3)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg hx₀ _)))

theorem eventual_grid_pair {U₀ M₀ : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hu : 0 ≤ U₀) (hm : 0 ≤ M₀) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ U M : ℝ, ∀ H : Option ℝ,
      let b := pace.B N n
      let S := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop S (2*orbitBudget U) p hκ H (M+rawBudget U)
      let Q₀ := potentialOne b γ₂ (2*orbitBudget U) hκ (M+rawBudget U)
      let W := timeInputCost U₀ M₀
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      0 ≤ P₀ ∧ 0 ≤ Q₀ ∧
      max Q₀ (π*4/3*P₀) ≤ gridPairScale T d g W p hκ * m N n ^ (max i j + 44) ∧
      P₀ ≤ topScale T d g W p hκ * m N n ^ (max i j + 44) ∧
      Q₀ ≤ oneScale W hκ * m N n ^ max i j ∧
      Fintype.card (Bands (1/pace.L d g N n) ℓ) * Q₀ ≤
        derivativeScale T d g W hκ * m N n ^ (max i j + 4) := by
  have hw := timeInputCost_nonneg hu hm
  filter_upwards [eventual_time_coefficients (pace := pace) hT hd hg hw hp hκ₀ hκ (max i j),
    eventually_m (eventually_ge_atTop (1:ℝ))] with N hprice hN
  intro n ℓ U M H b S P₀ Q₀ _ hℓ hU hM h₁ h₂
  have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  have hB := add_nonneg hM (rawBudget_nonneg hU)
  have hh := hprice n ℓ _ _ H hℓ hA hB (timeInput_polynomial (hN n) hU hu hm h₁ h₂)
  exact ⟨potentialTop_nonneg S hA hp hκ H hB,
    potentialOne_nonneg (pace.B_pos N n) _ hA hκ₀ hκ hB,
    gridPair_polynomial (hN n) hw hh.1 hh.2.1, hh⟩

end CriticalNS.Scale

end Shard_GridPair

section Shard_AdvectionPolynomial

/-! Advection term in the active region. Both logarithms take h as the wavelength lower bound;
the three coefficients retain m^8, m^15, and m^14, respectively, and decay as B^(-1/2) after merging. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open CriticalNS.Fourier
open scoped Real

variable {D R ℓ h b κ A C P Q W : ℝ} {N n j : ℕ}

private theorem advCost_mono {I I' O O' G G' : ℝ} (hb : 0 < b) (hr : 0 < R)
    (hi : I ≤ I') (ho : O ≤ O') (hg : G ≤ G') :
    advCost b R I O G ≤ advCost b R I' O' G' := by
  unfold advCost advFactor
  gcongr

private theorem advCost_split (hN : 2 ≤ N) (hb : 0 < b) (hκ : 0 < κ) (hR : κ*b ≤ R)
    (hh : 0 < h) (hℓ : h ≤ ℓ) (hD : ℓ ≤ D) (hr : h ≤ R)
    (hA : lerayDepth D h ≤ A * m N n ^ 4) (hA₀ : 0 ≤ A)
    (C : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    let K := layerCutCost n 13 17
    let P' := loczPeakCost D ℓ P K
    let Q' := loczMassCost D ℓ P Q K
    advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q') (advLargeCost n D R P P') ≤
      (2 * (advInnerBase C * m N n ^ 8 * Q +
        2 * (advOuterScale A C * m N n ^ 15 * max Q (π*4/3*P))) +
        8/7 * (advLargeScale A * m N n ^ 14 * P)) * (((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹) := by
  have hD₀ := (hh.trans_le hℓ).trans_le hD
  have hA' := (lerayDepth_antitone hD₀ hh hℓ).trans hA
  have hi := advInnerCost_scale hN n C hQ
  have ho := advOuterCost_scale hN (hh.trans_le hℓ) hD hA' C P hQ
  have hg := advLargeCost_floor hN hh hℓ hD hr hA hP
  have hg₀ := advLargeScale_nonneg hA₀
  have hm := m_nonneg N n
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  exact (advCost_mono hb (hh.trans_le hr) hi ho hg).trans (advCost_active hb hκ hR
    ((advInnerCost_nonneg n C hQ).trans hi)
    ((advOuterCost_nonneg n C hQ (loczMassCost_nonneg D ℓ P hQ hK)).trans ho) (by positivity))

@[expose] def advectionBudget (A C W κ : ℝ) :=
  (2*(advInnerBase C + 2*advOuterScale A C) + 8/7 * advLargeScale A) *
    W * ((κ+1)^((3:ℝ)/4) / κ)

private theorem advectionBudget_nonneg (hA : 0 ≤ A) (C : ℝ) (hW : 0 ≤ W) (hκ : 0 < κ) :
    0 ≤ advectionBudget A C W κ := by
  have hi := advInnerBase_nonneg C
  have ho := advOuterScale_nonneg hA C
  have hg := advLargeScale_nonneg hA
  unfold advectionBudget
  positivity

private theorem advection_polynomial (hN : 2 ≤ N) (hb : 0 < b) (hκ : 0 < κ) (hR : κ*b ≤ R)
    (hh : 0 < h) (hℓ : h ≤ ℓ) (hD : ℓ ≤ D) (hr : h ≤ R)
    (hA : lerayDepth D h ≤ A * m N n ^ 4) (hA₀ : 0 ≤ A)
    (C : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : max Q (π*4/3*P) ≤ W*m N n^j) :
    let K := layerCutCost n 13 17
    let P' := loczPeakCost D ℓ P K
    let Q' := loczMassCost D ℓ P Q K
    advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q') (advLargeCost n D R P P') ≤
      advectionBudget A C W κ * m N n ^ (j+15) * b^(-(1/2:ℝ)) := by
  have hi := advInnerBase_nonneg C
  have ho := advOuterScale_nonneg hA₀ C
  have hg := advLargeScale_nonneg hA₀
  have hm := adv_m_ge_one hN n
  have hm₀ := m_nonneg N n
  have h₁ := pow_le_pow_right₀ hm (by decide : 8 ≤ 15)
  have h₂ := pow_le_pow_right₀ hm (by decide : 14 ≤ 15)
  have hp := (peak_le_localPair hP Q).trans hPQ
  have hq := (le_max_left _ _).trans hPQ
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ hi) hq hQ (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hPQ
    (by positivity : 0 ≤ advOuterScale A C * m N n ^ 15)
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_left h₂ hg) hp hP (by positivity)
  refine (advCost_split hN hb hκ hR hh hℓ hD hr hA hA₀ C hP hQ).trans ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ zero_le_two))
      zero_le_two) (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 8/7)))
      (by positivity : 0 ≤ ((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹)).trans_eq ?_
  rw [advectionBudget, pow_add, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  ring

end CriticalNS.Scale

end Shard_AdvectionPolynomial

section Shard_AdvectionGrid

/-! Substitute grid parameters from time selection into the active-region advection term.
Compared to the original 1/10, the current estimate gains an extra 2/5 before deducting polynomial losses. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Filter
open scoped Real

variable {E : ℝ → ℝ} {c W p θ ε : ℝ}

private theorem advection_margin : (1/2:ℝ) - 1/10 = 2/5 := by norm_num

private theorem eventual_advection (hE : LipEnergy E) (hc : 0 < c) (hW : 0 ≤ W) (j : ℕ)
    (hθ : θ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ P Q t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let R := shellRadius E c b a t
      let C := √(supEnergy E) / c
      let K := layerCutCost n 13 17
      let P' := loczPeakCost D ℓ P K
      let Q' := loczMassCost D ℓ P Q K
      2 ≤ energyTime E b a t → η b γ₂ ≤ ℓ → ℓ ≤ D → 0 ≤ P → 0 ≤ Q →
      max Q (π*4/3*P) ≤ W*m N n^j →
      advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q') (advLargeCost n D R P P') <
        ε * b^(-θ) := by
  let d := 1+supEnergy E
  let C := √(supEnergy E) / c
  have hd := start_pos hE
  have hq := (γ₁_pos.trans γ₁_lt_γ₂).le
  have hA := (depthCost_pos d γ₁_pos.le hq).le
  have hκ := activeSlope_pos hE hc
  have hF := advectionBudget_nonneg hA C hW hκ
  filter_upwards [eventual_active_radius (pace := pace) hE hc, eventually_ge_atTop (2:ℕ),
    eventually_polynomial_decay (pace := pace) hθ hF hε (j+15)] with N hr hN hprice
  intro n ℓ P Q t _ b _ _ _ _ _ _ _ ht hℓ hD hP hQ hPQ
  obtain ⟨hR,_,h₀⟩ := hr n t ht
  have hb := pace.B_pos N n
  have hdepth := lerayDepth_eta (pace := pace) hd γ₁_pos.le hq (adv_m_ge_one hN n)
  exact (advection_polynomial hN hb hκ hR (η_pos hb _) hℓ hD h₀ hdepth hA C hP hQ hPQ).trans_lt
    (hprice n)

theorem eventual_advection_grid {T U₀ M₀ κ : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (i j : ℕ)
    (hθ : θ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ, ∀ H : Option ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := D/2^k
      let R := shellRadius E c b a t
      let C := √(supEnergy E) / c
      let S := gridSelection pace T d γ₁ N n ℓ
      let P₀ := potentialTop S (2*orbitBudget U) p hκ H (M+rawBudget U)
      let Q₀ := potentialOne b γ₂ (2*orbitBudget U) hκ (M+rawBudget U)
      let K := layerCutCost n 13 17
      let P' := loczPeakCost D ℓ P₀ K
      let Q' := loczMassCost D ℓ P₀ Q₀ K
      2 ≤ energyTime E b a t → η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M →
      U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      advCost b R (advInnerCost n C Q₀) (advOuterCost n C Q₀ Q') (advLargeCost n D R P₀ P') <
        ε * b^(-θ) := by
  let d := 1+supEnergy E
  have hd := start_pos hE
  have hW := gridPairScale_nonneg T d γ₁ (timeInputCost_nonneg hu hm) p hκ
  filter_upwards [eventual_advection (pace := pace) hE hc hW (max i j + 44) hθ hε,
    eventual_grid_pair (pace := pace) hT hd γ₁_pos.le hu hm hp hκ₀ hκ i j] with N hcost hgrid
  intro n k U M t H _ _ _ D ℓ _ _ _ P₀ Q₀ _ _ _ ht hℓ hU hM h₁ h₂
  have hD : 0 < D := one_div_pos.mpr (pace.L_pos hd _ _ _)
  have hℓD : ℓ ≤ D := div_le_self hD.le (one_le_pow₀ (by norm_num))
  obtain ⟨hP,hQ,hPQ,_⟩ := hgrid n ℓ U M H hℓ hU hM h₁ h₂
  exact hcost n ℓ P₀ Q₀ t ht hℓ hℓD hP hQ hPQ

end CriticalNS.Scale

end Shard_AdvectionGrid
