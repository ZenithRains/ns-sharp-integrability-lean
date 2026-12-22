module

public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Uniqueness.LorentzSobolev
public import CriticalNS.Uniqueness.WeakRegularity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse Negative-Laplacian Multiplier Theory and Closed-Interval Weak Evolution

Monograph chapter `CriticalNS.Uniqueness.NegativeEvolution` consolidating 2 topological layer sections.
-/

public section
noncomputable section

section Shard_NegativeOperator

/-!
Spatial `L²` theory of the inverse negative-Laplacian `𝒢 = (-Δ)⁻¹` on the three-dimensional
unit torus `𝕋³`: the `Ḣ⁻¹` homogeneous negative-Sobolev seminorm, `H¹` and `L⁶` convergence
bounds for frequency-cube truncations of `∇𝒢`, and uniform `L²` projection convergence
over compact time images.
-/

namespace CriticalNS

open MeasureTheory Filter Set UnitAddTorus
open scoped Real ENNReal Topology RealInnerProductSpace ComplexConjugate

/-! ### 1. Truncated Inverse-Laplacian Multiplier and `Ḣ⁻¹` Seminorm -/

@[expose] def poissonCubeSymbol (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ Fourier.frequencyCube n then Fourier.poissonSymbol k else 0

private theorem poissonCube_finite (n : ℕ) : Fourier.FiniteSymbol (poissonCubeSymbol n) := by
  refine ⟨(Fourier.frequencyCube n).finite_toSet.subset ?_, ?_⟩
  · intro k hk
    by_contra h
    exact hk (ite_eq_right h)
  · intro k
    simp only [poissonCubeSymbol, Fourier.mem_frequencyCube, norm_neg, Fourier.poissonSymbol_conj]
    split_ifs <;> simp

private theorem poissonCubeSymbol_zero (n : ℕ) : poissonCubeSymbol n 0 = 0 := by
  simp [poissonCubeSymbol, Fourier.poissonSymbol_zero]

@[expose] def solvePoissonCube (n : ℕ) (v : Slice) : Slice :=
  Fourier.vectorMultiplier (poissonCubeSymbol n) v

/-! Truncated Fourier symbol `+(4π²|k|²)⁻¹` of `𝒢 = (-Δ)⁻¹` on `frequencyCube n`,
vanishing at zero frequency via `0⁻¹ = 0`. -/
@[expose] def invLapSymbol (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ Fourier.frequencyCube n then ((Fourier.frequencySquare k : ℂ))⁻¹ else 0

theorem invLap_finite (n : ℕ) : Fourier.FiniteSymbol (invLapSymbol n) := by
  refine ⟨(Fourier.frequencyCube n).finite_toSet.subset ?_, ?_⟩
  · intro k hk
    by_contra h
    exact hk (ite_eq_right h)
  · intro k
    simp only [invLapSymbol, Fourier.mem_frequencyCube, norm_neg, Fourier.frequencySquare_neg]
    split_ifs <;> simp

private theorem invLapSymbol_zero (n : ℕ) : invLapSymbol n 0 = 0 := by
  simp [invLapSymbol, Fourier.frequencySquare_zero]

@[expose] def invLapCube (n : ℕ) (v : Slice) : Slice :=
  Fourier.vectorMultiplier (invLapSymbol n) v

theorem smooth_invLapCube (n : ℕ) (v : Slice) : Fourier.SmoothSlice (invLapCube n v) :=
  (invLap_finite n).smooth_vector v

private theorem invLapSymbol_eq_neg_poissonCubeSymbol (n : ℕ) (k : Axis → ℤ) :
    invLapSymbol n k = -poissonCubeSymbol n k := by
  simp only [invLapSymbol, poissonCubeSymbol, Fourier.poissonSymbol, inv_neg]
  split_ifs <;> simp

private theorem invLapCube_eq_neg_solvePoissonCube (n : ℕ) (v : Slice) :
    invLapCube n v = -solvePoissonCube n v := by
  ext x i
  change Fourier.scalarMultiplier (invLapSymbol n) (fun y => v y i) x =
    -Fourier.scalarMultiplier (poissonCubeSymbol n) (fun y => v y i) x
  simp only [Fourier.scalarMultiplier, Fourier.realSynthesis, Fourier.synthesis,
    invLapSymbol_eq_neg_poissonCubeSymbol, neg_mul, tsum_neg, Complex.neg_re]

@[expose] def negativeCubeSq (n : ℕ) (v : Slice) : ℝ :=
  ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy v k

@[expose] def negativeNormSq (v : Slice) : ℝ :=
  ∑' k : Axis → ℤ, (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy v k

private theorem frequencySquare_inv_nonneg (k : Axis → ℤ) : 0 ≤ (Fourier.frequencySquare k)⁻¹ :=
  inv_nonneg.mpr (Fourier.frequencySquare_nonneg k)

private theorem frequencySquare_inv_le (k : Axis → ℤ) :
    (Fourier.frequencySquare k)⁻¹ ≤ ((2 * π) ^ 2)⁻¹ := by
  by_cases hk : k = 0
  · rw [hk, Fourier.frequencySquare_zero, inv_zero]
    positivity
  · exact (inv_le_inv₀ (Fourier.frequencySquare_pos hk) (by positivity)).mpr
      (Fourier.frequencySquare_gap hk)

private theorem tendsto_frequencyCube_atTop :
    Tendsto Fourier.frequencyCube atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  obtain ⟨N, hN⟩ := Fourier.frequencyCube_exhausts s
  exact ⟨N, fun n hn => hN.trans (Fourier.frequencyCube_mono hn)⟩

private theorem tendsto_sum_frequencyCube {f : (Axis → ℤ) → ℝ} (hf : Summable f) :
    Tendsto (fun n => ∑ k ∈ Fourier.frequencyCube n, f k) atTop (𝓝 (∑' k, f k)) :=
  hf.hasSum.comp tendsto_frequencyCube_atTop

private theorem summable_negativeMode {v : Slice} (hv : MemLp v 2 dx) :
    Summable (fun k => (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy v k) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (frequencySquare_inv_nonneg k) (Fourier.modeEnergy_nonneg v k))
    (fun k => mul_le_mul_of_nonneg_right (frequencySquare_inv_le k) (Fourier.modeEnergy_nonneg v k))
    ((Regularity.hasSum_L2 hv).summable.mul_left (((2 * π) ^ 2)⁻¹))

private theorem negativeCubeSq_nonneg (n : ℕ) (v : Slice) : 0 ≤ negativeCubeSq n v :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (frequencySquare_inv_nonneg k) (Fourier.modeEnergy_nonneg v k)

theorem negativeNormSq_nonneg (v : Slice) : 0 ≤ negativeNormSq v :=
  tsum_nonneg fun k =>
    mul_nonneg (frequencySquare_inv_nonneg k) (Fourier.modeEnergy_nonneg v k)

private theorem negativeNormSq_le {v : Slice} (hv : MemLp v 2 dx) :
    negativeNormSq v ≤ ((2 * π) ^ 2)⁻¹ * (eLpNorm v 2 dx).toReal ^ 2 := by
  unfold negativeNormSq
  have hsum := Regularity.hasSum_L2 hv
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  exact (summable_negativeMode hv).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (frequencySquare_inv_le k) (Fourier.modeEnergy_nonneg v k))
    (hsum.summable.mul_left _)

private theorem modeEnergy_of_atRest {v : Slice} (h : AtRest v) (k : Axis → ℤ) :
    Fourier.modeEnergy v k = 0 := by
  unfold Fourier.modeEnergy Fourier.sliceCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : mFourierCoeff (fun x => (v x i : ℂ)) k = 0 := by
    rw [Fourier.mFourierCoeff_eq_integral_dx]
    refine integral_eq_zero_of_ae (h.mono fun x hx => ?_)
    simp [hx]
  rw [hz, norm_zero, sq, mul_zero]

theorem negativeNormSq_of_atRest {v : Slice} (h : AtRest v) : negativeNormSq v = 0 := by
  simp [negativeNormSq, modeEnergy_of_atRest h]

theorem tendsto_negativeCubeSq {v : Slice} (hv : MemLp v 2 dx) :
    Tendsto (fun n => negativeCubeSq n v) atTop (𝓝 (negativeNormSq v)) :=
  tendsto_sum_frequencyCube (summable_negativeMode hv)

/-! ### 2. `L²` Limits of Truncated Multipliers and `H¹` / `L⁶` Bounds for `∇𝒢` -/

@[expose] def truncSymbol (M : (Axis → ℤ) → ℂ) (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ Fourier.frequencyCube n then M k else 0

theorem truncSymbol_finite {M : (Axis → ℤ) → ℂ} (hM : ∀ k, M (-k) = conj (M k))
    (n : ℕ) : Fourier.FiniteSymbol (truncSymbol M n) := by
  refine ⟨(Fourier.frequencyCube n).finite_toSet.subset ?_, ?_⟩
  · intro k hk
    by_contra h
    exact hk (ite_eq_right h)
  · intro k
    simp only [truncSymbol, Fourier.mem_frequencyCube, norm_neg, hM]
    split_ifs <;> simp

private theorem vectorMultiplier_sub_symbol {m₁ m₂ : (Axis → ℤ) → ℂ}
    (hm₁ : Fourier.FiniteSymbol m₁) (hm₂ : Fourier.FiniteSymbol m₂) (v : Slice) :
    Fourier.vectorMultiplier (fun k => m₁ k - m₂ k) v =
      Fourier.vectorMultiplier m₁ v - Fourier.vectorMultiplier m₂ v := by
  ext x i
  change (Fourier.synthesis (fun k => (m₁ k - m₂ k) *
      mFourierCoeff (fun y => (v y i : ℂ)) k) x).re =
    (Fourier.synthesis (fun k => m₁ k * mFourierCoeff (fun y => (v y i : ℂ)) k) x).re -
    (Fourier.synthesis (fun k => m₂ k * mFourierCoeff (fun y => (v y i : ℂ)) k) x).re
  rw [← Complex.sub_re]
  congr 1
  unfold Fourier.synthesis
  have hs₁ := Fourier.summable_synthesis (hm₁.apply_real (fun y => v y i)).moments.summable x
  have hs₂ := Fourier.summable_synthesis (hm₂.apply_real (fun y => v y i)).moments.summable x
  rw [← hs₁.tsum_sub hs₂]
  exact tsum_congr fun k => by ring

private theorem summable_tail {a : (Axis → ℤ) → ℝ} (ha : Summable a)
    (ha_nn : ∀ k, 0 ≤ a k) (n : ℕ) :
    Summable (fun k => if k ∈ Fourier.frequencyCube n then 0 else a k) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact le_rfl; exact ha_nn k])
    (fun k => by split_ifs <;> [exact ha_nn k; exact le_rfl]) ha

private theorem tsum_tail_eq {a : (Axis → ℤ) → ℝ} (ha : Summable a)
    (ha_nn : ∀ k, 0 ≤ a k) (n : ℕ) :
    (∑' k, if k ∈ Fourier.frequencyCube n then 0 else a k) =
      (∑' k, a k) - ∑ k ∈ Fourier.frequencyCube n, a k := by
  let f₁ : (Axis → ℤ) → ℝ := fun k => if k ∈ Fourier.frequencyCube n then a k else 0
  have hf₁ : Summable f₁ := Summable.of_nonneg_of_le
    (fun k => by dsimp only [f₁]; split_ifs <;> [exact ha_nn k; exact le_rfl])
    (fun k => by dsimp only [f₁]; split_ifs <;> [exact le_rfl; exact ha_nn k]) ha
  have hf₂ := summable_tail ha ha_nn n
  have hsum₁ : (∑' k, f₁ k) = ∑ k ∈ Fourier.frequencyCube n, a k := by
    rw [tsum_eq_sum (s := Fourier.frequencyCube n) (fun k hk => ite_eq_right hk)]
    exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
  have hadd : (∑' k, a k) = (∑' k, f₁ k) +
      ∑' k, if k ∈ Fourier.frequencyCube n then 0 else a k := by
    rw [← hf₁.tsum_add hf₂]
    refine tsum_congr fun k => ?_
    dsimp only [f₁]
    split_ifs <;> ring
  linarith

private theorem truncMultiplier_diff_norm_sq {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) (v : Slice) (m n : ℕ) :
    (eLpNorm (Fourier.vectorMultiplier (truncSymbol M m) v -
      Fourier.vectorMultiplier (truncSymbol M n) v) 2 dx).toReal ^ 2 =
      ∑' k, ‖truncSymbol M m k - truncSymbol M n k‖ ^ 2 * Fourier.modeEnergy v k := by
  have hm := truncSymbol_finite hM m
  have hn := truncSymbol_finite hM n
  rw [← vectorMultiplier_sub_symbol hm hn v]
  have hs := Regularity.hasSum_L2 (((hm.sub hn).smooth_vector v).memLp 2)
  rw [← hs.tsum_eq]
  exact tsum_congr fun k => (hm.sub hn).modeEnergy_vector v k

private theorem norm_truncSymbol_sub_sq_le (M : (Axis → ℤ) → ℂ) (m n : ℕ) (k : Axis → ℤ) :
    ‖truncSymbol M m k - truncSymbol M n k‖ ^ 2 ≤ ‖M k‖ ^ 2 := by
  unfold truncSymbol
  by_cases hm : k ∈ Fourier.frequencyCube m <;> by_cases hn : k ∈ Fourier.frequencyCube n <;>
    simp [hm, hn]

theorem truncMultiplier_cauchySeq {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) {C : ℝ} (hC : ∀ k, ‖M k‖ ≤ C)
    {v : Slice} (hv : MemLp v 2 dx) :
    CauchySeq (fun n => (((truncSymbol_finite hM n).smooth_vector v).memLp 2).toLp
      (Fourier.vectorMultiplier (truncSymbol M n) v)) := by
  let a : (Axis → ℤ) → ℝ := fun k => ‖M k‖ ^ 2 * Fourier.modeEnergy v k
  have ha_nn (k : Axis → ℤ) : 0 ≤ a k :=
    mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k)
  have ha : Summable a := Summable.of_nonneg_of_le ha_nn
    (fun k => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hC k) 2) (Fourier.modeEnergy_nonneg v k))
    ((Regularity.hasSum_L2 hv).summable.mul_left (C ^ 2))
  have htail : Tendsto (fun N => (∑' k, a k) - ∑ k ∈ Fourier.frequencyCube N, a k)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' k, a k)).sub (tendsto_sum_frequencyCube ha)
    rwa [sub_self] at hsub
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hε₂ : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds hε₂)).exists
  refine ⟨N, fun n hn => ?_⟩
  let fn := (((truncSymbol_finite hM n).smooth_vector v).memLp 2).toLp
    (Fourier.vectorMultiplier (truncSymbol M n) v)
  let fN := (((truncSymbol_finite hM N).smooth_vector v).memLp 2).toLp
    (Fourier.vectorMultiplier (truncSymbol M N) v)
  have hdist : dist fn fN =
      (eLpNorm (Fourier.vectorMultiplier (truncSymbol M n) v -
        Fourier.vectorMultiplier (truncSymbol M N) v) 2 dx).toReal := by
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  change dist fn fN < ε
  have hsq : dist fn fN ^ 2 < ε ^ 2 := by
    rw [hdist, truncMultiplier_diff_norm_sq hM v n N]
    refine lt_of_le_of_lt ?_ hN
    rw [← tsum_tail_eq ha ha_nn N]
    have hdiff_sum : Summable (fun k =>
        ‖truncSymbol M n k - truncSymbol M N k‖ ^ 2 * Fourier.modeEnergy v k) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k))
        (fun k => mul_le_mul_of_nonneg_right
          (norm_truncSymbol_sub_sq_le M n N k) (Fourier.modeEnergy_nonneg v k)) ha
    have htail_sum := summable_tail ha ha_nn N
    refine hdiff_sum.tsum_le_tsum (fun k => ?_) htail_sum
    by_cases hk : k ∈ Fourier.frequencyCube N
    · have hkn : k ∈ Fourier.frequencyCube n := Fourier.frequencyCube_mono hn hk
      simp [truncSymbol, hk, hkn]
    · simp only [ite_eq_right hk]
      exact mul_le_mul_of_nonneg_right (norm_truncSymbol_sub_sq_le M n N k)
        (Fourier.modeEnergy_nonneg v k)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

open scoped Classical in
@[expose] def truncMultiplierLimit (M : (Axis → ℤ) → ℂ)
    (hM : ∀ k, M (-k) = conj (M k)) {C : ℝ} (hC : ∀ k, ‖M k‖ ≤ C) (v : Slice) : Slice :=
  if hv : MemLp v 2 dx then
    ↑(Classical.choose (cauchySeq_tendsto_of_complete (truncMultiplier_cauchySeq hM hC hv)))
  else 0

private theorem truncMultiplierLimit_spec {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) {C : ℝ} (hC : ∀ k, ‖M k‖ ≤ C)
    {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (truncMultiplierLimit M hM hC v) 2 dx ∧
    StrongLimit dx 2 (fun n => Fourier.vectorMultiplier (truncSymbol M n) v)
      (truncMultiplierLimit M hM hC v) ∧
    (eLpNorm (truncMultiplierLimit M hM hC v) 2 dx).toReal ^ 2 =
      ∑' k, ‖M k‖ ^ 2 * Fourier.modeEnergy v k ∧
    ∀ n, (eLpNorm (Fourier.vectorMultiplier (truncSymbol M n) v -
        truncMultiplierLimit M hM hC v) 2 dx).toReal ^ 2 =
      ∑' k, if k ∈ Fourier.frequencyCube n then 0 else ‖M k‖ ^ 2 * Fourier.modeEnergy v k := by
  let L := Classical.choose (cauchySeq_tendsto_of_complete (truncMultiplier_cauchySeq hM hC hv))
  have hL : Tendsto (fun n => (((truncSymbol_finite hM n).smooth_vector v).memLp 2).toLp
      (Fourier.vectorMultiplier (truncSymbol M n) v)) atTop (𝓝 L) :=
    Classical.choose_spec (cauchySeq_tendsto_of_complete (truncMultiplier_cauchySeq hM hC hv))
  have hu_eq : truncMultiplierLimit M hM hC v = (L : Slice) := by
    simp only [truncMultiplierLimit, hv, ↓reduceDIte]
    rfl
  have hmem : MemLp (truncMultiplierLimit M hM hC v) 2 dx := by
    rw [hu_eq]
    exact Lp.memLp L
  have htoLp : hmem.toLp (truncMultiplierLimit M hM hC v) = L := by
    apply Lp.ext
    refine hmem.coeFn_toLp.trans ?_
    rw [hu_eq]
  have hstrong : StrongLimit dx 2
      (fun n => Fourier.vectorMultiplier (truncSymbol M n) v)
      (truncMultiplierLimit M hM hC v) := by
    refine ⟨fun n => ((truncSymbol_finite hM n).smooth_vector v).memLp 2, hmem, ?_⟩
    have hed := tendsto_iff_edist_tendsto_0.mp hL
    rw [← htoLp] at hed
    simpa only [Lp.edist_toLp_toLp] using hed
  let a : (Axis → ℤ) → ℝ := fun k => ‖M k‖ ^ 2 * Fourier.modeEnergy v k
  have ha_nn (k : Axis → ℤ) : 0 ≤ a k :=
    mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k)
  have ha : Summable a := Summable.of_nonneg_of_le ha_nn
    (fun k => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hC k) 2) (Fourier.modeEnergy_nonneg v k))
    ((Regularity.hasSum_L2 hv).summable.mul_left (C ^ 2))
  have hnorm : (eLpNorm (truncMultiplierLimit M hM hC v) 2 dx).toReal ^ 2 = ∑' k, a k := by
    have h1 : Tendsto (fun n =>
        ‖(((truncSymbol_finite hM n).smooth_vector v).memLp 2).toLp
          (Fourier.vectorMultiplier (truncSymbol M n) v)‖ ^ 2) atTop (𝓝 (‖L‖ ^ 2)) :=
      (hL.norm).pow 2
    have h2 : ∀ n, ‖(((truncSymbol_finite hM n).smooth_vector v).memLp 2).toLp
        (Fourier.vectorMultiplier (truncSymbol M n) v)‖ ^ 2 =
        ∑ k ∈ Fourier.frequencyCube n, a k := by
      intro n
      rw [Lp.norm_toLp]
      have hs := Regularity.hasSum_L2 (((truncSymbol_finite hM n).smooth_vector v).memLp 2)
      rw [← hs.tsum_eq, tsum_eq_sum (s := Fourier.frequencyCube n)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [(truncSymbol_finite hM n).modeEnergy_vector, truncSymbol, ite_eq_left hk]
      · intro k hk
        rw [(truncSymbol_finite hM n).modeEnergy_vector, truncSymbol, ite_eq_right hk,
          norm_zero, sq, zero_mul, zero_mul]
    simp_rw [h2] at h1
    have h3 : ‖L‖ = (eLpNorm (truncMultiplierLimit M hM hC v) 2 dx).toReal := by
      rw [← htoLp, Lp.norm_toLp]
    rw [← h3]
    exact tendsto_nhds_unique h1 (tendsto_sum_frequencyCube ha)
  refine ⟨hmem, hstrong, hnorm, fun n => ?_⟩
  rw [tsum_tail_eq ha ha_nn n]
  let fn := (((truncSymbol_finite hM n).smooth_vector v).memLp 2).toLp
    (Fourier.vectorMultiplier (truncSymbol M n) v)
  have hd1 : Tendsto (fun m => dist fn
      ((((truncSymbol_finite hM m).smooth_vector v).memLp 2).toLp
        (Fourier.vectorMultiplier (truncSymbol M m) v)) ^ 2) atTop (𝓝 (dist fn L ^ 2)) :=
    ((tendsto_const_nhds.dist hL).pow 2)
  have hd2 : ∀ᶠ m in atTop,
      dist fn ((((truncSymbol_finite hM m).smooth_vector v).memLp 2).toLp
        (Fourier.vectorMultiplier (truncSymbol M m) v)) ^ 2 =
        (∑ k ∈ Fourier.frequencyCube m, a k) - ∑ k ∈ Fourier.frequencyCube n, a k := by
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, truncMultiplier_diff_norm_sq hM v n m]
    rw [tsum_eq_sum (s := Fourier.frequencyCube m \ Fourier.frequencyCube n)]
    · rw [← Finset.sum_sdiff (Fourier.frequencyCube_mono hm)]
      have hsub : ∀ k ∈ Fourier.frequencyCube m \ Fourier.frequencyCube n,
          ‖truncSymbol M n k - truncSymbol M m k‖ ^ 2 * Fourier.modeEnergy v k = a k := by
        intro k hk
        obtain ⟨hkm, hkn⟩ := Finset.mem_sdiff.mp hk
        simp [truncSymbol, hkm, hkn, a]
      rw [Finset.sum_congr rfl hsub, add_sub_cancel_right]
    · intro k hk
      by_cases hkm : k ∈ Fourier.frequencyCube m
      · have hkn : k ∈ Fourier.frequencyCube n := by
          by_contra hnot
          exact hk (Finset.mem_sdiff.mpr ⟨hkm, hnot⟩)
        simp [truncSymbol, hkm, hkn]
      · have hkn : k ∉ Fourier.frequencyCube n :=
          fun h => hkm (Fourier.frequencyCube_mono hm h)
        simp [truncSymbol, hkm, hkn]
  have hd3 : dist fn L =
      (eLpNorm (Fourier.vectorMultiplier (truncSymbol M n) v -
        truncMultiplierLimit M hM hC v) 2 dx).toReal := by
    rw [← htoLp, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  rw [← hd3]
  exact tendsto_nhds_unique (hd1.congr' hd2)
    ((tendsto_sum_frequencyCube ha).sub tendsto_const_nhds)

@[expose] def gradInvLapSymbol (j : Axis) (k : Axis → ℤ) : ℂ :=
  2 * (π : ℂ) * Complex.I * k j * ((Fourier.frequencySquare k : ℂ))⁻¹

@[expose] def hessInvLapSymbol (l j : Axis) (k : Axis → ℤ) : ℂ :=
  (2 * (π : ℂ) * Complex.I * k l) * (2 * (π : ℂ) * Complex.I * k j) *
    ((Fourier.frequencySquare k : ℂ))⁻¹

theorem gradInvLapSymbol_conj (j : Axis) (k : Axis → ℤ) :
    gradInvLapSymbol j (-k) = conj (gradInvLapSymbol j k) := by
  simp [gradInvLapSymbol, Fourier.frequencySquare_neg, map_ofNat]

theorem hessInvLapSymbol_conj (l j : Axis) (k : Axis → ℤ) :
    hessInvLapSymbol l j (-k) = conj (hessInvLapSymbol l j k) := by
  simp [hessInvLapSymbol, Fourier.frequencySquare_neg, map_ofNat]

private theorem axis_sq_le_frequencySquare (j : Axis) (k : Axis → ℤ) :
    (2 * π * (k j : ℝ)) ^ 2 ≤ Fourier.frequencySquare k :=
  Finset.single_le_sum (fun i _ => sq_nonneg (2 * π * (k i : ℝ))) (Finset.mem_univ j)

private theorem norm_two_pi_I_mul_axis (j : Axis) (k : Axis → ℤ) :
    ‖2 * (π : ℂ) * Complex.I * k j‖ = 2 * π * |(k j : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_intCast, ← Int.cast_abs]

private theorem sum_norm_gradInvLapSymbol_sq (k : Axis → ℤ) :
    (∑ j : Axis, ‖gradInvLapSymbol j k‖ ^ 2) = (Fourier.frequencySquare k)⁻¹ := by
  by_cases hk : k = 0
  · simp [hk, gradInvLapSymbol, Fourier.frequencySquare_zero]
  have hpos := Fourier.frequencySquare_pos hk
  have hterm (j : Axis) : ‖gradInvLapSymbol j k‖ ^ 2 =
      (2 * π * (k j : ℝ)) ^ 2 * ((Fourier.frequencySquare k)⁻¹) ^ 2 := by
    rw [gradInvLapSymbol, norm_mul, norm_inv,
      Complex.norm_of_nonneg (Fourier.frequencySquare_nonneg k),
      norm_two_pi_I_mul_axis, mul_pow, mul_pow, sq_abs, ← mul_pow]
  simp_rw [hterm, ← Finset.sum_mul]
  change Fourier.frequencySquare k * ((Fourier.frequencySquare k)⁻¹) ^ 2 = _
  field_simp [hpos.ne']

private theorem norm_gradInvLapSymbol_sq_le (j : Axis) (k : Axis → ℤ) :
    ‖gradInvLapSymbol j k‖ ^ 2 ≤ ((2 * π) ^ 2)⁻¹ :=
  (Finset.single_le_sum (fun i _ => sq_nonneg ‖gradInvLapSymbol i k‖) (Finset.mem_univ j)).trans
    ((sum_norm_gradInvLapSymbol_sq k).trans_le (frequencySquare_inv_le k))

theorem norm_gradInvLapSymbol_le_one (j : Axis) (k : Axis → ℤ) :
    ‖gradInvLapSymbol j k‖ ≤ 1 := by
  have hpi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
  have h1 : ‖gradInvLapSymbol j k‖ ^ 2 ≤ 1 ^ 2 := by
    refine (norm_gradInvLapSymbol_sq_le j k).trans ?_
    rw [one_pow]
    exact inv_le_one_of_one_le₀ hpi
  exact le_of_pow_le_pow_left₀ (by decide) zero_le_one h1

private theorem sum_norm_hessInvLapSymbol_sq_le (k : Axis → ℤ) :
    (∑ l : Axis, ∑ j : Axis, ‖hessInvLapSymbol l j k‖ ^ 2) ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk, hessInvLapSymbol, Fourier.frequencySquare_zero]
  have hpos := Fourier.frequencySquare_pos hk
  have hterm (l j : Axis) : ‖hessInvLapSymbol l j k‖ ^ 2 =
      (2 * π * (k l : ℝ)) ^ 2 * (2 * π * (k j : ℝ)) ^ 2 *
        ((Fourier.frequencySquare k)⁻¹) ^ 2 := by
    rw [hessInvLapSymbol, norm_mul, norm_mul, norm_inv,
      Complex.norm_of_nonneg (Fourier.frequencySquare_nonneg k),
      norm_two_pi_I_mul_axis, norm_two_pi_I_mul_axis, mul_pow, mul_pow,
      mul_pow (2 * π), sq_abs, mul_pow (2 * π), sq_abs, ← mul_pow, ← mul_pow]
  refine le_of_eq ?_
  simp_rw [hterm, ← Finset.sum_mul]
  have hfactor : (∑ x : Axis, ∑ y : Axis, (2 * π * (k x : ℝ)) ^ 2 * (2 * π * (k y : ℝ)) ^ 2) =
      Fourier.frequencySquare k * Fourier.frequencySquare k := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  rw [hfactor]
  field_simp [hpos.ne']

theorem norm_hessInvLapSymbol_le_one (l j : Axis) (k : Axis → ℤ) :
    ‖hessInvLapSymbol l j k‖ ≤ 1 := by
  have h1 : ‖hessInvLapSymbol l j k‖ ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow]
    refine le_trans ?_ (sum_norm_hessInvLapSymbol_sq_le k)
    refine le_trans
      (Finset.single_le_sum (fun j' _ => sq_nonneg ‖hessInvLapSymbol l j' k‖) (Finset.mem_univ j))
      (Finset.single_le_sum
        (fun l' _ => Finset.sum_nonneg fun j' _ => sq_nonneg ‖hessInvLapSymbol l' j' k‖)
        (Finset.mem_univ l))
  exact le_of_pow_le_pow_left₀ (by decide) zero_le_one h1

private theorem partialSlice_invLapCube_eq (n : ℕ) (j : Axis) (v : Slice) :
    Fourier.partialSlice j (invLapCube n v) =
      Fourier.vectorMultiplier (truncSymbol (gradInvLapSymbol j) n) v := by
  rw [invLapCube, (invLap_finite n).partialSlice_vector]
  congr 1
  funext k
  simp only [Fourier.derivSymbol, invLapSymbol, truncSymbol, gradInvLapSymbol]
  split_ifs <;> ring

private theorem partialSlice_partialSlice_invLapCube_eq (n : ℕ) (l j : Axis) (v : Slice) :
    Fourier.partialSlice l (Fourier.partialSlice j (invLapCube n v)) =
      Fourier.vectorMultiplier (truncSymbol (hessInvLapSymbol l j) n) v := by
  rw [invLapCube, (invLap_finite n).partialSlice_vector,
    ((invLap_finite n).deriv j).partialSlice_vector]
  congr 1
  funext k
  simp only [Fourier.derivSymbol, invLapSymbol, truncSymbol, hessInvLapSymbol]
  split_ifs <;> ring

/-- Strong `L²` limit representative of `∂ⱼ 𝒢 v` (zero outside `L²`). -/
@[expose] def invLapGrad (j : Axis) (v : Slice) : Slice :=
  truncMultiplierLimit (gradInvLapSymbol j) (gradInvLapSymbol_conj j)
    (norm_gradInvLapSymbol_le_one j) v

/-- Strong `L²` limit representative of `∂ₗ ∂ⱼ 𝒢 v` (zero outside `L²`). -/
@[expose] def invLapHess (l j : Axis) (v : Slice) : Slice :=
  truncMultiplierLimit (hessInvLapSymbol l j) (hessInvLapSymbol_conj l j)
    (norm_hessInvLapSymbol_le_one l j) v

theorem memLp_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (invLapGrad j v) 2 dx :=
  (truncMultiplierLimit_spec (gradInvLapSymbol_conj j)
    (norm_gradInvLapSymbol_le_one j) hv).1

private theorem strongLimit_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    StrongLimit dx 2 (fun n => Fourier.partialSlice j (invLapCube n v)) (invLapGrad j v) := by
  unfold invLapGrad
  simpa only [partialSlice_invLapCube_eq] using
    (truncMultiplierLimit_spec (gradInvLapSymbol_conj j)
      (norm_gradInvLapSymbol_le_one j) hv).2.1

theorem memLp_invLapHess (l j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (invLapHess l j v) 2 dx :=
  (truncMultiplierLimit_spec (hessInvLapSymbol_conj l j)
    (norm_hessInvLapSymbol_le_one l j) hv).1

private theorem strongLimit_invLapHess (l j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    StrongLimit dx 2
      (fun n => Fourier.partialSlice l (Fourier.partialSlice j (invLapCube n v)))
      (invLapHess l j v) := by
  unfold invLapHess
  simpa only [partialSlice_partialSlice_invLapCube_eq] using
    (truncMultiplierLimit_spec (hessInvLapSymbol_conj l j)
      (norm_hessInvLapSymbol_le_one l j) hv).2.1

private theorem weakPartial_of_smoothSlice {w : Slice} (hw : Fourier.SmoothSlice w) (l : Axis) :
    WeakPartial l w (Fourier.partialSlice l w) :=
  fun i _ hψ => Fourier.integral_partialX_mul (hw i) hψ l

theorem weakPartial_invLapGrad (l j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    WeakPartial l (invLapGrad j v) (invLapHess l j v) :=
  StrongLimit.weakPartial (strongLimit_invLapGrad j hv) (strongLimit_invLapHess l j hv)
    (by norm_num) l fun n =>
      weakPartial_of_smoothSlice (Fourier.smooth_partialSlice (smooth_invLapCube n v) j) l

theorem invLapGrad_H1_le {v : Slice} (hv : MemLp v 2 dx) :
    (∑ j : Axis, (eLpNorm (invLapGrad j v) 2 dx).toReal ^ 2) +
      (∑ l : Axis, ∑ j : Axis, (eLpNorm (invLapHess l j v) 2 dx).toReal ^ 2) ≤
      (1 + ((2 * π) ^ 2)⁻¹) * (eLpNorm v 2 dx).toReal ^ 2 := by
  have hsum := Regularity.hasSum_L2 hv
  have hgrad (j : Axis) : (eLpNorm (invLapGrad j v) 2 dx).toReal ^ 2 =
      ∑' k, ‖gradInvLapSymbol j k‖ ^ 2 * Fourier.modeEnergy v k :=
    (truncMultiplierLimit_spec (gradInvLapSymbol_conj j)
      (norm_gradInvLapSymbol_le_one j) hv).2.2.1
  have hhess (l j : Axis) : (eLpNorm (invLapHess l j v) 2 dx).toReal ^ 2 =
      ∑' k, ‖hessInvLapSymbol l j k‖ ^ 2 * Fourier.modeEnergy v k :=
    (truncMultiplierLimit_spec (hessInvLapSymbol_conj l j)
      (norm_hessInvLapSymbol_le_one l j) hv).2.2.1
  have hs_grad (j : Axis) :
      Summable (fun k => ‖gradInvLapSymbol j k‖ ^ 2 * Fourier.modeEnergy v k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k))
      (fun k => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_gradInvLapSymbol_le_one j k) 2)
        (Fourier.modeEnergy_nonneg v k))
      (hsum.summable.mul_left (1 ^ 2))
  have hs_hess (l j : Axis) :
      Summable (fun k => ‖hessInvLapSymbol l j k‖ ^ 2 * Fourier.modeEnergy v k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k))
      (fun k => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_hessInvLapSymbol_le_one l j k) 2)
        (Fourier.modeEnergy_nonneg v k))
      (hsum.summable.mul_left (1 ^ 2))
  simp_rw [hgrad, hhess]
  rw [← Summable.tsum_finsetSum (fun j _ => hs_grad j)]
  have hhess_inner (l : Axis) :
      (∑ j : Axis, ∑' k, ‖hessInvLapSymbol l j k‖ ^ 2 * Fourier.modeEnergy v k) =
        ∑' k, ∑ j : Axis, ‖hessInvLapSymbol l j k‖ ^ 2 * Fourier.modeEnergy v k :=
    (Summable.tsum_finsetSum (fun j _ => hs_hess l j)).symm
  simp_rw [hhess_inner]
  rw [← Summable.tsum_finsetSum (fun l _ => summable_sum fun j _ => hs_hess l j)]
  have h1 : (∑' k, ∑ j : Axis, ‖gradInvLapSymbol j k‖ ^ 2 * Fourier.modeEnergy v k) ≤
      ((2 * π) ^ 2)⁻¹ * (eLpNorm v 2 dx).toReal ^ 2 := by
    rw [← hsum.tsum_eq, ← tsum_mul_left]
    refine (summable_sum fun j _ => hs_grad j).tsum_le_tsum (fun k => ?_)
      (hsum.summable.mul_left _)
    rw [← Finset.sum_mul, sum_norm_gradInvLapSymbol_sq]
    exact mul_le_mul_of_nonneg_right (frequencySquare_inv_le k) (Fourier.modeEnergy_nonneg v k)
  have h2 : (∑' k, ∑ l : Axis, ∑ j : Axis, ‖hessInvLapSymbol l j k‖ ^ 2 * Fourier.modeEnergy v k) ≤
      1 * (eLpNorm v 2 dx).toReal ^ 2 := by
    rw [← hsum.tsum_eq, ← tsum_mul_left]
    refine (summable_sum fun l _ => summable_sum fun j _ => hs_hess l j).tsum_le_tsum
      (fun k => ?_) (hsum.summable.mul_left _)
    simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_norm_hessInvLapSymbol_sq_le k)
      (Fourier.modeEnergy_nonneg v k)
  linarith

/-! ### 3. Frequency-Cube Tail Identity, `L⁶` Approximation of `∇𝒢`, and Uniform Convergence -/

theorem project_sub_self_sq (n : ℕ) {v : Slice} (hv : MemLp v 2 dx) :
    (eLpNorm (Regularity.project n v - v) 2 dx).toReal ^ 2 =
      (eLpNorm v 2 dx).toReal ^ 2 - Regularity.squareMass n v := by
  have hp : MemLp (Regularity.project n v) 2 dx :=
    (Regularity.smooth_project n v).memLp 2
  have hdiff : MemLp (Regularity.project n v - v) (ENNReal.ofReal 2) dx := by
    simpa using hp.sub hv
  have hv₂ : MemLp v (ENNReal.ofReal 2) dx := by simpa using hv
  have hp₂ : MemLp (Regularity.project n v) (ENNReal.ofReal 2) dx := by simpa using hp
  have h_lhs := lp_rpow_eq_integral (by norm_num : (0 : ℝ) < 2) hdiff
  have h_v := lp_rpow_eq_integral (by norm_num : (0 : ℝ) < 2) hv₂
  simp only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] at h_lhs h_v
  rw [h_lhs, h_v]
  have hi_p : Integrable (fun x => ‖Regularity.project n v x‖ ^ 2) dx := by
    simpa only [Real.rpow_ofNat] using integral_norm_power (by norm_num : (0 : ℝ) < 2) hp₂
  have hi_v : Integrable (fun x => ‖v x‖ ^ 2) dx := by
    simpa only [Real.rpow_ofNat] using integral_norm_power (by norm_num : (0 : ℝ) < 2) hv₂
  have hi_in : Integrable (fun x => ⟪v x, Regularity.project n v x⟫) dx :=
    Regularity.integrable_pair (hv.integrable (by norm_num)) (Regularity.smooth_project n v)
  have hi_in2 : Integrable (fun x => 2 * ⟪v x, Regularity.project n v x⟫) dx :=
    hi_in.const_mul 2
  have hi_sub : Integrable
      (fun x => ‖Regularity.project n v x‖ ^ 2 - 2 * ⟪v x, Regularity.project n v x⟫) dx :=
    hi_p.sub hi_in2
  have hpt : (fun x => ‖(Regularity.project n v - v) x‖ ^ 2) =
      fun x => (‖Regularity.project n v x‖ ^ 2 - 2 * ⟪v x, Regularity.project n v x⟫) +
        ‖v x‖ ^ 2 := by
    funext x
    rw [Pi.sub_apply, norm_sub_sq_real, real_inner_comm]
  rw [hpt, integral_add hi_sub hi_v, integral_sub hi_p hi_in2, integral_const_mul,
    Regularity.mass_project, Regularity.mass_inner n (hv.integrable (by norm_num))]
  ring

private theorem project_sub_self_tail (n : ℕ) {v : Slice} (hv : MemLp v 2 dx) :
    (eLpNorm (Regularity.project n v - v) 2 dx).toReal ^ 2 =
      ∑' k, if k ∈ Fourier.frequencyCube n then 0 else Fourier.modeEnergy v k := by
  have hs := Regularity.hasSum_L2 hv
  rw [project_sub_self_sq n hv,
    tsum_tail_eq hs.summable (Fourier.modeEnergy_nonneg v) n, hs.tsum_eq]
  rfl

theorem memLp_six_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (invLapGrad j v) 6 dx := by
  have h := Sobolev.embedded_memLp (p := 2) (u := invLapGrad j v)
    (g := fun l => invLapHess l j v) (by norm_num) (by norm_num)
    (by simpa using memLp_invLapGrad j hv)
    (fun l => by simpa using memLp_invLapHess l j hv)
    (fun l => weakPartial_invLapGrad l j hv)
  simpa only [show (3 : ℝ) * 2 / (3 - 2) = 6 by norm_num, ENNReal.ofReal_ofNat] using h

private theorem tail_multiplier_le_project_sub {M : (Axis → ℤ) → ℂ}
    (hM : ∀ k, M (-k) = conj (M k)) (hM1 : ∀ k, ‖M k‖ ≤ 1)
    {v : Slice} (hv : MemLp v 2 dx) (n : ℕ) :
    (eLpNorm (Fourier.vectorMultiplier (truncSymbol M n) v -
      truncMultiplierLimit M hM hM1 v) 2 dx).toReal ≤
      (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
  have htail_sum := summable_tail (Regularity.hasSum_L2 hv).summable (Fourier.modeEnergy_nonneg v) n
  have hterm_le (k : Axis → ℤ) :
      (if k ∈ Fourier.frequencyCube n then 0 else ‖M k‖ ^ 2 * Fourier.modeEnergy v k) ≤
        if k ∈ Fourier.frequencyCube n then 0 else Fourier.modeEnergy v k := by
    split_ifs
    · exact le_rfl
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM1 k) 2)
        (Fourier.modeEnergy_nonneg v k)).trans_eq (by ring)
  have hsq : (eLpNorm (Fourier.vectorMultiplier (truncSymbol M n) v -
        truncMultiplierLimit M hM hM1 v) 2 dx).toReal ^ 2 ≤
      (eLpNorm (Regularity.project n v - v) 2 dx).toReal ^ 2 := by
    rw [(truncMultiplierLimit_spec hM hM1 hv).2.2.2 n, project_sub_self_tail n hv]
    refine (Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k)])
      hterm_le htail_sum).tsum_le_tsum hterm_le htail_sum
  exact le_of_pow_le_pow_left₀ (by decide) ENNReal.toReal_nonneg hsq

theorem invLapGrad_L6_sub_le (n : ℕ) (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    (eLpNorm (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v) 6 dx).toReal ≤
      7 * (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
  let g_n := Fourier.partialSlice j (invLapCube n v)
  let h_n : Axis → Slice := fun l => Fourier.partialSlice l g_n
  have hg_smooth : Fourier.SmoothSlice g_n :=
    Fourier.smooth_partialSlice (smooth_invLapCube n v) j
  have hu2 : MemLp (g_n - invLapGrad j v) 2 dx :=
    (hg_smooth.memLp 2).sub (memLp_invLapGrad j hv)
  have hd2 (l : Axis) : MemLp (h_n l - invLapHess l j v) 2 dx :=
    ((Fourier.smooth_partialSlice hg_smooth l).memLp 2).sub (memLp_invLapHess l j hv)
  have hweak (l : Axis) : WeakPartial l (g_n - invLapGrad j v) (h_n l - invLapHess l j v) :=
    Regularity.weak_sub (hg_smooth.memLp 2 |>.integrable (by norm_num))
      (memLp_invLapGrad j hv |>.integrable (by norm_num))
      ((Fourier.smooth_partialSlice hg_smooth l).memLp 2 |>.integrable (by norm_num))
      (memLp_invLapHess l j hv |>.integrable (by norm_num))
      (weakPartial_of_smoothSlice hg_smooth l) (weakPartial_invLapGrad l j hv)
  have hsob := Sobolev.two_to_six hu2 hd2 hweak
  have hsum_ne_top : (∑ l : Axis, eLpNorm (h_n l - invLapHess l j v) 2 dx) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun l _ => (hd2 l).eLpNorm_ne_top
  have hrhs_ne_top : eLpNorm (g_n - invLapGrad j v) 2 dx +
      2 * ∑ l : Axis, eLpNorm (h_n l - invLapHess l j v) 2 dx ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hu2.eLpNorm_ne_top,
      ENNReal.mul_ne_top (by norm_num) hsum_ne_top⟩
  have hsob_real : (eLpNorm (g_n - invLapGrad j v) 6 dx).toReal ≤
      (eLpNorm (g_n - invLapGrad j v) 2 dx).toReal +
        2 * ∑ l : Axis, (eLpNorm (h_n l - invLapHess l j v) 2 dx).toReal := by
    refine (ENNReal.toReal_mono hrhs_ne_top hsob).trans_eq ?_
    rw [ENNReal.toReal_add hu2.eLpNorm_ne_top
      (ENNReal.mul_ne_top (by norm_num) hsum_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_sum (fun l _ => (hd2 l).eLpNorm_ne_top)]
  have hbound_grad : (eLpNorm (g_n - invLapGrad j v) 2 dx).toReal ≤
      (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
    simpa only [g_n, invLapGrad, partialSlice_invLapCube_eq] using
      tail_multiplier_le_project_sub (gradInvLapSymbol_conj j) (norm_gradInvLapSymbol_le_one j) hv n
  have hbound_hess (l : Axis) : (eLpNorm (h_n l - invLapHess l j v) 2 dx).toReal ≤
      (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
    simpa only [h_n, g_n, invLapHess, partialSlice_partialSlice_invLapCube_eq] using
      tail_multiplier_le_project_sub (hessInvLapSymbol_conj l j) (norm_hessInvLapSymbol_le_one l j) hv n
  have hsum_le : (∑ l : Axis, (eLpNorm (h_n l - invLapHess l j v) 2 dx).toReal) ≤
      3 * (eLpNorm (Regularity.project n v - v) 2 dx).toReal :=
    (Finset.sum_le_sum fun l _ => hbound_hess l).trans_eq (by simp [Axis])
  linarith

theorem project_sub_le (n : ℕ) {v w : Slice} (hv : MemLp v 2 dx) (hw : MemLp w 2 dx) :
    (eLpNorm (Regularity.project n v - Regularity.project n w) 2 dx).toReal ≤
      (eLpNorm (v - w) 2 dx).toReal := by
  have heq : Regularity.project n v - Regularity.project n w = Regularity.project n (v - w) :=
    ((Regularity.cube_finite n).vector_sub_integrable
      (hv.integrable (by norm_num)) (hw.integrable (by norm_num))).symm
  rw [heq, Regularity.project_L2]
  have hs := Regularity.hasSum_L2 (hv.sub hw)
  have hle : Regularity.squareMass n (v - w) ≤ (eLpNorm (v - w) 2 dx).toReal ^ 2 :=
    (hs.summable.sum_le_tsum (Fourier.frequencyCube n)
      (fun k _ => Fourier.modeEnergy_nonneg _ k)).trans_eq hs.tsum_eq
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq ENNReal.toReal_nonneg)

private theorem tendsto_project_L2 {v : Slice} (hv : MemLp v 2 dx) :
    Tendsto (fun n => (eLpNorm (Regularity.project n v - v) 2 dx).toReal) atTop (𝓝 0) := by
  have hs := Regularity.hasSum_L2 hv
  have hsq : Tendsto (fun n => (eLpNorm (Regularity.project n v - v) 2 dx).toReal ^ 2)
      atTop (𝓝 0) := by
    simp_rw [project_sub_self_sq _ hv]
    have hsub := (tendsto_const_nhds (x := (eLpNorm v 2 dx).toReal ^ 2)).sub
      (tendsto_sum_frequencyCube hs.summable)
    rwa [hs.tsum_eq, sub_self] at hsub
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq ENNReal.toReal_nonneg] using hrt

private theorem tendsto_invLapGrad_L6 (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    Tendsto (fun n =>
        (eLpNorm (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v) 6 dx).toReal)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => invLapGrad_L6_sub_le n j hv) ?_
  simpa only [mul_zero] using (tendsto_project_L2 hv).const_mul 7

private theorem strongLimit_six_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    StrongLimit dx 6 (fun n => Fourier.partialSlice j (invLapCube n v)) (invLapGrad j v) := by
  have hm (n : ℕ) : MemLp (Fourier.partialSlice j (invLapCube n v)) 6 dx :=
    (Fourier.smooth_partialSlice (smooth_invLapCube n v) j).memLp 6
  have hu := memLp_six_invLapGrad j hv
  refine ⟨hm, hu, ?_⟩
  have h := ENNReal.tendsto_ofReal (tendsto_invLapGrad_L6 j hv)
  rw [ENNReal.ofReal_zero] at h
  exact h.congr' (Eventually.of_forall fun n =>
    ENNReal.ofReal_toReal ((hm n).sub hu).eLpNorm_ne_top)

theorem tendstoUniformlyOn_project_L2 {K : Set ℝ} {u : Velocity}
    (hK : IsCompact K) (hu : Distribution.StrongOn dx K u 2) :
    TendstoUniformlyOn
      (fun n t => (eLpNorm (Regularity.project n (u t) - u t) 2 dx).toReal) 0 atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε₄ : 0 < ε / 4 := by positivity
  have hnhds (t : ℝ) (ht : t ∈ K) :
      ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
        ∀ s ∈ U ∩ K, (eLpNorm (u s - u t) 2 dx).toReal < ε / 4 := by
    have hlim : Tendsto (fun s => (eLpNorm (u s - u t) 2 dx).toReal) (𝓝[K] t) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.2 t ht)
    have hev : {s | (eLpNorm (u s - u t) 2 dx).toReal < ε / 4} ∈ 𝓝[K] t :=
      hlim.eventually (gt_mem_nhds hε₄)
    rw [mem_nhdsWithin] at hev
    exact hev
  choose U hU_open htU hU_bound using fun t : K => hnhds t.1 t.2
  have hcover : K ⊆ ⋃ t : K, U t := fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, htU ⟨s, hs⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U (fun t => hU_open t) hcover
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hF_ev : ∀ᶠ n in atTop, ∀ t ∈ F,
      (eLpNorm (Regularity.project n (u t.1) - u t.1) 2 dx).toReal < ε / 2 :=
    (eventually_all_finset F).mpr fun t _ =>
      (tendsto_project_L2 (hu.1 t.1 t.2)).eventually (gt_mem_nhds hε₂)
  filter_upwards [hF_ev] with n hn s hs
  obtain ⟨t, htF, hsU⟩ := mem_iUnion₂.mp (hF hs)
  have hps : MemLp (Regularity.project n (u s)) 2 dx :=
    (Regularity.smooth_project n (u s)).memLp 2
  have hpt : MemLp (Regularity.project n (u t.1)) 2 dx :=
    (Regularity.smooth_project n (u t.1)).memLp 2
  have hus : MemLp (u s) 2 dx := hu.1 s hs
  have hut : MemLp (u t.1) 2 dx := hu.1 t.1 t.2
  have htri : (eLpNorm (Regularity.project n (u s) - u s) 2 dx).toReal ≤
      (eLpNorm (Regularity.project n (u t.1) - u t.1) 2 dx).toReal +
        (eLpNorm (Regularity.project n (u s) - Regularity.project n (u t.1)) 2 dx).toReal +
        (eLpNorm (u s - u t.1) 2 dx).toReal := by
    have h1 : Regularity.project n (u s) - u s =
        ((Regularity.project n (u t.1) - u t.1) +
          (Regularity.project n (u s) - Regularity.project n (u t.1))) -
          (u s - u t.1) := by
      ext x i
      dsimp only [Pi.add_apply, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply]
      ring
    rw [h1]
    exact (eLpNorm_toReal_sub_le ((hpt.sub hut).add (hps.sub hpt)) (hus.sub hut) (by norm_num)).trans
      (add_le_add_left (eLpNorm_toReal_add_le (hpt.sub hut) (hps.sub hpt) (by norm_num)) _)
  have hp_diff := project_sub_le n hus hut
  have hs_diff := hU_bound t s ⟨hsU, hs⟩
  have ht_small := hn t htF
  simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg ENNReal.toReal_nonneg]
  linarith

end CriticalNS

end Shard_NegativeOperator

section Shard_IntervalEvolution

/-!
Evolution theory on the closed interval `[0, T]` for weak Navier–Stokes solutions
with continuous weak-`L³` trajectories:
1. Strong `L^q` continuity and uniform norm bounds on `[0, T]` for every `0 < q < 3`;
2. Slicewise incompressibility and spatial mean conservation on `[0, T]`
   (with zero mean mode throughout `[0, T]` under zero initial data);
3. Integral evolution formulas, one-sided derivatives along fixed smooth solenoidal tests,
   and the frequency-truncated `Ḣ⁻¹` negative-Sobolev energy identity.
-/

namespace CriticalNS

open MeasureTheory Filter Set UnitAddTorus
open scoped Real ENNReal NNReal Topology ContDiff Convolution RealInnerProductSpace ComplexConjugate

/-! ### 1. Subcritical `L^q` Strong Continuity and Uniform Bounds on `[0, T]` -/

private theorem strongOn_of_continuousWeakThreeOn {J : Set ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn J u) {q : ℝ} (hq : 0 < q) (hs : q < 3) :
    Distribution.StrongOn dx J u (ENNReal.ofReal q) := by
  have hmem (t : ℝ) (ht : t ∈ J) : MemLp (u t) (ENNReal.ofReal q) dx :=
    Distribution.weak_memLp (hw.weakThree t ht) hq hs
  refine ⟨hmem, fun t ht => ?_⟩
  have hA : 0 < 3 / (3 - q) := div_pos (by norm_num) (sub_pos.mpr hs)
  have hpow : Tendsto (fun s => (eLpNorm (u s - u t) (ENNReal.ofReal q) dx).toReal ^ q)
      (𝓝[J] t) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun s =>
      ha.trans_le (Real.rpow_nonneg ENNReal.toReal_nonneg q), fun δ hδ => ?_⟩
    let ε := (δ / (2 * (3 / (3 - q)))) ^ (3 / q)
    have hbase : 0 < δ / (2 * (3 / (3 - q))) := by positivity
    have hε : 0 < ε := Real.rpow_pos_of_pos hbase _
    filter_upwards [self_mem_nhdsWithin, hw.tendsto t ht ε hε] with s hsJ hbound
    have hm_sub : AEStronglyMeasurable (u s - u t) dx :=
      (hw.weakThree s hsJ).aestronglyMeasurable.sub (hw.weakThree t ht).aestronglyMeasurable
    have hfp := (Distribution.finite_volume_power hm_sub
      (Distribution.torus_cubic.mpr hbound) hq hs).2
    refine hfp.trans_lt ?_
    have hcalc : 3 / (3 - q) * ε ^ (q / 3) = δ / 2 := by
      dsimp only [ε]
      rw [← Real.rpow_mul hbase.le,
        show (3 / q) * (q / 3) = (1 : ℝ) by field_simp, Real.rpow_one]
      field_simp [hA.ne']
    rw [hcalc]
    exact half_lt_self hδ
  have hreal : Tendsto (fun s => (eLpNorm (u s - u t) (ENNReal.ofReal q) dx).toReal)
      (𝓝[J] t) (𝓝 0) := by
    have hinv_pos : 0 < q⁻¹ := inv_pos.mpr hq
    have hcont : ContinuousAt (fun x : ℝ => x ^ q⁻¹) 0 :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr hinv_pos)
    have hcomp := hcont.tendsto.comp hpow
    rw [Real.zero_rpow hinv_pos.ne'] at hcomp
    refine hcomp.congr' (Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_def]
    exact Real.rpow_rpow_inv ENNReal.toReal_nonneg hq.ne'
  have henn := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at henn
  refine henn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hsJ
  exact ENNReal.ofReal_toReal ((hmem s hsJ).sub (hmem t ht)).eLpNorm_ne_top

private theorem strongOn_mono_exponent {J : Set ℝ} {u : Velocity} {p q : ℝ≥0∞}
    (hu : Distribution.StrongOn dx J u q) (hpq : p ≤ q) :
    Distribution.StrongOn dx J u p :=
  ⟨fun t ht => (hu.1 t ht).mono_exponent hpq, fun t ht =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu.2 t ht)
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hpq)⟩

theorem strongOn_one_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u 1 := by
  simpa only [ENNReal.ofReal_one] using
    strongOn_of_continuousWeakThreeOn hw (q := 1) (by norm_num) (by norm_num)

theorem strongOn_two_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u 2 := by
  simpa only [ENNReal.ofReal_ofNat] using
    strongOn_of_continuousWeakThreeOn hw (q := 2) (by norm_num) (by norm_num)

theorem strongOn_twelve_fifths_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u (ENNReal.ofReal (12 / 5)) :=
  strongOn_of_continuousWeakThreeOn hw (by norm_num) (by norm_num)

private theorem continuousOn_eLpNorm_of_strongOn {J : Set ℝ} {u : Velocity} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hu : Distribution.StrongOn dx J u p) :
    ContinuousOn (fun t => (eLpNorm (u t) p dx).toReal) J := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun s => (eLpNorm (u s - u t) p dx).toReal) (𝓝[J] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.2 t ht)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with s hsJ hst
  let fs := (hu.1 s hsJ).toLp (u s)
  let ft := (hu.1 t ht).toLp (u t)
  have htri : |‖fs‖ - ‖ft‖| ≤ ‖fs - ft‖ := abs_norm_sub_norm_le fs ft
  have hns : ‖fs‖ = (eLpNorm (u s) p dx).toReal := Lp.norm_toLp _ _
  have hnt : ‖ft‖ = (eLpNorm (u t) p dx).toReal := Lp.norm_toLp _ _
  have hnsub : ‖fs - ft‖ = (eLpNorm (u s - u t) p dx).toReal := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
  rw [hns, hnt, hnsub] at htri
  rw [Real.dist_eq]
  exact htri.trans_lt hst

theorem continuousOn_eLpNorm_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) {q : ℝ} (hq : 1 ≤ q) (hs : q < 3) :
    ContinuousOn (fun t => (eLpNorm (u t) (ENNReal.ofReal q) dx).toReal) (Icc 0 T) :=
  continuousOn_eLpNorm_of_strongOn
    (by simpa using ENNReal.ofReal_le_ofReal hq)
    (strongOn_of_continuousWeakThreeOn hw (zero_lt_one.trans_le hq) hs)

private theorem exists_bound_Lq_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) {q : ℝ} (hq : 1 ≤ q) (hs : q < 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, (eLpNorm (u t) (ENNReal.ofReal q) dx).toReal ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_eLpNorm_Icc hw hq hs)
  exact ⟨max M 0, le_max_right _ _, fun t ht =>
    (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))⟩

theorem exists_bound_L2_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ t ∈ Icc 0 T, (eLpNorm (u t) 2 dx).toReal ≤ M₂ := by
  simpa only [ENNReal.ofReal_ofNat] using
    exists_bound_Lq_Icc hw (q := 2) (by norm_num) (by norm_num)

theorem exists_bound_L12_5_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ∃ M₁₂ : ℝ, 0 ≤ M₁₂ ∧
      ∀ t ∈ Icc 0 T, (eLpNorm (u t) (ENNReal.ofReal (12 / 5)) dx).toReal ≤ M₁₂ :=
  exists_bound_Lq_Icc hw (by norm_num) (by norm_num)

/-! ### 2. Pairing Continuity and Slicewise Incompressibility on `[0, T]` -/

private theorem continuousOn_scalar_pair {J : Set ℝ} {u : Velocity}
    (h1 : Distribution.StrongOn dx J u 1) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) (i : Axis) :
    ContinuousOn (fun t => ∫ x, u t x i * ψ x ∂dx) J := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg (ψ 0)).trans (hC 0 (mem_univ 0))
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun s => (eLpNorm (u s - u t) 1 dx).toReal) (𝓝[J] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.2 t ht)
  have hδ : 0 < ε / (C + 1) := div_pos hε (by positivity)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hδ)] with s hsJ hst
  have hus : Integrable (u s) dx := (h1.1 s hsJ).integrable le_rfl
  have hut : Integrable (u t) dx := (h1.1 t ht).integrable le_rfl
  rw [Real.dist_eq, ← integral_sub (Regularity.integrable_test hus i hψ)
    (Regularity.integrable_test hut i hψ)]
  have hsub_int : Integrable (fun x => ‖(u s - u t) x‖) dx := (hus.sub hut).norm
  have hpt : ∀ x, |(u s x i - u t x i) * ψ x| ≤ C * ‖(u s - u t) x‖ := by
    intro x
    rw [abs_mul, mul_comm]
    refine mul_le_mul (by simpa only [Real.norm_eq_abs] using hC x (mem_univ x)) ?_
      (abs_nonneg _) hC₀
    simpa only [Real.norm_eq_abs, Pi.sub_apply, PiLp.sub_apply] using
      PiLp.norm_apply_le (u s x - u t x) i
  have hle : |∫ x, (u s x i * ψ x - u t x i * ψ x) ∂dx| ≤
      C * ∫ x, ‖(u s - u t) x‖ ∂dx := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hsub_int.const_mul C) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, ← sub_mul]
    exact hpt x
  have hnorm1 : (∫ x, ‖(u s - u t) x‖ ∂dx) = (eLpNorm (u s - u t) 1 dx).toReal := by
    have hm1 : MemLp (u s - u t) (ENNReal.ofReal 1) dx := by
      simpa only [ENNReal.ofReal_one] using (h1.1 s hsJ).sub (h1.1 t ht)
    have hr := lp_rpow_eq_integral zero_lt_one hm1
    simpa only [ENNReal.ofReal_one, Real.rpow_one] using hr.symm
  rw [hnorm1] at hle
  have hmul : (C + 1) * (eLpNorm (u s - u t) 1 dx).toReal < ε :=
    (lt_div_iff₀' (by positivity : (0 : ℝ) < C + 1)).mp hst
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (u s - u t) 1 dx)]

private theorem continuousOn_gradient_pair {J : Set ℝ} {u : Velocity}
    (h1 : Distribution.StrongOn dx J u 1) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    ContinuousOn (fun t => ∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) J :=
  (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_scalar_pair h1 (hψ.partialX i) i).congr fun t ht =>
    integral_finsetSum Finset.univ fun i _ =>
      Regularity.integrable_test ((h1.1 t ht).integrable le_rfl) i (hψ.partialX i)

private theorem continuousOn_pair {J : Set ℝ} {u : Velocity}
    (h1 : Distribution.StrongOn dx J u 1) {w : Slice} (hw : Fourier.SmoothSlice w) :
    ContinuousOn (fun t => Regularity.pair (u t) w) J :=
  (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_scalar_pair h1 (hw i) i).congr fun t ht =>
    Regularity.pair_sum ((h1.1 t ht).integrable le_rfl) hw

private theorem continuousOn_flux_pair {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) {w : Slice} (hw : Fourier.SmoothSlice w) (j : Axis) :
    ContinuousOn (fun t => Regularity.pair (Regularity.flux (u t) j) w) J := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg (w 0)).trans (hC 0 (mem_univ 0))
  have hnorm_cont := continuousOn_eLpNorm_of_strongOn (by norm_num) h2
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hdiff_lim : Tendsto (fun s => (eLpNorm (u s - u t) 2 dx).toReal) (𝓝[J] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2.2 t ht)
  have hprod_lim : Tendsto (fun s => C * (eLpNorm (u s - u t) 2 dx).toReal *
      ((eLpNorm (u s) 2 dx).toReal + (eLpNorm (u t) 2 dx).toReal)) (𝓝[J] t) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (hdiff_lim.const_mul C).mul (Tendsto.add (hnorm_cont t ht) tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin, hprod_lim.eventually (gt_mem_nhds hε)] with s hsJ hst
  have hus : MemLp (u s) (ENNReal.ofReal (2 * 1)) dx := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 s hsJ
  have hut : MemLp (u t) (ENNReal.ofReal (2 * 1)) dx := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 t ht
  have hfs : Integrable (Regularity.flux (u s) j) dx := by
    simpa only [ENNReal.ofReal_one] using
      (Regularity.flux_mem zero_lt_one hus j).integrable (by norm_num)
  have hft : Integrable (Regularity.flux (u t) j) dx := by
    simpa only [ENNReal.ofReal_one] using
      (Regularity.flux_mem zero_lt_one hut j).integrable (by norm_num)
  rw [Real.dist_eq, ← Regularity.pair_sub hfs hft hw]
  unfold Regularity.pair
  rw [← Real.norm_eq_abs]
  have hsub2 : MemLp (u s - u t) 2 dx := (h2.1 s hsJ).sub (h2.1 t ht)
  have hcs1 : (∫ x, ‖(u s - u t) x‖ * ‖u s x‖ ∂dx) ≤
      (eLpNorm (u s - u t) 2 dx).toReal * (eLpNorm (u s) 2 dx).toReal :=
    integral_norm_mul_le_eLpNorm_two hsub2 (h2.1 s hsJ)
  have hcs2 : (∫ x, ‖(u s - u t) x‖ * ‖u t x‖ ∂dx) ≤
      (eLpNorm (u s - u t) 2 dx).toReal * (eLpNorm (u t) 2 dx).toReal :=
    integral_norm_mul_le_eLpNorm_two hsub2 (h2.1 t ht)
  have hint1 : Integrable (fun x => ‖(u s - u t) x‖ * ‖u s x‖) dx :=
    hsub2.norm.integrable_mul (h2.1 s hsJ).norm
  have hint2 : Integrable (fun x => ‖(u s - u t) x‖ * ‖u t x‖) dx :=
    hsub2.norm.integrable_mul (h2.1 t ht).norm
  have hpt : ∀ x, ‖⟪(Regularity.flux (u s) j - Regularity.flux (u t) j) x, w x⟫‖ ≤
      C * (‖(u s - u t) x‖ * ‖u s x‖ + ‖(u s - u t) x‖ * ‖u t x‖) := by
    intro x
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul (hC x (mem_univ x)) ?_ (norm_nonneg _) hC₀
    have hid : (Regularity.flux (u s) j - Regularity.flux (u t) j) x =
        (u s x j - u t x j) • u s x + u t x j • (u s x - u t x) := by
      ext i
      change u s x j * u s x i - u t x j * u t x i =
        (u s x j - u t x j) * u s x i + u t x j * (u s x i - u t x i)
      ring
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le ((u s - u t) x) j) (norm_nonneg _)
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u t x) j) (norm_nonneg _)
  have hint12 : Integrable
      (fun x => ‖(u s - u t) x‖ * ‖u s x‖ + ‖(u s - u t) x‖ * ‖u t x‖) dx :=
    hint1.add hint2
  have hbound : ‖∫ x, ⟪(Regularity.flux (u s) j - Regularity.flux (u t) j) x, w x⟫ ∂dx‖ ≤
      C * (eLpNorm (u s - u t) 2 dx).toReal *
        ((eLpNorm (u s) 2 dx).toReal + (eLpNorm (u t) 2 dx).toReal) := by
    refine (norm_integral_le_of_norm_le (hint12.const_mul C)
      (ae_of_all _ hpt)).trans ?_
    rw [integral_const_mul, integral_add hint1 hint2]
    calc
      C * ((∫ x, ‖(u s - u t) x‖ * ‖u s x‖ ∂dx) + ∫ x, ‖(u s - u t) x‖ * ‖u t x‖ ∂dx) ≤
          C * ((eLpNorm (u s - u t) 2 dx).toReal * (eLpNorm (u s) 2 dx).toReal +
            (eLpNorm (u s - u t) 2 dx).toReal * (eLpNorm (u t) 2 dx).toReal) :=
        mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) hC₀
      _ = _ := by ring
  exact hbound.trans_lt hst

private theorem continuousOn_directionalPair_sum {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) {w : Slice} (hw : Fourier.SmoothSlice w) :
    ContinuousOn (fun r => ∑ j : Axis, Regularity.directionalPair (u r) w j) J := by
  have h1 : Distribution.StrongOn dx J u 1 := strongOn_mono_exponent h2 (by norm_num)
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (continuousOn_pair h1 (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw j) j)).add
    (continuousOn_flux_pair h2 (Fourier.smooth_partialSlice hw j) j)

private theorem bumpSeq_normed_zero_of_abs_ge (n : ℕ) {c r : ℝ}
    (hr : (Regularity.bumpSeq n).rOut ≤ |c - r|) :
    (Regularity.bumpSeq n).normed volume (c - r) = 0 := by
  apply Function.notMem_support.mp
  rw [(Regularity.bumpSeq n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
  exact not_lt.mpr hr

private theorem eqOn_Icc_of_eqOn_Ioo {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : EqOn f g (Ioo 0 T)) : EqOn f g (Icc 0 T) := by
  intro t ht
  have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
  have : (𝓝[Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hf_lim : Tendsto f (𝓝[Ioo 0 T] t) (𝓝 (f t)) := (hf t ht).mono Ioo_subset_Icc_self
  have hg_lim : Tendsto g (𝓝[Ioo 0 T] t) (𝓝 (g t)) := (hg t ht).mono Ioo_subset_Icc_self
  exact tendsto_nhds_unique hf_lim
    (hg_lim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => (hfg hs).symm))

private theorem smooth_time_scalar_test_on {I K : Set ℝ} {f : ℝ → ℝ} {ψ : Torus → ℝ}
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hKI : K ⊆ I) (hf0 : ∀ t ∉ K, f t = 0)
    (hψ : SmoothScalar ψ) :
    Test I (fun t x => f t * ψ x) :=
  ⟨(hf.comp contDiff_fst).mul (ContDiff.comp (g := fun y => ψ (project y)) hψ contDiff_snd),
    K, hK, hKI, fun t ht x => by simp [hf0 t ht]⟩

private theorem solenoidal_slice_Icc_of_strongOn {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (h1 : Distribution.StrongOn dx (Icc 0 T) u 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 := by
  let P : ℝ → ℝ := fun r => ∫ x, ∑ i, u r x i * partialX i ψ x ∂dx
  have hP_cont : ContinuousOn P (Icc 0 T) := continuousOn_gradient_pair h1 hψ
  let P_ext : ℝ → ℝ := fun r => P (projIcc 0 T hT.le r)
  have hP_ext_cont : Continuous P_ext :=
    hP_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r => (projIcc 0 T hT.le r).2
  have hP_Ioo : ∀ t₀ ∈ Ioo 0 T, P t₀ = 0 := by
    intro t₀ ht₀
    have hδ : 0 < min t₀ (T - t₀) := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
    have hrOut : Tendsto (fun n => (Regularity.bumpSeq n).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev : ∀ᶠ n in atTop,
        ((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] P_ext) t₀ = 0 := by
      filter_upwards [hrOut.eventually (gt_mem_nhds hδ)] with n hn
      let α : ℝ → ℝ := fun r => (Regularity.bumpSeq n).normed volume (t₀ - r)
      let K : Set ℝ := Icc (t₀ - (Regularity.bumpSeq n).rOut) (t₀ + (Regularity.bumpSeq n).rOut)
      have hα_avg : Regularity.average α := Regularity.bump_average (Regularity.bumpSeq n) t₀
      have hK_sub : K ⊆ Ioo 0 T := by
        intro r hr
        exact ⟨by linarith [hr.1, lt_of_lt_of_le hn (min_le_left _ _)],
          by linarith [hr.2, lt_of_lt_of_le hn (min_le_right _ _)]⟩
      have hα0 : ∀ r ∉ K, α r = 0 := by
        intro r hr
        apply bumpSeq_normed_zero_of_abs_ge
        by_contra hlt
        have habs := abs_lt.mp (not_le.mp hlt)
        exact hr ⟨by linarith, by linarith⟩
      obtain ⟨hi, hz⟩ := hu.div_free _ (smooth_time_scalar_test_on hα_avg.1 isCompact_Icc hK_sub hα0 hψ)
      unfold timeSpace at hi hz
      rw [integral_prod _ hi] at hz
      rw [Regularity.bump_value]
      change (∫ r, α r * P_ext r) = 0
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo 0 T) (fun r hr => by rw [hα0 r (fun hk => hr (hK_sub hk)), zero_mul])]
      refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)).trans hz
      have hr_icc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
      dsimp only [P_ext, P]
      rw [projIcc_of_mem hT.le hr_icc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [divPair, Fourier.partialX_const_mul hψ, Finset.mul_sum, mul_left_comm (α r)]
    have hlim := Regularity.tendsto_bump hP_ext_cont t₀
    have hval : P_ext t₀ = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    simpa only [P_ext, projIcc_of_mem hT.le (Ioo_subset_Icc_self ht₀)] using hval
  exact eqOn_Icc_of_eqOn_Ioo hT hP_cont continuousOn_const (fun r hr => hP_Ioo r hr) ht

private theorem solenoidal_slice_Icc {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {t : ℝ} (ht : t ∈ Icc 0 T) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 :=
  solenoidal_slice_Icc_of_strongOn hT hu (strongOn_one_Icc hw) ht hψ

/-! ### 3. Solenoidal Pairing Evolution, Mean Conservation, and Truncated `Ḣ⁻¹` Identity -/

private theorem momentum_product_smooth (u : Velocity) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : Slice} (hw : Fourier.SmoothSlice w) (t : ℝ) (x : Torus) :
    momentumPair u (fun s y => ψ s • w y) (t, x) =
      deriv ψ t * ⟪u t x, w x⟫ + ψ t * ∑ j, Regularity.directionalValue (u t) w j x := by
  have hd (i : Axis) : deriv (fun s => ψ s * w x i) t = deriv ψ t * w x i :=
    (((hψ.differentiable (by simp)) t).hasDerivAt.mul_const _).deriv
  simp only [momentumPair, PiLp.smul_apply, smul_eq_mul, hd, laplacianX,
    Fourier.partialX_const_mul (hw _), Fourier.partialX_const_mul ((hw _).partialX _),
    Regularity.directionalValue, Regularity.inner_coords, Fourier.partialSlice_apply,
    show ∀ (f : Slice) (j : Axis) (x : Torus), Regularity.flux f j x = f x j • f x from
      fun _ _ _ => rfl]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => u t x i * partialX j (partialX j (fun y => w y i)) x +
      (u t x j * u t x i) * partialX j (fun y => w y i) x)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)

private theorem momentum_integral_smooth {u : Velocity} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : Slice} (hw : Fourier.SmoothSlice w) (t : ℝ) (hf : Integrable (u t) dx)
    (hi : ∀ j, Integrable (Regularity.flux (u t) j) dx) :
    (∫ x, momentumPair u (fun s y => ψ s • w y) (t, x) ∂dx) =
      deriv ψ t * Regularity.pair (u t) w + ψ t * ∑ j, Regularity.directionalPair (u t) w j := by
  have h₁ (j : Axis) :=
    Regularity.integrable_pair hf (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw j) j)
  have h₂ (j : Axis) :=
    Regularity.integrable_pair (hi j) (Fourier.smooth_partialSlice hw j)
  have h₃ (j : Axis) : Integrable (Regularity.directionalValue (u t) w j) dx := (h₁ j).add (h₂ j)
  simp_rw [momentum_product_smooth u hψ hw]
  rw [integral_add ((Regularity.integrable_pair hf hw).const_mul _)
      ((integrable_finsetSum _ (fun j _ => h₃ j)).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ (fun j _ => h₃ j)]
  congr 2
  exact Finset.sum_congr rfl fun j _ => integral_add (h₁ j) (h₂ j)

private theorem test_vector_on {I K : Set ℝ} {ψ : ℝ → ℝ} {w : Slice}
    (hψ : ContDiff ℝ ∞ ψ) (hK : IsCompact K) (hKI : K ⊆ I) (hψ0 : ∀ t ∉ K, ψ t = 0)
    (hw : Fourier.SmoothSlice w) :
    Test I (fun t x => ψ t • w x) :=
  ⟨(hψ.comp contDiff_fst).smul (hw.contDiff.comp contDiff_snd),
    K, hK, hKI, fun t ht x => by simp [hψ0 t ht]⟩

private theorem solenoidal_pair_evolution_of_strongOn {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (h2 : Distribution.StrongOn dx (Icc 0 T) u 2)
    {w : Slice} (hw : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Regularity.pair (u t) w - Regularity.pair (u s) w =
      ∫ r in s..t, ∑ j : Axis, Regularity.directionalPair (u r) w j := by
  have h1 : Distribution.StrongOn dx (Icc 0 T) u 1 := strongOn_mono_exponent h2 (by norm_num)
  let A : ℝ → ℝ := fun r => Regularity.pair (u r) w
  let B : ℝ → ℝ := fun r => ∑ j : Axis, Regularity.directionalPair (u r) w j
  have hA_cont : ContinuousOn A (Icc 0 T) := continuousOn_pair h1 hw
  have hB_cont : ContinuousOn B (Icc 0 T) := continuousOn_directionalPair_sum h2 hw
  let A_ext : ℝ → ℝ := fun r => A (projIcc 0 T hT.le r)
  let B_ext : ℝ → ℝ := fun r => B (projIcc 0 T hT.le r)
  have hA_ext : Continuous A_ext :=
    hA_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r => (projIcc 0 T hT.le r).2
  have hB_ext : Continuous B_ext :=
    hB_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r => (projIcc 0 T hT.le r).2
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  have hMB_all (r : ℝ) : ‖B_ext r‖ ≤ MB := hMB _ (projIcc 0 T hT.le r).2
  have h_open : ∀ {a b : ℝ}, 0 < a → a < b → b < T →
      A b - A a = ∫ r in a..b, B r := by
    intro a b ha hab hbT
    let A_n (n : ℕ) : ℝ → ℝ :=
      (Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A_ext
    let B_n (n : ℕ) : ℝ → ℝ :=
      (Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B_ext
    have hBn_cont (n : ℕ) : Continuous (B_n n) :=
      ((Regularity.bumpSeq n).hasCompactSupport_normed.contDiff_convolution_left _
        ((Regularity.bumpSeq n).contDiff_normed : ContDiff ℝ ∞ _) hB_ext.locallyIntegrable).continuous
    have hrOut : Tendsto (fun n => (Regularity.bumpSeq n).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev_ftc : ∀ᶠ n in atTop, (∫ x in a..b, B_n n x) = A_n n b - A_n n a := by
      filter_upwards [hrOut.eventually (gt_mem_nhds (lt_min ha (sub_pos.mpr hbT)))] with n hn
      have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (A_n n) (B_n n x) x := by
        intro x hx
        rw [uIcc_of_le hab.le] at hx
        let rn := (Regularity.bumpSeq n).rOut
        let ψ : ℝ → ℝ := fun y => (Regularity.bumpSeq n).normed volume (x - y)
        let K : Set ℝ := Icc (x - rn) (x + rn)
        have hψ_avg : Regularity.average ψ := Regularity.bump_average (Regularity.bumpSeq n) x
        have hK_sub : K ⊆ Ioo 0 T := fun y hy =>
          ⟨by linarith [hy.1, hx.1, lt_of_lt_of_le hn (min_le_left _ _)],
           by linarith [hy.2, hx.2, lt_of_lt_of_le hn (min_le_right _ _)]⟩
        have hψ0 : ∀ y ∉ K, ψ y = 0 := fun y hy =>
          bumpSeq_normed_zero_of_abs_ge n <| not_lt.mp fun hlt =>
            hy ⟨by linarith [(abs_lt.mp hlt).2], by linarith [(abs_lt.mp hlt).1]⟩
        have hdψ0 : ∀ y ∉ K, deriv ψ y = 0 := fun y hy => by
          have hev : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
            (isClosed_Icc.isOpen_compl.eventually_mem hy).mono fun z hz => hψ0 z hz
          rw [hev.deriv_eq, deriv_const]
        obtain ⟨hi, hz⟩ := hu.momentum _
          (test_vector_on hψ_avg.1 isCompact_Icc hK_sub hψ0 hw)
          (Regularity.test_solenoidal ψ hw hd)
        unfold timeSpace at hi hz
        rw [integral_prod _ hi] at hz
        have h_inner : ∀ y ∈ Ioo 0 T,
            (∫ z, momentumPair u (fun s q => ψ s • w q) (y, z) ∂dx) =
              deriv ψ y * A_ext y + ψ y * B_ext y := by
          intro y hy
          have hy_icc : y ∈ Icc 0 T := Ioo_subset_Icc_self hy
          have huy2 : MemLp (u y) (ENNReal.ofReal (2 * 1)) dx := by
            simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 y hy_icc
          have hflux (j : Axis) : Integrable (Regularity.flux (u y) j) dx := by
            simpa only [ENNReal.ofReal_one] using
              (Regularity.flux_mem zero_lt_one huy2 j).integrable (by norm_num)
          rw [momentum_integral_smooth hψ_avg.1 hw y ((h1.1 y hy_icc).integrable le_rfl) hflux]
          simp only [A_ext, B_ext, A, B, projIcc_of_mem hT.le hy_icc]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_inner] at hz
        have hdψ_cs : HasCompactSupport (deriv ψ) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc
            fun y hy => by by_contra hnot; exact hy (hdψ0 y hnot)
        have hdψA_int : Integrable (fun y => deriv ψ y * A_ext y) volume :=
          ((hψ_avg.1.continuous_deriv (by simp)).mul hA_ext).integrable_of_hasCompactSupport
            hdψ_cs.mul_right
        have hψB_int : Integrable (fun y => ψ y * B_ext y) volume :=
          (hψ_avg.1.continuous.mul hB_ext).integrable_of_hasCompactSupport hψ_avg.2.1.mul_right
        rw [integral_add hdψA_int.integrableOn hψB_int.integrableOn,
          MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => by rw [hdψ0 y (fun hk => hy (hK_sub hk)), zero_mul]),
          MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => by rw [hψ0 y (fun hk => hy (hK_sub hk)), zero_mul])] at hz
        have hderiv_eq : -(∫ y, deriv ψ y * A_ext y) = B_n n x := by
          rw [show B_n n x = ∫ y, ψ y * B_ext y from Regularity.bump_value _ _ _]
          linarith
        simpa only [A_n, ψ, hderiv_eq] using Regularity.bump_derivative (Regularity.bumpSeq n) hA_ext x
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hBn_cont n).intervalIntegrable a b)
    have hBn_bound (n : ℕ) (x : ℝ) : ‖B_n n x‖ ≤ MB := by
      have hψ_avg := Regularity.bump_average (Regularity.bumpSeq n) x
      have hψ_int : Integrable (fun y => (Regularity.bumpSeq n).normed volume (x - y)) volume :=
        hψ_avg.1.continuous.integrable_of_hasCompactSupport hψ_avg.2.1
      rw [show B_n n x = ∫ y, (Regularity.bumpSeq n).normed volume (x - y) * B_ext y from
        Regularity.bump_value _ _ _]
      refine (norm_integral_le_of_norm_le (hψ_int.mul_const MB) (ae_of_all _ fun y => ?_)).trans ?_
      · rw [norm_mul, Real.norm_of_nonneg (hψ_avg.2.2.1 y)]
        exact mul_le_mul_of_nonneg_left (hMB_all y) (hψ_avg.2.2.1 y)
      · rw [integral_mul_const, hψ_avg.2.2.2, one_mul]
    have hlim_int : Tendsto (fun n => ∫ x in a..b, B_n n x) atTop (𝓝 (∫ x in a..b, B_ext x)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => MB)
        (Eventually.of_forall fun n => (hBn_cont n).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun x _ => hBn_bound n x)
        intervalIntegrable_const
        (ae_of_all _ fun x _ => Regularity.tendsto_bump hB_ext x)
    have hlim_sub : Tendsto (fun n => A_n n b - A_n n a) atTop (𝓝 (A_ext b - A_ext a)) :=
      (Regularity.tendsto_bump hA_ext b).sub (Regularity.tendsto_bump hA_ext a)
    have heq : (∫ x in a..b, B_ext x) = A_ext b - A_ext a :=
      tendsto_nhds_unique hlim_int (hlim_sub.congr' (hev_ftc.mono fun _ h => h.symm))
    have ha_icc : a ∈ Icc 0 T := ⟨ha.le, (hab.trans hbT).le⟩
    have hb_icc : b ∈ Icc 0 T := ⟨(ha.trans hab).le, hbT.le⟩
    have hB_int : (∫ r in a..b, B_ext r) = ∫ r in a..b, B r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hab.le] at hr
      simp [B_ext, projIcc_of_mem hT.le ⟨ha.le.trans hr.1, hr.2.trans hbT.le⟩]
    simp only [A_ext, projIcc_of_mem hT.le ha_icc, projIcc_of_mem hT.le hb_icc, hB_int] at heq
    exact heq.symm
  let t₀ : ℝ := T / 2
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  let G : ℝ → ℝ := fun τ => ∫ r in t₀..τ, B_ext r
  have hG_deriv (τ : ℝ) : HasDerivAt G (B_ext τ) τ :=
    intervalIntegral.integral_hasDerivAt_right
      (hB_ext.intervalIntegrable t₀ τ)
      (hB_ext.stronglyMeasurableAtFilter volume (𝓝 τ))
      hB_ext.continuousAt
  have hG_cont : Continuous G := Differentiable.continuous fun τ => (hG_deriv τ).differentiableAt
  have hAG_Ioo : EqOn (fun τ => A τ - A t₀) G (Ioo 0 T) := by
    intro τ hτ
    have hG_eq : G τ = ∫ r in t₀..τ, B r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr_icc : r ∈ Icc 0 T :=
        uIcc_subset_Icc (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hτ) hr
      simp [B_ext, projIcc_of_mem hT.le hr_icc]
    rw [hG_eq]
    rcases lt_trichotomy t₀ τ with hlt | rfl | hgt
    · exact h_open ht₀.1 hlt hτ.2
    · simp
    · have hrev := h_open hτ.1 hgt ht₀.2
      rw [intervalIntegral.integral_symm]
      linarith
  have hAG_Icc : EqOn (fun τ => A τ - A t₀) G (Icc 0 T) :=
    eqOn_Icc_of_eqOn_Ioo hT (hA_cont.sub continuousOn_const) hG_cont.continuousOn hAG_Ioo
  have hAt := hAG_Icc ht
  have hAs := hAG_Icc hs
  have hG_diff : G t - G s = ∫ r in s..t, B_ext r := by
    dsimp only [G]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hB_ext.intervalIntegrable (μ := volume) t₀ s)
      (hB_ext.intervalIntegrable (μ := volume) s t)
    linarith
  have hB_st : (∫ r in s..t, B_ext r) = ∫ r in s..t, B r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr_icc : r ∈ Icc 0 T := uIcc_subset_Icc hs ht hr
    simp [B_ext, projIcc_of_mem hT.le hr_icc]
  dsimp only at hAt hAs
  linarith

private theorem solenoidal_pair_evolution {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {w : Slice} (hws : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Regularity.pair (u t) w - Regularity.pair (u s) w =
      ∫ r in s..t, ∑ j : Axis, Regularity.directionalPair (u r) w j :=
  solenoidal_pair_evolution_of_strongOn hT hu (strongOn_two_Icc hw) hws hd
    ⟨hs0, hst.trans htT⟩ ⟨hs0.trans hst, htT⟩

private theorem hasDerivWithinAt_solenoidal_pair {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {w : Slice} (hws : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => Regularity.pair (u τ) w)
      (∑ j : Axis, Regularity.directionalPair (u r) w j) (Icc 0 T) r := by
  have h2 := strongOn_two_Icc hw
  let B : ℝ → ℝ := fun τ => ∑ j : Axis, Regularity.directionalPair (u τ) w j
  have hB_cont : ContinuousOn B (Icc 0 T) := continuousOn_directionalPair_sum h2 hws
  let B_ext : ℝ → ℝ := fun τ => B (projIcc 0 T hT.le τ)
  have hB_ext : Continuous B_ext :=
    hB_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ => (projIcc 0 T hT.le τ).2
  let F : ℝ → ℝ := fun τ => Regularity.pair (u 0) w + ∫ σ in (0 : ℝ)..τ, B_ext σ
  have hF_deriv : HasDerivAt F (B_ext r) r :=
    (intervalIntegral.integral_hasDerivAt_right
      (hB_ext.intervalIntegrable 0 r)
      (hB_ext.stronglyMeasurableAtFilter volume (𝓝 r))
      hB_ext.continuousAt).const_add (Regularity.pair (u 0) w)
  have hBr : B_ext r = B r := by simp [B_ext, projIcc_of_mem hT.le hr]
  rw [hBr] at hF_deriv
  have h0_icc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hcongr : ∀ τ ∈ Icc 0 T, Regularity.pair (u τ) w = F τ := by
    intro τ hτ
    have hev := solenoidal_pair_evolution_of_strongOn hT hu h2 hws hd h0_icc hτ
    have hint : (∫ σ in (0 : ℝ)..τ, B_ext σ) = ∫ σ in (0 : ℝ)..τ, B σ := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      have hσ_icc : σ ∈ Icc 0 T := uIcc_subset_Icc h0_icc hτ hσ
      simp [B_ext, projIcc_of_mem hT.le hσ_icc]
    dsimp only [F, B] at hint ⊢
    linarith
  exact hF_deriv.hasDerivWithinAt.congr hcongr (hcongr r hr)

private theorem integral_coord_conservation_Icc {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (i : Axis) :
    (∫ x, u t x i ∂dx) = ∫ x, u s x i ∂dx := by
  let w : Slice := fun _ => EuclideanSpace.single i (1 : ℝ)
  have hws : Fourier.SmoothSlice w := fun _ => contDiff_const
  have hd : Fourier.divergenceX w = 0 := by
    ext x
    simp [Fourier.divergenceX, partialX, w]
  have hdir (r : ℝ) (j : Axis) : Regularity.directionalPair (u r) w j = 0 := by
    have hp1 : Fourier.partialSlice j w = 0 := by
      ext x l
      simp [Fourier.partialSlice_apply, partialX, w]
    have hp2 : Fourier.partialSlice j (Fourier.partialSlice j w) = 0 := by
      rw [hp1]
      ext x l
      simp [Fourier.partialSlice_apply, partialX]
    rw [Regularity.directionalPair, hp2, hp1]
    simp [Regularity.pair]
  have hev := solenoidal_pair_evolution_of_strongOn hT hu (strongOn_two_Icc hw) hws hd hs ht
  simp only [hdir, Finset.sum_const_zero, intervalIntegral.integral_zero] at hev
  have hpair (r : ℝ) : Regularity.pair (u r) w = ∫ x, u r x i ∂dx := by
    unfold Regularity.pair
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [w, Regularity.inner_coords]
  rw [hpair t, hpair s] at hev
  linarith

private theorem integral_conservation_Icc {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (∫ x, u t x ∂dx) = ∫ x, u s x ∂dx := by
  have h1 := strongOn_one_Icc hw
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, u t x ∂dx) = L (∫ x, u s x ∂dx)
  rw [← L.integral_comp_comm ((h1.1 t ht).integrable le_rfl),
    ← L.integral_comp_comm ((h1.1 s hs).integrable le_rfl)]
  exact integral_coord_conservation_Icc hT hu hw hs ht i

private theorem integral_zero_Icc_of_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, u t x ∂dx) = 0 := by
  rw [integral_conservation_Icc hT hu hw ⟨le_rfl, hT.le⟩ ht]
  exact integral_eq_zero_of_ae h0

private theorem sliceCoeff_zero_Icc_of_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Fourier.sliceCoeff (u t) 0 = 0 := by
  have h1 := strongOn_one_Icc hw
  funext i
  change mFourierCoeff (fun x => (u t x i : ℂ)) 0 = 0
  rw [Fourier.mFourierCoeff_zero_frequency]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have hi : (∫ x, u t x i ∂dx) = L (∫ x, u t x ∂dx) :=
    (L.integral_comp_comm ((h1.1 t ht).integrable le_rfl))
  rw [hi, integral_zero_Icc_of_atRest hT hu hw h0 ht, map_zero, Complex.ofReal_zero]

/-! ### 4. Truncated Inverse-Laplacian Multiplier and Truncated `Ḣ⁻¹` Energy Identity -/

private def modeTestRe (k : Axis → ℤ) (i : Axis) : Slice :=
  fun x => (mFourier (-k) x).re • EuclideanSpace.single i (1 : ℝ)

private def modeTestIm (k : Axis → ℤ) (i : Axis) : Slice :=
  fun x => (mFourier (-k) x).im • EuclideanSpace.single i (1 : ℝ)

private theorem smooth_modeTestRe (k : Axis → ℤ) (i : Axis) :
    Fourier.SmoothSlice (modeTestRe k i) := by
  intro j
  change SmoothScalar (fun x => (mFourier (-k) x).re * EuclideanSpace.single i (1 : ℝ) j)
  exact (Fourier.smooth_mFourier (-k) Complex.reCLM).mul contDiff_const

private theorem smooth_modeTestIm (k : Axis → ℤ) (i : Axis) :
    Fourier.SmoothSlice (modeTestIm k i) := by
  intro j
  change SmoothScalar (fun x => (mFourier (-k) x).im * EuclideanSpace.single i (1 : ℝ) j)
  exact (Fourier.smooth_mFourier (-k) Complex.imCLM).mul contDiff_const

private theorem pair_modeTestRe {f : Slice} (hf : Integrable f dx) (k : Axis → ℤ) (i : Axis) :
    Regularity.pair f (modeTestRe k i) = (Fourier.sliceCoeff f k i).re := by
  have hi : Integrable (fun x => f x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hf
  unfold Fourier.sliceCoeff
  rw [Fourier.mFourierCoeff_eq_integral_dx]
  change Regularity.pair f (modeTestRe k i) =
    Complex.reCLM (∫ x, (f x i : ℂ) * mFourier (-k) x ∂dx)
  rw [← Complex.reCLM.integral_comp_comm (Fourier.integrable_mul_mFourier hi (-k))]
  unfold Regularity.pair
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [modeTestRe, Regularity.inner_coords, Complex.mul_re]

private theorem pair_modeTestIm {f : Slice} (hf : Integrable f dx) (k : Axis → ℤ) (i : Axis) :
    Regularity.pair f (modeTestIm k i) = (Fourier.sliceCoeff f k i).im := by
  have hi : Integrable (fun x => f x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hf
  unfold Fourier.sliceCoeff
  rw [Fourier.mFourierCoeff_eq_integral_dx]
  change Regularity.pair f (modeTestIm k i) =
    Complex.imCLM (∫ x, (f x i : ℂ) * mFourier (-k) x ∂dx)
  rw [← Complex.imCLM.integral_comp_comm (Fourier.integrable_mul_mFourier hi (-k))]
  unfold Regularity.pair
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [modeTestIm, Regularity.inner_coords, Complex.mul_im]

private theorem pair_leray_eq_pair {f η : Slice} (hf : Integrable f dx)
    (hm : (∫ x, f x ∂dx) = 0)
    (hd : ∀ ψ : Torus → ℝ, SmoothScalar ψ → (∫ x, ∑ i, f x i * partialX i ψ x ∂dx) = 0)
    (hη : Fourier.SmoothSlice η) :
    Regularity.pair f (Fourier.leray η) = Regularity.pair f η := by
  let b := Fourier.solvePoisson (Fourier.divergenceX η)
  have hb : SmoothScalar b := Fourier.smooth_solvePoisson (Fourier.smooth_divergenceX hη)
  let c : Vec := ∫ y, η y ∂dx
  have hc_smooth : Fourier.SmoothSlice (fun _ => c) := fun _ => contDiff_const
  have hgrad_smooth : Fourier.SmoothSlice (Fourier.gradientX b) := Fourier.smooth_gradientX hb
  have h_const : Regularity.pair f (fun _ => c) = 0 := by
    unfold Regularity.pair
    dsimp only
    simp_rw [real_inner_comm c]
    rw [integral_inner hf, hm, inner_zero_right]
  have h_grad : Regularity.pair f (Fourier.gradientX b) = 0 := by
    unfold Regularity.pair
    simp_rw [Regularity.inner_coords]
    exact hd b hb
  unfold Regularity.pair at h_const h_grad ⊢
  have hi_η : Integrable (fun x => ⟪f x, η x⟫) dx := Regularity.integrable_pair hf hη
  have hi_c : Integrable (fun x => ⟪f x, c⟫) dx := Regularity.integrable_pair hf hc_smooth
  have hi_g : Integrable (fun x => ⟪f x, Fourier.gradientX b x⟫) dx :=
    Regularity.integrable_pair hf hgrad_smooth
  have hi_sub : Integrable (fun x => ⟪f x, η x⟫ - ⟪f x, c⟫) dx := hi_η.sub hi_c
  have heq : (fun x => ⟪f x, Fourier.leray η x⟫) =
      fun x => (⟪f x, η x⟫ - ⟪f x, c⟫) - ⟪f x, Fourier.gradientX b x⟫ := by
    funext x
    simp only [Fourier.leray, b, c, inner_sub_right]
  rw [heq, integral_sub hi_sub hi_g, integral_sub hi_η hi_c, h_const, h_grad, sub_zero, sub_zero]

private theorem partialSlice_add {w₁ w₂ : Slice}
    (hw₁ : Fourier.SmoothSlice w₁) (hw₂ : Fourier.SmoothSlice w₂) (j : Axis) :
    Fourier.partialSlice j (w₁ + w₂) = Fourier.partialSlice j w₁ + Fourier.partialSlice j w₂ := by
  ext x i
  have h1 := Fourier.hasDerivAt_shift (hw₁ i) j x 0
  have h2 := Fourier.hasDerivAt_shift (hw₂ i) j x 0
  have hzero : project (Pi.single j 0) = 0 := by
    ext l
    simp [project, Pi.single_apply]
  rw [hzero, add_zero] at h1 h2
  have hsum : HasDerivAt (fun s : ℝ => (w₁ + w₂) (x + project (Pi.single j s)) i)
      (partialX j (fun y => w₁ y i) x + partialX j (fun y => w₂ y i) x) 0 := h1.add h2
  exact hsum.deriv

private theorem pair_add_right {f w₁ w₂ : Slice} (hf : Integrable f dx)
    (hw₁ : Fourier.SmoothSlice w₁) (hw₂ : Fourier.SmoothSlice w₂) :
    Regularity.pair f (w₁ + w₂) = Regularity.pair f w₁ + Regularity.pair f w₂ := by
  unfold Regularity.pair
  simp_rw [Pi.add_apply, inner_add_right]
  exact integral_add (Regularity.integrable_pair hf hw₁) (Regularity.integrable_pair hf hw₂)

private theorem pair_smul_right (f w : Slice) (c : ℝ) :
    Regularity.pair f (c • w) = c * Regularity.pair f w := by
  unfold Regularity.pair
  simp_rw [Pi.smul_apply, real_inner_smul_right]
  exact integral_const_mul c _

private theorem pair_finsetSum_right {ι : Type*} (s : Finset ι) {f : Slice} {w : ι → Slice}
    (hf : Integrable f dx) (hw : ∀ a ∈ s, Fourier.SmoothSlice (w a)) :
    Regularity.pair f (∑ a ∈ s, w a) = ∑ a ∈ s, Regularity.pair f (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Regularity.pair]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pair_add_right hf (hw a (Finset.mem_insert_self a s))
        (Fourier.smoothSlice_sum s fun b hb => hw b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hw b (Finset.mem_insert_of_mem hb)]

private theorem partialSlice_finsetSum {ι : Type*} (s : Finset ι) {w : ι → Slice}
    (hw : ∀ a ∈ s, Fourier.SmoothSlice (w a)) (j : Axis) :
    Fourier.partialSlice j (∑ a ∈ s, w a) = ∑ a ∈ s, Fourier.partialSlice j (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x i
    simp [Fourier.partialSlice_apply, partialX]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      partialSlice_add (hw a (Finset.mem_insert_self a s))
        (Fourier.smoothSlice_sum s fun b hb => hw b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hw b (Finset.mem_insert_of_mem hb)]

private theorem directionalPair_add_right {f w₁ w₂ : Slice} {j : Axis} (hf : Integrable f dx)
    (hflux : Integrable (Regularity.flux f j) dx)
    (hw₁ : Fourier.SmoothSlice w₁) (hw₂ : Fourier.SmoothSlice w₂) :
    Regularity.directionalPair f (w₁ + w₂) j =
      Regularity.directionalPair f w₁ j + Regularity.directionalPair f w₂ j := by
  unfold Regularity.directionalPair
  rw [partialSlice_add hw₁ hw₂ j,
    partialSlice_add (Fourier.smooth_partialSlice hw₁ j) (Fourier.smooth_partialSlice hw₂ j) j,
    pair_add_right hf (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw₁ j) j)
      (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw₂ j) j),
    pair_add_right hflux (Fourier.smooth_partialSlice hw₁ j) (Fourier.smooth_partialSlice hw₂ j)]
  ring

private theorem directionalPair_smul_right {f w : Slice} {j : Axis}
    (hw : Fourier.SmoothSlice w) (c : ℝ) :
    Regularity.directionalPair f (c • w) j = c * Regularity.directionalPair f w j := by
  unfold Regularity.directionalPair
  rw [Fourier.partialSlice_smul hw c j,
    Fourier.partialSlice_smul (Fourier.smooth_partialSlice hw j) c j,
    pair_smul_right f _ c, pair_smul_right (Regularity.flux f j) _ c]
  ring

private theorem directionalPair_finsetSum_right {ι : Type*} (s : Finset ι) {f : Slice}
    {w : ι → Slice} {j : Axis} (hf : Integrable f dx)
    (hflux : Integrable (Regularity.flux f j) dx)
    (hw : ∀ a ∈ s, Fourier.SmoothSlice (w a)) :
    Regularity.directionalPair f (∑ a ∈ s, w a) j =
      ∑ a ∈ s, Regularity.directionalPair f (w a) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp1 : Fourier.partialSlice j (0 : Slice) = 0 := by
      ext x i
      simp [Fourier.partialSlice_apply, partialX]
    simp [Regularity.directionalPair, Regularity.pair, hp1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      directionalPair_add_right hf hflux (hw a (Finset.mem_insert_self a s))
        (Fourier.smoothSlice_sum s fun b hb => hw b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hw b (Finset.mem_insert_of_mem hb)]

private theorem invLapCube_basis_expansion (n : ℕ) (v : Slice) :
    invLapCube n v =
      ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ •
        ∑ i : Axis, ((Fourier.sliceCoeff v k i).re • modeTestRe k i +
          (Fourier.sliceCoeff v k i).im • modeTestIm k i) := by
  ext x l
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj l
  change Fourier.scalarMultiplier (invLapSymbol n) (fun y => v y l) x =
    L ((∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ •
      ∑ i : Axis, ((Fourier.sliceCoeff v k i).re • modeTestRe k i +
        (Fourier.sliceCoeff v k i).im • modeTestIm k i)) x)
  rw [Finset.sum_apply, map_sum]
  have hsum_c : (Fourier.scalarMultiplier (invLapSymbol n) (fun y => v y l) x : ℂ) =
      ∑ k ∈ Fourier.frequencyCube n,
        invLapSymbol n k * mFourierCoeff (fun y => (v y l : ℂ)) k * mFourier k x := by
    refine (((invLap_finite n).apply_real (fun y => v y l)).kernel_sum
      (s := Fourier.frequencyCube n) (fun k hk => by simp [invLapSymbol, hk]) x)
  have hre := congrArg Complex.re hsum_c
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Pi.smul_apply, Finset.sum_apply, map_smul, map_sum]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · have h_lhs : (invLapSymbol n k * mFourierCoeff (fun y => (v y l : ℂ)) k * mFourier k x).re =
        ((Fourier.frequencySquare k : ℂ)⁻¹ * Fourier.sliceCoeff v k l * mFourier k x).re := by
      rw [invLapSymbol, ite_eq_left hk]
      rfl
    have h_rhs : L (((Fourier.sliceCoeff v k l).re • modeTestRe k l +
        (Fourier.sliceCoeff v k l).im • modeTestIm k l) x) =
        (Fourier.sliceCoeff v k l).re * (conj (mFourier k x)).re +
          (Fourier.sliceCoeff v k l).im * (conj (mFourier k x)).im := by
      simp [L, modeTestRe, modeTestIm, UnitAddTorus.mFourier_neg]
    rw [h_lhs, h_rhs, ← Complex.ofReal_inv, mul_assoc, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · intro i _ hil
    simp [L, modeTestRe, modeTestIm, hil.symm]

private theorem laplacian_invLapCube_eq_neg_project (n : ℕ) {v : Slice}
    (hv0 : Fourier.sliceCoeff v 0 = 0) :
    (∑ j : Axis, Fourier.partialSlice j (Fourier.partialSlice j (invLapCube n v))) =
      -Regularity.project n v := by
  have hm := invLap_finite n
  have hterm (j : Axis) :
      Fourier.partialSlice j (Fourier.partialSlice j (invLapCube n v)) =
        Fourier.vectorMultiplier (Fourier.derivSymbol j (Fourier.derivSymbol j (invLapSymbol n))) v := by
    rw [invLapCube, hm.partialSlice_vector, (hm.deriv j).partialSlice_vector]
  simp_rw [hterm]
  rw [← Fourier.vectorMultiplier_sum Finset.univ (fun j _ => (hm.deriv j).deriv j) v]
  ext x i
  change Fourier.scalarMultiplier
      (fun k => ∑ j : Axis, Fourier.derivSymbol j (Fourier.derivSymbol j (invLapSymbol n)) k)
      (fun y => v y i) x =
    -Fourier.scalarMultiplier (Regularity.cubeSymbol n) (fun y => v y i) x
  unfold Fourier.scalarMultiplier Fourier.realSynthesis Fourier.synthesis
  rw [← Complex.neg_re, ← tsum_neg]
  congr 1
  refine tsum_congr fun k => ?_
  dsimp only
  rw [← neg_mul]
  congr 1
  by_cases hk0 : k = 0
  · have hc0 : mFourierCoeff (fun y => (v y i : ℂ)) 0 = 0 := congrFun hv0 i
    rw [hk0, hc0, mul_zero, mul_zero, neg_zero]
  have hsum_sq : (∑ j : Axis, Fourier.derivSymbol j (Fourier.derivSymbol j (invLapSymbol n)) k) =
      -(Fourier.frequencySquare k : ℂ) * invLapSymbol n k := by
    unfold Fourier.derivSymbol Fourier.frequencySquare
    rw [Complex.ofReal_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [← mul_assoc (2 * (π : ℂ) * Complex.I * (k j : ℂ)), ← sq,
      mul_pow, mul_pow, Complex.I_sq]
    ring
  by_cases hk : k ∈ Fourier.frequencyCube n
  · have hne : (Fourier.frequencySquare k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Fourier.frequencySquare_pos hk0).ne'
    rw [hsum_sq]
    simp only [invLapSymbol, Regularity.cubeSymbol, ite_eq_left hk, neg_mul]
    rw [mul_inv_cancel₀ hne]
  · rw [hsum_sq]
    simp [invLapSymbol, Regularity.cubeSymbol, ite_eq_right hk]

private theorem hasDerivWithinAt_negativeCubeEnergy {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun τ => (1 / 2 : ℝ) * negativeCubeSq n (u τ))
      (-(eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2 +
        ∑ j : Axis, ∫ x, ⟪Regularity.flux (u r) j x,
          Fourier.partialSlice j (invLapCube n (u r)) x⟫ ∂dx)
      (Icc 0 T) r := by
  have h1 := strongOn_one_Icc hw
  have h2 := strongOn_two_Icc hw
  let wre (k : Axis → ℤ) (i : Axis) : Slice := Fourier.leray (modeTestRe k i)
  let wim (k : Axis → ℤ) (i : Axis) : Slice := Fourier.leray (modeTestIm k i)
  have hwre_s (k : Axis → ℤ) (i : Axis) : Fourier.SmoothSlice (wre k i) :=
    Fourier.smooth_leray (smooth_modeTestRe k i)
  have hwim_s (k : Axis → ℤ) (i : Axis) : Fourier.SmoothSlice (wim k i) :=
    Fourier.smooth_leray (smooth_modeTestIm k i)
  have hpair_re : ∀ τ ∈ Icc 0 T, ∀ k i,
      Regularity.pair (u τ) (wre k i) = (Fourier.sliceCoeff (u τ) k i).re := by
    intro τ hτ k i
    have hτ_int : Integrable (u τ) dx := (h1.1 τ hτ).integrable le_rfl
    rw [pair_leray_eq_pair hτ_int (integral_zero_Icc_of_atRest hT hu hw h0 hτ)
      (fun ψ hψ => solenoidal_slice_Icc hT hu hw hτ hψ) (smooth_modeTestRe k i),
      pair_modeTestRe hτ_int]
  have hpair_im : ∀ τ ∈ Icc 0 T, ∀ k i,
      Regularity.pair (u τ) (wim k i) = (Fourier.sliceCoeff (u τ) k i).im := by
    intro τ hτ k i
    have hτ_int : Integrable (u τ) dx := (h1.1 τ hτ).integrable le_rfl
    rw [pair_leray_eq_pair hτ_int (integral_zero_Icc_of_atRest hT hu hw h0 hτ)
      (fun ψ hψ => solenoidal_slice_Icc hT hu hw hτ hψ) (smooth_modeTestIm k i),
      pair_modeTestIm hτ_int]
  have hmode_eq : ∀ τ ∈ Icc 0 T, ∀ k,
      Fourier.modeEnergy (u τ) k =
        ∑ i : Axis, (Regularity.pair (u τ) (wre k i) ^ 2 +
          Regularity.pair (u τ) (wim k i) ^ 2) := by
    intro τ hτ k
    unfold Fourier.modeEnergy
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpair_re τ hτ k i, hpair_im τ hτ k i, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd_re (k : Axis → ℤ) (i : Axis) :
      HasDerivWithinAt (fun τ => Regularity.pair (u τ) (wre k i) ^ 2)
        (2 * (Fourier.sliceCoeff (u r) k i).re *
          ∑ j : Axis, Regularity.directionalPair (u r) (wre k i) j)
        (Icc 0 T) r := by
    have hd1 := hasDerivWithinAt_solenoidal_pair hT hu hw (hwre_s k i)
      (Fourier.divergenceX_leray (smooth_modeTestRe k i)) hr
    have hd2 := hd1.pow 2
    rw [hpair_re r hr k i] at hd2
    convert hd2 using 1
    push_cast
    ring
  have hd_im (k : Axis → ℤ) (i : Axis) :
      HasDerivWithinAt (fun τ => Regularity.pair (u τ) (wim k i) ^ 2)
        (2 * (Fourier.sliceCoeff (u r) k i).im *
          ∑ j : Axis, Regularity.directionalPair (u r) (wim k i) j)
        (Icc 0 T) r := by
    have hd1 := hasDerivWithinAt_solenoidal_pair hT hu hw (hwim_s k i)
      (Fourier.divergenceX_leray (smooth_modeTestIm k i)) hr
    have hd2 := hd1.pow 2
    rw [hpair_im r hr k i] at hd2
    convert hd2 using 1
    push_cast
    ring
  have hd_sum := (HasDerivWithinAt.fun_sum (u := Fourier.frequencyCube n) fun k _ =>
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (hd_re k i).add (hd_im k i)).const_mul ((Fourier.frequencySquare k)⁻¹)).const_mul (1 / 2 : ℝ)
  have hfn_congr : ∀ τ ∈ Icc 0 T,
      ((1 / 2 : ℝ) * negativeCubeSq n (u τ)) =
      ((1 / 2 : ℝ) * ∑ k ∈ Fourier.frequencyCube n,
        (Fourier.frequencySquare k)⁻¹ *
          ∑ i : Axis, (Regularity.pair (u τ) (wre k i) ^ 2 +
            Regularity.pair (u τ) (wim k i) ^ 2)) := by
    intro τ hτ
    unfold negativeCubeSq
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmode_eq τ hτ k]
  have hd_congr := hd_sum.congr hfn_congr (hfn_congr r hr)
  convert hd_congr using 1
  symm
  have hur_int : Integrable (u r) dx := (h1.1 r hr).integrable le_rfl
  have hur2 : MemLp (u r) (ENNReal.ofReal (2 * 1)) dx := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 r hr
  have hflux_int (j : Axis) : Integrable (Regularity.flux (u r) j) dx := by
    simpa only [ENNReal.ofReal_one] using
      (Regularity.flux_mem zero_lt_one hur2 j).integrable (by norm_num)
  let Gn : Slice := invLapCube n (u r)
  have hGn_smooth : Fourier.SmoothSlice Gn := smooth_invLapCube n (u r)
  have hGn_mean : (∫ x, Gn x ∂dx) = 0 :=
    (invLap_finite n).integral_vector_zero (invLapSymbol_zero n) (u r)
  have hGn_div : Fourier.divergenceX Gn = 0 := by
    refine Regularity.solenoidal_multiplier (invLap_finite n) hur_int fun b hb => ?_
    unfold Regularity.pair
    simp_rw [Regularity.inner_coords]
    exact solenoidal_slice_Icc hT hu hw hr hb
  have hGn_leray : Fourier.leray Gn = Gn := Fourier.leray_eq_self hGn_mean hGn_div
  have hW_eq : Gn =
      ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ •
        ∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re • wre k i +
          (Fourier.sliceCoeff (u r) k i).im • wim k i) := by
    conv_lhs =>
      rw [← hGn_leray]
      dsimp only [Gn]
      rw [invLapCube_basis_expansion n (u r)]
    have hinner_smooth (k : Axis → ℤ) (i : Axis) :
        Fourier.SmoothSlice ((Fourier.sliceCoeff (u r) k i).re • modeTestRe k i +
          (Fourier.sliceCoeff (u r) k i).im • modeTestIm k i) :=
      ((smooth_modeTestRe k i).smul _).add ((smooth_modeTestIm k i).smul _)
    have hsum_smooth (k : Axis → ℤ) :
        Fourier.SmoothSlice (∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re • modeTestRe k i +
          (Fourier.sliceCoeff (u r) k i).im • modeTestIm k i)) :=
      Fourier.smoothSlice_sum Finset.univ fun i _ => hinner_smooth k i
    rw [Fourier.leray_sum (Fourier.frequencyCube n)
      (fun k _ => (hsum_smooth k).smul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fourier.leray_smul (hsum_smooth k),
      Fourier.leray_sum Finset.univ (fun i _ => hinner_smooth k i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fourier.leray_add ((smooth_modeTestRe k i).smul _) ((smooth_modeTestIm k i).smul _),
      Fourier.leray_smul (smooth_modeTestRe k i),
      Fourier.leray_smul (smooth_modeTestIm k i)]
  have hlin : (1 / 2 : ℝ) * (∑ k ∈ Fourier.frequencyCube n,
      (Fourier.frequencySquare k)⁻¹ *
        ∑ i : Axis, (2 * (Fourier.sliceCoeff (u r) k i).re *
            (∑ j : Axis, Regularity.directionalPair (u r) (wre k i) j) +
          2 * (Fourier.sliceCoeff (u r) k i).im *
            (∑ j : Axis, Regularity.directionalPair (u r) (wim k i) j))) =
      ∑ j : Axis, Regularity.directionalPair (u r) Gn j := by
    have hinner_w (k : Axis → ℤ) (i : Axis) :
        Fourier.SmoothSlice ((Fourier.sliceCoeff (u r) k i).re • wre k i +
          (Fourier.sliceCoeff (u r) k i).im • wim k i) :=
      ((hwre_s k i).smul _).add ((hwim_s k i).smul _)
    have hsum_w (k : Axis → ℤ) :
        Fourier.SmoothSlice (∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re • wre k i +
          (Fourier.sliceCoeff (u r) k i).im • wim k i)) :=
      Fourier.smoothSlice_sum Finset.univ fun i _ => hinner_w k i
    have hj_eq (j : Axis) : Regularity.directionalPair (u r) Gn j =
        ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ *
          ∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re *
              Regularity.directionalPair (u r) (wre k i) j +
            (Fourier.sliceCoeff (u r) k i).im *
              Regularity.directionalPair (u r) (wim k i) j) := by
      rw [hW_eq, directionalPair_finsetSum_right (Fourier.frequencyCube n) hur_int (hflux_int j)
        (fun k _ => (hsum_w k).smul _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [directionalPair_smul_right (hsum_w k),
        directionalPair_finsetSum_right Finset.univ hur_int (hflux_int j)
          (fun i _ => hinner_w k i)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [directionalPair_add_right hur_int (hflux_int j) ((hwre_s k i).smul _)
          ((hwim_s k i).smul _),
        directionalPair_smul_right (hwre_s k i),
        directionalPair_smul_right (hwim_s k i)]
    simp_rw [hj_eq]
    rw [Finset.sum_comm (s := Finset.univ) (t := Fourier.frequencyCube n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hlin]
  unfold Regularity.directionalPair
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← pair_finsetSum_right Finset.univ hur_int
    (fun j _ => Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hGn_smooth j) j)]
  dsimp only [Gn]
  rw [laplacian_invLapCube_eq_neg_project n (sliceCoeff_zero_Icc_of_atRest hT hu hw h0 hr),
    ← neg_one_smul ℝ (Regularity.project n (u r)),
    pair_smul_right (u r) (Regularity.project n (u r)) (-1),
    neg_one_mul]
  unfold Regularity.pair
  rw [Regularity.mass_inner n hur_int, Regularity.project_L2,
    Real.sq_sqrt (Regularity.squareMass_nonneg n (u r))]

theorem truncated_negative_energy_identity {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) (n : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * negativeCubeSq n (u t) +
      (∫ r in s..t, (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2) =
    (1 / 2 : ℝ) * negativeCubeSq n (u s) +
      ∫ r in s..t, ∑ j : Axis, ∫ x,
        ⟪Regularity.flux (u r) j x,
          Fourier.partialSlice j (invLapCube n (u r)) x⟫ ∂dx := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have h1 := strongOn_one_Icc hw
  have h2 := strongOn_two_Icc hw
  let E : ℝ → ℝ := fun r => (1 / 2 : ℝ) * negativeCubeSq n (u r)
  let D₁ : ℝ → ℝ := fun r => (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2
  let D₂ : ℝ → ℝ := fun r => ∑ j : Axis, ∫ x,
    ⟪Regularity.flux (u r) j x,
      Fourier.partialSlice j (invLapCube n (u r)) x⟫ ∂dx
  have hmode_cont (k : Axis → ℤ) : ContinuousOn (fun r => Fourier.modeEnergy (u r) k) (Icc 0 T) := by
    refine (continuousOn_finsetSum Finset.univ fun i _ =>
      ((continuousOn_pair h1 (smooth_modeTestRe k i)).pow 2).add
        ((continuousOn_pair h1 (smooth_modeTestIm k i)).pow 2)).congr fun r hr => ?_
    have hr_int := (h1.1 r hr).integrable le_rfl
    unfold Fourier.modeEnergy
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Pi.add_apply, Pi.pow_apply]
    rw [pair_modeTestRe hr_int, pair_modeTestIm hr_int, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul (hmode_cont k))
  have hD₁_cont : ContinuousOn D₁ (Icc 0 T) := by
    refine (continuousOn_finsetSum (Fourier.frequencyCube n) fun k _ => hmode_cont k).congr
      fun r _ => ?_
    dsimp only [D₁]
    rw [Regularity.project_L2, Real.sq_sqrt (Regularity.squareMass_nonneg n (u r))]
    rfl
  have hD₂_cont : ContinuousOn D₂ (Icc 0 T) := by
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    refine (continuousOn_finsetSum (Fourier.frequencyCube n) fun k _ =>
      (continuousOn_const (c := (Fourier.frequencySquare k)⁻¹)).mul
      (continuousOn_finsetSum Finset.univ fun i _ =>
        ((continuousOn_pair h1 (smooth_modeTestRe k i)).mul
          (continuousOn_flux_pair h2
            (Fourier.smooth_partialSlice (smooth_modeTestRe k i) j) j)).add
        ((continuousOn_pair h1 (smooth_modeTestIm k i)).mul
          (continuousOn_flux_pair h2
            (Fourier.smooth_partialSlice (smooth_modeTestIm k i) j) j)))).congr fun r hr => ?_
    have hr_int := (h1.1 r hr).integrable le_rfl
    have hr2 : MemLp (u r) (ENNReal.ofReal (2 * 1)) dx := by
      simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 r hr
    have hflux_int : Integrable (Regularity.flux (u r) j) dx := by
      simpa only [ENNReal.ofReal_one] using
        (Regularity.flux_mem zero_lt_one hr2 j).integrable (by norm_num)
    change Regularity.pair (Regularity.flux (u r) j)
      (Fourier.partialSlice j (invLapCube n (u r))) = _
    have hinner_s (k : Axis → ℤ) (i : Axis) :
        Fourier.SmoothSlice ((Fourier.sliceCoeff (u r) k i).re • modeTestRe k i +
          (Fourier.sliceCoeff (u r) k i).im • modeTestIm k i) :=
      ((smooth_modeTestRe k i).smul _).add ((smooth_modeTestIm k i).smul _)
    have hsum_s (k : Axis → ℤ) :
        Fourier.SmoothSlice (∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re • modeTestRe k i +
          (Fourier.sliceCoeff (u r) k i).im • modeTestIm k i)) :=
      Fourier.smoothSlice_sum Finset.univ fun i _ => hinner_s k i
    rw [invLapCube_basis_expansion n (u r),
      partialSlice_finsetSum (Fourier.frequencyCube n) (fun k _ => (hsum_s k).smul _) j,
      pair_finsetSum_right (Fourier.frequencyCube n) hflux_int
        (fun k _ => Fourier.smooth_partialSlice ((hsum_s k).smul _) j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [Pi.mul_apply, Pi.add_apply]
    rw [Fourier.partialSlice_smul (hsum_s k) _ j,
      pair_smul_right (Regularity.flux (u r) j) _ _,
      partialSlice_finsetSum Finset.univ (fun i _ => hinner_s k i) j,
      pair_finsetSum_right Finset.univ hflux_int
        (fun i _ => Fourier.smooth_partialSlice (hinner_s k i) j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialSlice_add ((smooth_modeTestRe k i).smul _) ((smooth_modeTestIm k i).smul _) j,
      pair_add_right hflux_int
        (Fourier.smooth_partialSlice ((smooth_modeTestRe k i).smul _) j)
        (Fourier.smooth_partialSlice ((smooth_modeTestIm k i).smul _) j),
      Fourier.partialSlice_smul (smooth_modeTestRe k i) _ j,
      Fourier.partialSlice_smul (smooth_modeTestIm k i) _ j,
      pair_smul_right (Regularity.flux (u r) j) (Fourier.partialSlice j (modeTestRe k i)),
      pair_smul_right (Regularity.flux (u r) j) (Fourier.partialSlice j (modeTestIm k i)),
      pair_modeTestRe hr_int, pair_modeTestIm hr_int]
  have hsub : uIcc s t ⊆ Icc 0 T :=
    uIcc_subset_Icc ⟨hs0, hlt.le.trans htT⟩ ⟨hs0.trans hlt.le, htT⟩
  have hD₁_int : IntervalIntegrable D₁ volume s t := (hD₁_cont.mono hsub).intervalIntegrable
  have hD₂_int : IntervalIntegrable D₂ volume s t := (hD₂_cont.mono hsub).intervalIntegrable
  have hftc : (∫ r in s..t, (-D₁ r + D₂ r)) = E t - E s := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hE_cont.mono hsub) (fun r hr => ?_) (hD₁_int.neg.add hD₂_int)
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hr
    have hr_icc : r ∈ Icc 0 T := ⟨hs0.trans hr.1.le, hr.2.le.trans htT⟩
    have hnhds : Icc 0 T ∈ 𝓝 r :=
      Icc_mem_nhds (lt_of_le_of_lt hs0 hr.1) (lt_of_lt_of_le hr.2 htT)
    exact ((hasDerivWithinAt_negativeCubeEnergy hT hu hw h0 n hr_icc).hasDerivAt hnhds).hasDerivWithinAt
  change (∫ r in s..t, (-D₁) r + D₂ r) = E t - E s at hftc
  rw [intervalIntegral.integral_add hD₁_int.neg hD₂_int] at hftc
  dsimp only [Pi.neg_apply] at hftc
  rw [intervalIntegral.integral_neg] at hftc
  dsimp only [E, D₁, D₂] at hftc
  linarith

end CriticalNS

end Shard_IntervalEvolution
