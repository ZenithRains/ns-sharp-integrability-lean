module

public import CriticalNS.Uniqueness.RegularityCubes
public import CriticalNS.Uniqueness.RegularityTest
public import CriticalNS.Uniqueness.SobolevTorus
public import CriticalNS.Uniqueness.WeakTime
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
三维单位环面上负 Laplace 逆算子 𝒢 = (-Δ)⁻¹ 的空间 L² 理论、Ḣ⁻¹ 半范数、
∇𝒢 截断逼近的 H¹ 与 L⁶ 收敛界，以及有限立方体投影在紧时间像集上的一致 L² 收敛。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set UnitAddTorus
open scoped Real ENNReal Topology RealInnerProductSpace ComplexConjugate

/-! ### 1. 有限立方体上的逆 Laplace 乘子与 Ḣ⁻¹ 半范数 -/

def poissonCubeSymbol (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ Fourier.frequencyCube n then Fourier.poissonSymbol k else 0

theorem poissonCube_finite (n : ℕ) : Fourier.FiniteSymbol (poissonCubeSymbol n) := by
  refine ⟨(Fourier.frequencyCube n).finite_toSet.subset ?_, ?_⟩
  · intro k hk
    by_contra h
    exact hk (ite_eq_right h)
  · intro k
    simp only [poissonCubeSymbol, Fourier.mem_frequencyCube, norm_neg, Fourier.poissonSymbol_conj]
    split_ifs <;> simp

theorem poissonCubeSymbol_zero (n : ℕ) : poissonCubeSymbol n 0 = 0 := by
  simp [poissonCubeSymbol, Fourier.poissonSymbol_zero]

def solvePoissonCube (n : ℕ) (v : Slice) : Slice :=
  Fourier.vectorMultiplier (poissonCubeSymbol n) v

/-- 𝒢 = (-Δ)⁻¹ 在频率立方体上的截断符号 +(4π²|k|²)⁻¹，零频处由 0⁻¹ = 0 自动置零。 -/
def invLapSymbol (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ Fourier.frequencyCube n then ((Fourier.frequencySquare k : ℂ))⁻¹ else 0

theorem invLap_finite (n : ℕ) : Fourier.FiniteSymbol (invLapSymbol n) := by
  refine ⟨(Fourier.frequencyCube n).finite_toSet.subset ?_, ?_⟩
  · intro k hk
    by_contra h
    exact hk (ite_eq_right h)
  · intro k
    simp only [invLapSymbol, Fourier.mem_frequencyCube, norm_neg, Fourier.frequencySquare_neg]
    split_ifs <;> simp

theorem invLapSymbol_zero (n : ℕ) : invLapSymbol n 0 = 0 := by
  simp [invLapSymbol, Fourier.frequencySquare_zero]

def invLapCube (n : ℕ) (v : Slice) : Slice :=
  Fourier.vectorMultiplier (invLapSymbol n) v

theorem smooth_invLapCube (n : ℕ) (v : Slice) : Fourier.SmoothSlice (invLapCube n v) :=
  (invLap_finite n).smooth_vector v

theorem invLapSymbol_eq_neg_poissonCubeSymbol (n : ℕ) (k : Axis → ℤ) :
    invLapSymbol n k = -poissonCubeSymbol n k := by
  simp only [invLapSymbol, poissonCubeSymbol, Fourier.poissonSymbol, inv_neg]
  split_ifs <;> simp

theorem invLapCube_eq_neg_solvePoissonCube (n : ℕ) (v : Slice) :
    invLapCube n v = -solvePoissonCube n v := by
  ext x i
  change Fourier.scalarMultiplier (invLapSymbol n) (fun y => v y i) x =
    -Fourier.scalarMultiplier (poissonCubeSymbol n) (fun y => v y i) x
  simp only [Fourier.scalarMultiplier, Fourier.realSynthesis, Fourier.synthesis,
    invLapSymbol_eq_neg_poissonCubeSymbol, neg_mul, tsum_neg, Complex.neg_re]

def negativeCubeSq (n : ℕ) (v : Slice) : ℝ :=
  ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy v k

def negativeNormSq (v : Slice) : ℝ :=
  ∑' k : Axis → ℤ, (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy v k

theorem frequencySquare_inv_nonneg (k : Axis → ℤ) : 0 ≤ (Fourier.frequencySquare k)⁻¹ :=
  inv_nonneg.mpr (Fourier.frequencySquare_nonneg k)

theorem frequencySquare_inv_le (k : Axis → ℤ) :
    (Fourier.frequencySquare k)⁻¹ ≤ ((2 * π) ^ 2)⁻¹ := by
  by_cases hk : k = 0
  · rw [hk, Fourier.frequencySquare_zero, inv_zero]
    positivity
  · exact (inv_le_inv₀ (Fourier.frequencySquare_pos hk) (by positivity)).mpr
      (Fourier.frequencySquare_gap hk)

theorem tendsto_frequencyCube_atTop :
    Tendsto Fourier.frequencyCube atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  obtain ⟨N, hN⟩ := Fourier.frequencyCube_exhausts s
  exact ⟨N, fun n hn => hN.trans (Fourier.frequencyCube_mono hn)⟩

theorem tendsto_sum_frequencyCube {f : (Axis → ℤ) → ℝ} (hf : Summable f) :
    Tendsto (fun n => ∑ k ∈ Fourier.frequencyCube n, f k) atTop (𝓝 (∑' k, f k)) :=
  hf.hasSum.comp tendsto_frequencyCube_atTop

theorem summable_negativeMode {v : Slice} (hv : MemLp v 2 dx) :
    Summable (fun k => (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy v k) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (frequencySquare_inv_nonneg k) (Fourier.modeEnergy_nonneg v k))
    (fun k => mul_le_mul_of_nonneg_right (frequencySquare_inv_le k) (Fourier.modeEnergy_nonneg v k))
    ((Regularity.hasSum_L2 hv).summable.mul_left (((2 * π) ^ 2)⁻¹))

theorem negativeCubeSq_nonneg (n : ℕ) (v : Slice) : 0 ≤ negativeCubeSq n v :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (frequencySquare_inv_nonneg k) (Fourier.modeEnergy_nonneg v k)

theorem negativeNormSq_nonneg (v : Slice) : 0 ≤ negativeNormSq v :=
  tsum_nonneg fun k =>
    mul_nonneg (frequencySquare_inv_nonneg k) (Fourier.modeEnergy_nonneg v k)

theorem negativeNormSq_le {v : Slice} (hv : MemLp v 2 dx) :
    negativeNormSq v ≤ ((2 * π) ^ 2)⁻¹ * (eLpNorm v 2 dx).toReal ^ 2 := by
  unfold negativeNormSq
  have hsum := Regularity.hasSum_L2 hv
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  exact (summable_negativeMode hv).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (frequencySquare_inv_le k) (Fourier.modeEnergy_nonneg v k))
    (hsum.summable.mul_left _)

theorem modeEnergy_of_atRest {v : Slice} (h : AtRest v) (k : Axis → ℤ) :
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

/-! ### 2. 截断 Fourier 乘子的 L² 极限与 ∇𝒢 的 H¹ / L⁶ 估计 -/

def truncSymbol (M : (Axis → ℤ) → ℂ) (n : ℕ) (k : Axis → ℤ) : ℂ :=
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

private theorem tsum_tail_eq {a : (Axis → ℤ) → ℝ} (ha : Summable a)
    (ha_nn : ∀ k, 0 ≤ a k) (n : ℕ) :
    (∑' k, if k ∈ Fourier.frequencyCube n then 0 else a k) =
      (∑' k, a k) - ∑ k ∈ Fourier.frequencyCube n, a k := by
  let f₁ : (Axis → ℤ) → ℝ := fun k => if k ∈ Fourier.frequencyCube n then a k else 0
  let f₂ : (Axis → ℤ) → ℝ := fun k => if k ∈ Fourier.frequencyCube n then 0 else a k
  have hf₁ : Summable f₁ := Summable.of_nonneg_of_le
    (fun k => by dsimp only [f₁]; split_ifs <;> [exact ha_nn k; exact le_rfl])
    (fun k => by dsimp only [f₁]; split_ifs <;> [exact le_rfl; exact ha_nn k]) ha
  have hf₂ : Summable f₂ := Summable.of_nonneg_of_le
    (fun k => by dsimp only [f₂]; split_ifs <;> [exact le_rfl; exact ha_nn k])
    (fun k => by dsimp only [f₂]; split_ifs <;> [exact ha_nn k; exact le_rfl]) ha
  have hsum₁ : (∑' k, f₁ k) = ∑ k ∈ Fourier.frequencyCube n, a k := by
    rw [tsum_eq_sum (s := Fourier.frequencyCube n) (fun k hk => ite_eq_right hk)]
    exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
  have hadd : (∑' k, a k) = (∑' k, f₁ k) + ∑' k, f₂ k := by
    rw [← hf₁.tsum_add hf₂]
    refine tsum_congr fun k => ?_
    dsimp only [f₁, f₂]
    split_ifs <;> ring
  dsimp only [f₂] at hadd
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
    have htail_sum : Summable (fun k => if k ∈ Fourier.frequencyCube N then 0 else a k) :=
      Summable.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact le_rfl; exact ha_nn k])
        (fun k => by split_ifs <;> [exact ha_nn k; exact le_rfl]) ha
    refine hdiff_sum.tsum_le_tsum (fun k => ?_) htail_sum
    by_cases hk : k ∈ Fourier.frequencyCube N
    · have hkn : k ∈ Fourier.frequencyCube n := Fourier.frequencyCube_mono hn hk
      simp [truncSymbol, hk, hkn]
    · simp only [ite_eq_right hk]
      exact mul_le_mul_of_nonneg_right (norm_truncSymbol_sub_sq_le M n N k)
        (Fourier.modeEnergy_nonneg v k)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

open scoped Classical in
def truncMultiplierLimit (M : (Axis → ℤ) → ℂ)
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

def gradInvLapSymbol (j : Axis) (k : Axis → ℤ) : ℂ :=
  2 * (π : ℂ) * Complex.I * k j * ((Fourier.frequencySquare k : ℂ))⁻¹

def hessInvLapSymbol (l j : Axis) (k : Axis → ℤ) : ℂ :=
  (2 * (π : ℂ) * Complex.I * k l) * (2 * (π : ℂ) * Complex.I * k j) *
    ((Fourier.frequencySquare k : ℂ))⁻¹

theorem gradInvLapSymbol_conj (j : Axis) (k : Axis → ℤ) :
    gradInvLapSymbol j (-k) = conj (gradInvLapSymbol j k) := by
  simp [gradInvLapSymbol, Fourier.frequencySquare_neg, map_ofNat]

theorem hessInvLapSymbol_conj (l j : Axis) (k : Axis → ℤ) :
    hessInvLapSymbol l j (-k) = conj (hessInvLapSymbol l j k) := by
  simp [hessInvLapSymbol, Fourier.frequencySquare_neg, map_ofNat]

theorem axis_sq_le_frequencySquare (j : Axis) (k : Axis → ℤ) :
    (2 * π * (k j : ℝ)) ^ 2 ≤ Fourier.frequencySquare k :=
  Finset.single_le_sum (fun i _ => sq_nonneg (2 * π * (k i : ℝ))) (Finset.mem_univ j)

theorem norm_two_pi_I_mul_axis (j : Axis) (k : Axis → ℤ) :
    ‖2 * (π : ℂ) * Complex.I * k j‖ = 2 * π * |(k j : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_intCast, ← Int.cast_abs]

theorem sum_norm_gradInvLapSymbol_sq (k : Axis → ℤ) :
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

theorem norm_gradInvLapSymbol_sq_le (j : Axis) (k : Axis → ℤ) :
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

theorem sum_norm_hessInvLapSymbol_sq_le (k : Axis → ℤ) :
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

/-- ∇ⱼ 𝒢 v 的空间 L² 强极限代表元（非 L² 输入时取零）。 -/
def invLapGrad (j : Axis) (v : Slice) : Slice :=
  truncMultiplierLimit (gradInvLapSymbol j) (gradInvLapSymbol_conj j)
    (norm_gradInvLapSymbol_le_one j) v

/-- ∂ₗ ∂ⱼ 𝒢 v 的空间 L² 强极限代表元（非 L² 输入时取零）。 -/
def invLapHess (l j : Axis) (v : Slice) : Slice :=
  truncMultiplierLimit (hessInvLapSymbol l j) (hessInvLapSymbol_conj l j)
    (norm_hessInvLapSymbol_le_one l j) v

theorem memLp_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (invLapGrad j v) 2 dx :=
  (truncMultiplierLimit_spec (gradInvLapSymbol_conj j)
    (norm_gradInvLapSymbol_le_one j) hv).1

theorem strongLimit_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    StrongLimit dx 2 (fun n => Fourier.partialSlice j (invLapCube n v)) (invLapGrad j v) := by
  unfold invLapGrad
  simpa only [partialSlice_invLapCube_eq] using
    (truncMultiplierLimit_spec (gradInvLapSymbol_conj j)
      (norm_gradInvLapSymbol_le_one j) hv).2.1

theorem memLp_invLapHess (l j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    MemLp (invLapHess l j v) 2 dx :=
  (truncMultiplierLimit_spec (hessInvLapSymbol_conj l j)
    (norm_hessInvLapSymbol_le_one l j) hv).1

theorem strongLimit_invLapHess (l j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    StrongLimit dx 2
      (fun n => Fourier.partialSlice l (Fourier.partialSlice j (invLapCube n v)))
      (invLapHess l j v) := by
  unfold invLapHess
  simpa only [partialSlice_partialSlice_invLapCube_eq] using
    (truncMultiplierLimit_spec (hessInvLapSymbol_conj l j)
      (norm_hessInvLapSymbol_le_one l j) hv).2.1

theorem weakPartial_of_smoothSlice {w : Slice} (hw : Fourier.SmoothSlice w) (l : Axis) :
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

/-! ### 3. 有限立方体投影的尾项恒等式、∇𝒢 的 L⁶ 逼近与紧集一致收敛 -/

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

theorem project_sub_self_tail (n : ℕ) {v : Slice} (hv : MemLp v 2 dx) :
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
  have htail_sum : Summable (fun k =>
      if k ∈ Fourier.frequencyCube n then 0 else Fourier.modeEnergy v k) :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact le_rfl; exact Fourier.modeEnergy_nonneg v k])
      (fun k => by split_ifs <;> [exact Fourier.modeEnergy_nonneg v k; exact le_rfl])
      (Regularity.hasSum_L2 hv).summable
  have hbound_grad : (eLpNorm (g_n - invLapGrad j v) 2 dx).toReal ≤
      (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
    have hsq : (eLpNorm (g_n - invLapGrad j v) 2 dx).toReal ^ 2 ≤
        (eLpNorm (Regularity.project n v - v) 2 dx).toReal ^ 2 := by
      have hid := (truncMultiplierLimit_spec (gradInvLapSymbol_conj j)
        (norm_gradInvLapSymbol_le_one j) hv).2.2.2 n
      rw [← partialSlice_invLapCube_eq] at hid
      dsimp only [g_n, invLapGrad]
      rw [hid, project_sub_self_tail n hv]
      have hs1 : Summable (fun k => if k ∈ Fourier.frequencyCube n then 0 else
          ‖gradInvLapSymbol j k‖ ^ 2 * Fourier.modeEnergy v k) :=
        Summable.of_nonneg_of_le
          (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k)])
          (fun k => by
            split_ifs
            · exact le_rfl
            · exact (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (norm_gradInvLapSymbol_le_one j k) 2)
                (Fourier.modeEnergy_nonneg v k)).trans_eq (by ring))
          htail_sum
      refine hs1.tsum_le_tsum (fun k => ?_) htail_sum
      split_ifs
      · exact le_rfl
      · exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_gradInvLapSymbol_le_one j k) 2)
          (Fourier.modeEnergy_nonneg v k)).trans_eq (by ring)
    exact le_of_pow_le_pow_left₀ (by decide) ENNReal.toReal_nonneg hsq
  have hbound_hess (l : Axis) : (eLpNorm (h_n l - invLapHess l j v) 2 dx).toReal ≤
      (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
    have hsq : (eLpNorm (h_n l - invLapHess l j v) 2 dx).toReal ^ 2 ≤
        (eLpNorm (Regularity.project n v - v) 2 dx).toReal ^ 2 := by
      have hid := (truncMultiplierLimit_spec (hessInvLapSymbol_conj l j)
        (norm_hessInvLapSymbol_le_one l j) hv).2.2.2 n
      rw [← partialSlice_partialSlice_invLapCube_eq] at hid
      dsimp only [h_n, g_n, invLapHess]
      rw [hid, project_sub_self_tail n hv]
      have hs1 : Summable (fun k => if k ∈ Fourier.frequencyCube n then 0 else
          ‖hessInvLapSymbol l j k‖ ^ 2 * Fourier.modeEnergy v k) :=
        Summable.of_nonneg_of_le
          (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (Fourier.modeEnergy_nonneg v k)])
          (fun k => by
            split_ifs
            · exact le_rfl
            · exact (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (norm_hessInvLapSymbol_le_one l j k) 2)
                (Fourier.modeEnergy_nonneg v k)).trans_eq (by ring))
          htail_sum
      refine hs1.tsum_le_tsum (fun k => ?_) htail_sum
      split_ifs
      · exact le_rfl
      · exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_hessInvLapSymbol_le_one l j k) 2)
          (Fourier.modeEnergy_nonneg v k)).trans_eq (by ring)
    exact le_of_pow_le_pow_left₀ (by decide) ENNReal.toReal_nonneg hsq
  refine hsob_real.trans ?_
  have hsum_le : (∑ l : Axis, (eLpNorm (h_n l - invLapHess l j v) 2 dx).toReal) ≤
      3 * (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
    refine (Finset.sum_le_sum fun l _ => hbound_hess l).trans_eq ?_
    simp [Axis]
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

theorem tendsto_project_L2 {v : Slice} (hv : MemLp v 2 dx) :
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

theorem tendsto_invLapGrad_L6 (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
    Tendsto (fun n =>
        (eLpNorm (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v) 6 dx).toReal)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => invLapGrad_L6_sub_le n j hv) ?_
  simpa only [mul_zero] using (tendsto_project_L2 hv).const_mul 7

theorem strongLimit_six_invLapGrad (j : Axis) {v : Slice} (hv : MemLp v 2 dx) :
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
    have hm1 := hpt.sub hut
    have hm2 := hps.sub hpt
    have hm3 := hus.sub hut
    have h2 : eLpNorm (Regularity.project n (u s) - u s) 2 dx ≤
        eLpNorm ((Regularity.project n (u t.1) - u t.1) +
          (Regularity.project n (u s) - Regularity.project n (u t.1))) 2 dx +
          eLpNorm (u s - u t.1) 2 dx := by
      rw [h1]
      exact eLpNorm_sub_le (by norm_num)
    have h3 : eLpNorm ((Regularity.project n (u t.1) - u t.1) +
          (Regularity.project n (u s) - Regularity.project n (u t.1))) 2 dx ≤
        eLpNorm (Regularity.project n (u t.1) - u t.1) 2 dx +
          eLpNorm (Regularity.project n (u s) - Regularity.project n (u t.1)) 2 dx :=
      eLpNorm_add_le (by norm_num)
    have hne12 : eLpNorm (Regularity.project n (u t.1) - u t.1) 2 dx +
        eLpNorm (Regularity.project n (u s) - Regularity.project n (u t.1)) 2 dx ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hm1.eLpNorm_ne_top, hm2.eLpNorm_ne_top⟩
    have hne : (eLpNorm (Regularity.project n (u t.1) - u t.1) 2 dx +
        eLpNorm (Regularity.project n (u s) - Regularity.project n (u t.1)) 2 dx) +
        eLpNorm (u s - u t.1) 2 dx ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hne12, hm3.eLpNorm_ne_top⟩
    refine (ENNReal.toReal_mono hne (h2.trans (add_le_add_left h3 _))).trans_eq ?_
    rw [ENNReal.toReal_add hne12 hm3.eLpNorm_ne_top,
      ENNReal.toReal_add hm1.eLpNorm_ne_top hm2.eLpNorm_ne_top]
  have hp_diff := project_sub_le n hus hut
  have hs_diff := hU_bound t s ⟨hsU, hs⟩
  have ht_small := hn t htF
  simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg ENNReal.toReal_nonneg]
  linarith

end CriticalNS
