module

public import Hexagon.DampedCorrection
import Mathlib.Tactic.Positivity

/-!
# 从联合选取到时间修正

实际离散输入 Y 和分布输入 Z 来自同一组选项。时间窗可随频带改变，
涉及常数的量只有变差因子、截断误差的两个系数。无截断时两个系数同为零。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {o q : ℤ} {L ℓ B A U ρ p c a b M N : ℝ} {v : Velocity}
  {s : ℤ → ℝ} {F G : ℝ → Residual} {n : ℕ}
  {Z : ↥(Finset.Ico o q) → ℝ → Residual} {hc : c < 1/4}

def appliedPotential (hL : 0 < L) (v : Velocity) (a b : ℝ) (s : ℤ → ℝ)
    (Y : Bands L ℓ → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) : Velocity :=
  correctedPotential (wavelength_pos hL w) hL (radii L ℓ B w) v a b s (timeWeights (T w) s)
    (Y w) hZ

def appliedSlope (hL : 0 < L) (B : ℝ) (v : Velocity) (a b : ℝ) (s : ℤ → ℝ)
    (Y : Bands L ℓ → ℤ → ℝ → Slice) (Z : ↥(Finset.Ico o q) → ℝ → Residual)
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) : Velocity :=
  correctedSlope (wavelength_pos hL w) hL (√B)⁻¹ (radii L ℓ B w) v a b s (timeWeights (T w) s)
    (Y w) Z

def appliedError (hL : 0 < L) (v : Velocity) (a b : ℝ) (s : ℤ → ℝ)
    (Y : Bands L ℓ → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) : Velocity :=
  potentialError (wavelength_pos hL w) hL (√B)⁻¹ (radii L ℓ B w) v a b s (timeWeights (T w) s)
    (Y w) hZ

def AppliedBand (hL : 0 < L) (A p : ℝ) (hc : c < 1/4) (v : Velocity) (a b : ℝ)
    (F G : ℝ → Residual) (s : ℤ → ℝ) (Y : Bands L ℓ → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) : Prop :=
  JointBound o q L ℓ B A p hc v a b s w (Y w) ∧
  BandEvolution L (√B)⁻¹ (radii L ℓ B w) a b v
    (appliedPotential hL v a b s Y hZ T w) (appliedSlope hL B v a b s Y Z T w)
    (appliedError hL v a b s Y hZ T w) (velocitySource hL F G ℓ w)

def AppliedCorrection (hL : 0 < L) (n : ℕ) (A p : ℝ) (hc : c < 1/4)
    (v : Velocity) (a b : ℝ) (F G : ℝ → Residual) (s : ℤ → ℝ)
    (Y : Bands L (wavelength L n) → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L (wavelength L n) → Option ℝ) (T₀ : Option ℝ) (M N ρ : ℝ) : Prop :=
  let D := selectionP (Finset.Ico o q).card B L (wavelength L n)
  let P := potentialTop D A p hc T₀ U
  let Q := potentialOne B Scale.γ₂ A hc U
  let K := errorConstant U M N (longConstant B D A p hc T₀ ρ)
  TimeCorrection hL n B ρ P Q K a b v F G
    (appliedPotential hL v a b s Y hZ T) (appliedSlope hL B v a b s Y Z T)
    (appliedError hL v a b s Y hZ T)

theorem errorConstant_nonneg {D : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M) (hD : 0 ≤ D) (N : ℝ) :
    0 ≤ errorConstant U M N D :=
  add_nonneg (add_nonneg (hM.trans (le_max_left _ _)) hD)
    (mul_nonneg (shortConstant_nonneg hU) (by positivity))

theorem variation_transfer {T T₀ : Option ℝ} (he : variationFactor T = variationFactor T₀)
    (B D A p : ℝ) (hc : c < 1/4) (U ρ : ℝ) :
    potentialTop D A p hc T U = potentialTop D A p hc T₀ U ∧
    longConstant B D A p hc T ρ = longConstant B D A p hc T₀ ρ := by
  simp only [potentialTop,longConstant,selectedCommutatorConstant,selectedDampingConstant,
    stepTopConstant,he,and_self]

variable {Y : Bands L (wavelength L n) → ℤ → ℝ → Slice}
  {T : Bands L (wavelength L n) → Option ℝ} {T₀ : Option ℝ}

theorem correction_of_cutoff
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L)
    (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hρ : 0 < ρ) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hU : 0 ≤ U) (hz : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, AppliedBand hL A p hc v a b F G s Y hZ T w)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hT : ∀ w, ∀ r ∈ T w, 0 < r)
    (h₀ : ∀ w, variationFactor (T w) = variationFactor T₀)
    (hcut : ∀ (w : Bands L (wavelength L n)) t, t ∈ Icc a b →
      sliceNorm L (wavelength L w) 1 1 (cutoffError L (radii L (wavelength L n) B w) v
        a b (Finset.Ico o q) s (timeWeights (T w) s) (Y w) t) ≤
        ENNReal.ofReal (capRate B (wavelength L w) M N)) :
    AppliedCorrection hL n A p hc v a b F G s Y hZ T T₀ M N ρ := by
  let D := selectionP (Finset.Ico o q).card B L (wavelength L n)
  have hb := zero_lt_one.trans_le hB
  have hP := potentialTop_nonneg D hA hp hc T₀ hU
  have hQ := potentialOne_nonneg hb Scale.γ₂ hA hc₀ hc hU
  have hK := errorConstant_nonneg hU hM (longConstant_nonneg hB hA hp hc₀ hc hρ D T₀) N
  refine TimeCorrection.of_prices hv hL hB hℓ hρ hP hQ hK hz hΔ hF hG
    (fun w => (hY w).2) (fun t ht => ⟨?_,fun w => (hY w).2.error t ht,?_⟩)
  · intro w
    have he := ((hY w).1.uniform hv hB hL hℓ (by norm_num [Scale.γ₂]) hA hp hc₀ ho
      hs hm hsp (hT w) ht hU hZ).1
    rw [(variation_transfer (h₀ w) B _ A p hc U ρ).1] at he
    exact he
  intro w
  have he := (hY w).1.error_public hv hB hL hℓ hA hp hc₀ hρ ho hs hm hsp (hT w) ht hU hZ
    (fun r hr => hΔ r ⟨hr.1,hr.2.trans ht.2⟩) hM hN (hcut w t ht)
  dsimp only at he
  rw [(variation_transfer (h₀ w) B _ A p hc U ρ).2] at he
  exact he

/-- 全过去的修正。这里无需侧长下界，也无需截断参数。 -/
theorem correction_uncut
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L)
    (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hρ : 0 < ρ) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hU : 0 ≤ U) (hz : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, AppliedBand hL A p hc v a b F G s Y hZ (fun _ => none) w) :
    AppliedCorrection hL n A p hc v a b F G s Y hZ (fun _ => none) none 0 0 ρ :=
  correction_of_cutoff hv hB hL hℓ hA hp hc₀ hρ ho hs hm hsp hU hz hΔ hF hG hZ hY
    le_rfl le_rfl (by simp) (fun _ => rfl) (fun _ _ _ => cutoff_free_bound _ _ _ _ _ _ _ _ _ _ _)

def correctionCap (L ℓ B C cE δ : ℝ) (w : Bands L ℓ) : Option ℝ :=
  some (timeCap B L (wavelength L w) C (timeFraction cE δ))

/-- 逐带截时的修正。T₀ = some 1 只标记变差因子为二。
实际时间权重全部使用 correctionCap 给出的两个时间尺度的较小值。 -/
theorem correction_capped {C cE δ : ℝ}
    (hv : TransportOn v a b) (hB : 1 < B) (hL : 1 ≤ L)
    (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hρ : 0 < ρ) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hU : 0 ≤ U) (hz : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hC : 0 < C) (hsize : 1 ≤ C * Real.log B) (h20 : 20 ≤ c*C)
    (hcE : 0 < cE) (hδ : 0 < δ) (he : L * δ = B ^ (1-Scale.γ₁))
    (hY : ∀ w, AppliedBand (zero_lt_one.trans_le hL) A p hc v a b F G s Y hZ
      (correctionCap L (wavelength L n) B C cE δ) w) :
    let D := selectionP (Finset.Ico o q).card B L (wavelength L n)
    let M := prefixOneConstant B Scale.γ₂ A (cutoffVariation/2) hc 3
    let N := cutoffHigh B D A p hc C cE
    AppliedCorrection (zero_lt_one.trans_le hL) n A p hc v a b F G s Y hZ
      (correctionCap L (wavelength L n) B C cE δ) (some 1) M N ρ := by
  have h₀ := zero_lt_one.trans_le hL
  refine correction_of_cutoff hv hB.le h₀ hℓ hA hp hc₀ hρ ho hs hm hsp hU hz hΔ hF hG hZ hY
    (prefixOneConstant_nonneg (zero_lt_one.trans hB) hA (div_nonneg cutoffVariation_nonneg zero_le_two)
      hc₀ hc _ _) (cutoffHigh_nonneg hB _ hA hp hc hC cE) ?_ (fun _ => rfl) ?_
  · intro w r hr
    rw [← Option.mem_some_iff.mp hr]
    exact timeCap_pos hB h₀ (wavelength_pos h₀ w) hC (timeFraction_pos hcE hδ)
  intro w t ht
  exact ((hY w).1.cutoff_margin hv hB hL hℓ hA hp hc₀ ho hs hm hsp ht
    hC hsize h20 hcE hδ he).2.2.2

end Hexagon.Damped
