module

public import Hexagon.DampedGridAverage
public import Hexagon.DampedPublic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
第 3 节时间修正的一般有限选项版。只在各个保留带要求离散均值为零。
选项类型可以随格变化；一次选取对所有逐带时间窗通用。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Filter Set
open scoped Real ENNReal RealInnerProductSpace

variable {o q : ℤ} {L ℓ B A U K a b c p ρ : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {F : ℝ → Residual} {X : ↥(Finset.Ico o q) → Type} [∀ j, Fintype (X j)]
  {P : ∀ j, X j → ℝ} {G : ∀ j, X j → Residual} {V : ∀ j, X j → ℝ → Residual}

/-- 在有限分布的严格正概率支撑上选择，无需给零概率选项任何界。 -/
theorem lemma_3_3_positive (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, 0 < P j l → forceNorm (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j l, 0 < P j l → stressNorm L (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (h0 : ∀ j, ∀ w : Bands L ℓ, (∑ l, P j l • residualBand
      (wavelength_pos hL w) hL (G j l)) = 0) :
    ∃ k : ∀ j, X j, (∀ j, 0 < P j (k j)) ∧ ∀ w : Bands L ℓ,
      JointBound o q L ℓ B A p hc' v a b s w (selectedInput (dyadicInput hL ℓ B s G) k w) := by
  let R (j) (l : X j) := 0 < P j l
  let Z (j) := { l : X j // R j l }
  have split {E : Type} [AddCommMonoid E] (j) (f : X j → E)
      (h : ∀ l, P j l = 0 → f l = 0) : ∑ l : Z j, f l = ∑ l, f l := by
    rw [← Fintype.sum_subtype_add_sum_subtype (R j) f]
    have hz : (∑ l : {l : X j // ¬R j l}, f l) = 0 :=
      Finset.sum_eq_zero fun l _ => h l ((hP j l).eq_of_not_lt l.property).symm
    rw [hz, add_zero]
  obtain ⟨k,hk⟩ := lemma_3_3 (X := Z) (P := fun j l => P j l) (G := fun j l => G j l)
    hv hB hL hℓ hA hp hc hc' hs hm (fun j l => hP j l)
    (fun j => (split j (P j) (fun _ h => h)).trans (hP' j))
    (fun j l => hf j l l.property) (fun j l => hM j l l.property)
    (fun j w => (split j (fun l => P j l • residualBand (wavelength_pos hL w) hL (G j l))
      (fun _ h => by rw [h,zero_smul])).trans (h0 j w))
  exact ⟨fun j => k j, fun j => (k j).property, hk⟩

/-- 原始均值与实值窗口积分只需在有限测试空间上相等。 -/
theorem centered_action {S : Finset Freq} {M Q : Residual} {W : ℝ → Residual} {u : ℝ}
    (hmean : ∀ φ ∈ bandTests S, M φ = -(∫ t in cell (Scale.τ B) u, F t φ))
    (himp : ∀ φ ∈ bandTests S, (∫ t in Ioc (lowerEdge B u) (upperEdge B u), W t φ) = Q φ)
    (φ) (hφ : φ ∈ bandTests S) :
    (∫ t in cell (Scale.τ B) u, F t φ) +
      (∫ t in Ioc (lowerEdge B u) (upperEdge B u), W t φ) = (Q-M) φ := by
  rw [LinearMap.sub_apply, hmean φ hφ, himp φ hφ, sub_neg_eq_add, add_comm]

/-- 公开命题 3.4。F 表示待抵消的投影源，V 是每格的各个投影冲量密度。
G 是中心化总冲量，采用原始均值。h0 只要求用有限分布在逐带投影后居中。
同一 k 同时给出全过去修正和任意许可的截时修正。 -/
theorem proposition_3_4 {n : ℕ} (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hA : 0 ≤ A) (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hρ : 0 < ρ) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hz : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hF : ∀ φ ∈ bandTests (freqBall (wavelength L n/L) 2),
      AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal U)
    (hgrid : ∀ᵐ t, (∀ j : ↥(Finset.Ico o q), t ∉ cell (Scale.τ B) (s j)) → F t = 0)
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, 0 < P j l → forceNorm (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j l, 0 < P j l → stressNorm L (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (h0 : ∀ j, ∀ w : Bands L (wavelength L n), (∑ l, P j l • residualBand
      (wavelength_pos hL w) hL (G j l)) = 0)
    (hV : ∀ j l, 0 < P j l → BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) K (V j l))
    (hint : ∀ j l, 0 < P j l → ∀ φ ∈ bandTests (freqBall (wavelength L n/L) 2),
      (∫ t in cell (Scale.τ B) (s j), F t φ) +
      (∫ t in Ioc (lowerEdge B (s j)) (upperEdge B (s j)), V j l t φ) = G j l φ) :
    let ℓ := wavelength L n
    let D := selectionP (Finset.Ico o q).card B L ℓ
    let M := prefixOneConstant B Scale.γ₂ A (cutoffVariation/2) hc' 3
    let N := cutoffHigh B D A p hc'
    ∃ k : ∀ j, X j, (∀ j, 0 < P j (k j)) ∧
      let Q := fun t => ∑ j : ↥(Finset.Ico o q), V j (k j) t
      let Z := fun j : ↥(Finset.Ico o q) => cellSource (Scale.τ B) (s j) F (V j (k j))
      let Y := fun w => selectedInput (dyadicInput hL ℓ B s G) k w
      ∃ hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j))
          (U+K) (Z j),
        (∀ T w, AppliedBand hL A p hc' v a b F Q s Y hZ T w ∧
          BoundedPartialsOn (appliedSlope hL B v a b s Y Z T w) a b) ∧
        AppliedCorrection hL n A p hc' v a b F Q s Y hZ (fun _ => none) none 0 0 ρ ∧
        (∀ C cE δ : ℝ, 1 < B → 1 ≤ L → 0 < C → 1 ≤ C * Real.log B → 20 ≤ c*C →
          0 < cE → 0 < δ → L * δ = B ^ (1-Scale.γ₁) →
          AppliedCorrection hL n A p hc' v a b F Q s Y hZ
            (correctionCap L ℓ B C cE δ) (some 1) M (N C cE) ρ) := by
  intro ℓ D M N
  have hl := wavelength_pos hL n
  obtain ⟨k,hk,hy⟩ := lemma_3_3_positive hv hB hL hl hA hp hc hc' hs hm hP hP' hf hM h0
  refine ⟨k,hk,?_⟩
  intro Q Z Y
  have hτ := Scale.τ_pos (zero_lt_one.trans_le hB)
  have hsel (j : ↥(Finset.Ico o q)) := hV j (k j) (hk j)
  have hZ (j : ↥(Finset.Ico o q)) := cellSource_band hU hF hb (hsel j) (cell_sub_enlarged hτ.le (s j))
  have hsum (j : ↥(Finset.Ico o q)) (φ) (hφ : φ ∈ bandTests (freqBall (ℓ/L) 2)) :
      (∫ t in Ioc a b, Z j t φ) = G j (k j) φ :=
    (cellSource_integral hU hF hb (hsel j) (cell_sub_enlarged hτ.le (s j))
      (hw j) hφ).trans (hint j (k j) (hk j) φ hφ)
  have hY (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) :
      AppliedBand hL A p hc' v a b F Q s Y hZ T w := by
    have hcurl := hsp.curl_cellSource (wavelength_pos hL w) hL hgrid
      (μ := fun j => V j (k j)) hZ
    have hj := selectedInput_jump (G := G) hL hl B s k hZ hsum w
    exact ⟨hy w,(hy w).evolution hv hB hL hs hZ (J := velocitySource hL F Q ℓ w)
      hcurl (T w) ((hy w).primitive hv hB hL hl hs hZ hj (T w))⟩
  have hfin : ∀ᵐ t, forceNorm (F t) ≠ ∞ :=
    hb.mono fun _ h => (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hQ : ∀ᵐ t, forceNorm (Q t) ≠ ∞ :=
    (finite_sources_ae hsel).mono fun _ h => forceNorm_sum_finite h
  have hc₀ : 0 < c := by linarith
  refine ⟨hZ,fun T w => ⟨hY T w,?_⟩,?_,?_⟩
  · exact selectedSlope_bounded (G₀ := G) (z := k) hL hv hB hs
      (fun j => hf j (k j) (hk j)) (fun j => hM j (k j) (hk j)) hA hZ T w
  · exact correction_uncut hv hB hL hℓ hA hp hc₀ hρ ho hs hm hsp (add_nonneg hU hK)
      hz hΔ hfin hQ hZ (hY _)
  · intro C cE δ hB' hL' hC hsize h20 hcE hδ he
    exact correction_capped hv hB' hL' hℓ hA hp hc₀ hρ ho hs hm hsp (add_nonneg hU hK)
      hz hΔ hfin hQ hZ hC hsize h20 hcE hδ he (hY _)

end Hexagon.Damped
