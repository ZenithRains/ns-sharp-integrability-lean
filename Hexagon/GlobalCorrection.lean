module

public import Hexagon.CorrectionPatching
public import Hexagon.CorrectionSupport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
第 3 节的一次选择延至时间全轴。每个保留频带的长、短项分别相容，
积分消去的单元跳量不随闭区间改变。截时上限的选取在概率选取之后。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Filter Set
open scoped Real ENNReal RealInnerProductSpace

variable {o q : ℤ} {L ℓ B A U K a b c p ρ : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {F : ℝ → Residual} {X : ↥(Finset.Ico o q) → Type} [∀ j, Fintype (X j)]
  {P : ∀ j, X j → ℝ} {G : ∀ j, X j → Residual} {V : ∀ j, X j → ℝ → Residual}
/-- 公开命题 3.4。F 表示待抵消的投影源，V 是每格的各个投影冲量密度。
G 是中心化总冲量，采用原始均值。h0 只要求用有限分布在逐带投影后居中。
同一 k 同时给出全过去修正和任意许可的截时修正。 -/
theorem proposition_3_4_global {n : ℕ} (hv : ∀ α β, TransportOn v α β)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hA : 0 ≤ A) (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hρ : 0 < ρ) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hz : ∀ t, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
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
        (∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
          (∫ t in Ioc a b, Z j t φ) = G j (k j) φ) ∧
        (∀ α β, α ≤ a → b ≤ β → ∀ T w,
          AppliedBand hL A p hc' v α β F Q s Y hZ T w) ∧
        WholeAppliedCorrection hL n A p hc' v a b F Q s Y hZ (fun _ => none) none 0 0 ρ ∧
        (∀ C cE δ : ℝ, 1 < B → 1 ≤ L → 0 < C → 1 ≤ C * Real.log B → 20 ≤ c*C →
          0 < cE → 0 < δ → L * δ = B ^ (1-Scale.γ₁) →
          WholeAppliedCorrection hL n A p hc' v a b F Q s Y hZ
            (correctionCap L ℓ B C cE δ) (some 1) M (N C cE) ρ) := by
  intro ℓ D M N
  obtain ⟨k,hk,hZ,hy,_,_⟩ := proposition_3_4 (hv a b) hB hL hℓ hA hp hc hc' hρ ho
    hs hm hsp hw (fun t _ => hz t) (fun t _ => hΔ t) hU hK hF hb hgrid hP hP' hf hM h0 hV hint
  refine ⟨k,hk,?_⟩
  intro Q Z Y
  have hl := wavelength_pos hL n
  have hτ := Scale.τ_pos (zero_lt_one.trans_le hB)
  have hsel (j : ↥(Finset.Ico o q)) := hV j (k j) (hk j)
  have hsum (j : ↥(Finset.Ico o q)) (φ) (hφ : φ ∈ bandTests (freqBall (ℓ/L) 2)) :
      (∫ t in Ioc a b, Z j t φ) = G j (k j) φ :=
    (cellSource_integral hU hF hb (hsel j) (cell_sub_enlarged hτ.le (s j))
      (hw j) hφ).trans (hint j (k j) (hk j) φ hφ)
  have hJ (w : Bands L ℓ) : JointBound o q L ℓ B A p hc' v a b s w (Y w) :=
    (hy (fun _ => none) w).1.1
  have hs' {α β : ℝ} (ha : α ≤ a) (hb : b ≤ β) (i) (hi : i ∈ Finset.Ico o q) :=
    Icc_subset_Icc ha hb (hs i hi)
  have hY (α β : ℝ) (ha : α ≤ a) (hb : b ≤ β)
      (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) :
      AppliedBand hL A p hc' v α β F Q s Y hZ T w := by
    have hcurl := hsp.curl_cellSource (wavelength_pos hL w) hL hgrid
      (μ := fun j => V j (k j)) hZ
    have hsum' (j : ↥(Finset.Ico o q)) (φ) (hφ : φ ∈ bandTests (freqBall (ℓ/L) 2)) :
        (∫ t in Ioc α β, Z j t φ) = G j (k j) φ := by
      refine Eq.trans ?_ (hsum j φ hφ)
      exact ((hZ j).integral_window ((hw j).trans (Ioc_subset_Ioc ha hb)) φ).trans
        ((hZ j).integral_window (hw j) φ).symm
    have hj := selectedInput_jump (G := G) hL hl B s k hZ hsum' w
    have hW := (hJ w).window hB hL (hv a b) (hv α β) hs (hs' ha hb)
    exact ⟨hW,hW.evolution (hv α β) hB hL (hs' ha hb) hZ (J := velocitySource hL F Q ℓ w)
      hcurl (T w) (hW.primitive (hv α β) hB hL hl (hs' ha hb) hZ hj (T w))⟩
  have hfin : ∀ᵐ t, forceNorm (F t) ≠ ∞ :=
    hb.mono fun _ h => (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hQ : ∀ᵐ t, forceNorm (Q t) ≠ ∞ :=
    (finite_sources_ae hsel).mono fun _ h => forceNorm_sum_finite h
  have hc₀ : 0 < c := by linarith
  refine ⟨hZ,hsum,hY,wholeApplied_of_windows hL hB hv hs hw hZ hJ ?_,?_⟩
  · intro α β ha hb
    exact correction_uncut (hv α β) hB hL hℓ hA hp hc₀ hρ ho (hs' ha hb) hm hsp (add_nonneg hU hK)
      (fun t _ => hz t) (fun t _ => hΔ t) hfin hQ hZ (hY α β ha hb _)
  · intro C cE δ hB' hL' hC hsize h20 hcE hδ he
    refine wholeApplied_of_windows hL hB hv hs hw hZ hJ ?_
    intro α β ha hb
    exact correction_capped (hv α β) hB' hL' hℓ hA hp hc₀ hρ ho (hs' ha hb) hm hsp (add_nonneg hU hK)
      (fun t _ => hz t) (fun t _ => hΔ t) hfin hQ hZ hC hsize h20 hcE hδ he (hY α β ha hb _)

/-- 拼接可在有限频带求和之前或之后进行。 -/
theorem totalVelocity_patch {ι : Type} [Fintype ι] (L a b : ℝ)
    (Y : ℝ → ℝ → ι → Velocity) (t : ℝ) :
    totalVelocity L (patch a b Y) t = totalVelocity L (Y (min a t) (max b t)) t := rfl

section Support

variable {k : ∀ j, X j} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
  {C cE δ t : ℝ}

def selectedVelocity (hL : 0 < L) (v : Velocity) (a b : ℝ)
    (s : ℤ → ℝ) (G : ∀ j, X j → Residual) (k : ∀ j, X j)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (T : Bands L ℓ → Option ℝ) : Velocity :=
  totalVelocity L (patch a b fun α β => appliedPotential hL v α β s
    (fun w => selectedInput (dyadicInput hL ℓ B s G) k w) hZ T)

omit [∀ j, Fintype (X j)] in
theorem selectedVelocity_quiet (hB : 0 < B) (hL : 0 < L) (hℓ : 0 < ℓ) (v : Velocity)
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (hf : ∀ j, forceNorm (G j (k j)) ≠ ∞)
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ)
    (T : Bands L ℓ → Option ℝ) (hT : ∀ w r, r ∈ T w → 0 < r)
    (hz : ∀ w, ∀ j : ↥(Finset.Ico o q), t ∈ correctionWindow B (s j) (T w) →
      ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), ∀ᵐ r, Z j r φ = 0) :
    selectedVelocity hL v a b s G k hZ T t = 0 := by
  rw [selectedVelocity,totalVelocity_patch]
  refine totalVelocity_zero_of_quiet hB hL hℓ v (min a t) (max b t) hZ hf ?_ T hT hz
  intro j φ hφ
  refine Eq.trans ?_ (he j φ hφ)
  exact ((hZ j).integral_window ((hw j).trans
    (Ioc_subset_Ioc (min_le_left _ _) (le_max_left _ _))) φ).trans
      ((hZ j).integral_window (hw j) φ).symm

omit [∀ j, Fintype (X j)] in
theorem selectedVelocity_support (hB : 0 < B) (hL : 0 < L) (hℓ : 0 < ℓ) (v : Velocity)
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (hf : ∀ j, forceNorm (G j (k j)) ≠ ∞)
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ)
    (T : Bands L ℓ → Option ℝ) (hT : ∀ w r, r ∈ T w → 0 < r) :
    Function.support (selectedVelocity hL v a b s G k hZ T) ⊆
      ⋃ w, ⋃ j : ↥(Finset.Ico o q), correctionWindow B (s j) (T w) := by
  intro t ht
  by_contra h
  exact ht (selectedVelocity_quiet hB hL hℓ v hw hZ hf he T hT fun w j h' =>
    False.elim (h (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨j,h'⟩⟩)))

omit [∀ j, Fintype (X j)] in
theorem selectedVelocity_compact (hB : 1 < B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hC : 0 < C) (hcE : 0 < cE) (hδ : 0 < δ) (v : Velocity)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (hf : ∀ j, forceNorm (G j (k j)) ≠ ∞)
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ) :
    HasCompactSupport (selectedVelocity hL v a b s G k hZ (correctionCap L ℓ B C cE δ)) := by
  have hb := zero_lt_one.trans hB
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := lowerEdge B a) (b := b + max (2 * Scale.τ B/3)
      (domainCap B L (timeFraction cE δ)))) ?_
  refine (selectedVelocity_support hb hL hℓ v hw hZ hf he _ ?_).trans ?_
  · intro w r hr
    rw [← Option.mem_some_iff.mp hr]
    exact timeCap_pos hB hL (wavelength_pos hL w) hC (timeFraction_pos hcE hδ)
  · exact iUnion_subset fun w => iUnion_subset fun j =>
      correctionWindow_capped_subset hb (hs j j.property)

omit [∀ j, Fintype (X j)] in
theorem selectedVelocity_clearance (hB : 1 < B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hC : 0 < C) (hcE : 0 < cE) (hδ : 0 < δ) (v : Velocity)
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (hf : ∀ j, forceNorm (G j (k j)) ≠ ∞)
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ)
    (hz : ∀ j : ↥(Finset.Ico o q), ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), ∀ᵐ r,
      |Scale.timeUnit B L⁻¹ * r - Scale.timeUnit B L⁻¹ * t| ≤
        max (2 * shortRadius B L) (timeFraction cE δ + shortRadius B L) → Z j r φ = 0) :
    selectedVelocity hL v a b s G k hZ (correctionCap L ℓ B C cE δ) t = 0 := by
  have hb := zero_lt_one.trans hB
  refine selectedVelocity_quiet hb hL hℓ v hw hZ hf he _ ?_ ?_
  · intro w r hr
    rw [← Option.mem_some_iff.mp hr]
    exact timeCap_pos hB hL (wavelength_pos hL w) hC (timeFraction_pos hcE hδ)
  intro w j hw φ hφ
  filter_upwards [(hZ j).supported,hz j φ hφ] with r hr hquiet
  by_cases hs : r ∈ Ioc (lowerEdge B (s j)) (upperEdge B (s j))
  · exact hquiet (correctionWindow_width hb hL hw (Ioc_subset_Icc_self hs))
  rw [hr hs]
  rfl

end Support

end Hexagon.Damped
