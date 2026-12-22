module

public import CriticalNS.Correction.DampedCancel
public import CriticalNS.Correction.OrbitImpulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 每格的短源、均值相消及网格支撑

原始轨道积分与其期望均只在有限测试空间上使用。
同一格的两类时间源保留各自的支撑和力界。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter
open scoped ENNReal

variable {S : Finset Freq} {τ s A U α β a b : ℝ} {F μ : ℝ → Residual}

def cell (τ s : ℝ) := Ioc (s-τ/2) (s+τ/2)

def cellSource (τ s : ℝ) (F μ : ℝ → Residual) : ℝ → Residual :=
  (cell τ s).indicator F + μ

theorem indicator_action (u : Set ℝ) (F : ℝ → Residual) (φ : SpatialTest) :
    (fun t => u.indicator F t φ) = u.indicator (fun t => F t φ) := by
  funext t
  by_cases h : t ∈ u <;> simp [h]

theorem restrictedSource (hA : 0 ≤ A)
    (hF : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal A)
    (hsub : cell τ s ⊆ Ioc α β) :
    BandSource S α β A ((cell τ s).indicator F) := by
  refine ⟨hA, fun φ hφ => ?_, ?_, Eventually.of_forall fun t ht => ?_⟩
  · rw [indicator_action]
    exact (hF φ hφ).indicator measurableSet_Ioc
  · filter_upwards [hb] with t ht
    by_cases h : t ∈ cell τ s
    · rw [indicator_of_mem h]
      exact ht
    rw [indicator_of_notMem h]
    simp [forceNorm,dualSize]
  · exact indicator_of_notMem (mt (@hsub t) ht) _

theorem BandSource.add (hF : BandSource S α β A F) (hμ : BandSource S α β U μ) :
    BandSource S α β (A+U) (F+μ) := by
  refine ⟨add_nonneg hF.nonneg hμ.nonneg,fun φ hφ => ?_,?_,?_⟩
  · exact (hF.measurable φ hφ).add (hμ.measurable φ hφ)
  · filter_upwards [hF.bound,hμ.bound] with t hf hm
    exact dual_add (J := forceTest) hF.nonneg hμ.nonneg hf hm
  · filter_upwards [hF.supported,hμ.supported] with t hf hm ht
    rw [Pi.add_apply,hf ht,hm ht,add_zero]

theorem cellSource_band (hA : 0 ≤ A)
    (hF : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal A)
    (hμ : BandSource S α β U μ)
    (hsub : cell τ s ⊆ Ioc α β) :
    BandSource S α β (A+U) (cellSource τ s F μ) :=
  (restrictedSource hA hF hb hsub).add hμ

theorem BandSource.integral_window (h : BandSource S α β A F)
    (hsub : Ioc α β ⊆ Ioc a b) (φ : SpatialTest) :
    (∫ r in Ioc a b, F r φ) = ∫ r in Ioc α β, F r φ := by
  have he : (fun t => F t φ) =ᵐ[volume] (Ioc α β).indicator (fun t => F t φ) := by
    filter_upwards [h.supported] with r hr
    by_cases ht : r ∈ Ioc α β
    · rw [indicator_of_mem ht]
    rw [indicator_of_notMem ht, hr ht]
    rfl
  rw [integral_congr_ae (ae_restrict_of_ae he),setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hsub]

theorem cellSource_integral (hA : 0 ≤ A)
    (hF : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal A)
    (hμ : BandSource S α β U μ) (hsub : cell τ s ⊆ Ioc α β)
    (hw : Ioc α β ⊆ Ioc a b) {φ : SpatialTest} (hφ : φ ∈ bandTests S) :
    (∫ r in Ioc a b, cellSource τ s F μ r φ) =
      (∫ r in cell τ s, F r φ) + ∫ r in Ioc α β, μ r φ := by
  have hj := restrictedSource hA hF hb hsub
  simp only [cellSource, Pi.add_apply, LinearMap.add_apply]
  rw [integral_add (hj.integrable hφ a b) (hμ.integrable hφ a b),
    hμ.integral_window hw, indicator_action, setIntegral_indicator (show MeasurableSet (cell τ s) from measurableSet_Ioc),
    inter_eq_self_of_subset_right (hsub.trans hw)]

theorem cellSource_centered (hA : 0 ≤ A)
    (hF : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal A)
    (hμ : BandSource S α β U μ) (hsub : cell τ s ⊆ Ioc α β)
    (hw : Ioc α β ⊆ Ioc a b) {q m : Residual}
    (hmean : ∀ φ ∈ bandTests S, m φ = -(∫ r in cell τ s, F r φ))
    (himp : ∀ φ ∈ bandTests S, (∫ r in Ioc α β, μ r φ) = q φ)
    (φ : SpatialTest) (hφ : φ ∈ bandTests S) :
    (∫ r in Ioc a b, cellSource τ s F μ r φ) = (q - m) φ := by
  rw [cellSource_integral hA hF hb hμ hsub hw hφ,himp φ hφ, LinearMap.sub_apply,
    hmean φ hφ,sub_neg_eq_add,add_comm]

theorem cell_sub_enlarged (hτ : 0 ≤ τ) (s : ℝ) :
    cell τ s ⊆ Ioc (s-2*τ/3) (s+2*τ/3) :=
  Ioc_subset_Ioc (by linarith) (by linarith)

section Family

variable {ι : Type} {I : Finset ι} {u : ι → ℝ}

theorem Spaced.unique_cell (h : Spaced I u τ) {i j : ↥I} {t : ℝ}
    (hi : t ∈ cell τ (u i)) (hj : t ∈ cell τ (u j)) : i = j := by
  apply Subtype.ext
  by_contra hne
  obtain ⟨h₁,h₂⟩ := hi
  obtain ⟨h₃,h₄⟩ := hj
  exact (not_lt_of_ge (h i i.property j j.property hne)) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem Spaced.cells_sum (h : Spaced I u τ) (F : ℝ → Residual) (t : ℝ)
    (hs : (∀ j : ↥I, t ∉ cell τ (u j)) → F t = 0) :
    (∑ j : ↥I, (cell τ (u j)).indicator F t) = F t := by
  by_cases ht : ∃ j : ↥I, t ∈ cell τ (u j)
  · obtain ⟨j,hj⟩ := ht
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j),indicator_of_mem hj]
    exact fun i _ hij => indicator_of_notMem (fun hi => hij (h.unique_cell hi hj)) _
  push Not at ht
  rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (ht i) _, hs ht]

theorem Spaced.cellSource_sum (h : Spaced I u τ)
    (hs : ∀ᵐ t, (∀ j : ↥I, t ∉ cell τ (u j)) → F t = 0)
    (μ : ↥I → ℝ → Residual) :
    ∀ᵐ t, (∑ j : ↥I, cellSource τ (u j) F (μ j) t) = F t + ∑ j : ↥I, μ j t := by
  filter_upwards [hs] with t ht
  simp only [cellSource, Pi.add_apply, Finset.sum_add_distrib, h.cells_sum F t ht]

theorem curlX_sum {κ : Type} [Fintype κ] {V : κ → Slice} (hV : ∀ j, SmoothSlice (V j)) :
    curlX (∑ j, V j) = ∑ j, curlX (V j) := by
  ext x i
  let P := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  rw [Finset.sum_apply]
  change _ = P (∑ j, curlX (V j) x)
  rw [map_sum]
  have h (j k : Axis) : partialX j (fun y => (∑ a, V a) y k) x =
      ∑ a, partialX j (fun y => V a y k) x := by
    let Q := (EuclideanSpace.proj k : Vec →L[ℝ] ℝ)
    rw [← partialSlice_apply,partialSlice_sum hV,Finset.sum_apply]
    exact map_sum Q (fun a => partialSlice j (V a) x) Finset.univ
  change _ = ∑ a, curlX (V a) x i
  simp only [curlX_apply,h,Finset.sum_sub_distrib]

theorem residualBand_add {L d : ℝ} (hd : 0 < d) (hL : 0 < L) (G H : Residual) :
    residualBand hd hL (G + H) = residualBand hd hL G + residualBand hd hL H := by
  have hm := finite_bandSymbol (div_pos hd hL)
  have he : hm.residual (G + H) = hm.residual G + hm.residual H := by ext; rfl
  rw [residualBand, residualBand, residualBand,FiniteSymbol.physicalResidual,he,smul_add]
  rfl

theorem Spaced.curl_cellSource {L d : ℝ} (h : Spaced I u τ) (hd : 0 < d) (hL : 0 < L)
    (hs : ∀ᵐ t, (∀ j : ↥I, t ∉ cell τ (u j)) → F t = 0)
    {μ : ↥I → ℝ → Residual} {lo hi : ↥I → ℝ}
    (hZ : ∀ j : ↥I, BandSource S (lo j) (hi j) A (cellSource τ (u j) F (μ j))) :
    ∀ᵐ t, L⁻¹ • curlX (bandSourceSum hd hL (fun j => cellSource τ (u j) F (μ j)) t) =
      residualBand hd hL (F t) + residualBand hd hL (∑ j, μ j t) := by
  filter_upwards [h.cellSource_sum hs μ,finite_sources_ae hZ] with t he ht
  have hf (j : ↥I) := smooth_bandPotential hd hL (ht j)
  rw [bandSourceSum,curlX_sum hf,Finset.smul_sum,← residualBand_add,← he]
  have hw := weighted_band hd hL (fun _ : ↥I => 1) (fun j => cellSource τ (u j) F (μ j) t)
  simp only [one_smul] at hw
  rw [hw]
  exact Finset.sum_congr rfl fun j _ => curl_bandPotential hd hL (ht j)

end Family
end CriticalNS.Damped
