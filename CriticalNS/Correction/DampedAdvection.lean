module

public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Correction.CellMisfits
public import CriticalNS.Correction.DampedPrefixes
public import CriticalNS.Correction.OrbitImpulses
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import CriticalNS.Vortex.ResidualRotation

/-!
# Cell Damped Operators, Selected Amplitudes, Lamb Forms, and Advection Errors

Monograph chapter `CriticalNS.Correction.DampedAdvection` consolidating 11 topological layer sections.
-/

public section
noncomputable section

section Shard_DampedCell

/-!
# Cell Short Sources, Mean Cancellation, and Grid Supports

Both the raw orbit integral and its expectation are used only on the finite test space.
The two types of temporal sources in a given cell retain their respective supports and force bounds.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter
open scoped ENNReal

variable {S : Finset Freq} {τ s A U α β a b : ℝ} {F μ : ℝ → Residual}

@[expose] def cell (τ s : ℝ) := Ioc (s-τ/2) (s+τ/2)

@[expose] def cellSource (τ s : ℝ) (F μ : ℝ → Residual) : ℝ → Residual :=
  (cell τ s).indicator F + μ

private theorem indicator_action (u : Set ℝ) (F : ℝ → Residual) (φ : SpatialTest) :
    (fun t => u.indicator F t φ) = u.indicator (fun t => F t φ) := by
  funext t
  by_cases h : t ∈ u <;> simp [h]

private theorem restrictedSource (hA : 0 ≤ A)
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

private theorem cellSource_band (hA : 0 ≤ A)
    (hF : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal A)
    (hμ : BandSource S α β U μ)
    (hsub : cell τ s ⊆ Ioc α β) :
    BandSource S α β (A+U) (cellSource τ s F μ) :=
  (restrictedSource hA hF hb hsub).add hμ

private theorem BandSource.integral_window (h : BandSource S α β A F)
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

private theorem cellSource_integral (hA : 0 ≤ A)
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

private theorem cellSource_centered (hA : 0 ≤ A)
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

private theorem Spaced.cells_sum (h : Spaced I u τ) (F : ℝ → Residual) (t : ℝ)
    (hs : (∀ j : ↥I, t ∉ cell τ (u j)) → F t = 0) :
    (∑ j : ↥I, (cell τ (u j)).indicator F t) = F t := by
  by_cases ht : ∃ j : ↥I, t ∈ cell τ (u j)
  · obtain ⟨j,hj⟩ := ht
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j),indicator_of_mem hj]
    exact fun i _ hij => indicator_of_notMem (fun hi => hij (h.unique_cell hi hj)) _
  push Not at ht
  rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (ht i) _, hs ht]

private theorem Spaced.cellSource_sum (h : Spaced I u τ)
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

private theorem residualBand_add {L d : ℝ} (hd : 0 < d) (hL : 0 < L) (G H : Residual) :
    residualBand hd hL (G + H) = residualBand hd hL G + residualBand hd hL H := by
  have hm := finite_bandSymbol (div_pos hd hL)
  have he : hm.residual (G + H) = hm.residual G + hm.residual H := by ext; rfl
  rw [residualBand, residualBand, residualBand,FiniteSymbol.physicalResidual,he,smul_add]
  rfl

private theorem Spaced.curl_cellSource {L d : ℝ} (h : Spaced I u τ) (hd : 0 < d) (hL : 0 < L)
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

end Shard_DampedCell

section Shard_DampedOperators

/-!
# Weighted Costs for Physical Curl and Laplacian

Splitting nonempty derivative words by their leading direction avoids an extra dimensional factor in the directional sum.
Neither the pre- nor post-convolution bandwidth enters this estimate, allowing arbitrarily smooth transport terminal values.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped ENNReal

variable {L d : ℝ} {k : ℕ} {q : ℝ≥0∞} {f g : Slice}

@[expose] def physicalDiff (L : ℝ) (j : Axis) (f : Slice) : Slice := L⁻¹ • partialSlice j f
@[expose] def physicalCurl (L : ℝ) (f : Slice) : Slice := L⁻¹ • curlX f
@[expose] def physicalLaplace (L : ℝ) (f : Slice) : Slice := (L^2)⁻¹ • laplacianSlice f

theorem smooth_physicalDiff (hf : SmoothSlice f) (L : ℝ) (j : Axis) :
    SmoothSlice (physicalDiff L j f) := (smooth_partialSlice hf j).smul _

theorem smooth_physicalCurl (hf : SmoothSlice f) (L : ℝ) : SmoothSlice (physicalCurl L f) :=
  (smooth_curlX hf).smul _

theorem smooth_physicalLaplace (hf : SmoothSlice f) (L : ℝ) :
    SmoothSlice (physicalLaplace L f) := (smooth_laplacianSlice hf).smul _

theorem physicalPartial_singleton (L : ℝ) (i : Axis) (f : Slice) :
    physicalPartial L [i] f = physicalDiff L i f := by simp [physicalPartial, physicalDiff]

private theorem partialsSlice_partialSlice (hf : SmoothSlice f) (l : List Axis) (i : Axis) :
    partialsSlice l (partialSlice i f) = partialSlice i (partialsSlice l f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [partialsSlice_cons,ih,partialsSlice_cons]
    ext x a
    exact congrFun (partialX_comm (smooth_partialsSlice hf l a) j i) x

theorem partialsSlice_curlX (hf : SmoothSlice f) (l : List Axis) :
    partialsSlice l (curlX f) = curlX (partialsSlice l f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [partialsSlice_cons,ih,partialsSlice_cons,curlX_partialSlice (smooth_partialsSlice hf l)]

theorem physicalPartial_diff (hf : SmoothSlice f) (L : ℝ) (l : List Axis) (j : Axis) :
    physicalPartial L l (physicalDiff L j f) = physicalPartial L (j::l) f := by
  rw [physicalPartial,physicalDiff,partialsSlice_smul (smooth_partialSlice hf j),smul_smul,
    partialsSlice_partialSlice hf,physicalPartial,partialsSlice_cons,List.length_cons,pow_succ,
    mul_inv]

theorem physicalPartial_curl (hf : SmoothSlice f) (L : ℝ) (l : List Axis) :
    physicalPartial L l (physicalCurl L f) = physicalCurl L (physicalPartial L l f) := by
  rw [physicalPartial,physicalCurl,partialsSlice_smul (smooth_curlX hf),partialsSlice_curlX hf,
    physicalCurl,physicalPartial,curlX_smul (smooth_partialsSlice hf l),smul_comm]

theorem physicalDiff_partial (hf : SmoothSlice f) (L : ℝ) (l : List Axis) (j : Axis) :
    physicalDiff L j (physicalPartial L l f) = physicalPartial L (j::l) f := by
  rw [physicalDiff,physicalPartial,partialSlice_smul (smooth_partialsSlice hf l),smul_smul,
    physicalPartial,partialsSlice_cons,List.length_cons,pow_succ,mul_inv,mul_comm]

theorem physicalLaplace_eq (hf : SmoothSlice f) (L : ℝ) :
    physicalLaplace L f = ∑ j, physicalDiff L j (physicalDiff L j f) := by
  simp only [physicalLaplace,laplacianSlice,physicalDiff,Finset.smul_sum,
    partialSlice_smul (smooth_partialSlice hf _),smul_smul,sq,mul_inv]

private theorem sliceNorm_add_le (L d : ℝ) (k : ℕ) (hq : 1 ≤ q)
    (hf : SmoothSlice f) (hg : SmoothSlice g) :
    sliceNorm L d k q (f+g) ≤ sliceNorm L d k q f + sliceNorm L d k q g := by
  simp only [sliceNorm,physicalNorm,partialsSlice_add hf hg,smul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (eLpNorm_add_le hq) _

private theorem sliceNorm_sub_le (L d : ℝ) (k : ℕ) (hq : 1 ≤ q)
    (hf : SmoothSlice f) (hg : SmoothSlice g) :
    sliceNorm L d k q (f-g) ≤ sliceNorm L d k q f + sliceNorm L d k q g := by
  rw [sub_eq_add_neg]
  exact (sliceNorm_add_le L d k hq hf (smooth_negative hg)).trans_eq
    (by rw [sliceNorm_neg _ _ _ _ hg])

theorem words_succ_sum {E : Type*} [AddCommMonoid E] (k : ℕ) (H : List Axis → E) :
    (∑ l ∈ words (k+1), H l) = H [] + ∑ j : Axis, ∑ l ∈ words k, H (j::l) := by
  let J := (Finset.univ : Finset Axis) ×ˢ words k
  let cons (p : Axis × List Axis) := p.1 :: p.2
  have hw : words (k+1) = insert [] (J.image cons) := by
    ext l
    cases l with
    | nil => simp
    | cons j l => simp [cons,J]
  have hi : Set.InjOn cons ↑J := by
    rintro ⟨i,l⟩ _ ⟨j,m⟩ _ h
    simpa [cons] using h
  rw [hw,Finset.sum_insert (by simp [cons]),Finset.sum_image hi, Finset.sum_product]

private theorem sliceNorm_gradient_eq (hf : SmoothSlice f) (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) :
    sliceNorm L d (k+1) q f = eLpNorm f q (boxVolume L⁻¹) +
      ENNReal.ofReal d * ∑ j, sliceNorm L d k q (physicalDiff L j f) := by
  simp only [sliceNorm_eq, words_succ_sum, List.length_nil,pow_zero,one_mul,physicalPartial_nil,
    List.length_cons,pow_succ',mul_assoc,Finset.mul_sum,physicalPartial_diff hf]


private theorem sliceNorm_gradient (hf : SmoothSlice f) (hd : 0 < d) (L : ℝ) (k : ℕ) (q : ℝ≥0∞) :
    (∑ j, sliceNorm L d k q (physicalDiff L j f)) ≤
      ENNReal.ofReal d⁻¹ * sliceNorm L d (k+1) q f := by
  rw [ENNReal.ofReal_inv_of_pos hd]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,
    one_mul,sliceNorm_gradient_eq hf]
  exact le_add_self

private theorem sliceNorm_diff (hf : SmoothSlice f) (hd : 0 < d) (L : ℝ) (k : ℕ) (q : ℝ≥0∞)
    (j : Axis) :
    sliceNorm L d k q (physicalDiff L j f) ≤ ENNReal.ofReal d⁻¹ * sliceNorm L d (k+1) q f :=
  (Finset.single_le_sum (f := fun j => sliceNorm L d k q (physicalDiff L j f))
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans (sliceNorm_gradient hf hd L k q)

theorem norm_physicalCurl_le (L : ℝ) (f : Slice) (x : Torus) :
    ‖physicalCurl L f x‖ ≤ ∑ j, ‖physicalDiff L j f x‖ := by
  simp only [physicalCurl, physicalDiff,Pi.smul_apply,norm_smul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_curlX_le f x) (norm_nonneg _)

private theorem eLpNorm_physicalCurl (hf : SmoothSlice f) (L : ℝ) (hq : 1 ≤ q) (μ : Measure Torus) :
    eLpNorm (physicalCurl L f) q μ ≤ ∑ j, eLpNorm (physicalDiff L j f) q μ := by
  let H (j : Axis) (x : Torus) := ‖physicalDiff L j f x‖
  refine (eLpNorm_mono (g := ∑ j, H j) (smooth_physicalCurl hf L).continuous.aestronglyMeasurable
    (fun x => ?_)).trans ((eLpNorm_sum_le hq).trans_eq ?_)
  · rw [Finset.sum_apply]
    exact (norm_physicalCurl_le L f x).trans (Real.le_norm_self _)
  · exact Finset.sum_congr rfl fun j _ =>
      eLpNorm_norm _ (smooth_physicalDiff hf L j).continuous.aestronglyMeasurable

theorem sliceNorm_curl (hf : SmoothSlice f) (hd : 0 < d) (L : ℝ) (k : ℕ) (hq : 1 ≤ q) :
    sliceNorm L d k q (physicalCurl L f) ≤ ENNReal.ofReal d⁻¹ * sliceNorm L d (k+1) q f := by
  refine le_trans ?_ (sliceNorm_gradient hf hd L k q)
  simp only [sliceNorm_eq,physicalPartial_curl hf,physicalPartial_diff hf]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Axis))]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ((eLpNorm_physicalCurl
    ((smooth_partialsSlice hf l).smul ((L ^ l.length)⁻¹)) L hq _).trans_eq ?_) _
  exact Finset.sum_congr rfl fun j _ => congrArg (fun g => eLpNorm g q (boxVolume L⁻¹))
    (physicalDiff_partial hf L l j)

theorem sliceNorm_laplace (hf : SmoothSlice f) (hd : 0 < d) (L : ℝ) (k : ℕ) (hq : 1 ≤ q) :
    sliceNorm L d k q (physicalLaplace L f) ≤ ENNReal.ofReal (d^2)⁻¹ *
      sliceNorm L d (k+2) q f := by
  rw [physicalLaplace_eq hf, sq,mul_inv, ENNReal.ofReal_mul (inv_pos.mpr hd).le,mul_assoc]
  refine (sliceNorm_sum_le L d k hq
    (fun j _ => smooth_physicalDiff (smooth_physicalDiff hf L j) L j)).trans ?_
  refine (Finset.sum_le_sum (fun j _ =>
    sliceNorm_diff (smooth_physicalDiff hf L j) hd L k q j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (sliceNorm_gradient hf hd L (k+1) q) _

private theorem curlX_add (hf : SmoothSlice f) (hg : SmoothSlice g) : curlX (f+g) = curlX f + curlX g := by
  rw [← sub_neg_eq_add,curlX_sub hf (smooth_negative hg),← neg_one_smul ℝ g,
    curlX_smul hg,neg_one_smul,sub_neg_eq_add]

private theorem laplacianSlice_add (hf : SmoothSlice f) (hg : SmoothSlice g) :
    laplacianSlice (f+g) = laplacianSlice f + laplacianSlice g := by
  simp only [laplacianSlice,partialSlice_add hf hg,
    partialSlice_add (smooth_partialSlice hf _) (smooth_partialSlice hg _),Finset.sum_add_distrib]

theorem physicalCurl_add (hf : SmoothSlice f) (hg : SmoothSlice g) (L : ℝ) :
    physicalCurl L (f+g) = physicalCurl L f + physicalCurl L g := by
  simp only [physicalCurl,curlX_add hf hg,smul_add]

theorem physicalCurl_sub (hf : SmoothSlice f) (hg : SmoothSlice g) (L : ℝ) :
    physicalCurl L (f-g) = physicalCurl L f - physicalCurl L g := by
  simp only [physicalCurl,curlX_sub hf hg,smul_sub]

theorem physicalCurl_smul (hf : SmoothSlice f) (L a : ℝ) :
    physicalCurl L (a • f) = a • physicalCurl L f := by
  rw [physicalCurl,curlX_smul hf,physicalCurl,smul_comm]

theorem physicalLaplace_add (hf : SmoothSlice f) (hg : SmoothSlice g) (L : ℝ) :
    physicalLaplace L (f+g) = physicalLaplace L f + physicalLaplace L g := by
  simp only [physicalLaplace,laplacianSlice_add hf hg,smul_add]

theorem physicalCurl_laplace (hf : SmoothSlice f) (L : ℝ) :
    physicalCurl L (physicalLaplace L f) = physicalLaplace L (physicalCurl L f) := by
  have he : curlX (laplacianSlice f) = laplacianSlice (curlX f) := by
    rw [laplacianSlice,curlX_sum (fun i => smooth_partialSlice (smooth_partialSlice hf i) i)]
    simp only [laplacianSlice,curlX_partialSlice (smooth_partialSlice hf _),curlX_partialSlice hf]
  rw [physicalCurl,physicalLaplace,curlX_smul (smooth_laplacianSlice hf),he,
    physicalLaplace,physicalCurl,laplacianSlice_smul (smooth_curlX hf),smul_comm]

theorem physicalCurl_zero_mean (hf : SmoothSlice f) (L : ℝ) :
    (∫ x,physicalCurl L f x ∂dx) = 0 := by
  simp only [physicalCurl,Pi.smul_apply,integral_smul,integral_curlX hf,smul_zero]

theorem physicalCurl_divergence (hf : SmoothSlice f) (L : ℝ) :
    divergenceX (physicalCurl L f) = 0 := by
  funext x
  simp [physicalCurl,divergenceX_smul (smooth_curlX hf),divergenceX_curlX hf]

end CriticalNS.Damped

end Shard_DampedOperators

section Shard_DampedOption

/-!
# Timewise Ideal Point Sources from Full Options

The travel length and radius of the primary pulse cancel exactly in r³A'.
Compensatory terms use only the Lipschitz constant of the chosen type.
Uniform total variation bounds are established before projection, and full options are recovered after integration.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme CriticalNS.Rotations Pulse Directions ChoiceSpace
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Real NNReal

variable {ι : Type*} {a b s D τ γ ℓ R : ℝ} {d : ι → ℝ} {A : Unit ⊕ ι → ℝ → ℝ}

@[expose] def primaryPeak := sSup (Set.range fun t => |deriv primaryWindow t|)

theorem primaryPeak_nonneg : 0 ≤ primaryPeak :=
  Real.sSup_nonneg (by rintro _ ⟨t,rfl⟩; exact abs_nonneg _)

theorem primaryPeak_bound (t : ℝ) : |deriv primaryWindow t| ≤ primaryPeak := by
  have hc := primaryWindow_smooth.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := primaryWindow_compact.deriv.exists_bound_of_continuous hc
  exact le_csSup (show BddAbove (Set.range fun t => |deriv primaryWindow t|) from
    ⟨C, by rintro _ ⟨x,rfl⟩; exact (Real.norm_eq_abs _).symm.trans_le (hC x)⟩) ⟨t,rfl⟩

theorem primary_rate (hγ : 0 < γ) (hτ : 0 < τ) (hℓ : 0 < ℓ) (s t : ℝ) :
    primaryRadius γ τ ℓ ^ 3 * |deriv (waveAmplitude ℓ τ s) t| =
      γ * |deriv primaryWindow ((t-s)/τ)| := by
  rw [primary_cube hγ hτ hℓ,wave_deriv,abs_mul,abs_of_pos (by positivity : 0 < ℓ/τ^2)]
  field_simp

@[expose] def rawPrimary (a b s D γ Q τ : ℝ) (d : ι → ℝ) : Primary ι → ℝ → RawForce :=
  value 0 fun p y =>
    let ℓ := travelLength Q (d p.1)
    pointImpulse a b D (primaryRadius γ τ ℓ) y (direction p.2)
      (wavePath ℓ τ s p.2 0) (waveAmplitude ℓ τ s)

private theorem primary_raw (hγ : 0 < γ) (hτ : 0 < τ) (hd : ∀ i, 0 < d i)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (D Q : ℝ) (o : Primary ι) :
    RawImpulse a b (2*π*(γ*primaryPeak)) (rawPrimary a b s D γ Q τ d o)
      (primarySource D γ Q τ d o) := by
  have hp := primaryPeak_nonneg
  rcases o with ⟨⟩ | ⟨⟨k,e⟩,y⟩
  · exact RawImpulse.zero a b (by positivity)
  let ℓ := travelLength Q (d k)
  have hℓ : 0 < ℓ := travelLength_pos Q (hd k)
  change RawImpulse a b _ (pointImpulse a b D (primaryRadius γ τ ℓ) y
    (direction e) (wavePath ℓ τ s e 0) (waveAmplitude ℓ τ s)) (singleSource D γ ℓ τ e y)
  rw [single_window D hγ hℓ hτ e y ha hb]
  apply pointImpulse_raw _ _ _ (primaryRadius_pos hγ hℓ hτ).le (direction_norm e)
    (mul_nonneg hγ.le hp)
  intro t _
  rw [primary_rate hγ hτ hℓ]
  exact mul_le_mul_of_nonneg_left (primaryPeak_bound _) hγ.le

@[expose] def rawCompensation (a b D R : ℝ) (A : Unit ⊕ ι → ℝ → ℝ) (o : OptionSpace ι) :=
  pointImpulse a b D R 0 o.2.val (idealPath a 0 o.2.val (A (kind o.1))) (A (kind o.1))

@[expose] def rawOption (a b s D γ Q τ R : ℝ) (A : Unit ⊕ ι → ℝ → ℝ) (d : ι → ℝ)
    (o : OptionSpace ι) (t : ℝ) : RawForce :=
  rawOrbit (rawPrimary a b s D γ Q τ d o.1 t + rawCompensation a b D R A o t)

@[expose] def optionRate (γ R K : ℝ) := 24 * (2*π*(γ*primaryPeak) + 2*π*(R^3*K))

private theorem option_raw (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (hγ : 0 < γ) (hτ : 0 < τ) (hR : 0 ≤ R) (hd : ∀ i, 0 < d i)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (D Q : ℝ) (o : OptionSpace ι)
    {K : ℝ≥0} (hl : LipschitzWith K (A (kind o.1))) :
    RawImpulse a b (optionRate γ R K) (rawOption a b s D γ Q τ R A d o)
      (orbitOption hab hA hac D γ Q τ R d o) := by
  have h₁ := primary_raw hγ hτ hd ha hb D Q o.1
  have h₂ := pointImpulse_lipschitz hab
    (idealPath_motion (hA (kind o.1)).continuousOn 0 o.2.val) (hac _) hR (vector_norm o.2) hl D 0
  exact (h₁.add h₂).orbit

private theorem option_projected (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (hγ : 0 < γ) (hτ : 0 < τ) (hR : 0 ≤ R) (hd : ∀ i, 0 < d i)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (D Q : ℝ) (o : OptionSpace ι)
    {K : ℝ≥0} (hl : LipschitzWith K (A (kind o.1))) (S : Finset Freq) :
    let μ := fun t => projectForce (rawOption a b s D γ Q τ R A d o t)
    BandSource S a b (optionRate γ R K) μ ∧
    (∀ φ : SpatialTest, (∫ t in Ioc a b, μ t φ) = orbitOption hab hA hac D γ Q τ R d o φ) ∧
    (∀ t, EquivariantResidual (μ t)) ∧
    (∀ t z, rawOption a b s D γ Q τ R A d o t (fun _ => z) = 0) := by
  have h := option_raw hab hA hac hγ hτ hR hd ha hb D Q o hl
  refine ⟨h.source S,h.moment,fun t => ?_,fun t z => rawOrbit_const _ z⟩
  dsimp only [rawOption]
  rw [projectForce_orbit]
  exact residualOrbit_equivariant _


variable {S : Finset Freq} {U K a₀ b₀ : ℝ} {F : ℝ → Residual} {H : ℝ → RawForce}
  {q m : Residual}

theorem RawImpulse.cell (h : RawImpulse a b K H q)
    (hU : 0 ≤ U)
    (hF : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal U)
    (hsub : Damped.cell τ s ⊆ Ioc a b)
    (hw : Ioc a b ⊆ Ioc a₀ b₀)
    (hmean : ∀ φ ∈ bandTests S, m φ = -(∫ r in Damped.cell τ s, F r φ)) :
    let Z := cellSource τ s F (fun t => projectForce (H t))
    BandSource S a b (U+K) Z ∧
    ∀ φ ∈ bandTests S, (∫ t in Ioc a₀ b₀, Z t φ) = (q-m) φ :=
  ⟨cellSource_band hU hF hb (h.source S) hsub,
    cellSource_centered hU hF hb (h.source S) hsub hw hmean (fun φ _ => h.moment φ)⟩

private theorem optionRate_nonneg (hγ : 0 ≤ γ) (hR : 0 ≤ R) (hK : 0 ≤ K) : 0 ≤ optionRate γ R K := by
  have hp := primaryPeak_nonneg
  unfold optionRate
  positivity

private theorem optionRate_le (hK : R^3*K ≤ U) (γ : ℝ) :
    optionRate γ R K ≤ 24 * (2*π*(γ*primaryPeak) + 2*π*U) := by
  unfold optionRate
  gcongr

theorem option_raw_scaled (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (hγ : 0 < γ) (hτ : 0 < τ) (hR : 0 ≤ R) (hd : ∀ i, 0 < d i)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (D Q : ℝ) (o : OptionSpace ι)
    {N : ℝ≥0} (hl : LipschitzWith N (A (kind o.1))) (hN : R^3*N ≤ U) :
    RawImpulse a b (24 * (2*π*(γ*primaryPeak) + 2*π*U))
      (rawOption a b s D γ Q τ R A d o) (orbitOption hab hA hac D γ Q τ R d o) :=
  (option_raw hab hA hac hγ hτ hR hd ha hb D Q o hl).mono (optionRate_le hN γ)

end CriticalNS.Damped

end Shard_DampedOption

section Shard_DampedAdvection

/-!
# Physical Advection-Diffusion Operator

Retain the first- and second-order factors L⁻¹ and L⁻² explicitly in unit coordinates.
Short terms use only the coarse drift and its first derivative, accounting for the d⁻¹ and d⁻² losses separately.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped ENNReal Real

variable {L d B C ν r₀ t : ℝ} {f g u : Slice} {v : Velocity} {m : Torus → ℝ}

@[expose] def physicalAdvection (L : ℝ) (u f : Slice) : Slice :=
  ∑ j : Axis, (fun x => u x j) • physicalDiff L j f

@[expose] def transportPart (L ν : ℝ) (u f : Slice) : Slice :=
  physicalAdvection L u f - ν • physicalLaplace L f

theorem smooth_physicalAdvection (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ) :
    SmoothSlice (physicalAdvection L u f) :=
  smoothSlice_sum _ fun j _ => smooth_scalar_product (hu j) (smooth_physicalDiff hf L j)

theorem smooth_transportPart (hu : SmoothSlice u) (hf : SmoothSlice f) (L ν : ℝ) :
    SmoothSlice (transportPart L ν u f) :=
  (smooth_physicalAdvection hu hf L).sub ((smooth_physicalLaplace hf L).smul _)

theorem physicalAdvection_apply (L : ℝ) (u f : Slice) (x : Torus) :
    physicalAdvection L u f x = ∑ j, u x j • physicalDiff L j f x := by
  rw [physicalAdvection, Finset.sum_apply]
  rfl

theorem physicalAdvection_coord (L : ℝ) (u f : Slice) (x : Torus) (i : Axis) :
    physicalAdvection L u f x i =
      ∑ j, u x j * (L⁻¹ * partialX j (fun z => f z i) x) := by
  rw [physicalAdvection_apply]
  exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
    (fun j => u x j • physicalDiff L j f x) Finset.univ

private theorem physicalAdvection_add (hf : SmoothSlice f) (hg : SmoothSlice g) (L : ℝ) (u : Slice) :
    physicalAdvection L u (f+g) = physicalAdvection L u f + physicalAdvection L u g := by
  simp only [physicalAdvection,physicalDiff,partialSlice_add hf hg,smul_add,Finset.sum_add_distrib]

private theorem add_physicalAdvection (L : ℝ) (u f g : Slice) :
    physicalAdvection L (f+g) u = physicalAdvection L f u + physicalAdvection L g u := by
  funext x
  simp only [Pi.add_apply,physicalAdvection_apply,PiLp.add_apply,add_smul,Finset.sum_add_distrib]

private theorem transportPart_add (hf : SmoothSlice f) (hg : SmoothSlice g) (L ν : ℝ) (u : Slice) :
    transportPart L ν u (f+g) = transportPart L ν u f + transportPart L ν u g := by
  rw [transportPart,physicalAdvection_add hf hg,physicalLaplace_add hf hg,
    smul_add,transportPart,transportPart]
  abel

private theorem physicalGenerator_eq (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) :
    physicalGenerator L r₀ v t f =
      physicalAdvection L (coarseVelocity L r₀ (v t)) f + dampingTerm L r₀ v t f := by
  ext x i
  rw [Pi.add_apply,PiLp.add_apply,physicalAdvection_coord,physicalGenerator,generatorSlice_apply]
  simp only [coarseDrift_apply,PiLp.smul_apply,smul_eq_mul,← majorant_wrap,wrap_rep]
  change _ = _ + fixedDamping * (majorant L r₀ v t x * f x i)
  rw [mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem transportDiffusion_eq (ν L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) :
    transportDiffusion ν L r₀ v t f =
      transportPart L ν (coarseVelocity L r₀ (v t)) f + dampingTerm L r₀ v t f := by
  rw [transportDiffusion,physicalGenerator_eq,transportPart,physicalLaplace,
    smul_smul,div_eq_mul_inv]
  abel

private theorem sliceNorm_product_abs (hL : 0 < L) (hd : 0 ≤ d) (hm : SmoothScalar m)
    (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ x, |m x| + ∑ i, |d/L * partialX i m x| ≤ C) :
    sliceNorm L d 1 1 (m • f) ≤ ENNReal.ofReal C * sliceNorm L d 1 1 f := by
  have hmf := smooth_scalar_product hm hf
  have hi (j : List Axis) (_ : j ∈ words 1) := (smooth_partialsSlice hmf j).integrable
  have hj (j : List Axis) (_ : j ∈ words 1) := (smooth_partialsSlice hf j).integrable
  rw [sliceNorm,sliceNorm,physicalNorm_one_jetMass hL hd hi,physicalNorm_one_jetMass hL hd hj,
    ← ENNReal.ofReal_mul hC,mul_left_comm C,← integral_const_mul C]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left
    (integral_mono (jetMass_integrable _ hi) ((jetMass_integrable _ hj).const_mul _)
      (fun x => ?_)) (pow_pos hL _).le
  refine (jetMass_product hm hf _ x).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb x) (jetMass_nonneg _ _ _ _))
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (jetMass_one_le _ _ _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

private theorem advection_scalar_bound (hd : 0 ≤ d)
    (hu : ∀ x, ‖u x‖ + d * (∑ i, ‖physicalDiff L i u x‖) ≤ C) (j : Axis) (x : Torus) :
    |u x j| + ∑ i, |d/L * partialX i (fun y => u y j) x| ≤ C := by
  refine le_trans ?_ (hu x)
  rw [Finset.mul_sum,← Real.norm_eq_abs]
  refine add_le_add (PiLp.norm_apply_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [div_eq_mul_inv,mul_assoc,abs_mul,abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
    (PiLp.norm_apply_le (physicalDiff L i u x) j)) hd

private theorem sliceNorm_advection (hL : 0 < L) (hd : 0 < d) (hu : SmoothSlice u)
    (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖u x‖ + d * (∑ i, ‖physicalDiff L i u x‖) ≤ C) :
    sliceNorm L d 1 1 (physicalAdvection L u f) ≤ ENNReal.ofReal (C*d⁻¹) *
      sliceNorm L d 2 1 f := by
  rw [ENNReal.ofReal_mul hC,mul_assoc]
  refine (sliceNorm_sum_le L d 1 le_rfl
    (fun j _ => smooth_scalar_product (hu j) (smooth_physicalDiff hf L j))).trans ?_
  refine (Finset.sum_le_sum fun j _ => sliceNorm_product_abs hL hd.le (hu j)
    (smooth_physicalDiff hf L j) hC (advection_scalar_bound hd.le hb j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (sliceNorm_gradient hf hd L 1 1) _


private theorem sliceNorm_transportPart (hL : 0 < L) (hd : 0 < d) (hu : SmoothSlice u)
    (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖u x‖ + d * (∑ i, ‖physicalDiff L i u x‖) ≤ C) (ν : ℝ) :
    sliceNorm L d 1 1 (transportPart L ν u f) ≤ ENNReal.ofReal
      (C*d⁻¹ + |ν| * (d^2)⁻¹) * sliceNorm L d 3 1 f := by
  rw [transportPart,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (abs_nonneg ν),add_mul,mul_assoc (ENNReal.ofReal |ν|)]
  refine (sliceNorm_sub_le L d 1 le_rfl (smooth_physicalAdvection hu hf L)
    ((smooth_physicalLaplace hf L).smul ν)).trans (add_le_add ?_ ?_)
  · exact (sliceNorm_advection hL hd hu hf hC hb).trans
      (mul_le_mul_right (sliceNorm_mono L le_rfl (by decide : 2 ≤ 3) _ _) _)
  rw [sliceNorm_smul _ _ _ _ (smooth_physicalLaplace hf L)]
  exact mul_le_mul_right (sliceNorm_laplace hf hd L 1 le_rfl) _

@[expose] def coarseCost (B d r₀ : ℝ) :=
  8 * (3/π)^3 * √B / r₀ * (1+d/r₀)

private theorem coarseCost_nonneg (hd : 0 ≤ d) (h₀ : 0 < r₀) (B : ℝ) :
    0 ≤ coarseCost B d r₀ := by unfold coarseCost; positivity

private theorem coarseCost_bound (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀)
    (hu : SmoothSlice u) (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) (x : Torus) :
    ‖coarseVelocity L r₀ u x‖ + d * (∑ i, ‖physicalDiff L i (coarseVelocity L r₀ u) x‖)
      ≤ coarseCost B d r₀ := by
  have hv := coarse_LInf hL h₀ hu hΔ [] x
  have hg := Finset.sum_le_sum (s := Finset.univ) fun j _ => coarse_LInf hL h₀ hu hΔ [j] x
  simp only [physicalPartial_singleton,physicalPartial_nil] at hv hg
  refine (add_le_add hv (mul_le_mul_of_nonneg_left hg hd)).trans_eq ?_
  simp only [List.length_cons,List.length_nil,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,coarseCost]
  norm_num
  field_simp
  ring

private theorem short_transport_exact {C : ℝ} (hL : 0 < L) (hd : 0 < d) (h₀ : 0 < r₀)
    (hB : 0 < B) (hu : SmoothSlice u) (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B)
    (hf : SmoothSlice f) (h : sliceNorm L d 3 1 f ≤ ENNReal.ofReal (C * Scale.τ B * d)) :
    sliceNorm L d 1 1 (transportPart L (√B)⁻¹ (coarseVelocity L r₀ u) f) ≤
      ENNReal.ofReal (C * (coarseCost B d r₀ + (√B)⁻¹*d⁻¹) * Scale.τ B) := by
  have hc := coarseCost_nonneg hd.le h₀ B
  refine (sliceNorm_transportPart hL hd (smooth_coarse hL r₀ u) hf hc
    (coarseCost_bound hL hd.le h₀ hu hΔ) _).trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),abs_of_nonneg (by positivity : 0 ≤ (√B)⁻¹)]
  congr 1
  field_simp

private theorem short_transport_scale (hB : 0 < B) (hd : 0 < d) (C : ℝ) :
    C * (coarseCost B d (coarseRadius B d) + (√B)⁻¹*d⁻¹) * Scale.τ B =
      C * (8 * (3 / π) ^ 3 * (1 + B ^ (-(1 - Scale.α))) * B ^ (-(2 - Scale.α)) + (B ^ 2)⁻¹) * d⁻¹ := by
  have hb := Real.rpow_pos_of_pos hB (1 - Scale.α)
  have hs := Real.sqrt_pos.mpr hB
  have he : B ^ (-(2 - Scale.α)) = (B * B ^ (1 - Scale.α))⁻¹ := by
    rw [Real.rpow_neg hB.le, show (2 - Scale.α : ℝ) = 1 + (1 - Scale.α) by ring, Real.rpow_add hB,
      Real.rpow_one]
  rw [coarseCost, coarseRadius, Scale.τ, he, Real.rpow_neg hB.le]
  field_simp
  rw [Real.sq_sqrt hB.le]
  ring

end CriticalNS.Damped

end Shard_DampedAdvection

section Shard_LerayBandCost

/-! Projection endpoints on a single band, with constants expressed in terms of Euclidean kernel moments of the unit band.
The raw-field and physical-curl bounds take their minimum independently on each band. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped
open scoped Real FourierTransform

variable {r d D U W : ℝ} {v : Slice}

@[expose] def lerayBandCost : ℝ :=
  kernelMoment bandProfile 0 +
    ∑ i : Axis, ∑ j : Axis, kernelMoment (derivsProfile [i,j] (greenProfile bandProfile)) 0

@[expose] def curlBandCost : ℝ :=
  ∑ i : Axis, kernelMoment (derivsProfile [i] (greenProfile bandProfile)) 0

theorem lerayBandCost_nonneg : 0 ≤ lerayBandCost :=
  add_nonneg (kernelMoment_nonneg _ _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => kernelMoment_nonneg _ _)

theorem curlBandCost_nonneg : 0 ≤ curlBandCost :=
  Finset.sum_nonneg fun _ _ => kernelMoment_nonneg _ _

private theorem lerayMajorant_band_bound (hr : 0 < r) :
    (∫ x, lerayMajorant (bandSymbol r) x ∂dx) ≤ lerayBandCost := by
  have hm := finite_bandSymbol hr
  have hi (i j : Axis) := ((hm.green.deriv j).deriv i).integrable_abs_kernel
  have hs (i : Axis) := integrable_finsetSum Finset.univ fun j _ => hi i j
  simp only [lerayMajorant]
  rw [integral_add hm.integrable_abs_kernel (integrable_finsetSum Finset.univ fun i _ => hs i),
    integral_finsetSum _ (fun i _ => hs i)]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · simpa only [kernelMoment,pow_zero,mul_one,one_mul] using integral_abs_band hr
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_le_sum fun j _ => (green_band_kernel_L1 hr [i,j]).trans_eq (by
    simp only [List.length_cons,List.length_nil]
    field_simp
    ring)

private theorem potentialMajorant_band_bound (hr : 0 < r) :
    (∫ x, potentialMajorant (bandSymbol r) x ∂dx) ≤ curlBandCost * r := by
  have hm := finite_bandSymbol hr
  simp only [potentialMajorant,curlBandCost]
  rw [integral_finsetSum _ (fun i _ => (hm.green.deriv i).integrable_abs_kernel),Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (green_band_kernel_L1 hr [i]).trans_eq (by
    simp only [List.length_cons,List.length_nil]
    field_simp
    ring)

@[expose] def lerayBandPrice (d U W : ℝ) := min (lerayBandCost * U) (curlBandCost * d * W)

private theorem lerayBandPrice_nonneg (hd : 0 ≤ d) (hu : 0 ≤ U) (hw : 0 ≤ W) :
    0 ≤ lerayBandPrice d U W :=
  le_min (mul_nonneg lerayBandCost_nonneg hu) (mul_nonneg (mul_nonneg curlBandCost_nonneg hd) hw)

private theorem priorBand_leray_via_curl (hD : 0 < D) (hv : SmoothSlice v) (i : ℕ) :
    priorBand D i (leray v) =
      vectorPotential (vectorMultiplier (bandSymbol (wavelength D i / D)) (curlX v)) := by
  rw [(finite_bandSymbol (div_pos (wavelength_pos hD i) hD)).vectorPotential_vector
    (smooth_curlX hv),vectorPotential_curlX hv]
  rfl

theorem priorBand_leray_mass (hD : 0 < D) (hv : SmoothSlice v) (i : ℕ) :
    physicalL1 D (priorBand D i (leray v)) ≤
      lerayBandPrice (wavelength D i) (physicalL1 D v) (physicalL1 D (physicalCurl D v)) := by
  have hr := div_pos (wavelength_pos hD i) hD
  have hm := finite_bandSymbol hr
  apply le_min
  · rw [priorBand,← hm.leray_vector hv,← hm.vectorDensity_dx hv.integrable,physicalL1,physicalL1]
    refine (mul_le_mul_of_nonneg_left ((hm.integral_leray (bandSymbol_zero _) hv.integrable).trans
      (mul_le_mul_of_nonneg_right (lerayMajorant_band_bound hr)
        (integral_nonneg fun _ => norm_nonneg _))) (by positivity : 0 ≤ D^3)).trans_eq ?_
    ring
  · have hc := (smooth_curlX hv).integrable
    rw [priorBand_leray_via_curl hD hv,← hm.vectorDensity_dx hc,physicalL1,physicalCurl,
      physicalL1_smul,abs_of_pos (inv_pos.mpr hD)]
    refine (mul_le_mul_of_nonneg_left ((hm.integral_potential hc).trans
      (mul_le_mul_of_nonneg_right (potentialMajorant_band_bound hr)
        (integral_nonneg fun _ => norm_nonneg _))) (by positivity : 0 ≤ D^3)).trans_eq ?_
    field_simp

theorem priorBand_leray_point (hD : 0 < D) (hv : SmoothSlice v)
    (hu : ∀ x, ‖v x‖ ≤ U) (hw : ∀ x, ‖physicalCurl D v x‖ ≤ W) (i : ℕ) (x : Torus) :
    ‖priorBand D i (leray v) x‖ ≤ lerayBandPrice (wavelength D i) U W := by
  have hr := div_pos (wavelength_pos hD i) hD
  have hm := finite_bandSymbol hr
  have hU := (norm_nonneg _).trans (hu 0)
  have hW := (norm_nonneg _).trans (hw 0)
  apply le_min
  · rw [priorBand,← hm.leray_vector hv]
    exact (hm.norm_leray_of_bound (bandSymbol_zero _) hv.integrable (ae_of_all _ hu) x).trans
      (mul_le_mul_of_nonneg_right (lerayMajorant_band_bound hr) hU)
  · have h (y : Torus) : ‖curlX v y‖ ≤ D * W := by
      have hh := hw y
      rw [physicalCurl,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le,
        inv_mul_le_iff₀ hD] at hh
      exact hh
    rw [priorBand_leray_via_curl hD hv]
    refine ((hm.norm_potential_of_bound (smooth_curlX hv).integrable (ae_of_all _ h) x).trans
      (mul_le_mul_of_nonneg_right (potentialMajorant_band_bound hr) (mul_nonneg hD.le hW))).trans_eq ?_
    field_simp

theorem priorBand_zero_low (hD : 0 < D) (v : Slice) {i : ℕ} (hi : i < 2) :
    priorBand D i v = 0 := by
  have hr : 1 ≤ π * (wavelength D i / D) := by
    rw [wavelength,show D / 2^i / D = (2^i)⁻¹ by field_simp]
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i ≤ 1 by omega)).trans
      ((pow_one _).le.trans Real.two_le_pi)
  rw [priorBand,bandSymbol_empty hr]
  ext x j
  simp [vectorMultiplier,scalarMultiplier,realSynthesis,synthesis]
end CriticalNS.Fourier

end Shard_LerayBandCost

section Shard_DampedSelected

/-!
# From Actual Options to Jump-Free Correction Potentials

A single selection within the support simultaneously provides long-term cancellation, pre-projection cell total variation, short-term sources,
time primitives for all spatial partial derivatives, and raw sources after physical curl.
Means are taken under the original probability law, unaltered by finitization.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter
open scoped ENNReal

variable {o q : ℤ} {L ℓ B A U K a b c p : ℝ} {s : ℤ → ℝ} {v : Velocity}
    {F : ℝ → Residual}
    {X : ↥(Finset.Ico o q) → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)] [∀ j, SecondCountableTopology (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, OpensMeasurableSpace (X j)]
    {ν : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (ν j)]
    {G : ∀ j, X j → Residual} {V : ∀ j, X j → ℝ → RawForce}

@[expose] def lowerEdge (B s : ℝ) := s - 2*Scale.τ B/3
@[expose] def upperEdge (B s : ℝ) := s + 2*Scale.τ B/3

@[expose] def selectedSource {I : Finset ℤ} {X : ↥I → Type}
    (B : ℝ) (s : ℤ → ℝ) (F : ℝ → Residual) (V : ∀ j, X j → ℝ → RawForce)
    (k : ∀ j, X j) (j : ↥I) :=
  cellSource (Scale.τ B) (s j) F (fun t => projectForce (V j (k j) t))

theorem select_primitive (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hU : 0 ≤ U)
    (hF : ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal U)
    (hgrid : ∀ᵐ t, (∀ j : ↥(Finset.Ico o q), t ∉ cell (Scale.τ B) (s j)) → F t = 0)
    (hcont : ∀ j (φ : SpatialTest), Continuous fun x => G j x φ)
    (hf : ∀ j x, x ∈ (ν j).support → forceNorm (G j x) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j x, x ∈ (ν j).support → stressNorm L (G j x) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hraw : ∀ j x, x ∈ (ν j).support →
      RawImpulse (lowerEdge B (s j)) (upperEdge B (s j)) K (V j x) (G j x))
    (hmean : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ x, G j x φ ∂ν j) = -(∫ r in cell (Scale.τ B) (s j), F r φ)) :
    let I := Finset.Ico o q
    let G₀ := fun j x => G j x - meanResidual (ν j) (G j) (hcont j)
    ∃ k : ∀ j, X j,
      (∀ j, k j ∈ (ν j).support) ∧
      (∀ j : ↥I, RawImpulse (lowerEdge B (s j)) (upperEdge B (s j)) K (V j (k j)) (G j (k j))) ∧
      (∀ j, forceNorm (G₀ j (k j)) ≤ ENNReal.ofReal (2*A*Scale.τ B)) ∧
      (∀ j, stressNorm L (G₀ j (k j)) ≤ ENNReal.ofReal (2*A*Scale.τ B)) ∧
      ∃ h : ∀ j : ↥I, BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j))
        (U + K) (selectedSource B s F V k j), ∀ w : Bands L ℓ,
      let hd := wavelength_pos hL w
      let d := wavelength L w
      let Y := selectedInput (dyadicInput hL ℓ B s G₀) k w
      let Z := selectedSource B s F V k
      let r₀ := coarseRadius B d
      JointBound o q L ℓ B (2*A) p hc' v a b s w Y ∧
      (∀ᵐ t, L⁻¹ • curlX (bandSourceSum hd hL Z t) =
        residualBand hd hL (F t) + residualBand hd hL (∑ j : ↥I, projectForce (V j (k j) t))) ∧
      (∀ T l x,
        TimePrimitive (fun t => partialsSlice l
          (correctedPotential hd hL r₀ v a b s (timeWeights T s) Y h t) x)
          (fun t => partialsSlice l
            (correctedSlope hd hL (√B)⁻¹ r₀ v a b s (timeWeights T s) Y Z t) x) a b) := by
  intro I G₀
  obtain ⟨k,hk,hf',hM',hj⟩ := select_supported hv hB hL hℓ hA hp hc hc' hs hm hcont hf hM
  have hτ := Scale.τ_pos (zero_lt_one.trans_le hB)
  have hr (j : ↥I) := hraw j (k j) (hk j)
  have he (j : ↥I) := (hr j).cell hU hF hb (cell_sub_enlarged hτ.le (s j))
    (hw j) (m := meanResidual (ν j) (G j) (hcont j)) (hmean j)
  let h (j : ↥I) := (he j).1
  refine ⟨k,hk,hr,hf',hM',h,fun w => ?_⟩
  have h₁ := hsp.curl_cellSource (wavelength_pos hL w) hL hgrid
    (μ := fun j t => projectForce (V j (k j) t)) h
  have h₂ := selectedInput_jump (G := G₀) hL hℓ B s k h (a := a) (b := b)
    (fun j => (he j).2) w
  exact ⟨hj w,h₁,fun T l x => (hj w).primitive hv hB hL hℓ hs h h₂ T l x⟩

end CriticalNS.Damped

end Shard_DampedSelected

section Shard_WindowPrice

/-! The normalized amplitude of the compensatory orbit satisfies |A| ≤ H/τ and Lip(A) ≤ U/τ². Force bounds use U
and stress bounds use H²; both are integrated over window length 4τ/3, whereas pointwise atomic bounds carry no window length. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Directions
open scoped NNReal ENNReal

variable {τ γ Q r a b H U : ℝ} {A : ℝ → ℝ}

@[expose] def orbitForce (γ U : ℝ) := 24 * (2*π*γ*primaryVariation + 2*π*(4/3)*U)
@[expose] def orbitStress (γ Q H : ℝ) := 24 * (2*π*γ*travel Q*c₂ + 2*π*(4/3)*H^2)

theorem orbitForce_nonneg (hg : 0 ≤ γ) (hU : 0 ≤ U) : 0 ≤ orbitForce γ U := by
  have h := primaryVariation_nonneg
  unfold orbitForce
  positivity

private theorem orbitStress_nonneg (hg : 0 ≤ γ) (Q H : ℝ) : 0 ≤ orbitStress γ Q H := by
  have h := travel_pos Q
  have h' := c₂_pos
  unfold orbitStress
  positivity

theorem radius_rate_eq (ht : 0 < τ) (hr : r^3 = τ^2) (hU : 0 ≤ U) :
    r^3 * (↑(U / τ^2).toNNReal : ℝ) = U := by
  rw [hr,Real.coe_toNNReal _ (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem window_price (ht : 0 < τ) (hab : a ≤ b) (hwidth : b-a ≤ 4*τ/3)
    (hr : r^3 = τ^2) (hU : 0 ≤ U)
    (hA : LipschitzWith (U/τ^2).toNNReal A) (hb : ∀ t ∈ Ioc a b, |A t| ≤ H/τ)
    (γ Q : ℝ) :
    forcePrice γ τ r a b A ≤ orbitForce γ U * τ ∧
    stressPrice γ Q τ r a b A ≤ orbitStress γ Q H * τ := by
  obtain ⟨hf,hs⟩ := scaled_window_integrals ht hab hwidth hr hA hb
  rw [Real.coe_toNNReal _ (by positivity),
      show 4/3*τ^3*(U/τ^2) = 4/3*τ*U by field_simp] at hf
  unfold forcePrice stressPrice orbitForce orbitStress
  constructor
  · linarith [mul_le_mul_of_nonneg_left hf Real.pi_pos.le]
  · linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]


end CriticalNS.Scheme

end Shard_WindowPrice

section Shard_LambForm

/-! Vorticity formulation of the advection term. A componentwise formula for two arbitrary fields simultaneously yields both quadratic and mixed terms; the identity itself requires no divergence condition. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

open Damped Bogovskii

variable {u v : Slice} {D : ℝ}

@[expose] def lamb (D : ℝ) (u v : Slice) : Slice := fun x => D⁻¹ • crossVec (curlX u x) (v x)

theorem lamb_smooth (hu : SmoothSlice u) (hv : SmoothSlice v) (D : ℝ) :
    SmoothSlice (lamb D u v) := by
  intro i
  simp only [lamb,PiLp.smul_apply,smul_eq_mul,cross_coord]
  exact ContDiff.mul contDiff_const
    (ContDiff.sub (ContDiff.mul (smooth_curlX hu _) (hv _))
      (ContDiff.mul (smooth_curlX hu _) (hv _)))

theorem lamb_orthogonal (D : ℝ) (u v : Slice) (x : Torus) : ⟪v x,lamb D u v x⟫ = 0 := by
  rw [lamb,real_inner_smul_right,real_inner_comm,cross_inner_cyclic]
  have hz : crossVec (v x) (v x) = 0 := by
    ext i
    rw [cross_coord,mul_comm,sub_self,PiLp.zero_apply]
  rw [hz,inner_zero_right,mul_zero]

private theorem lamb_coord (D : ℝ) (u v : Slice) (x : Torus) (i : Axis) :
    physicalAdvection D v u x i = lamb D u v x i +
      D⁻¹ * ∑ j, v x j * partialX i (fun z => u z j) x := by
  have h₁ : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have h₂ : i + 1 + 2 = i := by rw [add_assoc, show (1+2 : Axis) = 0 from rfl, add_zero]
  have h₃ : i + 2 + 1 = i := by rw [add_assoc, show (2+1 : Axis) = 0 from rfl, add_zero]
  have h₄ : i + 2 + 2 = i + 1 := by rw [add_assoc]; rfl
  simp only [physicalAdvection_coord,lamb,PiLp.smul_apply,smul_eq_mul,cross_coord,
    curlX_apply,sum_cyclic i,h₁,h₂,h₃,h₄]
  ring

@[expose] def scalarProduct (u v : Slice) (x : Torus) := ∑ j, u x j * v x j

theorem scalarProduct_smooth (hu : SmoothSlice u) (hv : SmoothSlice v) :
    SmoothScalar (scalarProduct u v) :=
  ContDiff.sum (fun j _ => ContDiff.mul (hu j) (hv j))

private theorem scalarProduct_partial (hu : SmoothSlice u) (hv : SmoothSlice v) (i : Axis) (x : Torus) :
    partialX i (scalarProduct u v) x =
      ∑ j, (partialX i (fun z => u z j) x * v x j + u x j * partialX i (fun z => v z j) x) := by
  unfold scalarProduct
  rw [partialX_sum _ (g := fun j x => u x j * v x j)
    (fun j _ => ContDiff.mul (hu j) (hv j))]
  exact Finset.sum_congr rfl fun j _ => partialX_mul (hu j) (hv j) i x

private theorem mixed_lamb (hu : SmoothSlice u) (hv : SmoothSlice v) (D : ℝ) :
    physicalAdvection D u v + physicalAdvection D v u =
      lamb D u v + lamb D v u + D⁻¹ • gradientX (scalarProduct u v) := by
  ext x i
  simp only [Pi.add_apply,PiLp.add_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,
    lamb_coord,gradientX,scalarProduct_partial hu hv,Finset.sum_add_distrib]
  rw [show (∑ j, partialX i (fun z => u z j) x * v x j) =
    ∑ j, v x j * partialX i (fun z => u z j) x from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem advection_lamb (hu : SmoothSlice u) (D : ℝ) :
    physicalAdvection D u u = lamb D u u + (D⁻¹/2) • gradientX (scalarProduct u u) := by
  have h := mixed_lamb hu hu D
  ext x i
  have he := congrArg (fun f : Slice => f x i) h
  simp only [Pi.add_apply,PiLp.add_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul] at he ⊢
  linarith


end CriticalNS.Fourier

end Shard_LambForm

section Shard_LerayPrice

/-! Sum the bandwise costs shared by the two Leray endpoints.
The first two bands are empty, and for any cutoff N the geometric sum starts from the first active wavelength. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Damped Filter

variable {D r U W : ℝ}

@[expose] def lerayEntry (D U W : ℝ) (i : ℕ) :=
  if i < 2 then 0 else lerayBandPrice (wavelength D i) U W

@[expose] def lerayPrice (D U W : ℝ) := ∑' i, lerayEntry D U W i

@[expose] def lerayTail (D U W : ℝ) (N i : ℕ) :=
  ((N - max i 2 : ℕ) : ℝ) * (lerayBandCost * U) +
    2 * wavelength D (max N (max i 2)) * (curlBandCost * W)

private theorem lerayEntry_nonneg (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) (i : ℕ) :
    0 ≤ lerayEntry D U W i := by
  unfold lerayEntry
  split
  · exact le_rfl
  exact lerayBandPrice_nonneg (wavelength_pos hD i).le hU hW

private theorem lerayPrice_nonneg (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    0 ≤ lerayPrice D U W := tsum_nonneg (lerayEntry_nonneg hD hU hW)

private theorem lerayTail_nonneg (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) (N i : ℕ) :
    0 ≤ lerayTail D U W N i := by
  have hc := lerayBandCost_nonneg
  have hb := curlBandCost_nonneg
  have hh := wavelength_pos hD (max N (max i 2))
  unfold lerayTail
  positivity

private theorem lerayEntry_le_sub (D U W : ℝ) (N i : ℕ) :
    lerayEntry D U W i ≤ lerayTail D U W N i - lerayTail D U W N (i+1) := by
  unfold lerayEntry lerayTail
  by_cases hi : i < 2
  · rw [ite_eq_left hi,max_eq_right hi.le,max_eq_right (show i+1 ≤ 2 from hi),sub_self]
  rw [ite_eq_right hi,max_eq_left (le_of_not_gt hi),max_eq_left (by omega : 2 ≤ i+1)]
  by_cases h : i < N
  · rw [max_eq_left h.le,max_eq_left h,show N-i = N-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    exact (min_le_left _ _).trans_eq (by ring)
  · rw [max_eq_right (le_of_not_gt h),max_eq_right (by omega : N ≤ i+1),
      Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.sub_eq_zero_of_le (by omega : N ≤ i+1),
      wavelength_succ]
    exact (min_le_right _ _).trans_eq (by ring)

private theorem lerayEntry_sum_le (D U W : ℝ) (N k : ℕ) :
    (∑ i ∈ Finset.range k, lerayEntry D U W i) ≤ lerayTail D U W N 0 - lerayTail D U W N k :=
  (Finset.sum_le_sum fun i _ => lerayEntry_le_sub D U W N i).trans_eq
    (Finset.sum_range_sub' (lerayTail D U W N) k)

theorem summable_lerayEntry (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    Summable (lerayEntry D U W) :=
  summable_of_sum_range_le (c := lerayTail D U W 0 0) (lerayEntry_nonneg hD hU hW)
    fun k => (lerayEntry_sum_le D U W 0 k).trans (sub_le_self _ (lerayTail_nonneg hD hU hW _ _))

private theorem lerayPrice_le_split (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) (N : ℕ) :
    lerayPrice D U W ≤ ((N-2 : ℕ) : ℝ) * (lerayBandCost * U) +
      2 * wavelength D (max N 2) * (curlBandCost * W) := by
  apply le_of_tendsto ((summable_lerayEntry hD hU hW).hasSum.tendsto_sum_nat)
  exact Eventually.of_forall fun k =>
    (lerayEntry_sum_le D U W N k).trans (sub_le_self _ (lerayTail_nonneg hD hU hW _ _))

private theorem wavelength_retained_card_lt (hD : 0 < D) (hr : 0 < r) :
    wavelength D (retained D r).card < r := by
  by_contra! h
  have hs : Finset.range ((retained D r).card+1) ⊆ retained D r := fun i hi =>
    (mem_retained hr).mpr (h.trans ((wavelength_strictAnti hD).antitone
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
  have hh := Finset.card_le_card hs
  rw [Finset.card_range] at hh
  omega

@[expose] def lerayLog (D r U W : ℝ) := (1 + Real.log (D/r) / Real.log 2) * (lerayBandCost * U) +
  2 * r * (curlBandCost * W)

theorem lerayPrice_le_log (hr : 0 < r) (hrD : r ≤ D) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    lerayPrice D U W ≤ lerayLog D r U W := by
  have hD := hr.trans_le hrD
  refine (lerayPrice_le_split hD hU hW (retained D r).card).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans
      (retained_card_log hr hrD)) (mul_nonneg lerayBandCost_nonneg hU)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (((wavelength_strictAnti hD).antitone (le_max_left _ _)).trans
        (wavelength_retained_card_lt hD hr).le) (by norm_num)) (mul_nonneg curlBandCost_nonneg hW)

private theorem lerayEntry_mono (hD : 0 < D) {U' W' : ℝ} (hU : U ≤ U') (hW : W ≤ W') (i : ℕ) :
    lerayEntry D U W i ≤ lerayEntry D U' W' i := by
  unfold lerayEntry
  split
  · exact le_rfl
  exact min_le_min (mul_le_mul_of_nonneg_left hU lerayBandCost_nonneg)
    (mul_le_mul_of_nonneg_left hW (mul_nonneg curlBandCost_nonneg (wavelength_pos hD i).le))

theorem lerayPrice_mono (hD : 0 < D) {U' W' : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hu : U ≤ U') (hw : W ≤ W') : lerayPrice D U W ≤ lerayPrice D U' W' :=
  (summable_lerayEntry hD hU hW).tsum_le_tsum (lerayEntry_mono hD hu hw)
    (summable_lerayEntry hD (hU.trans hu) (hW.trans hw))

theorem lerayPrice_le_curl (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    lerayPrice D U W ≤ D/2 * (curlBandCost * W) := by
  refine (lerayPrice_le_split hD hU hW 2).trans_eq ?_
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul,zero_add,max_self,wavelength]
  ring
end CriticalNS.Fourier

end Shard_LerayPrice

section Shard_DampedSolution

/-!
# Both Endpoints for the Full Potential and Velocity

Short terms retain the true time length and long-wave loss. Exact d-dependent constants are used in single-band bounds
and replaced by d-independent upper bounds when summing across bands.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory
open scoped ENNReal

variable {L d B γ P Q U A : ℝ} {f g : Slice}

@[expose] def shortRatio (B d : ℝ) := (B^2)⁻¹ * max ((d^2)⁻¹) d⁻¹

private theorem shortRatio_nonneg (hB : 0 < B) (hd : 0 < d) : 0 ≤ shortRatio B d := by
  unfold shortRatio
  positivity

private theorem shortRatio_eq (hB : 0 < B) (hd : 0 < d) :
    shortRatio B d * (√B * d^3 * sigma d) = Scale.τ B * d := by
  have hs := Real.sqrt_pos.mpr hB
  unfold shortRatio Scale.τ sigma
  rcases le_total d 1 with h|h
  · have he := one_le_inv₀ hd |>.mpr h
    rw [min_eq_left he,max_eq_left (by rw [← inv_pow]; exact le_self_pow₀ he (by decide))]
    field_simp
    rw [Real.sq_sqrt hB.le]
  · have he := inv_le_one_of_one_le₀ h
    rw [min_eq_right he,max_eq_right (by
      rw [← inv_pow]
      exact pow_le_of_le_one (inv_pos.mpr hd).le he (by decide))]
    field_simp
    rw [Real.sq_sqrt hB.le]

private theorem shortRatio_margin (hB : 1 ≤ B) (hγ : 0 ≤ γ) (hd : B^(-γ) ≤ d) :
    shortRatio B d ≤ B^(2*γ-2) := by
  have hB' := zero_lt_one.trans_le hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  have hi := inv_le_of_cutoff hB' hd
  have hp := Real.one_le_rpow hB hγ
  have hh : max ((d^2)⁻¹) d⁻¹ ≤ (B^γ)^2 :=
    max_le (by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hi 2)
      (hi.trans (le_self_pow₀ hp (by decide)))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (B^2)⁻¹)).trans_eq ?_
  rw [Real.rpow_sub hB', div_eq_mul_inv, mul_comm, ← Real.rpow_mul_natCast hB'.le]
  norm_num
  ring_nf
  simp

private theorem shortRatio_public (hB : 1 ≤ B) (hd : B ^ (-Scale.γ₂) ≤ d) :
    shortRatio B d ≤ B ^ (-Scale.shortRatioDecay) := by
  have h := shortRatio_margin hB Scale.γ₂_nonneg hd
  rwa [show 2 * Scale.γ₂ - 2 = -Scale.shortRatioDecay by unfold Scale.shortRatioDecay; ring] at h

@[expose] def shortConstant (U : ℝ) := bandPotentialConstant 3 * (U * (2/3))

theorem shortConstant_nonneg (hU : 0 ≤ U) : 0 ≤ shortConstant U :=
  mul_nonneg (bandPotentialConstant_pos _).le (mul_nonneg hU (by norm_num))

structure PotentialBounds (L d B P Q : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  top : sliceNorm L d 3 ∞ f ≤ ENNReal.ofReal (P * Scale.τ B * (d^2)⁻¹)
  one : sliceNorm L d 3 1 f ≤ ENNReal.ofReal (Q * (√B * d^3 * sigma d))

structure VelocityBounds (L d B P Q : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  mean : (∫ x, f x ∂dx) = 0
  solenoidal : divergenceX f = 0
  top : sliceNorm L d 2 ∞ f ≤ ENNReal.ofReal (P * Scale.τ B * (d^3)⁻¹)
  one : sliceNorm L d 2 1 f ≤ ENNReal.ofReal (Q * (√B * d^2 * sigma d))

theorem PotentialBounds.curl (h : PotentialBounds L d B P Q f) (hd : 0 < d) :
    VelocityBounds L d B P Q (physicalCurl L f) := by
  refine ⟨smooth_physicalCurl h.smooth _,physicalCurl_zero_mean h.smooth _,
    physicalCurl_divergence h.smooth _,?_,?_⟩
  · refine (sliceNorm_curl h.smooth hd L 2 le_top).trans
      ((mul_le_mul_right h.top _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hd).le]
    congr 1
    field_simp
  · refine (sliceNorm_curl h.smooth hd L 2 le_rfl).trans
      ((mul_le_mul_right h.one _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hd).le]
    congr 1
    field_simp

theorem PotentialBounds.mono (h : PotentialBounds L d B P Q f) (hB : 0 < B) (hd : 0 < d)
    {P' Q' : ℝ} (hP : P ≤ P') (hQ : Q ≤ Q') : PotentialBounds L d B P' Q' f := by
  have hτ := Scale.τ_pos hB
  have hs := sigma_pos hd
  exact ⟨h.smooth,h.top.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    h.one.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

private theorem add_short_bounds (hB : 0 < B) (hd : 0 < d) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hU : 0 ≤ U) (hf : SmoothSlice f) (hg : SmoothSlice g)
    (hft : sliceNorm L d 3 ∞ f ≤ ENNReal.ofReal (P * Scale.τ B * (d^2)⁻¹ * sigma d))
    (hfo : sliceNorm L d 3 1 f ≤ ENNReal.ofReal (Q * (√B * d^3 * sigma d)))
    (hgt : sliceNorm L d 3 ∞ g ≤ ENNReal.ofReal
      (bandPotentialConstant 3 * (U * (2*Scale.τ B/3) * (d^2)⁻¹)))
    (hgo : sliceNorm L d 3 1 g ≤ ENNReal.ofReal
      (bandPotentialConstant 3 * (U * (2*Scale.τ B/3) * d))) :
    PotentialBounds L d B (P*sigma d + shortConstant U)
      (Q + shortConstant U * shortRatio B d) (f+g) := by
  have hs := sigma_pos hd
  have hτ := Scale.τ_pos hB
  have hc := bandPotentialConstant_pos 3
  refine ⟨hf.add hg,?_,?_⟩
  · refine (sliceNorm_add_le L d 3 le_top hf hg).trans ((add_le_add hft hgt).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),shortConstant]
    congr 1
    ring
  · refine (sliceNorm_add_le L d 3 le_rfl hf hg).trans ((add_le_add hfo hgo).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul,mul_assoc (shortConstant U),
      shortRatio_eq hB hd,shortConstant]
    congr 1
    ring

variable {o q : ℤ} {p c a b t ℓ : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {Y : ℤ → ℝ → Slice} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
  {T : Option ℝ} {hc : c < 1/4} {w : Bands L ℓ}

theorem JointBound.potential (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b) (hU : 0 ≤ U)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j)) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := correctedPotential (wavelength_pos hL w) hL (coarseRadius B d)
      v a b s (timeWeights T s) Y h t
    let P := stepTopConstant (selectionP I.card B L ℓ) A p hc T
    let Q := prefixOneConstant B γ A 1 hc 3
    PotentialBounds L d B (P*sigma d + shortConstant U)
      (Q + shortConstant U * shortRatio B d) H := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  have hτ := Scale.τ_pos hB'
  obtain ⟨hf,htop⟩ := hy.top hv hB hL hℓ' hA hp ho hs hm hT ht le_rfl
  have hone := (hy.one hv hB hL hℓ hA hc₀ hs hsp T ht le_rfl).2
  simp only [sub_self,mul_zero,neg_zero,Real.exp_zero,mul_one] at htop hone
  obtain ⟨hgo,hgt⟩ := shortSum_bounds hd hL h hU hsp (ρ := 2*Scale.τ B/3)
    (by positivity) (by linarith) (fun _ => le_rfl) (fun _ => le_rfl) a b t 3
  exact add_short_bounds hB' hd (stepTopConstant_nonneg _ hA hp hc T)
    (prefixOneConstant_nonneg hB' hA zero_le_one hc₀ hc γ 3) hU hf
    (shortSum_smooth hd hL a b s h t) htop hone hgt hgo

@[expose] def potentialTop (D A p : ℝ) (hc : c < 1/4) (T : Option ℝ) (U : ℝ) :=
  stepTopConstant D A p hc T + shortConstant U

@[expose] def potentialOne (B γ A : ℝ) (hc : c < 1/4) (U : ℝ) :=
  prefixOneConstant B γ A 1 hc 3 + shortConstant U * B^(2*γ-2)

theorem potentialTop_nonneg (D : ℝ) (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4)
    (T : Option ℝ) (hU : 0 ≤ U) :
    0 ≤ potentialTop D A p hc T U :=
  add_nonneg (stepTopConstant_nonneg D hA hp hc T) (shortConstant_nonneg hU)

theorem potentialOne_nonneg (hB : 0 < B) (γ : ℝ) (hA : 0 ≤ A) (hc₀ : 0 < c)
    (hc : c < 1/4) (hU : 0 ≤ U) :
    0 ≤ potentialOne B γ A hc U :=
  add_nonneg (prefixOneConstant_nonneg hB hA zero_le_one hc₀ hc γ 3)
    (mul_nonneg (shortConstant_nonneg hU) (Real.rpow_nonneg hB.le _))

theorem JointBound.uniform (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b) (hU : 0 ≤ U)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j)) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := correctedPotential (wavelength_pos hL w) hL (coarseRadius B d)
      v a b s (timeWeights T s) Y h t
    let P := potentialTop (selectionP I.card B L ℓ) A p hc T U
    let Q := potentialOne B γ A hc U
    PotentialBounds L d B P Q H ∧ VelocityBounds L d B P Q (physicalCurl L H) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  have he := hy.potential hv hB hL hℓ hA hp hc₀ ho hs hm hsp hT ht hU h
  have hu := he.mono hB' hd
    (add_le_add (mul_le_of_le_one_right (stepTopConstant_nonneg _ hA hp hc T)
      (sigma_le_one _)) le_rfl)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (shortRatio_margin hB hγ (hℓ.trans ((mem_retained hℓ').mp w.property)))
      (shortConstant_nonneg hU)))
  exact ⟨hu,hu.curl hd⟩

end CriticalNS.Damped

end Shard_DampedSolution

section Shard_DampedError

/-!
# Error Decomposition for the Potential Equation

Diffusion commutators, cutoff, damping, and short-term advection each use true physical derivatives.
Damping is omitted from the advection generator in the potential equation, so it enters the error with a minus sign.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter
open scoped ENNReal Real

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {lo hi : ↥I → ℝ} {Z : ↥I → ℝ → Residual}
  {A U L r₀ d ν ℓ a b t B : ℝ} {v : Velocity} {S : Finset Freq}

@[expose] def potentialError (hd : 0 < d) (hL : 0 < L) (ν r₀ : ℝ) (v : Velocity)
    (a b : ℝ) (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j)) (t : ℝ) : Slice :=
  cutoffError L r₀ v a b I s ω Y t + commutatorError ν L r₀ v a b I s ω Y t -
    dampingTerm L r₀ v t (prefixSolution L r₀ v a b I s ω Y t t) +
    transportPart L ν (coarseVelocity L r₀ (v t)) (shortSum hd hL a b s h t)

theorem potential_equation (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j)) :
    correctedSlope hd hL ν r₀ v a b s ω Y Z t +
      transportPart L ν (coarseVelocity L r₀ (v t)) (correctedPotential hd hL r₀ v a b s ω Y h t) =
    potentialError hd hL ν r₀ v a b s ω Y h t - bandSourceSum hd hL Z t := by
  rw [correctedSlope, prefixSlope,transportDiffusion_eq,correctedPotential,potentialError,
    transportPart_add (smooth_prefixSolution hL h₀ hv ht hs hY ω) (shortSum_smooth hd hL a b s h t)]
  abel

private theorem smooth_dampingTerm {f : Slice} (hL : 0 < L) (r₀ : ℝ) (v : Velocity)
    (t : ℝ) (hf : SmoothSlice f) : SmoothSlice (dampingTerm L r₀ v t f) :=
  (smooth_scalar_product (majorant_smooth hL r₀ v t) hf).smul _

theorem smooth_potentialError (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j)) :
    SmoothSlice (potentialError hd hL ν r₀ v a b s ω Y h t) := by
  have he : SmoothSlice (cutoffError L r₀ v a b I s ω Y t) :=
    smooth_prefixSolution hL h₀ hv ht hs hY _
  have hc := smooth_commutatorError hL h₀ hv ht hs hY ω ν
  have hk := smooth_dampingTerm hL r₀ v t (smooth_prefixSolution hL h₀ hv ht hs hY ω)
  have hr := smooth_transportPart (smooth_coarse hL r₀ (v t)) (shortSum_smooth hd hL a b s h t) L ν
  exact ((he.add hc).sub hk).add hr

private theorem sliceNorm_error (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j)) :
    sliceNorm L d 1 1 (potentialError hd hL ν r₀ v a b s ω Y h t) ≤
      sliceNorm L d 1 1 (cutoffError L r₀ v a b I s ω Y t) +
      sliceNorm L d 1 1 (commutatorError ν L r₀ v a b I s ω Y t) +
      sliceNorm L d 1 1 (dampingTerm L r₀ v t (prefixSolution L r₀ v a b I s ω Y t t)) +
      sliceNorm L d 1 1
        (transportPart L ν (coarseVelocity L r₀ (v t)) (shortSum hd hL a b s h t)) := by
  have he : SmoothSlice (cutoffError L r₀ v a b I s ω Y t) :=
    smooth_prefixSolution hL h₀ hv ht hs hY _
  have hc := smooth_commutatorError hL h₀ hv ht hs hY ω ν
  have hk := smooth_dampingTerm hL r₀ v t (smooth_prefixSolution hL h₀ hv ht hs hY ω)
  have hr := smooth_transportPart (smooth_coarse hL r₀ (v t)) (shortSum_smooth hd hL a b s h t) L ν
  exact (sliceNorm_add_le L d 1 le_rfl ((he.add hc).sub hk) hr).trans (add_le_add
    ((sliceNorm_sub_le L d 1 le_rfl (he.add hc) hk).trans
      (add_le_add (sliceNorm_add_le L d 1 le_rfl he hc) le_rfl)) le_rfl)

@[expose] def shortTransportRate (B U : ℝ) := shortConstant U *
  (8 * (3 / π) ^ 3 * (1 + B ^ (-(1 - Scale.α))) * B ^ (-(2 - Scale.α)) + (B ^ 2)⁻¹)

theorem shortTransportRate_nonneg (hB : 0 < B) (hU : 0 ≤ U) :
    0 ≤ shortTransportRate B U :=
  mul_nonneg (shortConstant_nonneg hU) (by positivity)

private theorem shortSum_transport (hd : 0 < d) (hL : 0 < L) (hB : 1 ≤ B)
    (hU : 0 ≤ U)
    (h : ∀ j : ↥I, BandSource S (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hsp : Spaced I s (Scale.τ B))
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) (a b : ℝ) :
    sliceNorm L d 1 1 (transportPart L (√B)⁻¹ (coarseVelocity L (coarseRadius B d) (v t))
      (shortSum hd hL a b s h t)) ≤ ENNReal.ofReal (shortTransportRate B U * d⁻¹) := by
  have hB' := zero_lt_one.trans_le hB
  have hτ := Scale.τ_pos hB'
  have hh := (shortSum_bounds hd hL h hU hsp (ρ := 2*Scale.τ B/3)
    (by positivity) (by linarith) (fun _ => le_rfl) (fun _ => le_rfl) a b t 3).1
  rw [show bandPotentialConstant 3 * (U * (2*Scale.τ B/3) * d) = shortConstant U * Scale.τ B * d by
    unfold shortConstant; ring] at hh
  refine (short_transport_exact hL hd (hd.trans_le (coarseRadius_ge hB hd)) hB' hv hΔ
    (shortSum_smooth hd hL a b s h t) hh).trans_eq ?_
  rw [short_transport_scale hB' hd]
  rfl


section Joint

variable {o q : ℤ} {γ c p z : ℝ} {hc : c < 1/4} {w : Bands L ℓ}
    {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
    {T : Option ℝ}

@[expose] def errorRate (B d U R C W D : ℝ) : ℝ :=
  R + (C*W + D) * commutatorScale B d (3/2) + shortTransportRate B U * d⁻¹

private theorem errorRate_nonneg (hB : 0 < B) (hd : 0 < d) (hU : 0 ≤ U) {R C W D : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hW : 0 ≤ W) (hD : 0 ≤ D) :
    0 ≤ errorRate B d U R C W D := by
  have hh := shortTransportRate_nonneg hB hU
  have hσ := sigma_pos hd
  unfold errorRate commutatorScale
  positivity

theorem JointBound.error (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b) (hU : 0 ≤ U)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B)
    {R : ℝ} (hR : 0 ≤ R)
    (hcut : sliceNorm L (wavelength L w) 1 1 (cutoffError L
      (coarseRadius B (wavelength L w)) v a b (Finset.Ico o q) s (timeWeights T s) Y t)
      ≤ ENNReal.ofReal R) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := potentialError (wavelength_pos hL w) hL (√B)⁻¹ (coarseRadius B d)
      v a b s (timeWeights T s) Y h t
    let P := selectionP I.card B L ℓ
    let C := selectedCommutatorConstant B γ P A p hc T z
    let W := heatWindow d (√B)⁻¹ ((2*p+c)/3) a t
    let D := selectedDampingConstant B γ d P A p hc T z
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal (errorRate B d U R C W D) := by
  let d := wavelength L w
  let P := selectionP (Finset.Ico o q).card B L ℓ
  have hd : 0 < d := wavelength_pos hL w
  have hB' := zero_lt_one.trans_le hB
  have h₀ := hd.trans_le (coarseRadius_ge hB hd)
  have hΔt := hΔ t ⟨ht.1,le_rfl⟩
  have he := sliceNorm_error hd hL h₀ hv.continuous ht hs (fun j hj => (hy.1 j hj).smooth hd hL t)
    (timeWeights T s) (√B)⁻¹ h
  have hco := hy.commutator hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hΔ
  have hda := hy.damping hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hΔt
  have hsh := shortSum_transport hd hL hB hU h hsp (hv.smooth t ht) hΔt a b
  refine he.trans ((add_le_add (add_le_add (add_le_add hcut hco) hda) hsh).trans_eq ?_)
  have hW := heatWindow_nonneg (by positivity : 0 < (2*p+c)/3) hd
    (by positivity : 0 < (√B)⁻¹) ht.1
  have hC := selectedCommutatorConstant_nonneg hB' hA hp hc₀ hc hz γ P T
  have hD := selectedDampingConstant_nonneg hB hd hA hp hc₀ hc hz γ P T
  have hK := shortTransportRate_nonneg hB' hU
  have hS : 0 ≤ commutatorScale B d (3/2) := by
    have hs' := sigma_pos hd
    unfold commutatorScale
    positivity
  rw [← ENNReal.ofReal_add hR (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),errorRate]
  congr 1
  ring

end Joint
end CriticalNS.Damped

end Shard_DampedError
