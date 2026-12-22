module

public import CriticalNS.Correction.DampedProduct
public import CriticalNS.Correction.DampedCell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 物理旋度和拉普拉斯算子的带权代价

按首方向分割非空偏导字，方向和不再另乘维数因子。
卷积前后的带宽均不参与此估计，允许任意光滑的输运终值。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped ENNReal

variable {L d : ℝ} {k : ℕ} {q : ℝ≥0∞} {f g : Slice}

def physicalDiff (L : ℝ) (j : Axis) (f : Slice) : Slice := L⁻¹ • partialSlice j f
def physicalCurl (L : ℝ) (f : Slice) : Slice := L⁻¹ • curlX f
def physicalLaplace (L : ℝ) (f : Slice) : Slice := (L^2)⁻¹ • laplacianSlice f

theorem smooth_physicalDiff (hf : SmoothSlice f) (L : ℝ) (j : Axis) :
    SmoothSlice (physicalDiff L j f) := (smooth_partialSlice hf j).smul _

theorem smooth_physicalCurl (hf : SmoothSlice f) (L : ℝ) : SmoothSlice (physicalCurl L f) :=
  (smooth_curlX hf).smul _

theorem smooth_physicalLaplace (hf : SmoothSlice f) (L : ℝ) :
    SmoothSlice (physicalLaplace L f) := (smooth_laplacianSlice hf).smul _

theorem physicalPartial_singleton (L : ℝ) (i : Axis) (f : Slice) :
    physicalPartial L [i] f = physicalDiff L i f := by simp [physicalPartial, physicalDiff]

theorem partialsSlice_partialSlice (hf : SmoothSlice f) (l : List Axis) (i : Axis) :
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

theorem sliceNorm_add_le (L d : ℝ) (k : ℕ) (hq : 1 ≤ q)
    (hf : SmoothSlice f) (hg : SmoothSlice g) :
    sliceNorm L d k q (f+g) ≤ sliceNorm L d k q f + sliceNorm L d k q g := by
  simp only [sliceNorm,physicalNorm,partialsSlice_add hf hg,smul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (eLpNorm_add_le hq) _

theorem sliceNorm_sub_le (L d : ℝ) (k : ℕ) (hq : 1 ≤ q)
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

theorem sliceNorm_gradient_eq (hf : SmoothSlice f) (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) :
    sliceNorm L d (k+1) q f = eLpNorm f q (boxVolume L⁻¹) +
      ENNReal.ofReal d * ∑ j, sliceNorm L d k q (physicalDiff L j f) := by
  simp only [sliceNorm_eq, words_succ_sum, List.length_nil,pow_zero,one_mul,physicalPartial_nil,
    List.length_cons,pow_succ',mul_assoc,Finset.mul_sum,physicalPartial_diff hf]


theorem sliceNorm_gradient (hf : SmoothSlice f) (hd : 0 < d) (L : ℝ) (k : ℕ) (q : ℝ≥0∞) :
    (∑ j, sliceNorm L d k q (physicalDiff L j f)) ≤
      ENNReal.ofReal d⁻¹ * sliceNorm L d (k+1) q f := by
  rw [ENNReal.ofReal_inv_of_pos hd]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,
    one_mul,sliceNorm_gradient_eq hf]
  exact le_add_self

theorem sliceNorm_diff (hf : SmoothSlice f) (hd : 0 < d) (L : ℝ) (k : ℕ) (q : ℝ≥0∞)
    (j : Axis) :
    sliceNorm L d k q (physicalDiff L j f) ≤ ENNReal.ofReal d⁻¹ * sliceNorm L d (k+1) q f :=
  (Finset.single_le_sum (f := fun j => sliceNorm L d k q (physicalDiff L j f))
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans (sliceNorm_gradient hf hd L k q)

theorem norm_physicalCurl_le (L : ℝ) (f : Slice) (x : Torus) :
    ‖physicalCurl L f x‖ ≤ ∑ j, ‖physicalDiff L j f x‖ := by
  simp only [physicalCurl, physicalDiff,Pi.smul_apply,norm_smul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_curlX_le f x) (norm_nonneg _)

theorem eLpNorm_physicalCurl (hf : SmoothSlice f) (L : ℝ) (hq : 1 ≤ q) (μ : Measure Torus) :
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

theorem curlX_add (hf : SmoothSlice f) (hg : SmoothSlice g) : curlX (f+g) = curlX f + curlX g := by
  rw [← sub_neg_eq_add,curlX_sub hf (smooth_negative hg),← neg_one_smul ℝ g,
    curlX_smul hg,neg_one_smul,sub_neg_eq_add]

theorem laplacianSlice_add (hf : SmoothSlice f) (hg : SmoothSlice g) :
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
