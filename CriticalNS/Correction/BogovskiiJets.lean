module

public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Transport.AnnularHeat
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.GreenTails
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.PrimaryWindows
public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bogovskii Rate Masses, Curl Jet Factors, Band Error Patches, and Radial Duals

Monograph chapter `CriticalNS.Correction.BogovskiiJets` consolidating 17 topological layer sections.
-/

public section
noncomputable section

section Shard_BogovskiiRate

/-! Logarithmic radial derivative of the normalized segment density. Factoring out R'/R leaves a kernel of the same scale as the original density. -/

namespace CriticalNS.Bogovskii
open Set MeasureTheory Metric
open scoped ContDiff

variable {r r₀ t d : ℝ} {R : ℝ → ℝ}

@[expose] def rateProfile (x : Vec) : ℝ :=
  -3 * density zero_lt_one x - fderiv ℝ (density zero_lt_one) x x

@[expose] def densityRate (_hr : 0 < r) (x : Vec) : ℝ := (r^3)⁻¹ * rateProfile (r⁻¹ • x)

private theorem rateProfile_smooth : ContDiff ℝ ∞ rateProfile :=
  (contDiff_const.mul (density_smooth zero_lt_one)).sub
    (((density_smooth zero_lt_one).fderiv_right (by simp)).clm_apply contDiff_id)

theorem densityRate_smooth (hr : 0 < r) : ContDiff ℝ ∞ (densityRate hr) :=
  contDiff_const.mul (rateProfile_smooth.comp (contDiff_id.const_smul r⁻¹))

private theorem rateProfile_outside (x : Vec) (hx : (1:ℝ)/16 < ‖x‖) : rateProfile x = 0 := by
  have hs : x ∉ tsupport (density zero_lt_one) := by
    rw [density_tsupport,mem_closedBall,dist_zero_right]
    exact hx.not_ge
  rw [rateProfile,image_eq_zero_of_notMem_tsupport hs,fderiv_of_notMem_tsupport ℝ hs,
    zero_apply,mul_zero,sub_zero]

private theorem densityRate_outside (hr : 0 < r) (x : Vec) (hx : r/16 < ‖x‖) : densityRate hr x = 0 := by
  rw [densityRate,rateProfile_outside,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),inv_mul_eq_div,lt_div_iff₀ hr]
  exact (show (1:ℝ)/16*r = r/16 by ring).trans_lt hx

theorem densityRate_tsupport (hr : 0 < r) : tsupport (densityRate hr) ⊆ closedBall 0 (r/16) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (densityRate_outside hr x h))

theorem densityRate_compact (hr : 0 < r) : HasCompactSupport (densityRate hr) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r/16))
    ((subset_tsupport _).trans (densityRate_tsupport hr))

private theorem rateProfile_compact : HasCompactSupport rateProfile := by
  have he : densityRate zero_lt_one = rateProfile := by
    ext x
    simp [densityRate]
  exact he ▸ densityRate_compact zero_lt_one

@[expose] def densityRateTop := sSup (range fun x => |rateProfile x|)

private theorem rateProfile_le (x : Vec) : |rateProfile x| ≤ densityRateTop := by
  have h : IsCompact (range fun x => |rateProfile x|) :=
    (rateProfile_compact.comp_left (g := fun z => |z|) abs_zero).isCompact_range
      rateProfile_smooth.continuous.abs
  exact le_csSup h.bddAbove ⟨x,rfl⟩

private theorem densityRateTop_nonneg : 0 ≤ densityRateTop :=
  (abs_nonneg _).trans (rateProfile_le 0)

private theorem densityRate_bound (h₀ : 0 < r₀) (hr : 0 < r) (hle : r₀ ≤ r) (x : Vec) :
    |densityRate hr x| ≤ (r₀^3)⁻¹ * densityRateTop := by
  rw [densityRate,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r^3)⁻¹)]
  exact mul_le_mul (inv_anti₀ (by positivity : 0 < r₀^3) (pow_le_pow_left₀ h₀.le hle 3))
    (rateProfile_le _) (abs_nonneg _) (by positivity)

private theorem densityRate_continuous (hR : ∀ s, 0 < R s) (hc : Continuous R) :
    Continuous (fun p : ℝ × Vec => densityRate (hR p.1) p.2) := by
  have h := hc.comp (@continuous_fst ℝ Vec _ _)
  exact ((h.pow 3).inv₀ (fun p => pow_ne_zero _ (hR p.1).ne')).mul
    (rateProfile_smooth.continuous.comp ((h.inv₀ (fun p => (hR p.1).ne')).smul continuous_snd))

theorem density_hasDerivAt (hR : ∀ s, 0 < R s) (ht : HasDerivAt R d t) (x : Vec) :
    HasDerivAt (fun s => density (hR s) x) ((d / R t) * densityRate (hR t) x) t := by
  have hp := hR t
  rw [show (fun s => density (hR s) x) =
      fun s => (R s ^ 3)⁻¹ * density zero_lt_one ((R s)⁻¹ • x) from
    funext fun s => density_rescale (hR s) x]
  have hi := ((ht.pow 3).inv (pow_ne_zero _ hp.ne'))
  have hu := ((ht.inv hp.ne').smul_const x)
  have hf := (((density_smooth zero_lt_one).differentiable (by simp))
    ((R t)⁻¹ • x)).hasFDerivAt.comp_hasDerivAt t hu
  refine (hi.mul hf).congr_deriv ?_
  simp only [Function.comp_apply,densityRate,rateProfile,map_smul,smul_eq_mul,Nat.cast_ofNat,Pi.inv_apply,Pi.pow_apply]
  field_simp
  ring
end CriticalNS.Bogovskii

end Shard_BogovskiiRate

section Shard_BogovskiiSlab

/-! For fixed segment parameters, move all spatial derivatives from the input onto the density and displacement to avoid derivative loss on the input. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ f : Vec → ℝ} {A B : ℝ} {w : ℝ → ℝ} {K : Vec → F}

private theorem slab_parts_const (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v w : Vec) (t : ℝ) (x : Vec) :
    (1-t) • slab ρ (dir v f) (fun _ => w) t x =
      t • slab (dir v ρ) f (fun _ => w) t x := by
  let a := fun z : Vec => f (x+(t-1) • z)
  let b := fun z : Vec => ρ (x+t • z) • w
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have ha' : (fun z => fderiv ℝ a z v • b z) =
      fun z => (t-1) • fiber ρ (dir v f) (fun _ => w) t x z := by
    funext z
    change dir v a z • b z = _
    unfold a b
    rw [dir_shift hf]
    simp only [fiber,smul_smul]
    ring_nf
  have hb' : (fun z => a z • fderiv ℝ b z v) =
      fun z => t • fiber (dir v ρ) f (fun _ => w) t x z := by
    funext z
    let g := fun y => ρ (x+t • y)
    have hg : DifferentiableAt ℝ g z :=
      (hρ.differentiable (by simp) _).comp z (by fun_prop)
    change a z • fderiv ℝ (fun y => g y • w) z v = _
    rw [fderiv_smul_const hg]
    change a z • dir v g z • w = _
    unfold a g
    rw [dir_shift hρ]
    simp only [fiber,smul_smul]
    ring_nf
  have hab : (fun z => a z • b z) = fiber ρ f (fun _ => w) t x := by
    funext z
    simp only [a,b,fiber,smul_smul,mul_comm]
  have hK : ContDiff ℝ ∞ (fun _ : Vec => w) := contDiff_const
  have h₁ := integrable_fiber hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) hK t x
  have h₂ := integrable_fiber (contDiff_dir v hρ) hf
    ((tsupport_dir v ρ).trans hsρ) hsf hK t x
  have hp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := a) (g := b)
    (v := v) (μ := volume) (by rw [ha']; exact h₁.smul (t-1))
    (by rw [hb']; exact h₂.smul t)
    (by rw [hab]; exact integrable_fiber hρ hf hsρ hsf hK t x)
    (fun z _ => ha.differentiable (by simp) z) (fun z _ => hb.differentiable (by simp) z)
  rw [ha',hb',integral_smul,integral_smul,← neg_smul,neg_sub] at hp
  exact hp.symm

private theorem dir_slab_id_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v : Vec) (t : ℝ) :
    (1-t) • dir v (slab ρ f id t) =
      slab ρ f (fun _ => v) t + slab (dir v ρ) f id t := by
  funext x
  rw [Pi.smul_apply,Pi.add_apply,dir_slab hρ hf hsρ hsf contDiff_id,smul_add,
    slab_parts hρ hf hsρ hsf]
  module

private theorem dir_slab_const_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v w : Vec) (t : ℝ) :
    (1-t) • dir v (slab ρ f (fun _ => w) t) =
      slab (dir v ρ) f (fun _ => w) t := by
  funext x
  rw [Pi.smul_apply,dir_slab hρ hf hsρ hsf contDiff_const,smul_add,
    slab_parts_const hρ hf hsρ hsf]
  module

private theorem smooth_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) : ContDiff ℝ ∞ (slab ρ f K t) :=
  (contDiff_slab hρ hf hsρ hsf hK).comp (contDiff_id.prodMk contDiff_const)

private theorem dirs_slab_id_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (v : Vec) (t : ℝ) :
    (1-t) • dirs (l++[v]) (slab ρ f id t) =
      dirs l (slab ρ f (fun _ => v) t) + dirs l (slab (dir v ρ) f id t) := by
  rw [dirs_append,dirs_cons,dirs_nil,
    ← dirs_smul (contDiff_dir v (smooth_slab hρ hf hsρ hsf contDiff_id t)),
    dir_slab_id_scaled hρ hf hsρ hsf]
  exact dirs_add (smooth_slab hρ hf hsρ hsf contDiff_const t)
    (smooth_slab (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf contDiff_id t) l

private theorem dirs_slab_const_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (w : Vec) (t : ℝ) :
    ((1-t)^l.length) • dirs l (slab ρ f (fun _ => w) t) =
      slab (dirs l ρ) f (fun _ => w) t := by
  induction l using List.reverseRec generalizing ρ with
  | nil => simp [dirs_nil]
  | append_singleton l v ih =>
    have hc := smooth_slab hρ hf hsρ hsf
      (show ContDiff ℝ ∞ (fun _ : Vec => w) from contDiff_const) t
    rw [List.length_append,List.length_singleton,pow_succ,mul_smul,
      dirs_append,dirs_cons,dirs_nil,← dirs_smul (contDiff_dir v hc),
      dir_slab_const_scaled hρ hf hsρ hsf,dirs_append,dirs_cons,dirs_nil]
    exact ih (contDiff_dir v hρ) ((tsupport_dir _ _).trans hsρ)

variable [CompleteSpace F]

private theorem dirs_dir_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (l : List Vec) (v : Vec) (t : ℝ) :
    dirs (l++[v]) (slab ρ f K t) =
      dirs l (slab ρ (dir v f) K t) + dirs l (slab (dir v ρ) f K t) := by
  have he : dir v (slab ρ f K t) =
      slab ρ (dir v f) K t + slab (dir v ρ) f K t :=
    funext (dir_slab hρ hf hsρ hsf hK v t)
  rw [dirs_append,dirs_cons,dirs_nil,he]
  exact dirs_add
    (smooth_slab hρ (contDiff_dir v hf) hsρ ((tsupport_dir _ _).trans hsf) hK t)
    (smooth_slab (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf hK t) l

private theorem continuous_dirs_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (l : List Vec) (x : Vec) :
    Continuous (fun t => dirs l (slab ρ f K t) x) := by
  induction l using List.reverseRec generalizing ρ f with
  | nil => exact continuous_slab_time hρ hf hsρ hsf hK x
  | append_singleton l v ih =>
    simp only [dirs_dir_slab hρ hf hsρ hsf hK,Pi.add_apply]
    exact (ih hρ (contDiff_dir v hf) hsρ ((tsupport_dir _ _).trans hsf)).add
      (ih (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf)

private theorem dirs_weighted_eq (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (l : List Vec) (x : Vec) :
    dirs l (weighted w ρ f K) x = ∫ t in (0:ℝ)..1, w t • dirs l (slab ρ f K t) x := by
  induction l using List.reverseRec generalizing ρ f with
  | nil => rfl
  | append_singleton l v ih =>
    have hs := (tsupport_dir v f).trans hsf
    have hs' := (tsupport_dir v ρ).trans hsρ
    rw [dirs_append,dirs_cons,dirs_nil,dirs_dir_weighted hρ hf hsρ hsf hK hw,
      Pi.add_apply,ih hρ (contDiff_dir v hf) hsρ hs,ih (contDiff_dir v hρ) hf hs' hsf]
    simp only [dirs_dir_slab hρ hf hsρ hsf hK,Pi.add_apply,smul_add]
    exact (intervalIntegral.integral_add
      ((hw.continuous.smul (continuous_dirs_slab hρ (contDiff_dir v hf) hsρ hs hK l x)).intervalIntegrable _ _)
      ((hw.continuous.smul (continuous_dirs_slab (contDiff_dir v hρ) hf hs' hsf hK l x)).intervalIntegrable _ _)).symm
end CriticalNS.Bogovskii

end Shard_BogovskiiSlab

section Shard_CutoffEntries

/-!
Products in the local error. One derivative on the tensor entry is pulled outside the product,
leaving only second-order partial derivatives of the cutoff. The bound records the highest derivative orders required for the cutoff and the stress.
-/

namespace CriticalNS.Fourier
open MeasureTheory Bogovskii

variable {χ : Torus → ℝ} {F : TensorField} {r s b t : ℝ} {K B : ℕ → ℝ} {n : ℕ}

@[expose] def CutoffPartials (r : ℝ) (K : ℕ → ℝ) (n : ℕ) (χ : Torus → ℝ) : Prop :=
  ∀ ks : List Axis, 1 ≤ ks.length → ks.length ≤ n →
    ∀ x, |partials ks χ x| ≤ K ks.length / r^ks.length

@[expose] def TensorPartials (s t : ℝ) (B : ℕ → ℝ) (n : ℕ) (F : TensorField) : Prop :=
  ∀ i j, ∀ ks : List Axis, ks.length ≤ n →
    partialMass ks (F i j) ≤ B ks.length * (t / s^ks.length)

@[expose] def cutPiece (χ : Torus → ℝ) (F : TensorField) (i j : Axis) (is : List Axis) (x : Torus) : ℝ :=
  partials is χ x * F i j x

@[expose] def divProduct (χ : Torus → ℝ) (F : TensorField) (i k : Axis) (x : Torus) : ℝ :=
  tensorDiv F x i * partialX k χ x

@[expose] def cutoffCost (z : ℝ) (K B : ℕ → ℝ) (m n : ℕ) : ℝ :=
  leibnizSum n (fun a c => z^a * (K (a+m) * B c))

private theorem cutPiece_smooth (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i j : Axis) (is : List Axis) :
    SmoothScalar (cutPiece χ F i j is) :=
  ContDiff.mul (hχ.partials is) (hF i j)

private theorem cutPiece_outside (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (F : TensorField) (i j : Axis) (is : List Axis) (x : Torus) (hx : b < flatDist x 0) :
    cutPiece χ F i j is x = 0 := by
  rw [cutPiece, partials_outside hc is x hx, zero_mul]

private theorem divProduct_smooth (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i k : Axis) :
    SmoothScalar (divProduct χ F i k) :=
  ContDiff.mul (hF.div i) (hχ.partialX k)

private theorem divProduct_outside (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (F : TensorField) (i k : Axis) (x : Torus) (hx : b < flatDist x 0) :
    divProduct χ F i k x = 0 := by
  rw [divProduct, partialX_outside hc hx, mul_zero]

private theorem divProduct_eq (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i k : Axis) :
    divProduct χ F i k =
      fun x => ∑ j, (partialX j (cutPiece χ F i j [k]) x - cutPiece χ F i j [j,k] x) := by
  funext x
  rw [divProduct, tensorDiv_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change partialX j (F i j) x * partialX k χ x =
    partialX j (fun y => partialX k χ y * F i j y) x - partialX j (partialX k χ) x * F i j x
  rw [partialX_mul (hχ.partialX k) (hF i j)]
  ring

private theorem cutPiece_bound (hr : 0 < r) (hp : 0 < s)
    (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i j : Axis) (is js : List Axis)
    (hi : 1 ≤ is.length) {m : ℕ} (hK : CutoffPartials r K m χ)
    (hB : TensorPartials s t B n F) (ha : js.length + is.length ≤ m) (hb : js.length ≤ n) :
    partialMass js (cutPiece χ F i j is) ≤
      cutoffCost (s/r) K B is.length js.length * (t / r^is.length / s^js.length) := by
  refine partialMass_mul_scaled hp hr hχ (hF i j) js is K B t ?_
    (fun ks hk => hB i j ks (hk.trans hb))
  intro ks hk x
  simpa only [List.length_append] using
    hK (ks++is) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) x

private theorem tensorApply_eq_sum (χ : Torus → ℝ) (F : TensorField) (i : Axis) :
    (fun x => tensorApply F (gradientX χ) x i) = (fun x => ∑ j, cutPiece χ F i j [j] x) := by
  funext x
  change (∑ j, F i j x * partialX j χ x) = _
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem sum_axes_le {a : Axis → ℝ} {T : ℝ} (h : ∀ j, a j ≤ T) :
    (∑ j, a j) ≤ 3 * T := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans_eq ?_
  simp [Axis]

private theorem sliceMass_tensorApply_le (hr : 0 < r) (hp : 0 < s)
    (hχ : SmoothScalar χ) (hF : SmoothTensor F) (js : List Axis)
    {m : ℕ} (hK : CutoffPartials r K m χ) (hB : TensorPartials s t B n F)
    (ha : js.length + 1 ≤ m) (hb : js.length ≤ n) :
    sliceMass js (tensorApply F (gradientX χ)) ≤
      9 * cutoffCost (s/r) K B 1 js.length * (t / r / s^js.length) := by
  refine (sliceMass_components (smooth_tensorApply hF (smooth_gradientX hχ)) js).trans ?_
  rw [show (9:ℝ) = 3*3 by norm_num, mul_assoc, mul_assoc]
  refine sum_axes_le fun i => ?_
  rw [tensorApply_eq_sum]
  refine (partialMass_sum_le Finset.univ (V := fun j => cutPiece χ F i j [j])
    (fun j _ => cutPiece_smooth hχ hF i j [j]) js).trans (sum_axes_le fun j => ?_)
  simpa only [List.length_singleton, pow_one] using
    cutPiece_bound hr hp hχ hF i j [j] js le_rfl hK hB ha hb

end CriticalNS.Fourier

end Shard_CutoffEntries

section Shard_BogovskiiRateMass

/-! The absolute mass of the radial derivative is scale-invariant; the segment length retains the input support radius. -/

namespace CriticalNS.Bogovskii
open Set MeasureTheory Metric
open scoped ContDiff Real

variable {r b V : ℝ} {f w : Vec → ℝ}

@[expose] def densityRateMass := mass rateProfile

theorem densityRateMass_nonneg : 0 ≤ densityRateMass :=
  integral_nonneg fun _ => norm_nonneg _

theorem mass_densityRate (hr : 0 < r) : mass (densityRate hr) = densityRateMass := by
  unfold densityRateMass mass
  simp_rw [densityRate,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ 3)⁻¹)]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => ‖rateProfile y‖) hr.le]
  simp only [Vec,Axis,finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp

private theorem integral_norm_weighted_rate (hr : 0 < r) (hb : 0 ≤ b)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 b)
    {W : ℝ → ℝ} (hw : Continuous W) :
    (∫ x, ‖weighted W (densityRate hr) f id x‖) ≤
      (∫ t in (0:ℝ)..1, ‖W t‖) * (r/16 + b) * densityRateMass * ∫ y, ‖f y‖ := by
  refine (integral_norm_weighted_id (densityRate_smooth hr) hf
    (densityRate_tsupport hr) hs (by positivity) hw).trans_eq ?_
  rw [← mass_densityRate hr,mass]
  ring

private theorem norm_weighted_rate (hr : 0 < r) (hb : 0 ≤ b)
    (hs : tsupport f ⊆ closedBall 0 b)
    (hf : ∀ y, ‖f y‖ ≤ V) {W : ℝ → ℝ} (hw : Continuous W) (x : Vec) :
    ‖weighted W (densityRate hr) f id x‖ ≤
      (∫ t in (0:ℝ)..1, ‖W t‖) * ((r ^ 3)⁻¹ * densityRateTop * V) *
        (π*(r/16 + b)^4) := by
  refine (norm_weighted_id (densityRate_tsupport hr) hs (by positivity)
    (fun y => (Real.norm_eq_abs _).le.trans (densityRate_bound hr hr le_rfl y)) hf hw x).trans_eq ?_
  ring

private theorem integral_norm_weighted_time_rate (hr : 0 < r)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 r) :
    (∫ x, ‖weighted id (densityRate hr) f id x‖) ≤
      (17/32) * r * densityRateMass * ∫ y, ‖f y‖ := by
  refine (integral_norm_weighted_rate hr hr.le hf hs
    (show Continuous (id : ℝ → ℝ) from continuous_id)).trans_eq ?_
  rw [integral_weight_id]
  ring

private theorem norm_weighted_time_rate (hr : 0 < r) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ∀ y, ‖f y‖ ≤ V) (x : Vec) :
    ‖weighted id (densityRate hr) f id x‖ ≤
      (1/2) * (densityRateTop * π * (17/16)^4) * r * V := by
  refine (norm_weighted_rate hr hr.le hs hf
    (show Continuous (id : ℝ → ℝ) from continuous_id) x).trans_eq ?_
  rw [integral_weight_id]
  field_simp
  ring
end CriticalNS.Bogovskii

end Shard_BogovskiiRateMass

section Shard_BogovskiiSeparated

/-! Fixed-time bound under separated supports. The three-dimensional change of variables yields a cubic power, and each spatial derivative costs one additional power. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {ρ f : Vec → ℝ} {A B M N t δ : ℝ} {x : Vec}

/-! Exact time cutoff from support endpoints and displacement bounds, without smoothing the separation distance. -/
private theorem slab_zero_of_gap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 < A+B) (hsep : ∀ y ∈ tsupport f, δ*(A+B) ≤ ‖y-x‖)
    (ht : 1-δ < t) (ht' : t ≤ 1) (K : Vec → F) : slab ρ f K t x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  by_contra h
  have hz := displacement_le hsρ hsf h
  have hg := hsep _ (fiber_ne_zero h).2
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr ht')] at hg
  exact (mul_lt_mul_of_pos_right (by linarith : 1-t < δ) hAB).not_ge
    (hg.trans (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht')))

private theorem dirs_slab_zero_of_gap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {K : Vec → F} (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 < A+B) (hsep : ∀ y ∈ tsupport f, δ*(A+B) ≤ ‖y-x‖)
    (ht : 1-δ < t) (ht' : t ≤ 1) (hK : ContDiff ℝ ∞ K) (l : List Vec) :
    dirs l (slab ρ f K t) x = 0 := by
  induction l using List.reverseRec generalizing ρ f with
  | nil => exact slab_zero_of_gap hsρ hsf hAB hsep ht ht' K
  | append_singleton l v ih =>
    rw [dirs_dir_slab hρ hf hsρ hsf hK,Pi.add_apply,
      ih hρ (contDiff_dir v hf) hsρ ((tsupport_dir _ _).trans hsf)
        (fun y hy => hsep y (tsupport_dir _ _ hy)),
      ih (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf hsep,add_zero]

private theorem shifted_mass (ht : t < 1) (x : Vec) (f : Vec → ℝ) :
    (∫ z, ‖f (x + (t-1) • z)‖) = ((1-t)^3)⁻¹ * mass f := by
  have he := Measure.integral_comp_smul volume (fun y : Vec => ‖f (x+y)‖) (t-1)
  rw [integral_add_left_eq_self (fun y => ‖f y‖) x,abs_inv,abs_pow,abs_sub_comm,
    abs_of_pos (sub_pos.mpr ht),smul_eq_mul] at he
  simpa only [mass,Vec,Axis,finrank_euclideanSpace,Fintype.card_fin] using he

private theorem norm_slab_mass {K : Vec → Vec}
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hρ : ∀ y, ‖ρ y‖ ≤ M) (hK : ∀ z, ‖z‖ ≤ A+B → ‖K z‖ ≤ N)
    (hN : 0 ≤ N) (hf : Integrable f) (ht : t < 1) (x : Vec) :
    (1-t)^3 * ‖slab ρ f K t x‖ ≤ N * M * mass f := by
  have hs := (hf.norm.comp_add_left x).comp_smul (sub_ne_zero.mpr ht.ne)
  have hM := (norm_nonneg _).trans (hρ 0)
  refine le_trans (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (hs.const_mul (N*M)) (ae_of_all _ fun z => ?_))
      (pow_nonneg (sub_nonneg.mpr ht.le) 3)) ?_
  · change ‖fiber ρ f K t x z‖ ≤ N*M*‖f (x+(t-1) • z)‖
    by_cases h : fiber ρ f K t x z = 0
    · rw [h,norm_zero]
      positivity
    rw [fiber,norm_smul,norm_mul,mul_comm,mul_assoc N]
    exact mul_le_mul (hK z (displacement_le hsρ hsf h))
      (mul_le_mul_of_nonneg_right (hρ _) (norm_nonneg _))
      (by positivity) hN
  · change (1-t)^3 * (∫ z, N*M*‖f (x+(t-1) • z)‖) ≤ _
    rw [integral_const_mul,shifted_mass ht]
    have he := sub_pos.mpr ht
    apply le_of_eq
    field_simp

private theorem norm_dirs_slab_const_mass (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (hM : ∀ y, ‖dirs l ρ y‖ ≤ M) (ht : t < 1) (x v : Vec) :
    (1-t)^(l.length+3) * ‖dirs l (slab ρ f (fun _ => v) t) x‖ ≤ ‖v‖ * M * mass f := by
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans hsf))
  have h := norm_slab_mass (K := fun _ => v) ((tsupport_dirs ρ l).trans hsρ) hsf hM
    (fun _ _ => le_rfl) (norm_nonneg _) hfi ht x
  rw [← dirs_slab_const_scaled hρ hf hsρ hsf,Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.le) _),← mul_assoc,mul_comm ((1-t)^3),
    ← pow_add] at h
  exact h

/-- Each term uses the k-th and (k−1)-th derivatives of the density; the displacement is only once differentiable. -/
private theorem norm_dirs_slab_id_mass (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (l : List Vec)
    (hM : ∀ y, ‖dirs l ρ y‖ ≤ (l.map norm).prod * M)
    (hN : ∀ m : List Vec, m.length + 1 = l.length →
      ∀ y, ‖dirs m ρ y‖ ≤ (m.map norm).prod * N)
    (ht : t < 1) (x : Vec) :
    (1-t)^(l.length+3) * ‖dirs l (slab ρ f id t) x‖ ≤
      (l.map norm).prod * ((A+B)*M + l.length*N) * mass f := by
  induction l using List.reverseRec generalizing ρ M N with
  | nil =>
    have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans hsf))
    simp only [dirs_nil,List.map_nil,List.prod_nil,one_mul,List.length_nil,Nat.cast_zero,zero_mul,
      add_zero,zero_add] at hM ⊢
    exact norm_slab_mass hsρ hsf hM (fun _ h => h) hAB hfi ht x
  | append_singleton l v ih =>
    have he := dirs_slab_id_scaled hρ hf hsρ hsf l v t
    have h0 := sub_pos.mpr ht
    have h₁ := norm_dirs_slab_const_mass hρ hf hsρ hsf l
      (hN l (by simp)) ht x v
    have h₂ := ih (contDiff_dir v hρ) ((tsupport_dir v ρ).trans hsρ)
      (M := ‖v‖*M) (N := ‖v‖*N) (by
        intro y
        have h := hM y
        simpa only [dirs_append,dirs_cons,dirs_nil,List.map_append,List.prod_append,
          List.map_singleton,List.prod_singleton,mul_assoc] using h)
      (by
        intro m hm y
        have h := hN (m++[v]) (by simp only [List.length_append,List.length_singleton]; omega) y
        simpa only [dirs_append,dirs_cons,dirs_nil,List.map_append,List.prod_append,
          List.map_singleton,List.prod_singleton,mul_assoc] using h)
    rw [List.length_append,List.length_singleton,show l.length+1+3 = l.length+3+1 by omega,
      pow_succ,mul_assoc,← Real.norm_of_nonneg h0.le,← norm_smul,← Pi.smul_apply,he,Pi.add_apply,
      Real.norm_of_nonneg h0.le]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg h0.le _)).trans ?_
    rw [mul_add]
    refine (add_le_add h₁ h₂).trans_eq ?_
    simp only [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,Nat.cast_add,
      Nat.cast_one]
    ring
end CriticalNS.Bogovskii

end Shard_BogovskiiSeparated

section Shard_LocalError

/-!
Arbitrary-order mass bounds for the local stress error. Integrating the divergence product by parts first
confines the logarithmic loss to the single partial derivative retained on the input; estimating the input divergence directly would lose r/s.
-/

namespace CriticalNS.Fourier
open MeasureTheory Bogovskii
open scoped Real

variable {χ f g : Torus → ℝ} {F : TensorField} {r s b t D : ℝ} {K B : ℕ → ℝ}

@[expose] def divProductCost (z L : ℝ) (K B : ℕ → ℝ) (n : ℕ) : ℝ :=
  logSegmentCost z L (cutoffCost z K B 1) n + rawSegmentCost z (cutoffCost z K B 2) n

@[expose] def localErrorCost (z L : ℝ) (K B : ℕ → ℝ) (n : ℕ) : ℝ :=
  18 * divProductCost z L K B n + 9 * cutoffCost z K B 1 n

private theorem sliceMass_segment_sub_le (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (ht : ∀ x, b < flatDist x 0 → g x = 0)
    (js : List Axis) :
    sliceMass js (localSegment hr id (f-g)) ≤
      sliceMass js (localSegment hr id f) + sliceMass js (localSegment hr id g) := by
  rw [localSegment_sub hr h₀ hb contDiff_id hf hg hs ht]
  exact sliceMass_sub_le (localSegment_smooth hr h₀ hb contDiff_id hf hs)
    (localSegment_smooth hr h₀ hb contDiff_id hg ht) js

private theorem sliceMass_segment_sum_le (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    {V : Axis → Torus → ℝ} (hV : ∀ j, SmoothScalar (V j))
    (hs : ∀ j, ∀ x, b < flatDist x 0 → V j x = 0) (js : List Axis) {A : ℝ}
    (hA : ∀ j, sliceMass js (localSegment hr id (V j)) ≤ A) :
    sliceMass js (localSegment hr id (fun x => ∑ j, V j x)) ≤ 3 * A := by
  rw [localSegment_sum hr h₀ hb contDiff_id Finset.univ (V := V)
    (fun j _ => hV j) (fun j _ => hs j)]
  exact (sliceMass_sum_le (fun j => localSegment_smooth hr h₀ hb contDiff_id (hV j) (hs j)) js).trans
    (sum_axes_le hA)

private theorem divProduct_bound (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hp : 0 < s) (hsr : s ≤ r)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hF : SmoothTensor F) (i k : Axis) (js : List Axis)
    (hK : CutoffPartials r K (js.length+2) χ) (hB : TensorPartials s t B (js.length+1) F) :
    sliceMass js (localSegment hr id (divProduct χ F i k)) ≤
      3 * (divProductCost (s/r) (Real.log (r/s)) K B js.length * (t / r / s^js.length)) := by
  let U (j : Axis) := partialX j (cutPiece χ F i j [k])
  let V (j : Axis) := cutPiece χ F i j [j,k]
  have hu (j) : SmoothScalar (U j) := (cutPiece_smooth hχ hF i j [k]).partialX j
  have hv (j) : SmoothScalar (V j) := cutPiece_smooth hχ hF i j [j,k]
  have hsu (j : Axis) (x : Torus) (hx : b < flatDist x 0) : U j x = 0 :=
    partialX_outside (cutPiece_outside hc F i j [k]) hx j
  have hsv (j : Axis) : ∀ x, b < flatDist x 0 → V j x = 0 := cutPiece_outside hc F i j [j,k]
  rw [divProduct_eq hχ hF]
  refine sliceMass_segment_sum_le hr h₀ hb (V := fun j => U j - V j)
    (fun j => ContDiff.sub (hu j) (hv j))
    (fun j x hx => by rw [Pi.sub_apply, hsu j x hx, hsv j x hx, sub_zero]) js ?_
  intro j
  rw [divProductCost, add_mul]
  refine (sliceMass_segment_sub_le hr h₀ hb (hu j) (hv j) (hsu j) (hsv j) js).trans
    (add_le_add ?_ ?_)
  · refine localSegment_id_input_scaled hr h₀ hb hbr (cutPiece_smooth hχ hF i j [k])
      (cutPiece_outside hc F i j [k]) hp hsr js j (cutoffCost (s/r) K B 1) (t/r) ?_
    intro ks hk
    simpa only [List.length_singleton, pow_one] using
      cutPiece_bound hr hp hχ hF i j [k] ks le_rfl hK hB
        (by rw [List.length_singleton]; omega) hk
  · have ht : t / r = r * (t / r^2) := by field_simp
    rw [ht]
    refine localSegment_id_scaled hr h₀ hb hbr (hv j) (hsv j) hp js
      (cutoffCost (s/r) K B 2) (t/r^2) ?_
    intro ks hk
    exact cutPiece_bound hr hp hχ hF i j [j,k] ks (by simp) hK hB
      (by simp; omega) (by omega)

private theorem sliceMass_unitCurlAdj_div_le (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hp : 0 < s) (hsr : s ≤ r)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hF : SmoothTensor F) (js : List Axis)
    (hK : CutoffPartials r K (js.length+2) χ) (hB : TensorPartials s t B (js.length+1) F) :
    sliceMass js (unitCurlAdj hr (cutoffCross χ (tensorDiv F))) ≤
      18 * divProductCost (s/r) (Real.log (r/s)) K B js.length * (t / r / s^js.length) := by
  let T := divProductCost (s/r) (Real.log (r/s)) K B js.length * (t / r / s^js.length)
  have he (j : Axis) : (fun x => cutoffCross χ (tensorDiv F) x j) =
      divProduct χ F (j+1) (j+2) - divProduct χ F (j+2) (j+1) :=
    funext fun x => cutoffCross_apply χ (tensorDiv F) x j
  have h (j : Axis) : sliceMass js (localSegment hr id
      (fun x => cutoffCross χ (tensorDiv F) x j)) ≤ 3*T + 3*T := by
    rw [he]
    refine (sliceMass_segment_sub_le hr h₀ hb (divProduct_smooth hχ hF _ _)
      (divProduct_smooth hχ hF _ _) (divProduct_outside hc F _ _)
      (divProduct_outside hc F _ _) js).trans ?_
    exact add_le_add (divProduct_bound hr h₀ hb hbr hp hsr hχ hc hF _ _ js hK hB)
      (divProduct_bound hr h₀ hb hbr hp hsr hχ hc hF _ _ js hK hB)
  refine ((sliceMass_unitCurlAdj hr h₀ hb (cutoffCross_smooth hχ hF.div)
    (cutoffCross_outside hc _) js).trans (sum_axes_le h)).trans_eq ?_
  unfold T
  ring

/-! The k-th order error uses only orders 1 to k+2 of the cutoff and orders 0 to k+1 of the tensor. -/
private theorem localError_bound (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hp : 0 < s) (hsr : s ≤ r)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hF : SmoothTensor F) (js : List Axis)
    (hK : CutoffPartials r K (js.length+2) χ) (hB : TensorPartials s t B (js.length+1) F) :
    sliceMass js (localError D hr χ F) ≤
      D⁻¹ * (localErrorCost (s/r) (Real.log (r/s)) K B js.length * (t / r / s^js.length)) := by
  have hu := unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hF.div) (cutoffCross_outside hc _)
  have hv := smooth_tensorApply hF (smooth_gradientX hχ)
  rw [localError, patchError, sliceMass_smul (hu.sub hv), abs_of_pos (inv_pos.mpr hD),
    localErrorCost, add_mul]
  exact mul_le_mul_of_nonneg_left ((sliceMass_sub_le hu hv js).trans (add_le_add
    (sliceMass_unitCurlAdj_div_le hr h₀ hb hbr hp hsr hχ hc hF js hK hB)
    (sliceMass_tensorApply_le hr hp hχ hF js hK hB (by omega) (by omega)))) (by positivity)

private theorem partialMass_le_tensorMass (hF : SmoothTensor F) (js : List Axis) (i j : Axis) :
    partialMass js (F i j) ≤ tensorMass dx (partialsTensor js F) := by
  have hi := (continuous_tensorValue (smooth_partialsTensor hF js)).norm.integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
    (ae_of_all _ fun x => ?_)
  exact (PiLp.norm_apply_le (column (partialsTensor js F) j x) i).trans
    (PiLp.norm_apply_le (tensorValue (partialsTensor js F) x) j)

private theorem tensorPartials_of_physical {S : ℝ} {n : ℕ} (hD : 0 < D) (hS : 0 < S)
    (hF : SmoothTensor F)
    (hB : ∀ js : List Axis, js.length ≤ n →
      tensorMass (Chart.boxVolume D⁻¹) (physicalTensorPartial D js F) ≤
        B js.length * t / S^js.length) :
    TensorPartials (S/D) (t/D^3) B n F := by
  intro i j js hj
  refine (partialMass_le_tensorMass hF js i j).trans ?_
  have h := hB js hj
  rw [physicalTensorPartial, tensorMass_smul, tensorMass_box hD,
    abs_of_pos (inv_pos.mpr (pow_pos hD _)), inv_mul_le_iff₀ (pow_pos hD _),
    ← le_div_iff₀' (pow_pos hD 3)] at h
  exact h.trans_eq (by rw [div_pow]; field_simp)

private theorem localError_physical {R S : ℝ} (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D) (hS : 0 < S) (hsr : S ≤ R)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hF : SmoothTensor F)
    (js : List Axis) (hK : CutoffPartials (R/D) K (js.length+2) χ)
    (hB : ∀ ks : List Axis, ks.length ≤ js.length+1 →
      tensorMass (Chart.boxVolume D⁻¹) (physicalTensorPartial D ks F) ≤
        B ks.length * t / S^ks.length) :
    physicalL1 D (Damped.physicalPartial D js (localError D (div_pos hR hD) χ F)) ≤
      localErrorCost (S/R) (Real.log (R/S)) K B js.length * t / R / S^js.length := by
  have h := localError_bound hD (div_pos hR hD) h₀ hb hbr (div_pos hS hD)
    (div_le_div_of_nonneg_right hsr hD.le) hχ hc hF js hK (tensorPartials_of_physical hD hS hF hB)
  rw [div_div_div_cancel_right₀ hD.ne', div_div_div_cancel_right₀ hD.ne'] at h
  rw [Damped.physicalPartial, physicalL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hD _))]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ D^3 * (D^js.length)⁻¹)).trans_eq ?_
  rw [div_pow]
  field_simp

end CriticalNS.Fourier

end Shard_LocalError

section Shard_BogovskiiCurlMass

/-! Estimate the cross-product vector directly, retaining the segment length and the t-weight to avoid a six-component cost. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory Filter CriticalNS.Fourier
open scoped ContDiff

variable {r A B : ℝ} {ρ : Vec → ℝ} {f : Vec → Vec}

private theorem curlFiber_ne_zero {t : ℝ} {x z : Vec} (h : curlFiber ρ f t x z ≠ 0) :
    (x+t • z) ∈ tsupport ρ ∧ (x+(t-1) • z) ∈ tsupport f := by
  refine ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩
  · intro he
    exact h (by rw [curlFiber,he,zero_smul])
  · intro he
    have hz : crossVec 0 z = 0 := by
      ext j
      simp [cross_coord]
    exact h (by rw [curlFiber,he,hz,smul_zero])

private theorem curlFiber_displacement (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B)
    {t : ℝ} {x z : Vec} (h : curlFiber ρ f t x z ≠ 0) : ‖z‖ ≤ A + B := by
  have hx := hsρ (curlFiber_ne_zero h).1
  have hy := hsf (curlFiber_ne_zero h).2
  rw [mem_closedBall,dist_zero_right] at hx hy
  calc
    _ = ‖x + t • z - (x + (t-1) • z)‖ := by rw [ends_sub]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hx hy)

private theorem integral_norm_curlSlab (hρ : Integrable ρ) (hf : Integrable f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (t : ℝ) :
    (∫ x, ‖curlSlab ρ f t x‖) ≤ (mass ρ * mass f) * (A+B) := by
  let g := fun p : Vec × Vec => (‖ρ p.1‖ * ‖f p.2‖) * (A+B)
  have hg : Integrable g (volume.prod volume) := (hρ.norm.mul_prod hf.norm).mul_const _
  have he : (∫ u, ∫ y, g (u,y)) = (mass ρ * mass f) * (A+B) := by
    rw [← integral_prod g hg]
    unfold g mass
    rw [integral_mul_const,integral_prod_mul (fun u => ‖ρ u‖) (fun y => ‖f y‖)]
  rw [← he,← integral_ends t g hg]
  have hp := (measurePreserving_endPoints t).integrable_comp_of_integrable hg
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hp.integral_prod_left
  filter_upwards [hp.prod_right_ae] with x hx
  refine norm_integral_le_of_norm_le hx (Eventually.of_forall fun z => ?_)
  change ‖curlFiber ρ f t x z‖ ≤ (‖ρ (x+t • z)‖ * ‖f (x+(t-1) • z)‖) * (A+B)
  by_cases hz : curlFiber ρ f t x z = 0
  · rw [hz,norm_zero]
    positivity
  rw [curlFiber,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_crossVec_le _ _).trans
    (mul_le_mul_of_nonneg_left (curlFiber_displacement hsρ hsf hz) (norm_nonneg _))) (norm_nonneg _)

private theorem continuous_curlSlab_pair (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) :
    Continuous (Function.uncurry (curlSlab ρ f)) := by
  have hi (i j : Axis) : Continuous (fun p : ℝ × Vec => slab ρ (fun y => f y i) id p.1 p.2 j) :=
    (EuclideanSpace.proj j).continuous.comp
      ((contDiff_slab hρ ((contDiff_piLp 2).mp hf i) hsρ
        ((tsupport_coord _ i).trans hsf) contDiff_id).continuous.comp continuous_swap)
  have he : Continuous (fun p : ℝ × Vec => (curlSlab ρ f p.1 p.2).ofLp) := by
    apply continuous_pi
    intro i
    simp_rw [curlSlab_apply hρ hf hsρ hsf]
    exact (hi _ _).sub (hi _ _)
  exact (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp he

private theorem support_curlSlab (ρ : Vec → ℝ) (f : Vec → Vec) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Function.support (curlSlab ρ f t) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  intro x hx
  by_contra h
  have he (z : Vec) : curlFiber ρ f t x z = 0 := by
    by_contra hn
    exact h ⟨((x+t • z,x+(t-1) • z),t),⟨curlFiber_ne_zero hn,ht⟩,affine_ends x z t⟩
  exact hx (by simp [curlSlab,he])

theorem mass_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) :
    mass (curlAdj ρ f) ≤ (1/2) * (A+B) * mass ρ * mass f := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  have hc : Continuous (Function.uncurry fun (t : ℝ) (x : Vec) => t • curlSlab ρ f t x) :=
    continuous_fst.smul (continuous_curlSlab_pair hρ hf hsρ hsf)
  rw [mass]
  simp_rw [curlAdj_integral hρ hf hsρ hsf]
  refine le_trans (integral_norm_time zero_le_one hc (isCompact_segJoin hρc hfc) ?_) ?_
  · intro t ht x hx
    apply support_curlSlab ρ f (Ioc_subset_Icc_self ht)
    intro he
    exact hx (by simp only [he,smul_zero])
  · rw [show (1/2) * (A+B) * mass ρ * mass f =
        (∫ t in (0:ℝ)..1, ‖id t‖) * ((mass ρ * mass f) * (A+B)) by
          rw [integral_weight_id]; ring,
      intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      integral_nonneg (fun _ => norm_nonneg _))
      ((continuous_id.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _) ?_
    filter_upwards with t
    simp only [norm_smul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_curlSlab
      (hρ.continuous.integrable_of_hasCompactSupport hρc)
      (hf.continuous.integrable_of_hasCompactSupport hfc) hsρ hsf hAB t) (norm_nonneg _)

private theorem mass_curlAdj_rate (hr : 0 < r) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 r) :
    mass (curlAdj (densityRate hr) f) ≤ 17/32 * r * densityRateMass * mass f := by
  refine (mass_curlAdj (densityRate_smooth hr) hf (densityRate_tsupport hr) hs
    (by positivity)).trans_eq ?_
  rw [mass_densityRate]
  ring

private theorem mass_curlAdj_density (hr : 0 < r) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 r) :
    mass (curlAdj (density hr) f) ≤ 17/32 * r * mass f := by
  refine (mass_curlAdj (density_smooth hr) hf (density_tsupport hr).subset hs
    (by positivity)).trans_eq ?_
  rw [show mass (density hr) = 1 from integral_norm_density hr]
  ring
end CriticalNS.Bogovskii

end Shard_BogovskiiCurlMass

section Shard_BogovskiiMoments

/-! Truncated time integrals in the far region of the segment, keeping the constant weight and the t-weight for the curl transpose separately. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {δ : ℝ} {w : ℝ → ℝ}

@[expose] def inverseMoment (δ : ℝ) (k : ℕ) := ((δ^(k+1))⁻¹ - 1) / (k + 1 : ℝ)

@[expose] def gapMoment (w : ℝ → ℝ) (δ : ℝ) (k : ℕ) :=
  ∫ t in (0:ℝ)..1-δ, ‖w t‖ * ((1-t)^(k+3))⁻¹

private theorem gapMoment_nonneg (hδ : 0 < δ) (h₁ : δ ≤ 1) (w : ℝ → ℝ) (k : ℕ) :
    0 ≤ gapMoment w δ k := by
  apply intervalIntegral.integral_nonneg (sub_nonneg.mpr h₁)
  intro t ht
  exact mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg (by linarith [ht.2]) _))

private theorem invPow_continuous (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    ContinuousOn (fun t => ((1-t)^k)⁻¹) (uIcc 0 (1-δ)) := by
  rw [uIcc_of_le (sub_nonneg.mpr h₁)]
  exact ((continuousOn_const.sub continuousOn_id).pow _).inv₀
    (fun t ht => (pow_pos (by linarith [ht.2] : 0 < 1-t) k).ne')

private theorem invPow_integrable (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    IntervalIntegrable (fun t => ((1-t)^k)⁻¹) volume 0 (1-δ) :=
  (invPow_continuous hδ h₁ _).intervalIntegrable

private theorem invPow_integral (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    (∫ t in (0:ℝ)..1-δ, ((1-t)^(k+2))⁻¹) = inverseMoment δ k := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => (t^(k+2))⁻¹) 1,
    sub_sub_cancel,sub_zero]
  have he := integral_zpow (n := -((k+2:ℕ) : ℤ)) (a := δ) (b := 1)
    (Or.inr ⟨by omega,by rw [uIcc_of_le h₁]; exact fun h => hδ.not_ge h.1⟩)
  rw [show -((k+2:ℕ) : ℤ) + 1 = -((k+1:ℕ) : ℤ) by omega] at he
  simp only [zpow_neg,zpow_natCast,one_pow,inv_one] at he
  refine he.trans ?_
  unfold inverseMoment
  push_cast
  rw [show -((k:ℝ)+2)+1 = -(k+1:ℝ) by ring,div_neg_eq_neg_div,← neg_div,neg_sub]

private theorem gapMoment_one (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    gapMoment (fun _ => 1) δ k = inverseMoment δ (k+1) := by
  simpa only [gapMoment,norm_one,one_mul] using invPow_integral hδ h₁ (k+1)

theorem gapMoment_id (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    gapMoment id δ k = inverseMoment δ (k+1) - inverseMoment δ k := by
  rw [← invPow_integral hδ h₁ (k+1),← invPow_integral hδ h₁ k,
    ← intervalIntegral.integral_sub (invPow_integrable hδ h₁ _) (invPow_integrable hδ h₁ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_nonneg.mpr h₁)]
  intro t ht
  have ht0 : 0 < 1-t := by linarith [ht.2]
  dsimp only [id_eq]
  rw [Real.norm_of_nonneg ht.1,show k+1+2 = k+3 by omega,show k+3 = k+2+1 by omega,pow_succ]
  field_simp
  ring

theorem gapMoment_le (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    gapMoment w δ k ≤ ((δ^(k+2))⁻¹ - 1) / (k + 2 : ℝ) := by
  have hl := sub_nonneg.mpr h₁
  have hc := invPow_continuous hδ h₁ (k+3)
  rw [gapMoment]
  refine le_trans (intervalIntegral.integral_mono_on hl
    ((hw.norm.continuousOn.mul hc).intervalIntegrable) hc.intervalIntegrable ?_) ?_
  · intro t ht
    exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by linarith [ht.2]) _))
      (hw₁ _ ⟨ht.1,by linarith [ht.2]⟩)
  · rw [invPow_integral hδ h₁ (k+1),inverseMoment]
    push_cast
    exact le_of_eq (by ring_nf)

private theorem norm_integral_gap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hw : Continuous w) (hg : Continuous g)
    (hnear : ∀ t ∈ Ioc (1-δ) 1, g t = 0)
    (hfar : ∀ t ∈ Icc 0 (1-δ), (1-t)^(k+3) * ‖g t‖ ≤ C) :
    ‖∫ t in (0:ℝ)..1, w t • g t‖ ≤ gapMoment w δ k * C := by
  have hl := sub_nonneg.mpr h₁
  have hc : Continuous (fun t => w t • g t) := hw.smul hg
  have hz : (∫ t in (1-δ)..1, w t • g t) = 0 := by
    rw [intervalIntegral.integral_of_le (sub_le_self _ hδ.le)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (congrArg (w t • ·) (hnear _ ht)).trans (smul_zero _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1-δ))
    (hc.intervalIntegrable _ 1),hz,add_zero,gapMoment,← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le hl
    (ae_of_all _ fun t ht => ?_)
    (((hw.norm.continuousOn.mul (invPow_continuous hδ h₁ _)).intervalIntegrable).mul_const C)
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_inv_mul_iff₀ (pow_pos (by linarith [ht.2] : 0 < 1-t) _)).mpr
      (hfar t (Ioc_subset_Icc_self ht))) (norm_nonneg _)

private theorem norm_dirs_weighted_gap {ρ f : Vec → ℝ} {A B M N : ℝ} {x : Vec}
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 < A+B) (l : List Vec)
    (hM : ∀ y, ‖dirs l ρ y‖ ≤ (l.map norm).prod * M)
    (hN : ∀ m : List Vec, m.length + 1 = l.length →
      ∀ y, ‖dirs m ρ y‖ ≤ (m.map norm).prod * N)
    (hw : ContDiff ℝ ∞ w) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hsep : ∀ y ∈ tsupport f, δ*(A+B) ≤ ‖y-x‖) :
    ‖dirs l (weighted w ρ f id) x‖ ≤
      gapMoment w δ l.length * ((l.map norm).prod * ((A+B)*M + l.length*N) * mass f) := by
  rw [dirs_weighted_eq hρ hf hsρ hsf contDiff_id hw]
  refine norm_integral_gap hδ h₁ hw.continuous
    (continuous_dirs_slab hρ hf hsρ hsf contDiff_id l x)
    (fun _ ht => dirs_slab_zero_of_gap hρ hf hsρ hsf hAB hsep ht.1 ht.2 contDiff_id l) ?_
  intro t ht
  exact norm_dirs_slab_id_mass hρ hf hsρ hsf hAB.le l hM hN (by linarith [ht.2]) x
end CriticalNS.Bogovskii

end Shard_BogovskiiMoments

section Shard_ErrorCost

/-!
In addition to order-by-order estimates, give a uniform upper bound for the three lowest orders.
Cutoff constants are taken only up to order four and band stresses up to order three; logarithms arise solely from integration by parts on the input.
-/

namespace CriticalNS.Fourier
open Bogovskii

variable {z L T M : ℝ} {K K' B B' N N' : ℕ → ℝ}

theorem cutoffCost_nonneg (hz : 0 ≤ z) (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (m n : ℕ) :
    0 ≤ cutoffCost z K B m n :=
  leibnizSum_nonneg fun a c _ => mul_nonneg (pow_nonneg hz a) (mul_nonneg (hK _) (hB c))

private theorem rawSegmentCost_nonneg (hz : 0 ≤ z) (hN : ∀ k, 0 ≤ N k) (n : ℕ) :
    0 ≤ rawSegmentCost z N n :=
  leibnizSum_nonneg fun a c _ => mul_nonneg (pow_nonneg hz a)
    (mul_nonneg (mul_nonneg (by norm_num) (densityMass_nonneg a)) (hN c))

private theorem logSegmentCost_nonneg (hz : 0 ≤ z) (hL : 0 ≤ L) (hN : ∀ k, 0 ≤ N k) (n : ℕ) :
    0 ≤ logSegmentCost z L N n :=
  leibnizSum_nonneg fun a c _ => mul_nonneg (pow_nonneg hz a)
    (mul_nonneg (mul_nonneg (by norm_num) (derivativeCost_nonneg a))
      (add_nonneg (mul_nonneg hL (hN c)) (hN (c+1))))

private theorem localErrorCost_nonneg (hz : 0 ≤ z) (hL : 0 ≤ L)
    (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (n : ℕ) :
    0 ≤ localErrorCost z L K B n :=
  add_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (logSegmentCost_nonneg hz hL (cutoffCost_nonneg hz hK hB 1) n)
    (rawSegmentCost_nonneg hz (cutoffCost_nonneg hz hK hB 2) n)))
    (mul_nonneg (by norm_num) (cutoffCost_nonneg hz hK hB 1 n))

theorem cutoffCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1)
    (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (m n : ℕ)
    (hK' : ∀ k ≤ n+m, K k ≤ K' k * M) (hB' : ∀ k ≤ n, B k ≤ B' k) :
    cutoffCost z K B m n ≤ cutoffCost 1 K' B' m n * M := by
  rw [cutoffCost, cutoffCost, ← leibnizSum_mul]
  refine leibnizSum_mono fun a c e => ?_
  have hu := hK' (a+m) (by omega)
  have hv := hB' c (by omega)
  refine (mul_le_mul (pow_le_pow_left₀ hz hz₁ a)
    (mul_le_mul hu hv (hB c) ((hK _).trans hu)) (mul_nonneg (hK _) (hB c))
    (by positivity)).trans_eq ?_
  ring

private theorem rawSegmentCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1)
    (hN : ∀ k, 0 ≤ N k) (n : ℕ) (hN' : ∀ k ≤ n, N k ≤ N' k * M) :
    rawSegmentCost z N n ≤ rawSegmentCost 1 N' n * M := by
  rw [rawSegmentCost, rawSegmentCost, ← leibnizSum_mul]
  refine leibnizSum_mono fun a c e => ?_
  have h : 0 ≤ 17/32 * densityMass a := mul_nonneg (by norm_num) (densityMass_nonneg a)
  refine (mul_le_mul (pow_le_pow_left₀ hz hz₁ a)
    (mul_le_mul_of_nonneg_left (hN' c (by omega)) h)
    (mul_nonneg h (hN c)) (by positivity)).trans_eq ?_
  ring

private theorem logSegmentCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hL : 0 ≤ L)
    (hT : 1 ≤ T) (hLT : L ≤ T) (hN : ∀ k, 0 ≤ N k) (n : ℕ)
    (hN' : ∀ k ≤ n+1, N k ≤ N' k * M) :
    logSegmentCost z L N n ≤ logSegmentCost 1 1 N' n * (M*T) := by
  rw [logSegmentCost, logSegmentCost, ← leibnizSum_mul]
  refine leibnizSum_mono fun a c e => ?_
  have h : 0 ≤ 33/16 * derivativeCost a := mul_nonneg (by norm_num) (derivativeCost_nonneg a)
  have ht := zero_le_one.trans hT
  have hu : L * N c ≤ T * (N' c * M) := mul_le_mul hLT (hN' c (by omega)) (hN c) ht
  have hv : N (c+1) ≤ T * (N' (c+1) * M) := by
    exact (hN' _ (by omega)).trans (le_mul_of_one_le_left ((hN _).trans (hN' _ (by omega))) hT)
  refine (mul_le_mul (pow_le_pow_left₀ hz hz₁ a)
    (mul_le_mul_of_nonneg_left (add_le_add hu hv) h)
    (mul_nonneg h (add_nonneg (mul_nonneg hL (hN c)) (hN _))) (by positivity)).trans_eq ?_
  ring

private theorem localErrorCost_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hL : 0 ≤ L)
    (hT : 1 ≤ T) (hLT : L ≤ T) (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) (n : ℕ)
    (hK' : ∀ k ≤ n+2, K k ≤ K' k * M) (hB' : ∀ k ≤ n+1, B k ≤ B' k) :
    localErrorCost z L K B n ≤ localErrorCost 1 1 K' B' n * (M*T) := by
  have hc (m k : ℕ) (ha : k+m ≤ n+2) (hb : k ≤ n+1) :
      cutoffCost z K B m k ≤ cutoffCost 1 K' B' m k * M :=
    cutoffCost_compare hz hz₁ hK hB m k (fun j hj => hK' j (hj.trans ha))
      (fun j hj => hB' j (hj.trans hb))
  have hc' (m k : ℕ) (ha : k+m ≤ n+2) (hb : k ≤ n+1) :
      cutoffCost z K B m k ≤ cutoffCost 1 K' B' m k * (M*T) := by
    rw [← mul_assoc]
    have h := hc m k ha hb
    exact h.trans (le_mul_of_one_le_right ((cutoffCost_nonneg hz hK hB m k).trans h) hT)
  have hl := logSegmentCost_compare hz hz₁ hL hT hLT (cutoffCost_nonneg hz hK hB 1) n
    (N' := cutoffCost 1 K' B' 1) (M := M) (fun k hk => hc 1 k (by omega) hk)
  have hr := rawSegmentCost_compare hz hz₁ (cutoffCost_nonneg hz hK hB 2) n
    (N' := cutoffCost 1 K' B' 2) (M := M*T) (fun k hk => hc' 2 k (by omega) (by omega))
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num : (0:ℝ) ≤ 18))
    (mul_le_mul_of_nonneg_left (hc' 1 n (by omega) (by omega)) (by norm_num : (0:ℝ) ≤ 9))).trans_eq ?_
  unfold localErrorCost divProductCost
  ring

/-! Maximum over the three derivative orders actually used by the divergence inverse. -/
@[expose] def localErrorMax (K B : ℕ → ℝ) : ℝ :=
  max (localErrorCost 1 1 K B 0) (max (localErrorCost 1 1 K B 1) (localErrorCost 1 1 K B 2))

theorem localErrorMax_nonneg (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k) :
    0 ≤ localErrorMax K B :=
  (localErrorCost_nonneg zero_le_one zero_le_one hK hB 0).trans (le_max_left _ _)

private theorem localErrorCost_le_max (K B : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2) :
    localErrorCost 1 1 K B n ≤ localErrorMax K B := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem localErrorCost_uniform (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hK : ∀ k, 0 ≤ K k) (hB : ∀ k, 0 ≤ B k)
    (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hB' : ∀ k ≤ 3, B k ≤ B' k)
    {n : ℕ} (hn : n ≤ 2) :
    localErrorCost z L K B n ≤ localErrorMax K' B' * (M * max 1 L) := by
  exact (localErrorCost_compare hz hz₁ hL (le_max_left _ _) (le_max_right _ _) hK hB n
    (fun k hk => hK' k (by omega)) (fun k hk => hB' k (by omega))).trans
      (mul_le_mul_of_nonneg_right (localErrorCost_le_max K' B' hn) (by positivity))

end CriticalNS.Fourier

end Shard_ErrorCost

section Shard_BogovskiiCurlJet

/-! Ordered directional derivatives of the vector segment operator at both endpoints, allowing prior normalized ordered derivatives of arbitrary order on the centered density, while retaining the 1/2 segment weight and the first moment on the displacement ball. -/
namespace CriticalNS.Bogovskii

open Set Metric MeasureTheory Filter CriticalNS.Fourier
open scoped ContDiff Real

variable {A B R U V : ℝ} {ρ : Vec → ℝ} {f : Vec → Vec} {l d : List Vec}

private theorem norm_curlSlab (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (hAB : 0 ≤ A+B)
    (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V) (t : ℝ) (x : Vec) :
    ‖curlSlab ρ f t x‖ ≤ (U*V) * (π * (A+B)^4) := by
  have he : curlSlab ρ f t x =
      ∫ z in closedBall (0 : Vec) (A+B), curlFiber ρ f t x z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_contra hn
    exact hz (by rw [mem_closedBall,dist_zero_right]; exact curlFiber_displacement hsρ hsf hn)
  rw [he, ← integral_displacement hAB, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul _)
    (Eventually.of_forall fun z => ?_)
  rw [curlFiber,norm_smul,mul_assoc]
  have hU := (norm_nonneg _).trans (hρ 0)
  exact mul_le_mul (hρ _) ((norm_crossVec_le _ _).trans
    (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _))) (norm_nonneg _) hU

private theorem norm_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hU : ∀ x, ‖ρ x‖ ≤ U) (hV : ∀ x, ‖f x‖ ≤ V) (x : Vec) :
    ‖curlAdj ρ f x‖ ≤ (1/2) * ((U*V) * (π * (A+B)^4)) := by
  rw [curlAdj_integral hρ hf hsρ hsf x, ← integral_weight_id,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((continuous_id.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _) ?_
  filter_upwards with t
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_curlSlab hsρ hsf hAB hU hV t x) (norm_nonneg _)

theorem integrable_dirs_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) : Integrable (dirs l (curlAdj ρ f)) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  refine (contDiff_dirs (contDiff_curlAdj hρ hf hsρ hsf) l).continuous.integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hρc hfc)
    (((subset_tsupport _).trans (tsupport_dirs _ l)).trans (tsupport_curlAdj hρc hfc))

theorem dirs_dir_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v : Vec) (l : List Vec) :
    dirs (l++[v]) (curlAdj ρ f) =
      dirs l (curlAdj ρ (dir v f)) + dirs l (curlAdj (dir v ρ) f) := by
  have he (j : Axis) := dirs_dir_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id v l
  have he' (j : Axis) : dir v (fun y => f y j) = fun y => dir v f y j := dirs_coord hf [v] j
  ext x i
  rw [dirs_curlAdj_apply hρ hf hsρ hsf, Pi.add_apply, PiLp.add_apply,
    dirs_curlAdj_apply hρ (contDiff_dir v hf) hsρ ((tsupport_dir v f).trans hsf),
    dirs_curlAdj_apply (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf]
  simp only [dirs_append,dirs_cons,dirs_nil,he,he',Pi.add_apply,PiLp.add_apply]
  ring

private theorem dirs_curlAdj_le_on (E : Set Vec)
    (M : (Vec → Vec) → ℝ)
    (hplus : ∀ {g h : Vec → Vec}, Integrable g → Integrable h → M (g+h) ≤ M g + M h)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (C : ℕ → ℕ → ℝ) {l : List Vec} (hl : ∀ v ∈ l, v ∈ E)
    (hterm : ∀ (a b : List Vec), a.length + b.length = l.length →
      (∀ v ∈ a, v ∈ E) → (∀ v ∈ b, v ∈ E) →
        M (curlAdj (dirs a ρ) (dirs b f)) ≤ C a.length b.length) :
    M (dirs l (curlAdj ρ f)) ≤ leibnizSum l.length C := by
  induction l using List.reverseRec generalizing ρ f C with
  | nil =>
    rw [List.length_nil,leibnizSum_zero]
    exact hterm [] [] rfl (by simp) (by simp)
  | append_singleton l v ih =>
    have hv := hl v (by simp)
    have hl' : ∀ z ∈ l, z ∈ E := fun z hz => hl z (by simp [hz])
    have hvs := (tsupport_dir v f).trans hsf
    have hvρ := (tsupport_dir v ρ).trans hsρ
    rw [dirs_dir_curlAdj hρ hf hsρ hsf,
      List.length_append,List.length_singleton,leibnizSum_succ]
    refine le_trans (hplus
      (integrable_dirs_curlAdj hρ (contDiff_dir v hf) hsρ hvs l)
      (integrable_dirs_curlAdj (contDiff_dir v hρ) hf hvρ hsf l)) (add_le_add ?_ ?_)
    · refine ih hρ (contDiff_dir v hf) hsρ hvs (fun a b => C a (b+1)) hl' ?_
      intro a b hab ha hb
      have h := hterm a (b++[v]) (by simp [← Nat.add_assoc,hab]) ha
        (by simp only [List.forall_mem_append,List.mem_singleton,forall_eq]; exact ⟨hb,hv⟩)
      rwa [dirs_append,dirs_cons,dirs_nil,List.length_append,List.length_singleton] at h
    · refine ih (contDiff_dir v hρ) hf hvρ hsf (fun a b => C (a+1) b) hl' ?_
      intro a b hab ha hb
      have h := hterm (a++[v]) b (by simp only [List.length_append,List.length_singleton]; omega)
        (by simp only [List.forall_mem_append,List.mem_singleton,forall_eq]; exact ⟨ha,hv⟩) hb
      rwa [dirs_append,dirs_cons,dirs_nil,List.length_append,List.length_singleton] at h

@[expose] def curlMassFactor (k : ℕ) := 17/32 * densityMass k

@[expose] def curlTopFactor (k : ℕ) := π/2 * (17/16)^4 * densityTop k

theorem curlMassFactor_nonneg (k : ℕ) : 0 ≤ curlMassFactor k :=
  mul_nonneg (by norm_num) (densityMass_nonneg _)

theorem curlTopFactor_nonneg (k : ℕ) : 0 ≤ curlTopFactor k :=
  mul_nonneg (by positivity) (densityTop_nonneg _)

@[expose] def curlJetCost (R : ℝ) (C N : ℕ → ℝ) (k : ℕ) :=
  leibnizSum k fun a b => R * (C a / R^a * N b)

private theorem mass_curlAdj_scaled_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hl : ∀ v ∈ l, v ∈ E) (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) →
      mass (dirs b f) ≤ N b.length) :
    mass (dirs l (curlAdj (scaledDensity hR d) f)) ≤ curlJetCost R (fun k => curlMassFactor (k+d.length)) N l.length := by
  have hsρ := tsupport_scaledDensity hR d
  refine dirs_curlAdj_le_on E mass mass_add_le (contDiff_scaledDensity hR d) hf hsρ hsf _ hl ?_
  intro a b hab ha hb
  have hA := mass_dirs_scaledDensity (l := a) hR hd (fun v h => hE v (ha v h))
  have hB := hN b (by omega) hb
  refine (mass_curlAdj (contDiff_dirs (contDiff_scaledDensity hR d) a) (contDiff_dirs hf b)
    ((tsupport_dirs _ a).trans hsρ) ((tsupport_dirs _ b).trans hsf) (by positivity)).trans ?_
  have hA₀ := (mass_nonneg _).trans hA
  have hB₀ := mass_nonneg (dirs b f)
  calc
    _ ≤ (1/2) * (R/16 + R) * ((R^a.length)⁻¹ * densityMass (a.length+d.length)) * N b.length := by gcongr
    _ = _ := by unfold curlMassFactor; rw [div_eq_mul_inv]; ring

private theorem norm_curlAdj_scaled_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hl : ∀ v ∈ l, v ∈ E) (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) →
      ∀ x, ‖dirs b f x‖ ≤ N b.length) (x : Vec) :
    ‖dirs l (curlAdj (scaledDensity hR d) f) x‖ ≤ curlJetCost R (fun k => curlTopFactor (k+d.length)) N l.length := by
  have hsρ := tsupport_scaledDensity hR d
  refine dirs_curlAdj_le_on E (fun g => ‖g x‖) (fun _ _ => norm_add_le _ _)
    (contDiff_scaledDensity hR d) hf hsρ hsf _ hl ?_
  intro a b hab ha hb
  refine (norm_curlAdj (contDiff_dirs (contDiff_scaledDensity hR d) a) (contDiff_dirs hf b)
    ((tsupport_dirs _ a).trans hsρ) ((tsupport_dirs _ b).trans hsf) (by positivity)
    (norm_dirs_scaledDensity (l := a) hR hd (fun v h => hE v (ha v h)))
    (hN b (by omega) hb) x).trans_eq ?_
  unfold curlTopFactor
  field_simp
  ring

private theorem mass_curlAdj_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hl : ∀ v ∈ l, v ∈ E) (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) →
      mass (dirs b f) ≤ N b.length) :
    mass (dirs l (curlAdj (density hR) f)) ≤ curlJetCost R curlMassFactor N l.length := by
  simpa only [scaledDensity_nil,List.length_nil,Nat.add_zero] using
    mass_curlAdj_scaled_on (d := []) hE hR (by simp) hf hsf hl N hN

private theorem norm_curlAdj_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hl : ∀ v ∈ l, v ∈ E) (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) →
      ∀ x, ‖dirs b f x‖ ≤ N b.length) (x : Vec) :
    ‖dirs l (curlAdj (density hR) f) x‖ ≤ curlJetCost R curlTopFactor N l.length := by
  simpa only [scaledDensity_nil,List.length_nil,Nat.add_zero] using
    norm_curlAdj_scaled_on (d := []) hE hR (by simp) hf hsf hl N hN x

end CriticalNS.Bogovskii

end Shard_BogovskiiCurlJet

section Shard_BogovskiiGapScale

/-! Exact scaling and directional factors under support separation, allowing the density to be replaced by normalized directional derivatives of arbitrary order. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff Real

variable {δ R B : ℝ} {w : ℝ → ℝ} {f : Vec → ℝ} {x : Vec}

@[expose] def gapCost (w : ℝ → ℝ) (δ q : ℝ) (j k : ℕ) :=
  gapMoment w δ k * ((1/16+q)*densityTop (k+j) + k * densityTop (k-1+j))

theorem gapCost_nonneg {q : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (h₁ : δ ≤ 1) (w : ℝ → ℝ) (j k : ℕ) :
    0 ≤ gapCost w δ q j k :=
  mul_nonneg (gapMoment_nonneg hδ h₁ _ _) (add_nonneg
    (mul_nonneg (by positivity) (densityTop_nonneg _))
    (mul_nonneg (by positivity) (densityTop_nonneg _)))

private theorem gapCost_le {q : ℝ} (hq : 0 ≤ q) (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (j k : ℕ) :
    gapCost w δ q j k ≤ (((δ^(k+2))⁻¹ - 1) / (k + 2 : ℝ)) *
      ((1/16+q)*densityTop (k+j) + k * densityTop (k-1+j)) :=
  mul_le_mul_of_nonneg_right (gapMoment_le hw hw₁ hδ h₁ k) (add_nonneg
    (mul_nonneg (by positivity) (densityTop_nonneg _))
    (mul_nonneg (by positivity) (densityTop_nonneg _)))

theorem norm_product_nonneg (l : List Vec) : 0 ≤ (l.map norm).prod := by
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact norm_nonneg _

private theorem norm_dirs_scaledDensity_raw (hR : 0 < R) (d l : List Vec) (y : Vec) :
    ‖dirs l (scaledDensity hR d) y‖ ≤
      (l.map norm).prod * ((d.map norm).prod * densityTop (l.length+d.length) / R^(l.length+3)) := by
  rw [dirs_scaledDensity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^d.length)]
  have hp := norm_product_nonneg (l++d)
  have he := norm_dirs (density_smooth hR) (l++d) y
  rw [norm_density_deriv hR] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_densityTop _ _) (by positivity)) hp))
    (by positivity : 0 ≤ R^d.length)).trans_eq ?_
  rw [List.map_append,List.prod_append,List.length_append,pow_add,pow_add]
  field_simp

private theorem scaled_gap_identity (hR : 0 < R) (k : ℕ) (p q : ℝ) :
    (R / 16 + B) * (p / R^(k+3)) + k * (q / R^(k-1+3)) =
      ((1/16+B/R)*p + k*q) / R^(k+2) := by
  cases k with
  | zero =>
    norm_num
    field_simp
  | succ k =>
    rw [Nat.succ_sub_one,show k.succ + 3 = k+3+1 by omega,
      show k.succ+2 = k+3 by omega,pow_succ]
    field_simp

private theorem norm_dirs_weighted_scaled_gap (hR : 0 < R) (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f)
    (hsf : tsupport f ⊆ closedBall 0 B) (hw : ContDiff ℝ ∞ w)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport f, δ*(R/16+B) ≤ ‖y-x‖)
    (d l : List Vec) :
    ‖dirs l (weighted w (scaledDensity hR d) f id) x‖ ≤
      gapCost w δ (B/R) d.length l.length * (d.map norm).prod * (l.map norm).prod /
        R^(l.length+2) * mass f := by
  have hM := norm_dirs_scaledDensity_raw hR d l
  have hN (m : List Vec) (hm : m.length+1 = l.length) (y : Vec) :
      ‖dirs m (scaledDensity hR d) y‖ ≤
        (m.map norm).prod * ((d.map norm).prod * densityTop (l.length-1+d.length) /
          R^(l.length-1+3)) := by
    rw [show l.length-1 = m.length by omega]
    exact norm_dirs_scaledDensity_raw hR d m y
  refine (norm_dirs_weighted_gap (contDiff_scaledDensity hR d) hf (tsupport_scaledDensity hR d)
    hsf (by positivity) l hM hN hw hδ h₁ hsep).trans_eq ?_
  rw [scaled_gap_identity hR,gapCost]
  ring

private theorem norm_dirs_weighted_density_gap (hR : 0 < R) (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f)
    (hsf : tsupport f ⊆ closedBall 0 B) (hw : ContDiff ℝ ∞ w)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport f, δ*(R/16+B) ≤ ‖y-x‖)
    (l : List Vec) :
    ‖dirs l (weighted w (density hR) f id) x‖ ≤
      gapCost w δ (B/R) 0 l.length * (l.map norm).prod / R^(l.length+2) * mass f := by
  simpa only [scaledDensity_nil,List.length_nil,List.map_nil,List.prod_nil,mul_one] using
    norm_dirs_weighted_scaled_gap hR hB hf hsf hw hδ h₁ hsep [] l

private theorem norm_dirs_curlAdj_gap_pair {g : Vec → Vec}
    (hR : 0 < R) (hB : 0 ≤ B) (hg : ContDiff ℝ ∞ g)
    (hsg : tsupport g ⊆ closedBall 0 B)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport g, δ*(R/16+B) ≤ ‖y-x‖)
    (l : List Vec) (i : Axis) :
    ‖dirs l (curlAdj (density hR) g) x i‖ ≤
      gapCost id δ (B/R) 0 l.length * (l.map norm).prod / R^(l.length+2) *
        (mass (fun y => g y (i+1)) + mass (fun y => g y (i+2))) := by
  have he (j : Axis) := norm_dirs_weighted_density_gap hR hB ((contDiff_piLp 2).mp hg j)
    ((tsupport_coord _ j).trans hsg) contDiff_id hδ h₁
    (fun y hy => hsep y (tsupport_coord _ _ hy)) l
  rw [mul_add]
  exact (norm_dirs_curlAdj_apply (density_smooth hR) hg (density_tsupport hR).subset hsg l x i).trans
    (add_le_add (he (i+1)) (he (i+2)))

private theorem norm_dirs_curlAdj_gap {g : Vec → Vec}
    (hR : 0 < R) (hB : 0 ≤ B) (hg : ContDiff ℝ ∞ g)
    (hsg : tsupport g ⊆ closedBall 0 B)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport g, δ*(R/16+B) ≤ ‖y-x‖)
    (l : List Vec) (i : Axis) :
    ‖dirs l (curlAdj (density hR) g) x i‖ ≤
      gapCost id δ (B/R) 0 l.length * (l.map norm).prod / R^(l.length+2) * (2 * mass g) := by
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans hsg))
  have hc (j : Axis) : mass (fun y => g y j) ≤ mass g :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi.norm
      (ae_of_all _ fun y => PiLp.norm_apply_le (g y) j)
  refine (norm_dirs_curlAdj_gap_pair hR hB hg hsg hδ h₁ hsep l i).trans ?_
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hc _) (hc _)) (div_nonneg
    (mul_nonneg (gapCost_nonneg (div_nonneg hB hR.le) hδ h₁ _ _ _) (norm_product_nonneg _))
    (by positivity))
end CriticalNS.Bogovskii

end Shard_BogovskiiGapScale

section Shard_BandError

/-!
Local error for the actual band stress. The physical small scale S may be chosen independently,
retaining (S/d)^k at order k; setting S = min(d, R) yields a common bound for the three lowest orders.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii
open scoped Real ENNReal

variable {χ : Torus → ℝ} {D d R S b ρ M : ℝ} {K K' : ℕ → ℝ} {G : Residual}

@[expose] def bandStressConstant (k : ℕ) := (bandStress_mass_cell k).choose

theorem bandStressConstant_pos (k : ℕ) : 0 < bandStressConstant k :=
  (bandStress_mass_cell k).choose_spec.1

@[expose] def scaledBandCost (z : ℝ) (k : ℕ) : ℝ := bandStressConstant k * z^k

private theorem scaledBandCost_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ scaledBandCost z k :=
  mul_nonneg (bandStressConstant_pos k).le (pow_nonneg hz k)

private theorem scaledBandCost_le {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (k : ℕ) :
    scaledBandCost z k ≤ bandStressConstant k :=
  mul_le_of_le_one_right (bandStressConstant_pos k).le (pow_le_one₀ hz hz₁)

private theorem bandStress_mass_scaled (hd : 0 < d) (hD : 0 < D) (hS : 0 < S) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (js : List Axis) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
      scaledBandCost (S/d) js.length * (ρ * min d 1) / S^js.length := by
  refine ((bandStress_mass_cell js.length).choose_spec.2 hd hD hρ hf ht js rfl).trans_eq ?_
  rw [scaledBandCost, bandStressConstant, div_pow]
  field_simp

private theorem localError_band (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D) (hS : 0 < S) (hsr : S ≤ R)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (js : List Axis) (hK : CutoffPartials (R/D) K (js.length+2) χ) :
    physicalL1 D (Damped.physicalPartial D js
        (localError D (div_pos hR hD) χ (bandStress hd hD G))) ≤
      localErrorCost (S/R) (Real.log (R/S)) K (scaledBandCost (S/d)) js.length *
        (ρ * min d 1) / R / S^js.length :=
  localError_physical hD hR h₀ hb hbr hS hsr hχ hc
    (smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)) js hK
    (fun ks _ => bandStress_mass_scaled hd hD hS hρ hf ht ks)

private theorem localError_band_uniform (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R/D) K 4 χ) (hKn : ∀ k, 0 ≤ K k)
    (hM : 0 ≤ M) (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (js : List Axis) (hj : js.length ≤ 2) :
    physicalL1 D (Damped.physicalPartial D js
        (localError D (div_pos hR hD) χ (bandStress hd hD G))) ≤
      (localErrorMax K' bandStressConstant * (M * max 1 (Real.log (R/min d R))) * ρ) *
        min d 1 / R / (min d R)^js.length := by
  have hS := lt_min hd hR
  have hK₀ : CutoffPartials (R/D) K (js.length+2) χ :=
    fun ks hp hk => hK ks hp (by omega)
  refine (localError_band hd hD hR h₀ hb hbr hS (min_le_right d R)
    hχ hc hρ hf ht js hK₀).trans ?_
  have hL := Real.log_nonneg ((one_le_div hS).mpr (min_le_right d R))
  have hz := (div_pos hS hd).le
  have hz₁ := (div_le_one hd).mpr (min_le_left d R)
  have h := localErrorCost_uniform (div_pos hS hR).le ((div_le_one hR).mpr (min_le_right d R))
    hL hM hKn (scaledBandCost_nonneg hz) hK' (fun k _ => scaledBandCost_le hz hz₁ k) hj
  rw [mul_assoc _ ρ (min d 1)]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (mul_nonneg hρ (lt_min hd zero_lt_one).le))
      hR.le) (pow_nonneg hS.le _)

end CriticalNS.Fourier

end Shard_BandError

section Shard_BandPatch

/-!
Compactly supported single-band patch. The unprojected divergence identity carries a minus sign; the mass and first-derivative bounds retain
min(d, 1) and min(d, 1)/d, with the two logarithmic losses coming from integration by parts on the input and the second divergence inverse.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real ENNReal

variable {χ : Torus → ℝ} {D d R b ρ M L T : ℝ} {K K' : ℕ → ℝ} {G : Residual}

@[expose] def bandPatch (hd : 0 < d) (hD : 0 < D) (hR : 0 < R) (χ : Torus → ℝ)
    (G : Residual) : TensorField :=
  compactPatch D (div_pos hR hD) χ (bandStress hd hD G)
    (localError D (div_pos hR hD) χ (bandStress hd hD G))

theorem smooth_bandPatch (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞) :
    SmoothTensor (bandPatch hd hD hR χ G) :=
  compactPatch_smooth D _ h₀ hb hχ (smooth_bandStress hd hD hf)
    (localError_smooth D _ h₀ hb hχ hc (smooth_bandStress hd hD hf))
    (localError_outside D _ h₀ hb hc _)

theorem bandPatch_symmetric (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞)
    (x : Torus) (i j : Axis) :
    bandPatch hd hD hR χ G i j x = bandPatch hd hD hR χ G j i x :=
  compactPatch_symmetric D _ h₀ hb χ (bandStress_symmetric hd hD G)
    (localError_smooth D _ h₀ hb hχ hc (smooth_bandStress hd hD hf))
    (localError_outside D _ h₀ hb hc _) x i j

theorem bandPatch_outside (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (G : Residual) (x : Torus) (hx : b < flatDist x 0) (i j : Axis) :
    bandPatch hd hD hR χ G i j x = 0 :=
  compactPatch_outside D _ h₀ hb hc _ (localError_outside D _ h₀ hb hc _) x hx i j

theorem bandPatch_div (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hf : forceNorm G ≠ ∞) (he : EquivariantResidual G) :
    D⁻¹ • tensorDiv (bandPatch hd hD hR χ G) =
      -unitLocal (div_pos hR hD) χ (residualBand hd hD G) :=
  localBand_div hD hd _ h₀ hb hχ hc hg hf he

@[expose] def bandPatchCost (d R L M : ℝ) (K : ℕ → ℝ) : ℝ :=
  let T := Real.log (R/min d R)
  ((1+L) * bandStressConstant 0 + 3 * bandStressConstant 1 / d) * min d 1 +
    compactConstant * (1+T) * (localErrorMax K bandStressConstant * (M * max 1 T))

@[expose] def patchCost (L M T : ℝ) (K : ℕ → ℝ) : ℝ :=
  (1+L) * bandStressConstant 0 + 3 * bandStressConstant 1 +
    compactConstant * (1+T) * (localErrorMax K bandStressConstant * (M * max 1 T))

private theorem bandStress_cutoff_cost (hd : 0 < d) (hD : 0 < D)
    (hχ : SmoothScalar χ) (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    tensorW11 D (cutoffTensor χ (bandStress hd hD G)) ≤
      ((1+L) * bandStressConstant 0 + 3 * bandStressConstant 1 / d) * min d 1 * ρ := by
  have h := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  have hl := (norm_nonneg _).trans (hL 0)
  have hm := (bandStress_mass_cell 0).choose_spec.2 hd hD hρ hf ht [] rfl
  rw [physicalTensorPartial_nil] at hm
  have hg := (tensorGradientMass_le_sum h D).trans (sum_axes_le fun j =>
    (bandStress_mass_cell 1).choose_spec.2 hd hD hρ hf ht [j] rfl)
  refine ((tensorW11_cutoff_le hχ h ha hL).trans (add_le_add
    (mul_le_mul_of_nonneg_left hm (by positivity)) (mul_le_mul_of_nonneg_left hg zero_le_one))).trans_eq ?_
  unfold bandStressConstant
  ring

theorem bandPatch_bound (hd : 0 < d) (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R/D) K 4 χ) (hKn : ∀ k, 0 ≤ K k)
    (hM : 0 ≤ M) (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hKn' : ∀ k, 0 ≤ K' k) :
    tensorW11 D (bandPatch hd hD (zero_lt_one.trans_le hR) χ G) ≤ bandPatchCost d R L M K' * ρ := by
  have h := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  have hu := localError_smooth D (div_pos (zero_lt_one.trans_le hR) hD) h₀ hb hχ hc h
  have hU := localError_band_uniform hd hD (zero_lt_one.trans_le hR) h₀ hb hbr hχ hc
    hρ hf ht hK hKn hM hK'
  have hm := localErrorMax_nonneg hKn' (fun k => (bandStressConstant_pos k).le)
  refine (compactPatch_bound hD hR h₀ hb hbr hχ h hu (localError_outside D _ h₀ hb hc _) hd
    (by positivity) hU).trans ?_
  refine (add_le_add_left (bandStress_cutoff_cost hd hD hχ ha hL hρ hf ht) _).trans_eq ?_
  unfold bandPatchCost
  ring

theorem patchCost_nonneg (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hK : ∀ k, 0 ≤ K k) : 0 ≤ patchCost L M T K := by
  have h := localErrorMax_nonneg hK (fun k => (bandStressConstant_pos k).le)
  have h₀ := bandStressConstant_pos 0
  have h₁ := bandStressConstant_pos 1
  have h₂ := compactConstant_pos
  unfold patchCost
  positivity

theorem bandPatchCost_le (hd : 0 < d) (hR : 0 < R) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hT : Real.log (R/min d R) ≤ T) (hK : ∀ k, 0 ≤ K k) :
    bandPatchCost d R L M K ≤ patchCost L M T K := by
  have hl := Real.log_nonneg ((one_le_div (lt_min hd hR)).mpr (min_le_right d R))
  have hm := localErrorMax_nonneg hK (fun k => (bandStressConstant_pos k).le)
  have h₀ := bandStressConstant_pos 0
  have h₁ := bandStressConstant_pos 1
  have h₂ := compactConstant_pos
  unfold bandPatchCost patchCost
  dsimp only
  refine add_le_add ?_ ?_
  · rw [add_mul]
    refine add_le_add (mul_le_of_le_one_right (by positivity) (min_le_right _ _)) ?_
    exact (mul_le_mul_of_nonneg_left (min_le_left d 1)
      (by positivity : 0 ≤ 3 * bandStressConstant 1 / d)).trans_eq (div_mul_cancel₀ _ hd.ne')
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hT _) h₂.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le_max le_rfl hT) hM) hm)
      (by positivity) (mul_nonneg h₂.le (add_nonneg zero_le_one (hl.trans hT)))

end CriticalNS.Fourier

end Shard_BandPatch

section Shard_UnitCurlGap

/-! Separated bound for the segment curl transpose, stated first for arbitrary directions and then specialized to coordinate partials. -/
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Rotations
open scoped ContDiff Real Topology

variable {r b δ : ℝ} {u : Slice} {x : Torus}

private theorem dirs_period_wrap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec → F}
    (hb : b < 1/2) (hs : tsupport g ⊆ closedBall 0 b) (l : List Vec) :
    dirs l (period g ∘ wrap) = period (dirs l g) ∘ wrap := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirs_cons,ih,dirs_cons]
    funext y
    have ht := (tsupport_dirs g l).trans hs
    rw [dir,show period (dirs l g) ∘ wrap = periodSum (dirs l g) from funext (period_wrap _),
      fderiv_periodSum hb ht,Function.comp_apply,period_eq_rep hb ((tsupport_dir _ _).trans ht)]
    rfl

theorem dirs_axis_wrap (hu : SmoothSlice u) (js : List Axis) :
    dirs (js.map axis) (u ∘ wrap) = (partialsSlice js u) ∘ wrap := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.map_cons,dirs_cons,ih,partialsSlice_cons]
    exact funext fun y => fderiv_wrap_axis (smooth_partialsSlice hu js) y i

theorem product_axes (js : List Axis) : ((js.map axis).map norm).prod = 1 := by
  induction js with
  | nil => rfl
  | cons i js ih => rw [List.map_cons,List.map_cons,List.prod_cons,axis_norm,ih,one_mul]

private theorem compactVectorLift_gap (hsep : ∀ z, flatDist z x < δ → u z = 0) :
    ∀ y ∈ tsupport (compactVectorLift u), δ ≤ ‖y-rep x‖ := by
  have hs : tsupport (compactVectorLift u) ⊆ {y | δ ≤ ‖y-rep x‖} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    intro y hy
    change δ ≤ ‖y-rep x‖
    apply le_of_not_gt
    intro he
    have h := flatDist_wrap_le y (rep x)
    rw [wrap_rep,dist_eq_norm] at h
    exact hy (by rw [compactVectorLift_apply,hsep _ (h.trans_lt he),ite_self])
  exact fun _ hy => hs hy

theorem compactVectorLift_mass (hb : b < 1/2) (hs : ∀ z, b < flatDist z 0 → u z = 0) :
    mass (compactVectorLift u) = ∫ z, ‖u z‖ ∂dx := by
  have he := integral_local_rep (g := fun y => ‖compactVectorLift u y‖) hb (by
    intro y hy
    have hn : y ∉ tsupport (compactVectorLift u) := fun hm =>
      hy.not_ge (by simpa only [mem_closedBall,dist_zero_right] using (compactVectorLift_support hs hm))
    rw [image_eq_zero_of_notMem_tsupport hn,norm_zero])
  rw [mass,← he]
  simp only [compactVectorLift_rep hb hs]

theorem dirs_unitCurlAdj_gap (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ z, b < flatDist z 0 → u z = 0)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ z, flatDist z x < δ*(r/16+b) → u z = 0)
    (l : List Vec) (i : Axis) :
    ‖dirs l (unitCurlAdj hr u ∘ wrap) (rep x) i‖ ≤
      gapCost id δ (b/r) 0 l.length * (l.map norm).prod / r^(l.length+2) *
        (2 * ∫ z, ‖u z‖ ∂dx) := by
  have h := curlAdj_lift_support hr h₀ hs
  rw [unitCurlAdj_eq_period hr h₀ hb hs,dirs_period_wrap hb h,Function.comp_apply,wrap_rep,
    period_eq_rep hb ((tsupport_dirs _ _).trans h),← compactVectorLift_mass hb hs]
  exact norm_dirs_curlAdj_gap hr (by linarith) (compactVectorLift_smooth hb hu hs)
    (compactVectorLift_support hs) hδ h₁ (compactVectorLift_gap hsep) l i

private theorem partials_unitCurlAdj_gap (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ z, b < flatDist z 0 → u z = 0)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ z, flatDist z x < δ*(r/16+b) → u z = 0)
    (js : List Axis) (i : Axis) :
    ‖partialsSlice js (unitCurlAdj hr u) x i‖ ≤
      gapCost id δ (b/r) 0 js.length / r^(js.length+2) * (2 * ∫ z, ‖u z‖ ∂dx) := by
  have h := dirs_unitCurlAdj_gap hr h₀ hb hu hs hδ h₁ hsep (js.map axis) i
  rwa [dirs_axis_wrap (unitCurlAdj_smooth hr h₀ hb hu hs),Function.comp_apply,wrap_rep,
    List.length_map,product_axes,mul_one] at h

private theorem dirs_congr_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Vec → F} {y : Vec} (he : f =ᶠ[𝓝 y] g) (l : List Vec) :
    dirs l f =ᶠ[𝓝 y] dirs l g := by
  induction l with
  | nil => exact he
  | cons v l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with z hz
    exact congrArg (fun T : Vec →L[ℝ] F => T v) hz

theorem dirs_congr_ball {v : Slice} {a : ℝ}
    (h : ∀ z, flatDist z 0 ≤ a → u z = v z) (hx : flatDist x 0 < a) (l : List Vec) :
    dirs l (u ∘ wrap) (rep x) = dirs l (v ∘ wrap) (rep x) := by
  have hc := (continuous_flatDist 0).comp wrap_continuous
  have he : (u ∘ wrap) =ᶠ[𝓝 (rep x)] (v ∘ wrap) := by
    have hx' : flatDist (wrap (rep x)) 0 < a := by rwa [wrap_rep]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx')] with y hy
    exact h _ (le_of_lt hy)
  exact (dirs_congr_germ he l).eq_of_nhds
end CriticalNS.Fourier

end Shard_UnitCurlGap

section Shard_UnitCurlJet

/-! Segment curl transpose on the unit torus; compactly supported lifting and periodization preserve mass at every order. -/
namespace CriticalNS.Fourier

open Set Metric MeasureTheory Chart Bogovskii
open scoped Real ContDiff

variable {b r : ℝ} {u : Slice}

private theorem partialsSlice_outside (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis) :
    ∀ x, b < flatDist x 0 → partialsSlice js u x = 0 := by
  intro x hx
  ext i
  rw [partialsSlice_apply,partials_outside (component_outside hs i) js x hx,PiLp.zero_apply]

private theorem dirs_compactVectorLift (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (l : List Axis) :
    dirs (l.map Hill.axis) (compactVectorLift u) = compactVectorLift (partialsSlice l u) := by
  ext x i
  rw [← congrFun (dirs_coord (compactVectorLift_smooth hb hu hs) _ i) x]
  change dirs _ (compactLift (fun y => u y i)) x = compactLift (fun y => partialsSlice l u y i) x
  rw [← coordDerivs_eq_dirs,coordDerivs_compactLift hb (hu i) (component_outside hs i)]
  simp only [partialsSlice_apply]

private theorem mass_dirs_compactVectorLift (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (l : List Axis) :
    mass (dirs (l.map Hill.axis) (compactVectorLift u)) = sliceMass l u := by
  rw [dirs_compactVectorLift hb hu hs,compactVectorLift_mass hb (partialsSlice_outside hs l)]
  rfl

private theorem norm_dirs_compactVectorLift (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (l : List Axis) (x : Vec) :
    ‖dirs (l.map Hill.axis) (compactVectorLift u) x‖ ≤ ‖partialsSlice l u (wrap x)‖ := by
  rw [dirs_compactVectorLift hb hu hs,compactVectorLift_apply]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem unitCurlAdj_jet_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (js : List Axis) (N : ℕ → ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length → sliceMass ks u ≤ N ks.length) :
    sliceMass js (unitCurlAdj hr u) ≤ curlJetCost r curlMassFactor N js.length := by
  have hc := compactVectorLift_smooth hb hu hs
  have hv := compactVectorLift_support hs
  have ht := curlAdj_lift_support hr h₀ hs
  have hg := contDiff_curlAdj (density_smooth hr) hc (density_tsupport hr).subset hv
  rw [sliceMass,unitCurlAdj_eq_period hr h₀ hb hs,partialsSlice_period_mass hb ht hg,
    coordDerivs_eq_dirs]
  refine (mass_curlAdj_on axes_norm_le hr hc (hv.trans (closedBall_subset_closedBall hbr))
    (map_axes_mem js) N ?_).trans_eq (by rw [List.length_map])
  intro l hl he
  obtain ⟨ks,rfl⟩ := list_axes_map l he
  simp only [List.length_map] at hl
  rw [mass_dirs_compactVectorLift hb hu hs,List.length_map]
  exact hN ks hl

theorem unitCurlAdj_jet_point (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (js : List Axis) (N : ℕ → ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x, ‖partialsSlice ks u x‖ ≤ N ks.length)
    (x : Torus) :
    ‖partialsSlice js (unitCurlAdj hr u) x‖ ≤ curlJetCost r curlTopFactor N js.length := by
  have hc := compactVectorLift_smooth hb hu hs
  have hv := compactVectorLift_support hs
  have ht := curlAdj_lift_support hr h₀ hs
  have hg := contDiff_curlAdj (density_smooth hr) hc (density_tsupport hr).subset hv
  rw [unitCurlAdj_eq_period hr h₀ hb hs,partialsSlice_period hb ht hg,
    period_eq_rep hb ((support_coordDerivs _ _).trans ht),coordDerivs_eq_dirs]
  refine (norm_curlAdj_on axes_norm_le hr hc (hv.trans (closedBall_subset_closedBall hbr))
    (map_axes_mem js) N ?_ (rep x)).trans_eq (by rw [List.length_map])
  intro l hl he y
  obtain ⟨ks,rfl⟩ := list_axes_map l he
  simp only [List.length_map] at hl
  rw [List.length_map]
  exact (norm_dirs_compactVectorLift hb hu hs ks y).trans (hN ks hl _)

end CriticalNS.Fourier

end Shard_UnitCurlJet

section Shard_RadialGradient

/-! Periodized radial cutoff. The gradient is read from the dual norm, and the Hessian introduces √3 only when combining rows. -/
namespace CriticalNS.Radial
open Set Metric MeasureTheory Chart Bogovskii Hill CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff

variable {r a b s D : ℝ} {f : Vec → ℝ}

theorem gradientX_period_dual (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) (x : Torus) :
    innerSL ℝ (gradientX (period f) x) = fderiv ℝ f (rep x) := by
  ext1 v
  have h := congrArg (fderiv ℝ f (rep x)) (axis_decomposition v)
  rw [map_sum] at h
  rw [← h,innerSL_apply_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply,map_smul,mul_comm]
  change v j * partialX j (period f) x = v j * _
  rw [partialX_local_period hr hs hf]

theorem norm_gradientX_period (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) (x : Torus) :
    ‖gradientX (period f) x‖ = ‖iteratedFDeriv ℝ 1 f (rep x)‖ := by
  rw [← innerSL_apply_norm ℝ,gradientX_period_dual hr hs hf,norm_iteratedFDeriv_one]

private theorem norm_gradientX_period_partial (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) (j : Axis) (x : Torus) :
    ‖partialSlice j (gradientX (period f)) x‖ ≤ ‖iteratedFDeriv ℝ 2 f (rep x)‖ := by
  have h : partialX j (period f) = period (dir (axis j) f) :=
    partials_period hr hs hf [j]
  rw [← gradientX_partialX (contDiff_local_period hr hs hf),h,
    norm_gradientX_period hr ((tsupport_dir _ _).trans hs) (contDiff_dir _ hf)]
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,axis_norm,
    one_mul,List.length_singleton,dirs_cons,dirs_nil] using norm_iterated_dirs hf [axis j] 1 (rep x)

theorem cutoff_gradient (hD : 0 < D) (ha : 0 < a) (hb : 0 < b)
    (hr : (a+b)/D < 1/2) (x : Torus) :
    ‖D⁻¹ • gradientX (cutoff D a b) x‖ ≤ cost 1 / b := by
  let s := min a b
  have hs : 0 < s := lt_min ha hb
  have hsa := div_le_div_of_nonneg_right (min_le_left a b) hD.le
  have hsb := div_le_div_of_nonneg_right (min_le_right a b) hD.le
  rw [cutoff_period hD hb hr,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le]
  rw [add_div] at hr
  rw [norm_gradientX_period hr (shell_support (div_pos hb hD))
    (shell_smooth (div_pos ha hD) (div_pos hb hD))]
  refine (mul_le_mul_of_nonneg_left (shell_bound_scaled (div_pos hs hD) hsa hsb (rep x)
    (show 1 ≠ (0:ℕ) by decide)) (inv_pos.mpr hD).le).trans_eq ?_
  rw [pow_one]
  change D⁻¹ * (s/D / (b/D) * (cost 1 / (s/D))) = _
  field_simp

private theorem cutoff_hessian_of_le (hD : 0 < D) (hs : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (cutoff D a b)) x‖ ≤
      Real.sqrt 3 * (cost 2 / (b*s)) := by
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  rw [cutoff_period hD hb hr]
  rw [add_div] at hr
  refine norm_stress_le_rows_const (div_nonneg (cost_nonneg _) (by positivity)) (fun j => ?_)
  rw [PiLp.smul_apply,spatialGradient_apply,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hD).le]
  have h := (norm_gradientX_period_partial hr (shell_support (div_pos hb hD))
    (shell_smooth (div_pos ha hD) (div_pos hb hD)) j x).trans (shell_bound_scaled
      (div_pos hs hD) (div_le_div_of_nonneg_right hsa hD.le)
      (div_le_div_of_nonneg_right hsb hD.le) _ (by decide))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_pos.mpr hD).le)
    (inv_pos.mpr hD).le).trans_eq ?_
  field_simp

theorem cutoff_hessian (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a)
    (hr : (a+b)/D < 1/2) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (cutoff D a b)) x‖ ≤
      Real.sqrt 3 * (cost 2 / b^2) := by
  simpa only [sq] using cutoff_hessian_of_le hD hb hba le_rfl hr x

private theorem cutoff_hessian_wide {R : ℝ} (hD : 0 < D) (hb : 0 < b)
    (ha : R/3 ≤ a) (hout : a+b ≤ 9*R/10) (hr : (a+b)/D < 1/2) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (cutoff D a b)) x‖ ≤
      Real.sqrt 3 * (17/10) * (cost 2 / b^2) := by
  have h := le_min_iff.mp (min_width_ge hb.le ha hout)
  refine (cutoff_hessian_of_le hD (by positivity : 0 < (10/17)*b) h.1 h.2 hr x).trans_eq ?_
  field_simp
end CriticalNS.Radial

end Shard_RadialGradient

section Shard_RadialDual

/-! Dual constants after stripping the physical radius. Writing M for the interior ball function bound and N for the physical gradient bound,
these multiply the M/R and N costs respectively. -/
namespace CriticalNS.Fourier
open Set MeasureTheory Rotations
open scoped ENNReal

variable {R D B G H M N : ℝ} {χ : Torus → ℝ} {φ : Slice}

@[expose] def localGradientCost (W G : ℝ) := 1 + Real.sqrt 3 * (G * (W/3))
@[expose] def localValueCost (W G H : ℝ) := G + (W/2*H + Real.sqrt 3 * (G/2))

private theorem localStressCost_split (B W G H : ℝ) :
    localStressCost B W G H = localGradientCost W G + localValueCost W G H * B := by
  unfold localStressCost localGradientCost localValueCost
  ring

private theorem localForceCost_scale (hR : 0 < R) (W G : ℝ) :
    localForceCost (W*R) (G/R) = localForceCost W G := by
  unfold localForceCost
  field_simp

private theorem localStressCost_scale (hR : 0 < R) (B W G H : ℝ) :
    localStressCost (B*R) (W*R) (G/R) (H/R^2) = localStressCost B W G H := by
  unfold localStressCost
  field_simp

private theorem width_scale (hD : 0 < D) (B R : ℝ) :
    D * (B*R/D + R/D/16) = (B + 1/16)*R := by
  field_simp

private theorem scaled_radius (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B) :
    R/D/16 ≤ B*R/D := by
  rw [div_right_comm,div_eq_inv_mul R 16]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using hB : (16:ℝ)⁻¹ ≤ B) hR.le) hD.le

theorem scaledTest_bound (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B)
    (hc : ∀ x, B*R/D < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ 1)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G/R)
    (hM : ∀ z, flatDist z 0 ≤ B*R/D → ‖φ z‖ ≤ M) (x : Torus) :
    ‖unitTest (div_pos hR hD) χ φ x‖ ≤ localForceCost (B+1/16) G * M := by
  have h₀ := scaled_radius hD hR hB
  refine (unitTest_physical hD (div_pos hR hD) h₀ hc hA hG hM x).trans_eq ?_
  rw [width_scale hD]
  unfold localForceCost
  field_simp

theorem scaledTest_gradient (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B)
    (hb : B*R/D < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, B*R/D < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G/R)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H/R^2) (hφ : SmoothSlice φ)
    (hM : ∀ z, flatDist z 0 ≤ B*R/D → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ B*R/D → ‖spatialGradient D φ z‖ ≤ N) (x : Torus) :
    ‖spatialGradient D (unitTest (div_pos hR hD) χ φ) x‖ ≤
      localGradientCost (B+1/16) G * N + localValueCost (B+1/16) G H * (M/R) := by
  have h₀ := scaled_radius hD hR hB
  refine (spatialGradient_unitTest hD (div_pos hR hD) h₀ hb hχ hc hφ hA hG hH hM hN x).trans_eq ?_
  rw [width_scale hD]
  unfold localGradientCost localValueCost
  field_simp
  ring

theorem forceNorm_scaled (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B)
    (hb : B*R/D < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, B*R/D < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G/R)
    (F : Residual) :
    forceNorm (localizeResidual (div_pos hR hD) hb hχ hc F) ≤
      ENNReal.ofReal (localForceCost (B+1/16) G) * forceNorm F := by
  refine (forceNorm_localize hD (div_pos hR hD) (scaled_radius hD hR hB)
    hb hχ hc hA hG F).trans_eq ?_
  rw [width_scale hD,localForceCost_scale hR]

theorem stressNorm_scaled (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B)
    (hb : B*R/D < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, B*R/D < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G/R)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H/R^2)
    (hact : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    {F : Residual} (hF : EquivariantResidual F) :
    stressNorm D (localizeResidual (div_pos hR hD) hb hχ hc F) ≤
      ENNReal.ofReal (localStressCost B (B+1/16) G H) * stressNorm D F := by
  refine (stressNorm_localize hD (div_pos hR hD) (scaled_radius hD hR hB)
    hb hχ hc hA hG hH hact hF).trans_eq ?_
  rw [width_scale hD,mul_div_cancel₀ _ hD.ne',localStressCost_scale hR]
end CriticalNS.Fourier

end Shard_RadialDual
