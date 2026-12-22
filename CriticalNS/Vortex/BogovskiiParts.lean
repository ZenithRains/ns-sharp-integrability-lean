module

public import CriticalNS.Vortex.BogovskiiDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Ring

/-! 只在位移 z 上分部积分，保留 t 与 1−t 两个因子。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Filter Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {A B t : ℝ}

theorem integrable_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) (x : Vec) : Integrable (fiber ρ f K t x) := by
  exact (integrableOn_fiber hρ hf hK t x (A+B)).integrable_of_forall_notMem_eq_zero
    (fiber_eq_zero hsρ hsf K t x)

theorem integrable_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (ht : t ∈ Icc (0:ℝ) 1) : Integrable (slab ρ f K t) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  have hc : Continuous (slab ρ f K t) := (contDiff_slab hρ hf hsρ hsf hK).continuous.comp
    (continuous_id.prodMk continuous_const)
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hρc hfc)
      (support_slab ρ f K ht))

theorem dir_shift (hf : ContDiff ℝ ∞ f) (v x z : Vec) (t : ℝ) :
    dir v (fun y => f (x+t • y)) z = t * dir v f (x+t • z) := by
  have ha : HasFDerivAt (fun y => x+t • y) (t • ContinuousLinearMap.id ℝ Vec) z :=
    ((hasFDerivAt_id z).const_smul t).const_add x
  unfold dir
  change fderiv ℝ (f ∘ fun y => x+t • y) z v = _
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp z ha).fderiv]
  simp [smul_eq_mul]

theorem dir_shift_smul_id (hρ : ContDiff ℝ ∞ ρ) (v x z : Vec) (t : ℝ) :
    dir v (fun y => ρ (x+t • y) • y) z =
      ρ (x+t • z) • v + (t * dir v ρ (x+t • z)) • z := by
  have h : DifferentiableAt ℝ (fun y => ρ (x+t • y)) z :=
    (hρ.differentiable (by simp) _).comp z (by fun_prop)
  rw [← dir_shift hρ]
  unfold dir
  change fderiv ℝ ((fun y : Vec => ρ (x+t • y)) • (id : Vec → Vec)) z v = _
  rw [(h.hasFDerivAt.smul (hasFDerivAt_id z)).fderiv]
  simp

theorem slab_parts (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v : Vec) (t : ℝ) (x : Vec) :
    (1-t) • slab ρ (dir v f) id t x =
      slab ρ f (fun _ => v) t x + t • slab (dir v ρ) f id t x := by
  let a := fun z : Vec => f (x+(t-1) • z)
  let b := fun z : Vec => ρ (x+t • z) • z
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have ha' : (fun z => fderiv ℝ a z v • b z) =
      fun z => (t-1) • fiber ρ (dir v f) id t x z := by
    funext z
    change dir v a z • b z = _
    unfold a b
    rw [dir_shift hf]
    simp only [fiber, id_eq,smul_smul]
    ring_nf
  have hb' : (fun z => a z • fderiv ℝ b z v) =
      fun z => fiber ρ f (fun _ => v) t x z + t • fiber (dir v ρ) f id t x z := by
    funext z
    change a z • dir v b z = _
    unfold a b
    rw [dir_shift_smul_id hρ]
    simp only [fiber, id_eq, smul_add, smul_smul]
    ring_nf
  have hab : (fun z => a z • b z) = fiber ρ f id t x := by
    funext z
    simp only [a,b,fiber,id_eq,smul_smul,mul_comm]
  have h₁ := integrable_fiber hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) contDiff_id t x
  have h₂ := integrable_fiber hρ hf hsρ hsf
    (show ContDiff ℝ ∞ (fun _ : Vec => v) from contDiff_const) t x
  have h₃ := integrable_fiber (contDiff_dir v hρ) hf
    ((tsupport_dir v ρ).trans hsρ) hsf contDiff_id t x
  have hp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := a) (g := b)
    (v := v) (μ := volume) (by rw [ha']; exact h₁.smul (t-1))
    (by rw [hb']; exact h₂.add (h₃.smul t))
    (by rw [hab]; exact integrable_fiber hρ hf hsρ hsf contDiff_id t x)
    (fun z _ => ha.differentiable (by simp) z) (fun z _ => hb.differentiable (by simp) z)
  rw [ha', hb', integral_add h₂ (show Integrable (fun z => t • fiber (dir v ρ) f id t x z) from h₃.smul t), integral_smul, integral_smul,
    ← neg_smul, neg_sub] at hp
  exact hp.symm

/-- 物理欧氏坐标下的 L¹ 质量。 -/
def mass (g : Vec → F) : ℝ := ∫ x, ‖g x‖

omit [NormedSpace ℝ F] in
theorem mass_nonneg (g : Vec → F) : 0 ≤ mass g := integral_nonneg fun _ => norm_nonneg _

omit [NormedSpace ℝ F] in
theorem mass_add_le {g h : Vec → F} (hg : Integrable g) (hh : Integrable h) :
    mass (g+h) ≤ mass g + mass h := by
  unfold mass
  rw [← integral_add hg.norm hh.norm]
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    (hg.norm.add hh.norm) (Eventually.of_forall fun x => norm_add_le _ _)

theorem mass_smul (c : ℝ) (g : Vec → F) : mass (c • g) = ‖c‖ * mass g := by
  simp only [mass,Pi.smul_apply,norm_smul,integral_const_mul]

omit [NormedSpace ℝ F] in
theorem integrable_supported {g : Vec → F} (hg : Continuous g)
    (hs : tsupport g ⊆ closedBall 0 A) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hs))

theorem mass_slab_near (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (v : Vec) (t : ℝ) :
    mass (slab ρ (dir v f) id t) ≤ (mass ρ * mass (dir v f)) * (A+B) :=
  integral_norm_slab (integrable_supported hρ.continuous hsρ)
    (integrable_supported (contDiff_dir v hf).continuous ((tsupport_dir v f).trans hsf))
    hsρ ((tsupport_dir v f).trans hsf) hAB (fun _ hz => hz) t

theorem mass_slab_far (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (v : Vec) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t) * mass (slab ρ (dir v f) id t) ≤
      (mass ρ * ‖v‖ + t * (A+B) * mass (dir v ρ)) * mass f := by
  have hvs := (tsupport_dir v ρ).trans hsρ
  have he : (1-t) • slab ρ (dir v f) id t =
      slab ρ f (fun _ => v) t + t • slab (dir v ρ) f id t :=
    funext (slab_parts hρ hf hsρ hsf v t)
  have h₀ : ContDiff ℝ ∞ (fun _ : Vec => v) := contDiff_const
  have h₁ := integrable_slab hρ hf hsρ hsf h₀ ht
  have h₂ := integrable_slab (contDiff_dir v hρ) hf hvs hsf contDiff_id ht
  have h := mass_add_le h₁ (h₂.smul t)
  rw [← he,mass_smul,mass_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1] at h
  have hu : mass (slab ρ f (fun _ => v) t) ≤ (mass ρ * mass f) * ‖v‖ :=
    integral_norm_slab (integrable_supported hρ.continuous hsρ)
      (integrable_supported hf.continuous hsf) hsρ hsf (norm_nonneg _) (fun _ _ => le_rfl) t
  have hv : mass (slab (dir v ρ) f id t) ≤ (mass (dir v ρ) * mass f) * (A+B) :=
    integral_norm_slab (integrable_supported (contDiff_dir v hρ).continuous hvs)
      (integrable_supported hf.continuous hsf) hvs hsf hAB (fun _ hz => hz) t
  exact (h.trans (add_le_add hu (mul_le_mul_of_nonneg_left hv ht.1))).trans_eq (by ring)

end CriticalNS.Bogovskii
