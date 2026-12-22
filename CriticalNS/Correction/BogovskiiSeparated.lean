module

public import CriticalNS.Correction.BogovskiiSlab
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 支撑分离时的固定时间界。三维换元产生三次幂，每次空间微分再损失一次。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {ρ f : Vec → ℝ} {A B M N t δ : ℝ} {x : Vec}

/-- 由支撑端点和位移界得到精确的时间截断，不必对分离距离作光滑截断。 -/
theorem slab_zero_of_gap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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

theorem dirs_slab_zero_of_gap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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

theorem shifted_mass (ht : t < 1) (x : Vec) (f : Vec → ℝ) :
    (∫ z, ‖f (x + (t-1) • z)‖) = ((1-t)^3)⁻¹ * mass f := by
  have he := Measure.integral_comp_smul volume (fun y : Vec => ‖f (x+y)‖) (t-1)
  rw [integral_add_left_eq_self (fun y => ‖f y‖) x,abs_inv,abs_pow,abs_sub_comm,
    abs_of_pos (sub_pos.mpr ht),smul_eq_mul] at he
  simpa only [mass,Vec,Axis,finrank_euclideanSpace,Fintype.card_fin] using he

theorem norm_slab_mass {K : Vec → Vec}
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

theorem norm_dirs_slab_const_mass (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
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

/-- 每项成本使用密度的第 k 阶和第 k−1 阶导数。位移只有一次可微分。 -/
theorem norm_dirs_slab_id_mass (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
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
