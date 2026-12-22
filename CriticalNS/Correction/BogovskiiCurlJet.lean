module

public import CriticalNS.Correction.BogovskiiCurlMass
public import CriticalNS.Vortex.BogovskiiHigher
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 向量线段算子在两端的有序方向导数。允许在中心密度上先作任意阶归一化有序导数。保留线段权重的 1/2 和位移球的一阶矩。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set Metric MeasureTheory Filter CriticalNS.Fourier
open scoped ContDiff Real

variable {A B R U V : ℝ} {ρ : Vec → ℝ} {f : Vec → Vec} {l d : List Vec}

theorem norm_curlSlab (hsρ : tsupport ρ ⊆ closedBall 0 A)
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

theorem norm_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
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

theorem dirs_curlAdj_le_on (E : Set Vec)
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

def curlMassFactor (k : ℕ) := 17/32 * densityMass k

def curlTopFactor (k : ℕ) := π/2 * (17/16)^4 * densityTop k

theorem curlMassFactor_nonneg (k : ℕ) : 0 ≤ curlMassFactor k :=
  mul_nonneg (by norm_num) (densityMass_nonneg _)

theorem curlTopFactor_nonneg (k : ℕ) : 0 ≤ curlTopFactor k :=
  mul_nonneg (by positivity) (densityTop_nonneg _)

def curlJetCost (R : ℝ) (C N : ℕ → ℝ) (k : ℕ) :=
  leibnizSum k fun a b => R * (C a / R^a * N b)

theorem mass_curlAdj_scaled_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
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

theorem norm_curlAdj_scaled_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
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

theorem mass_curlAdj_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hl : ∀ v ∈ l, v ∈ E) (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) →
      mass (dirs b f) ≤ N b.length) :
    mass (dirs l (curlAdj (density hR) f)) ≤ curlJetCost R curlMassFactor N l.length := by
  simpa only [scaledDensity_nil,List.length_nil,Nat.add_zero] using
    mass_curlAdj_scaled_on (d := []) hE hR (by simp) hf hsf hl N hN

theorem norm_curlAdj_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hl : ∀ v ∈ l, v ∈ E) (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) →
      ∀ x, ‖dirs b f x‖ ≤ N b.length) (x : Vec) :
    ‖dirs l (curlAdj (density hR) f) x‖ ≤ curlJetCost R curlTopFactor N l.length := by
  simpa only [scaledDensity_nil,List.length_nil,Nat.add_zero] using
    norm_curlAdj_scaled_on (d := []) hE hR (by simp) hf hsf hl N hN x

end CriticalNS.Bogovskii
