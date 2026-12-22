module

public import CriticalNS.Vortex.BogovskiiSecond
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! 有序方向微分的各个分配按落在输入上的导数个数合并。
同一项的常数可随两个阶数独立变化。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

/-- i 表示落在输入上的导数个数。 -/
def leibnizSum (n : ℕ) (C : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C (n-i) i

theorem leibnizSum_zero (C : ℕ → ℕ → ℝ) : leibnizSum 0 C = C 0 0 := by
  simp [leibnizSum]

theorem leibnizSum_succ (n : ℕ) (C : ℕ → ℕ → ℝ) :
    leibnizSum (n+1) C = leibnizSum n (fun a b => C a (b+1)) +
      leibnizSum n (fun a b => C (a+1) b) := by
  unfold leibnizSum
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,Nat.cast_add,
    add_mul,Finset.sum_add_distrib,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
  rw [add_assoc]
  congr 1
  rw [Finset.sum_range_succ,Finset.sum_range_succ' (n := n)]
  simp only [Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,Nat.choose_zero_right,
    Nat.cast_one,one_mul,Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hit := Finset.mem_range.mp hi
  rw [show n - (i+1) + 1 = n-i by omega]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {A B : ℝ} {w : ℝ → ℝ}

theorem dirs_append (a b : List Vec) (g : Vec → F) :
    dirs (a++b) g = dirs a (dirs b g) := by
  induction a with
  | nil => rfl
  | cons v a ih => rw [List.cons_append, dirs_cons, dirs_cons, ih]

/-- 只要求用到的阶数上的单项估计。M 可取 L¹ 质量或任一点的范数。 -/
theorem dirs_weighted_le_on (E : Set Vec) [CompleteSpace F] {K : Vec → F}
    (M : (Vec → F) → ℝ)
    (hplus : ∀ {g h : Vec → F}, Integrable g → Integrable h → M (g+h) ≤ M g + M h)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w)
    (C : ℕ → ℕ → ℝ) {l : List Vec} (hl : ∀ v ∈ l, v ∈ E)
    (hterm : ∀ (a b : List Vec), a.length + b.length = l.length →
      (∀ v ∈ a, v ∈ E) → (∀ v ∈ b, v ∈ E) →
        M (weighted w (dirs a ρ) (dirs b f) K) ≤ C a.length b.length) :
    M (dirs l (weighted w ρ f K)) ≤ leibnizSum l.length C := by
  induction l using List.reverseRec generalizing ρ f C with
  | nil =>
    rw [List.length_nil,leibnizSum_zero]
    exact hterm [] [] rfl (by simp) (by simp)
  | append_singleton l v ih =>
    have hv := hl v (by simp)
    have hl' : ∀ z ∈ l, z ∈ E := fun z hz => hl z (by simp [hz])
    have hvs := (tsupport_dir v f).trans hsf
    have hvρ := (tsupport_dir v ρ).trans hsρ
    rw [dirs_append,dirs_cons,dirs_nil,dirs_dir_weighted hρ hf hsρ hsf hK hw,
      List.length_append,List.length_singleton,leibnizSum_succ]
    refine le_trans (hplus
      (integrable_dirs_weighted hρ (contDiff_dir v hf) hsρ hvs hK hw l)
      (integrable_dirs_weighted (contDiff_dir v hρ) hf hvρ hsf hK hw l)) (add_le_add ?_ ?_)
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

theorem dirs_weighted_le [CompleteSpace F] {K : Vec → F}
    (M : (Vec → F) → ℝ)
    (hplus : ∀ {g h : Vec → F}, Integrable g → Integrable h → M (g+h) ≤ M g + M h)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w)
    (C : ℕ → ℕ → ℝ) {l : List Vec} (hl : ∀ v ∈ l, ‖v‖ ≤ 1)
    (hterm : ∀ (a b : List Vec), a.length + b.length = l.length →
      (∀ v ∈ a, ‖v‖ ≤ 1) → (∀ v ∈ b, ‖v‖ ≤ 1) →
        M (weighted w (dirs a ρ) (dirs b f) K) ≤ C a.length b.length) :
    M (dirs l (weighted w ρ f K)) ≤ leibnizSum l.length C :=
  dirs_weighted_le_on {v | ‖v‖ ≤ 1} M hplus hρ hf hsρ hsf hK hw C hl hterm

end CriticalNS.Bogovskii
