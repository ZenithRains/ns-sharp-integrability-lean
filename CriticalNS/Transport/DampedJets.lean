module

public import CriticalNS.Transport.Hill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 阻尼输运的空间交换余项

每个空间偏导都乘上同一长度 w。用偏导序列保留求导顺序，逐次分配乘积求导，
在同一点以两个局部上界控制全部项。无需空间最大值或正则化绝对值。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Hill
open scoped ContDiff

variable {w : ℝ} {f g : Vec → ℝ} {v : Vec → Vec}

/-- 单步缩放偏导。 -/
def step (w : ℝ) (i : Axis) (f : Vec → ℝ) (x : Vec) : ℝ :=
  w * fderiv ℝ f x (axis i)

/-- 从右向左求导，各阶的权重为 w 的对应次幂。 -/
def jet (w : ℝ) : List Axis → (Vec → ℝ) → Vec → ℝ
  | [] => id
  | i :: l => fun f => step w i (jet w l f)

@[simp] theorem jet_nil (w : ℝ) (f : Vec → ℝ) : jet w [] f = f := rfl

theorem jet_cons (w : ℝ) (i : Axis) (l : List Axis) (f : Vec → ℝ) :
    jet w (i :: l) f = step w i (jet w l f) := rfl

theorem jet_append (w : ℝ) (l m : List Axis) (f : Vec → ℝ) :
    jet w (l ++ m) f = jet w l (jet w m f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, jet_cons, jet_cons, ih]

theorem smooth_step (hf : ContDiff ℝ ∞ f) (w : ℝ) (i : Axis) :
    ContDiff ℝ ∞ (step w i f) :=
  contDiff_const.mul ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

theorem smooth_jet (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) :
    ContDiff ℝ ∞ (jet w l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact smooth_step ih w i

theorem smooth_coord (hv : ContDiff ℝ ∞ v) (j : Axis) :
    ContDiff ℝ ∞ (fun x => v x j) :=
  (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).contDiff.comp hv

theorem jet_const_mul (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) (c : ℝ) :
    jet w l (fun x => c * f x) = fun x => c * jet w l f x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, jet_cons, ih]
    funext x
    rw [step, step, fderiv_const_mul ((smooth_jet hf w l).differentiable (by simp) x)]
    exact mul_left_comm _ _ _

theorem jet_scale (hf : ContDiff ℝ ∞ f) (w z : ℝ) (l : List Axis) :
    jet (w * z) l f = fun x => w ^ l.length * jet z l f x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [jet_cons, jet_cons, ih]
    funext x
    rw [step, step, fderiv_const_mul ((smooth_jet hf z l).differentiable (by simp) x),
      smul_apply, smul_eq_mul, List.length_cons, pow_succ]
    ring

theorem jet_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (l : List Axis) :
    jet w l (f + g) = jet w l f + jet w l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, jet_cons, jet_cons, ih]
    funext x
    rw [Pi.add_apply, step, step, step,
      fderiv_add ((smooth_jet hf w l).differentiable (by simp) x)
        ((smooth_jet hg w l).differentiable (by simp) x),
      add_apply, mul_add]

theorem jet_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (l : List Axis) :
    jet w l (f - g) = jet w l f - jet w l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, jet_cons, jet_cons, ih]
    funext x
    rw [Pi.sub_apply, step, step, step,
      fderiv_sub ((smooth_jet hf w l).differentiable (by simp) x)
        ((smooth_jet hg w l).differentiable (by simp) x),
      sub_apply, mul_sub]

theorem jet_sum {ι : Type*} {S : Finset ι} {u : ι → Vec → ℝ}
    (hu : ∀ i ∈ S, ContDiff ℝ ∞ (u i)) (w : ℝ) (l : List Axis) :
    jet w l (∑ i ∈ S, u i) = ∑ i ∈ S, jet w l (u i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [jet_cons, ih]
    funext x
    simp only [jet_cons, step, fderiv_sum (fun i hi =>
      (smooth_jet (hu i hi) w l).differentiable (by simp) x),
      sum_apply, Finset.mul_sum, Finset.sum_apply]

theorem step_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (i : Axis) :
    step w i (f * g) = (step w i f) * g + f * (step w i g) := by
  funext x
  simp only [step, Pi.add_apply, Pi.mul_apply, fderiv_mul (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- 二项和。下标 j 的系数为 n 选 j，递推保留每一阶输入的常数。 -/
def binomial (P : ℕ → ℝ) : ℕ → ℝ
  | 0 => P 0
  | n + 1 => binomial (fun j => P (j + 1)) n + binomial P n

theorem binomial_le {P Q : ℕ → ℝ} (n : ℕ) (h : ∀ j ≤ n, P j ≤ Q j) :
    binomial P n ≤ binomial Q n := by
  induction n generalizing P Q with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [binomial, binomial]
    exact add_le_add (ih fun j hj => h _ (Nat.succ_le_succ hj))
      (ih fun j hj => h _ (by omega))

theorem binomial_const (C : ℝ) (n : ℕ) : binomial (fun _ => C) n = 2 ^ n * C := by
  induction n with
  | zero => simp [binomial]
  | succ n ih => rw [binomial, ih, pow_succ]; ring

/-- 乘积估计只对第二因子取各阶共同的上界。 -/
theorem jet_mul_le {P : ℕ → ℝ} {Q : ℝ} {x : Vec}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Axis)
    (hp : ∀ m : List Axis, m.length ≤ l.length → |jet w m f x| ≤ P m.length)
    (hq : ∀ m : List Axis, m.length ≤ l.length → |jet w m g x| ≤ Q) :
    |jet w l (f * g) x| ≤ binomial P l.length * Q := by
  induction l using List.reverseRecOn generalizing f g P with
  | nil =>
    rw [jet_nil, Pi.mul_apply, abs_mul, List.length_nil, binomial]
    exact mul_le_mul (hp [] le_rfl) (hq [] le_rfl) (abs_nonneg _)
      ((abs_nonneg _).trans (hp [] le_rfl))
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton] at hp hq ⊢
    rw [jet_append, jet_cons, jet_nil, step_mul hf hg,
      jet_add (f := step w i f * g) (g := f * step w i g)
        ((smooth_step hf w i).mul hg) (hf.mul (smooth_step hg w i)),
      Pi.add_apply]
    have h₁ := ih (P := fun j => P (j + 1)) (smooth_step hf w i) hg (fun m hm => by
      simpa only [jet_append, jet_cons, jet_nil, List.length_append, List.length_singleton] using hp (m ++ [i]) (by simp [hm]))
        (fun m hm => hq _ (by omega))
    have h₂ := ih (P := P) hf (smooth_step hg w i) (fun m hm => hp _ (by omega)) (fun m hm => by
      simpa only [jet_append, jet_cons, jet_nil, List.length_append, List.length_singleton] using hq (m ++ [i]) (by simp [hm]))
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [binomial, add_mul]

/-- 两个序列分别对应阻尼与漂移，均从一次导数开始计数。第一个指标是
已经交换的偏导数，第二个是随后施加的偏导数。 -/
def loss (S V : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, m => loss S V n (m + 1) + binomial S m + 3 * binomial V m

theorem loss_le {S V S' V' : ℕ → ℝ} (n m : ℕ)
    (hS : ∀ j < n + m, S j ≤ S' j) (hV : ∀ j < n + m, V j ≤ V' j) :
    loss S V n m ≤ loss S' V' n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    rw [loss, loss]
    exact add_le_add (add_le_add (ih _ (fun j hj => hS j (by omega))
      (fun j hj => hV j (by omega))) (binomial_le _ fun j hj => hS j (by omega)))
      (mul_le_mul_of_nonneg_left (binomial_le _ fun j hj => hV j (by omega)) (by norm_num))

theorem loss_const (S V : ℝ) (n m : ℕ) :
    loss (fun _ => S) (fun _ => V) n m = 2 ^ m * (2 ^ n - 1) * (S + 3 * V) := by
  induction n generalizing m with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, ih, binomial_const, binomial_const, pow_succ, pow_succ]
    ring

/-- 空间缩放偏导和漂移阻尼算子交换的余项。漂移项已把权重移到解的下一阶上。 -/
def remainder (w : ℝ) (v : Vec → Vec) (κ f : Vec → ℝ) :
    List Axis → Vec → ℝ
  | [] => 0
  | i :: l =>
    step w i (remainder w v κ f l) - step w i κ * jet w l f -
      ∑ j : Axis, step 1 i (fun x => v x j) * jet w (j :: l) f

variable {κ : Vec → ℝ}

theorem smooth_sum {ι : Type*} {S : Finset ι} {u : ι → Vec → ℝ}
    (hu : ∀ i ∈ S, ContDiff ℝ ∞ (u i)) : ContDiff ℝ ∞ (∑ i ∈ S, u i) := by
  have h : (∑ i ∈ S, u i) = fun x => ∑ i ∈ S, u i x := by
    funext x
    exact Finset.sum_apply x S u
  rw [h]
  exact ContDiff.sum hu

theorem smooth_remainder (hv : ContDiff ℝ ∞ v) (hκ : ContDiff ℝ ∞ κ)
    (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) :
    ContDiff ℝ ∞ (remainder w v κ f l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    rw [remainder]
    refine ContDiff.sub (ContDiff.sub (smooth_step ih w i)
      ((smooth_step hκ w i).mul (smooth_jet hf w l))) ?_
    exact smooth_sum fun j _ =>
      (smooth_step (smooth_coord hv j) 1 i).mul (smooth_jet hf w (j :: l))

theorem jet_zero (w : ℝ) (l : List Axis) : jet w l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, ih]
    funext x
    simp [step]

/-- 点态交换界。S 和 V 只须分别控制该点的阻尼和漂移的一次及更高阶偏导。
索引 m 用于归纳，应用时取空序列。 -/
theorem jet_remainder_le {x : Vec} {S V : ℕ → ℝ} {B : ℝ}
    (hv : ContDiff ℝ ∞ v) (hκ : ContDiff ℝ ∞ κ) (hf : ContDiff ℝ ∞ f)
    (l m : List Axis)
    (hs : ∀ i (p : List Axis), p.length < l.length + m.length →
      |jet w p (step w i κ) x| ≤ S p.length)
    (hu : ∀ i j (p : List Axis), p.length < l.length + m.length →
      |jet w p (step 1 i (fun y => v y j)) x| ≤ V p.length)
    (hB : ∀ p : List Axis, p.length ≤ l.length + m.length → |jet w p f x| ≤ B) :
    |jet w m (remainder w v κ f l) x| ≤ loss S V l.length m.length * B := by
  induction l generalizing m with
  | nil => simp [remainder, jet_zero, loss]
  | cons i l ih =>
    rw [remainder, List.length_cons, loss]
    simp only [List.length_cons] at hs hu hB
    let L (j : Axis) := step 1 i (fun y => v y j) * jet w (j :: l) f
    have hL (j : Axis) (_ : j ∈ Finset.univ) : ContDiff ℝ ∞ (L j) :=
      (smooth_step (smooth_coord hv j) 1 i).mul (smooth_jet hf w (j :: l))
    have hR := smooth_step (smooth_remainder hv hκ hf w l) w i
    have hK : ContDiff ℝ ∞ (step w i κ * jet w l f) :=
      (smooth_step hκ w i).mul (smooth_jet hf w l)
    rw [jet_sub (f := step w i (remainder w v κ f l) - step w i κ * jet w l f)
        (hR.sub hK) (smooth_sum hL), jet_sub hR hK, jet_sum hL,
      Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, add_mul, add_mul]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · have h := ih (m ++ [i])
        (fun a p hp => hs a p (by simp only [List.length_append, List.length_singleton] at hp; omega))
        (fun a b p hp => hu a b p (by simp only [List.length_append, List.length_singleton] at hp; omega))
        (fun p hp => hB p (by simp only [List.length_append, List.length_singleton] at hp; omega))
      simpa only [List.length_append, List.length_singleton, jet_append, jet_cons, jet_nil] using h
    · refine jet_mul_le (smooth_step hκ w i) (smooth_jet hf w l) m
        (fun p hp => hs i p (by omega)) (fun p hp => ?_)
      rw [← jet_append]
      exact hB _ (by rw [List.length_append]; omega)
    · have hj (j : Axis) (_ : j ∈ Finset.univ) :
          |jet w m (L j) x| ≤ binomial V m.length * B := by
        refine jet_mul_le (smooth_step (smooth_coord hv j) 1 i) (smooth_jet hf w (j :: l)) m
          (fun p hp => hu i j p (by omega)) (fun p hp => ?_)
        rw [← jet_append]
        exact hB _ (by rw [List.length_append, List.length_cons]; omega)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hj).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
        mul_assoc]


/-- 换序后可直接读出从 n 阶到 n+1 阶实际增加的系数。 -/
theorem loss_succ (S V : ℕ → ℝ) (n m : ℕ) :
    loss S V (n + 1) m =
      loss S V n m + binomial S (n + m) + 3 * binomial V (n + m) := by
  induction n generalizing m with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, ih, show loss S V (n + 1) m =
      loss S V n (m + 1) + binomial S m + 3 * binomial V m from rfl,
      show n.succ + m = n + (m + 1) by omega]
    ring

theorem loss_mono {S V : ℕ → ℝ} (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (m : ℕ) : Monotone (fun n => loss S V n m) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hnn {P : ℕ → ℝ} (hp : ∀ j, 0 ≤ P j) (p : ℕ) : 0 ≤ binomial P p := by
    simpa only [binomial_const, mul_zero] using
      binomial_le (P := fun _ => 0) (Q := P) p (fun j _ => hp j)
  rw [loss_succ]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hnn hS _))
    (mul_nonneg (by norm_num) (hnn hV _))

theorem loss_scale (S V : ℕ → ℝ) (c : ℝ) (n m : ℕ) :
    loss (fun j => S j * c) (fun j => V j * c) n m = loss S V n m * c := by
  have hb (P : ℕ → ℝ) (p : ℕ) :
      binomial (fun j => P j * c) p = binomial P p * c := by
    induction p generalizing P with
    | zero => rfl
    | succ p ih =>
      rw [binomial, binomial, ih (fun j => P (j + 1)), ih P, add_mul]
  induction n generalizing m with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, loss, ih, hb, hb]
    ring

end CriticalNS.Damped
