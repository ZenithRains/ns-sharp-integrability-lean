module

public import CriticalNS.Vortex.BogovskiiLeibniz
public import CriticalNS.Vortex.CompactEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
对各阶有序坐标偏导使用相同的二项式系数。
一个因子取逐点上界，另一个取 L¹。只需界定所用阶数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Bogovskii

variable {f g : Torus → ℝ}

theorem partialMass_mul_le (hf : SmoothScalar f) (hg : SmoothScalar g)
    (js : List Axis) (A B : ℕ → ℝ)
    (hA : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x, |partials ks f x| ≤ A ks.length)
    (hB : ∀ ks : List Axis, ks.length ≤ js.length → partialMass ks g ≤ B ks.length) :
    partialMass js (fun x => f x * g x) ≤ leibnizSum js.length (fun a b => A a * B b) := by
  induction js using List.reverseRec generalizing f g A B with
  | nil =>
    rw [List.length_nil, leibnizSum_zero]
    have hA₀ : 0 ≤ A 0 := (abs_nonneg _).trans (hA [] le_rfl 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB [] le_rfl) hA₀)
    unfold partialMass
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_partialMass hg []).const_mul (A 0)) (ae_of_all _ fun x => ?_)
    change ‖f x * g x‖ ≤ A 0 * ‖g x‖
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hA [] le_rfl x) (norm_nonneg _)
  | append_singleton js j ih =>
    rw [partialMass_append_singleton, funext (partialX_mul hf hg j), List.length_append,
      List.length_singleton, leibnizSum_succ, add_comm]
    refine (partialMass_add_le (f := fun x => partialX j f x * g x)
      (g := fun x => f x * partialX j g x)
      ((hf.partialX j).mul hg) (hf.mul (hg.partialX j)) js).trans (add_le_add ?_ ?_)
    · refine ih (hf.partialX j) hg (fun a => A (a+1)) B ?_ ?_
      · intro ks hk x
        simpa only [partials_append, partials_cons, partials_nil, List.length_append,
          List.length_singleton] using hA (ks++[j]) (by simpa using hk) x
      · exact fun ks hk => hB ks (by simp; omega)
    · refine ih hf (hg.partialX j) A (fun b => B (b+1)) ?_ ?_
      · exact fun ks hk => hA ks (by simp; omega)
      · intro ks hk
        simpa only [partialMass_append_singleton, List.length_append, List.length_singleton]
          using hB (ks++[j]) (by simpa using hk)

theorem leibnizSum_mono {n : ℕ} {A B : ℕ → ℕ → ℝ}
    (h : ∀ a b, a + b = n → A a b ≤ B a b) :
    leibnizSum n A ≤ leibnizSum n B := by
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _ _ ?_) (by positivity)
  exact Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem leibnizSum_nonneg {n : ℕ} {A : ℕ → ℕ → ℝ}
    (h : ∀ a b, a + b = n → 0 ≤ A a b) :
    0 ≤ leibnizSum n A := by
  refine Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (h _ _ ?_)
  exact Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem leibnizSum_mul (n : ℕ) (A : ℕ → ℕ → ℝ) (t : ℝ) :
    leibnizSum n (fun a b => A a b * t) = leibnizSum n A * t := by
  simp only [leibnizSum, Finset.sum_mul, mul_assoc]

theorem leibnizSum_congr {n : ℕ} {A B : ℕ → ℕ → ℝ}
    (h : ∀ a b, a + b = n → A a b = B a b) :
    leibnizSum n A = leibnizSum n B :=
  le_antisymm (leibnizSum_mono fun a b e => (h a b e).le)
    (leibnizSum_mono fun a b e => (h a b e).ge)

/-- 两种微分尺度 s、r 并存时，逐项保留落在第一因子上的小量 (s/r)^a。 -/
theorem leibnizSum_scale {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (n : ℕ) (A : ℕ → ℕ → ℝ) (t : ℝ) :
    leibnizSum n (fun a b => A a b / r^a * (t / s^b)) =
      leibnizSum n (fun a b => (s/r)^a * A a b) * (t / s^n) := by
  rw [← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [← e, pow_add, div_pow]
  field_simp

/-- 截断因子预带 is 阶偏导，后续求导只要求这一个子区间内的截断常数。 -/
theorem partialMass_mul_scaled {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hf : SmoothScalar f) (hg : SmoothScalar g) (js is : List Axis)
    (A B : ℕ → ℝ) (t : ℝ)
    (hA : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x,
      |partials (ks++is) f x| ≤ A (ks.length+is.length) / r^(ks.length+is.length))
    (hB : ∀ ks : List Axis, ks.length ≤ js.length →
      partialMass ks g ≤ B ks.length * (t / s^ks.length)) :
    partialMass js (fun x => partials is f x * g x) ≤
      leibnizSum js.length (fun a b => (s/r)^a * (A (a+is.length) * B b)) *
        (t / r^is.length / s^js.length) := by
  refine (partialMass_mul_le (hf.partials is) hg js
    (fun a => A (a+is.length) / r^(a+is.length)) (fun b => B b * (t / s^b))
    (fun ks hk x => by rw [← partials_append]; exact hA ks hk x) hB).trans_eq ?_
  rw [← leibnizSum_scale hs hr js.length (fun a b => A (a+is.length) * B b)]
  refine leibnizSum_congr fun a b _ => ?_
  rw [pow_add]
  field_simp

end CriticalNS.Fourier
