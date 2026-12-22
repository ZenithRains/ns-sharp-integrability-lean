module

public import CriticalNS.Transport.DampedMaximum
public import CriticalNS.Transport.DampedJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 逐阶保留局部阻尼

M 是当前点上的包络。输入 S j 和 V j 分别控制 M 和漂移的 j+1 阶偏导。
权重从 d 缩小到 θd，使阻尼产生的余项多一个 θ。先按每阶真实系数比较，
再用同一组常数覆盖所有迭代步、频带、时间区间和 k ≤ 6。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set
open scoped ContDiff

/-- 从零阶到 k 阶的所有有序空间偏导。 -/
def words (k : ℕ) : Finset (List Axis) :=
  (Finset.range (k + 1)).biUnion fun n => Finset.univ.image (@List.ofFn Axis n)

@[simp] theorem mem_words {k : ℕ} {l : List Axis} : l ∈ words k ↔ l.length ≤ k := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and, Nat.lt_succ_iff]
  constructor
  · rintro ⟨n, hn, f, rfl⟩
    simpa using hn
  · intro h
    exact ⟨l.length, h, l.get, List.ofFn_get l⟩

/-- 每个系数对应正阶，漂移的一次导数不乘 d。 -/
structure MajorizedAt (d : ℝ) (k : ℕ) (S V : ℕ → ℝ) (v : Vec → Vec) (M : Vec → ℝ)
    (x : Vec) : Prop where
  nonneg : 0 ≤ M x
  envelope : ∀ i (p : List Axis), p.length < k →
    |jet d p (step d i M) x| ≤ S p.length * M x
  drift : ∀ i j (p : List Axis), p.length < k →
    |jet d p (step 1 i (fun y => v y j)) x| ≤ V p.length * M x

/-- 显式保留各阶常数和 θ 幂。 -/
def cost (c θ : ℝ) (S V : ℕ → ℝ) (k : ℕ) : ℝ :=
  loss (fun j => c * θ ^ (j + 1) * S j) (fun j => θ ^ j * V j) k 0

variable {d c θ : ℝ} {k : ℕ} {S V : ℕ → ℝ} {v : Vec → Vec} {M f : Vec → ℝ} {x : Vec}

theorem cost_mono (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) :
    Monotone (cost c θ S V) :=
  loss_mono (fun j => mul_nonneg (by positivity) (hS j))
    (fun j => mul_nonneg (by positivity) (hV j)) 0

theorem MajorizedAt.remainder_le (h : MajorizedAt d k S V v M x)
    (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M) (hf : ContDiff ℝ ∞ f)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) {B : ℝ}
    (hB : ∀ p : List Axis, p.length ≤ k → |jet (θ * d) p f x| ≤ B)
    {l : List Axis} (hl : l.length ≤ k) :
    |remainder (θ * d) v (fun y => c * M y) f l x| ≤ cost c θ S V l.length * M x * B := by
  let A (j : ℕ) := c * θ ^ (j + 1) * S j
  let D (j : ℕ) := θ ^ j * V j
  change _ ≤ loss A D l.length 0 * M x * B
  rw [← loss_scale]
  have hk : ContDiff ℝ ∞ (fun y => c * M y) := contDiff_const.mul hM
  refine jet_remainder_le hv hk hf l [] ?_ ?_ (fun p hp => hB p (by simpa using hp.trans hl))
  · intro i p hp
    have heq : step (θ * d) i (fun y => c * M y) = fun y => c * θ * step d i M y := by
      funext y
      rw [step, step, fderiv_const_mul (hM.differentiable (by simp) y) c,
        smul_apply, smul_eq_mul]
      ring
    rw [heq, jet_const_mul (smooth_step hM d i), jet_scale (smooth_step hM d i), abs_mul,
      abs_of_nonneg (mul_nonneg hc hθ), abs_mul, abs_of_nonneg (pow_nonneg hθ _)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.envelope i p (lt_of_lt_of_le hp hl)) (pow_nonneg hθ _))
        (mul_nonneg hc hθ)).trans
    exact le_of_eq (by unfold A; rw [pow_succ]; ring)
  · intro i j p hp
    rw [jet_scale (smooth_step (smooth_coord hv j) 1 i), abs_mul,
      abs_of_nonneg (pow_nonneg hθ _)]
    apply (mul_le_mul_of_nonneg_left (h.drift i j p (lt_of_lt_of_le hp hl))
      (pow_nonneg hθ _)).trans
    exact le_of_eq (mul_assoc _ _ _).symm

/-- 只知道各阶共同的上界时，按两个来源分别计价。 -/
theorem cost_le {A D : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hS : ∀ j < k, S j ≤ A) (hV : ∀ j < k, V j ≤ D) :
    cost c θ S V k ≤ (2 ^ k - 1) * (c * θ * A + 3 * D) := by
  unfold cost
  have h₁ (j : ℕ) (hj : j < k + 0) : c * θ ^ (j + 1) * S j ≤ c * θ * A := by
    refine (mul_le_mul_of_nonneg_left (hS _ hj) (show 0 ≤ c * θ ^ (j + 1) by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) hA)
    rw [pow_succ]
    exact mul_le_of_le_one_left hθ (pow_le_one₀ hθ hθ1)
  have h₂ (j : ℕ) (hj : j < k + 0) : θ ^ j * V j ≤ D := by
    exact (mul_le_mul_of_nonneg_left (hV j hj) (pow_nonneg hθ _)).trans
      (mul_le_of_le_one_left hD (pow_le_one₀ hθ hθ1))
  refine (loss_le (S' := fun _ => c * θ * A) (V' := fun _ => D) _ _ h₁ h₂).trans ?_
  rw [loss_const, pow_zero, one_mul]

/-- 对 k ≤ 6 的一个统一选取。可取 θ = c⁻¹，仅需 c ≥ 1，且
c ≥ 126 (A + 3D)。阻尼和漂移具有同一常数时后者为 c ≥ 504 A。 -/
theorem half_reserve {A D : ℝ} (hk : k ≤ 6) (hc : 1 ≤ c)
    (hsize : 126 * (A + 3 * D) ≤ c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hS : ∀ j < k, S j ≤ A) (hV : ∀ j < k, V j ≤ D) :
    c / 2 ≤ c - cost c c⁻¹ S V k := by
  have hc' : 0 < c := by linarith
  have h := cost_le hc'.le (inv_pos.mpr hc').le (inv_le_one_of_one_le₀ hc) hA hD hS hV
  rw [mul_inv_cancel₀ hc'.ne', one_mul] at h
  have hp : (2 : ℝ) ^ k ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
  have hu := mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1)
    (show 0 ≤ A + 3 * D by positivity)
  linarith

section Along

variable {s t : ℝ} {u : ℝ → Vec → Vec} {m Y : ℝ → Vec → ℝ} {X : ℝ → Vec}

/-- 轨道上的缩放偏导方程。右侧的 remainder 已显式给出，不含未知误差。 -/
def JetEquation (u : ℝ → Vec → Vec) (κ Y : ℝ → Vec → ℝ) (X : ℝ → Vec)
    (w : ℝ) (l : List Axis) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, HasDerivWithinAt (fun z => jet w l (Y z) (X z))
    (remainder w (u r) (κ r) (Y r) l (X r) - κ r (X r) * jet w l (Y r) (X r)) I r

/-- 单轨道估计，保留全部局部剩余衰减。常数可逐阶计算，取 k 为目标偏导的
长度即可同时消去初值的更高阶项。 -/
theorem characteristic_estimate {A : ℝ} (hst : s ≤ t)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hu : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (u r))
    (hm : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (m r))
    (hY : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (Y r))
    (hmX : ContinuousOn (fun r => m r (X r)) (Icc s t))
    (hmaj : ∀ r ∈ Icc s t, MajorizedAt d k S V (u r) (m r) (X r))
    (heq : ∀ l : List Axis, l.length ≤ k →
      JetEquation u (fun r y => c * m r y) Y X (θ * d) l (Icc s t))
    (hA : ∀ l : List Axis, l.length ≤ k → |jet (θ * d) l (Y s) (X s)| ≤ A)
    {l : List Axis} (hl : l.length ≤ k) :
    Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (X r)) *
      |jet (θ * d) l (Y t) (X t)| ≤ A := by
  let N (r : ℝ) := m r (X r)
  let a (r : ℝ) := c * N r
  let b (r : ℝ) := cost c θ S V k * N r
  let Z (p : List Axis) (r : ℝ) := jet (θ * d) p (Y r) (X r)
  have hi : (c - cost c θ S V k) * (∫ r in s..t, m r (X r)) =
      ∫ r in s..t, a r - b r := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [a, b, N, sub_mul]
  rw [hi]
  refine damped_integral (S := words k) (Y := Z) (κ := a) (μ := b) hst
    ((continuousOn_const.mul hmX).sub (continuousOn_const.mul hmX))
    (fun p hp => hA p (mem_words.mp hp)) ?_ l (mem_words.mpr hl)
  intro p hp r hr
  refine ⟨_, heq p (mem_words.mp hp) r hr, ?_⟩
  intro B hB
  have hB' : 0 ≤ B := (abs_nonneg _).trans (hB [] (by simp))
  have h := hmaj r hr
  apply (h.remainder_le (hu r hr) (hm r hr) (hY r hr) hc hθ
    (fun j hj => hB j (mem_words.mpr hj)) (mem_words.mp hp)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (cost_mono hc hθ hS hV (mem_words.mp hp)) h.nonneg) hB'

end Along

end CriticalNS.Damped
