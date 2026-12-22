module

public import CriticalNS.Vortex.DampedPrefixNorm
public import CriticalNS.Correction.DampedAbel
public import CriticalNS.Correction.PrefixAlgebra
public import CriticalNS.Correction.DyadicIntervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 从选取的有符号二进块到两时间前缀

唯一需要由选取提供的估计是末格时刻的整块范数。热龄的附加变量 w 任意非负。
先传递整块，再拼接区间，最终应用 Abel 求和。三个步骤均保留内部抵消。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set
open scoped ENNReal

variable {L d r₀ a b σ t C rate : ℝ} {k n : ℕ} {v : Velocity}
  {I : Finset ℤ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice} {o p q : ℤ}

/-- s j 确定每个原子进入输运的时间，热终值 t 独立于输运终值 σ。 -/
def transportedAtom (L r₀ : ℝ) (v : Velocity) (a b : ℝ)
    (s : ℤ → ℝ) (Y : ℤ → ℝ → Slice) (σ t : ℝ) (j : ℤ) : Slice :=
  solution L (retained L r₀) (wavelength L) v a b σ (s j) (Y j t)

def lastTime (o : ℤ) (z : Index) (s : ℤ → ℝ) : ℝ :=
  s (start o z.1 (z.2+1) - 1)

/-- 选择列所需的单时间接口。仅考察完全包含在真实索引集内的块。 -/
def SelectedBlocks (o : ℤ) (n : ℕ) (I : Finset ℤ) (L d r₀ : ℝ) (k : ℕ)
    (v : Velocity) (a b : ℝ) (s : ℤ → ℝ) (Y : ℤ → ℝ → Slice) (C rate : ℝ) : Prop :=
  ∀ z ∈ indices n, block o z ⊆ I → ∀ w : ℝ, 0 ≤ w →
    sliceNorm L d k ∞
      (∑ j ∈ block o z, transportedAtom L r₀ v a b s Y (lastTime o z s)
        (lastTime o z s + w) j) ≤ ENNReal.ofReal (C * Real.exp (-(rate*w)))

theorem SelectedBlocks.restrict (h : SelectedBlocks o n I L d r₀ k v a b s Y C rate)
    {J : Finset ℤ} (hJ : J ⊆ I) : SelectedBlocks o n J L d r₀ k v a b s Y C rate :=
  fun z hz hs => h z hz (hs.trans hJ)

theorem TransportOn.chosen_block (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hC : 0 ≤ C) (hrate : 0 ≤ rate)
    (hsel : SelectedBlocks o n I L d r₀ k v a b s Y C rate)
    {z : Index} (hz : z ∈ indices n) (hsub : block o z ⊆ I)
    (hs : ∀ j ∈ block o z, s j ∈ Icc a b)
    (hprev : lastTime o z s ≤ σ) (hY : ∀ j ∈ block o z, SmoothSlice (Y j t)) :
    sliceNorm L d k ∞ (∑ j ∈ block o z, transportedAtom L r₀ v a b s Y σ t j) ≤
      ENNReal.ofReal ((normCost k).toReal * C * Real.exp (-(rate * (t-σ)))) := by
  let u := lastTime o z s
  let F := ∑ j ∈ block o z, transportedAtom L r₀ v a b s Y u t j
  obtain ⟨j,hj⟩ := block_nonempty o z
  have hu : u ∈ Icc a b := hs _ (block_last o z j hj).1
  have hr₀ := hd.trans_le hr
  have hρ (i : ℕ) (hi : i ∈ retained L r₀) : 0 < wavelength L i :=
    hr₀.trans_le ((mem_retained hr₀).mp hi)
  have hf : SmoothSlice F := smoothSlice_sum _ fun j hj =>
    smooth_dyadic_solution hL hr₀ hv.continuous hu (hs j hj) (hY j hj)
  have he : (∑ j ∈ block o z, transportedAtom L r₀ v a b s Y σ t j) =
      solution L (retained L r₀) (wavelength L) v a b σ u F := by
    simpa only [one_smul, F, transportedAtom] using block_transfer hL hρ hv.continuous hσ hu _
      hs (fun _ _ => 1) Y t
  have hbound := hsel z hz hsub (t - lastTime o z s) (sub_nonneg.mpr (hprev.trans ht))
  rw [add_sub_cancel] at hbound
  rw [he]
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  refine (sliceNorm_solution hL hd hr hv.continuous hv.smooth hv.div hu hσ hprev hk
    le_top hf).2.trans ((mul_le_mul_right hbound _).trans ?_)
  rw [mul_assoc, ENNReal.ofReal_mul hn, ENNReal.ofReal_toReal (normCost_finite k)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (exp_tail_mono hrate t hprev) hC)) _

/-- 任意真实区间。损失为覆盖的实际高度预算，保留各端点节省的层数。 -/
theorem TransportOn.chosen_interval (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hC : 0 ≤ C) (hrate : 0 ≤ rate)
    (hsel : SelectedBlocks o n I L d r₀ k v a b s Y C rate)
    (hp : o ≤ p) (hq : q ≤ o + 2^n) (hsub : Finset.Ico p q ⊆ I)
    (hs : ∀ j ∈ Finset.Ico p q, s j ∈ Icc a b)
    (hprev : ∀ j ∈ Finset.Ico p q, s j ≤ σ)
    (hY : ∀ j ∈ Finset.Ico p q, SmoothSlice (Y j t)) :
    sliceNorm L d k ∞ (∑ j ∈ Finset.Ico p q, transportedAtom L r₀ v a b s Y σ t j) ≤
      ENNReal.ofReal (budget n o (o+2^n) p q *
        ((normCost k).toReal * C * Real.exp (-(rate * (t-σ))))) := by
  obtain ⟨S,hS,hcov,hcard⟩ := cover hp hq
  let Z := transportedAtom L r₀ v a b s Y σ t
  let K := (normCost k).toReal * C * Real.exp (-(rate * (t-σ)))
  have hK : 0 ≤ K := by
    have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
    unfold K; positivity
  have sm (j : ℤ) (hj : j ∈ Finset.Ico p q) : SmoothSlice (Z j) :=
    smooth_dyadic_solution hL (hd.trans_le hr) hv.continuous hσ (hs j hj) (hY j hj)
  have hz (z : Index) (hz : z ∈ S) : SmoothSlice (∑ j ∈ block o z, Z j) :=
    smoothSlice_sum _ fun j hj => sm j (hcov.subset hz hj)
  have hb (z : Index) (hz : z ∈ S) :
      sliceNorm L d k ∞ (∑ j ∈ block o z, Z j) ≤ ENNReal.ofReal K := by
    have hq' := hcov.subset hz
    obtain ⟨j,hj⟩ := block_nonempty o z
    exact hv.chosen_block hL hd hr hk hσ ht hC hrate hsel (hS hz) (hq'.trans hsub)
      (fun j hj => hs _ (hq' hj)) (hprev _ (hq' (block_last o z j hj).1))
      (fun j hj => hY _ (hq' hj))
  rw [hcov.sum_eq]
  refine (sliceNorm_sum_of_bounds L d k le_top (A := fun _ => K)
    hz (fun _ _ => hK) hb).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hK

/-- 权重作用于区间的全部初始子段，故右端节省可消失，左端节省始终保留。 -/
def intervalCost (n : ℕ) (o p : ℤ) : ℕ := 1 + (if o < p then n else 0) + n

theorem budget_le_intervalCost (n : ℕ) (o p q : ℤ) :
    budget n o (o+2^n) p q ≤ intervalCost n o p := by
  unfold budget intervalCost
  split_ifs <;> omega

theorem intervalCost_le (n : ℕ) (o p : ℤ) : intervalCost n o p ≤ 2*n+1 := by
  unfold intervalCost
  split_ifs <;> omega

@[simp] theorem intervalCost_origin (n : ℕ) (o : ℤ) : intervalCost n o o = n+1 := by
  simp [intervalCost, Nat.add_comm]

/-- 任意权重可在选定各列后指定，乘子为末项绝对值加离散总变差。 -/
theorem TransportOn.chosen_weighted (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hC : 0 ≤ C) (hrate : 0 ≤ rate)
    (hsel : SelectedBlocks o n I L d r₀ k v a b s Y C rate)
    (hp : o ≤ p) (hq : q ≤ o + 2^n) (hsub : Finset.Ico p q ⊆ I)
    (hs : ∀ j ∈ Finset.Ico p q, s j ∈ Icc a b)
    (hprev : ∀ j ∈ Finset.Ico p q, s j ≤ σ)
    (hY : ∀ j ∈ Finset.Ico p q, SmoothSlice (Y j t)) (ω : ℤ → ℝ) :
    sliceNorm L d k ∞ (∑ j ∈ Finset.Ico p q, ω j • transportedAtom L r₀ v a b s Y σ t j) ≤
      ENNReal.ofReal (abelMass p q ω * (intervalCost n o p *
        ((normCost k).toReal * C * Real.exp (-(rate * (t-σ)))))) := by
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  refine sliceNorm_abel le_top (by positivity) ω (fun j hj =>
    smooth_dyadic_solution hL (hd.trans_le hr) hv.continuous hσ (hs j hj) (hY j hj)) ?_
  intro i hi
  have hiq : i+1 ≤ q := (Finset.mem_Ico.mp hi).2
  have hsub' : Finset.Ico p (i+1) ⊆ Finset.Ico p q := Finset.Ico_subset_Ico le_rfl hiq
  exact (hv.chosen_interval hL hd hr hk hσ ht hC hrate hsel hp (hiq.trans hq)
    (hsub'.trans hsub) (fun j hj => hs _ (hsub' hj)) (fun j hj => hprev _ (hsub' hj))
    (fun j hj => hY _ (hsub' hj))).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast budget_le_intervalCost n o p (i+1))
        (by positivity)))

/-- 终值时间与输运终点均可落在格点，不删去取等的原子。 -/
theorem active_prefix (hpq : p ≤ q) (hmono : MonotoneOn s (↑(Finset.Ico p q) : Set ℤ))
    (σ : ℝ) :
    ∃ r : ℤ, p ≤ r ∧ r ≤ q ∧
      (Finset.Ico p q).filter (fun j => s j ≤ σ) = Finset.Ico p r := by
  let J := (Finset.Ico p q).filter (fun j => s j ≤ σ)
  rcases J.eq_empty_or_nonempty with he | he
  · exact ⟨p, le_rfl, hpq, by rw [Finset.Ico_self]; exact he⟩
  obtain ⟨m,hm,hmax⟩ := J.exists_max_image id he
  obtain ⟨hm',hs⟩ := Finset.mem_filter.mp hm
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hm'
  refine ⟨m+1, by omega, hb, ?_⟩
  ext j
  constructor
  · intro hj
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1,
      Int.lt_add_one_iff.mpr (hmax j hj)⟩
  · intro hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    have h₃ : j ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨h₁, by omega⟩
    exact Finset.mem_filter.mpr ⟨h₃, (hmono h₃ hm' (by omega)).trans hs⟩


variable {ω : ℤ → ℝ → ℝ} {W : ℝ}

/-- 前缀从整棵二进树的左端开始，所以只需 n+1 个块。
时间权重与其变化量只在实际进入的原子上计费。 -/
theorem TransportOn.prefix_top (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hC : 0 ≤ C) (hrate : 0 ≤ rate)
    (hsel : SelectedBlocks o n (Finset.Ico o q) L d r₀ k v a b s Y C rate)
    (ho : o ≤ q) (hq : q ≤ o + 2^n) (hmono : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hs : ∀ j ∈ Finset.Ico o q, s j ≤ σ → s j ∈ Icc a b)
    (hY : ∀ j ∈ Finset.Ico o q, s j ≤ σ → SmoothSlice (Y j t))
    (hω : ∀ r : ℤ, o ≤ r → r ≤ q → (∀ j ∈ Finset.Ico o r, s j ≤ σ) →
      abelMass o r (fun j => ω j t) ≤ W) :
    SmoothSlice (prefixSolution L r₀ v a b (Finset.Ico o q) s ω Y σ t) ∧
    sliceNorm L d k ∞ (prefixSolution L r₀ v a b (Finset.Ico o q) s ω Y σ t) ≤
      ENNReal.ofReal (W * ((n+1 : ℝ) *
        ((normCost k).toReal * C * Real.exp (-(rate * (t-σ)))))) := by
  obtain ⟨r,h₁,h₂,he⟩ := active_prefix ho hmono σ
  have hsub : Finset.Ico o r ⊆ Finset.Ico o q := Finset.Ico_subset_Ico le_rfl h₂
  have hprev (j : ℤ) (hj : j ∈ Finset.Ico o r) : s j ≤ σ := by
    rw [← he] at hj
    exact (Finset.mem_filter.mp hj).2
  have hs' (j : ℤ) (hj : j ∈ Finset.Ico o r) := hs j (hsub hj) (hprev j hj)
  have hY' (j : ℤ) (hj : j ∈ Finset.Ico o r) := hY j (hsub hj) (hprev j hj)
  have hsm := smoothSlice_sum (Finset.Ico o r) fun j hj =>
    (smooth_dyadic_solution hL (hd.trans_le hr) hv.continuous hσ (hs' j hj) (hY' j hj)).smul
      (ω j t)
  rw [prefixSolution, he, sliceNorm_neg _ _ _ _ hsm]
  have hb := hv.chosen_weighted hL hd hr hk hσ ht hC hrate hsel le_rfl (h₂.trans hq)
    hsub hs' hprev hY' (fun j => ω j t)
  rw [intervalCost_origin, Nat.cast_add, Nat.cast_one] at hb
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  exact ⟨smooth_negative hsm, hb.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hω r h₁ h₂ hprev) (by positivity)))⟩

/-- 选择常数 K 乘单块尺度后恢复物理前缀估计，保留长波因子 σ(d)。 -/
theorem TransportOn.prefix_Ainf {B K c : ℝ} (hv : TransportOn v a b)
    (hB : 0 < B) (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hsel : SelectedBlocks o n (Finset.Ico o q) L d r₀ k v a b s Y
      (K * Scale.τ B * (d^2)⁻¹ * sigma d) (c / bandTime d (√B)⁻¹))
    (ho : o ≤ q) (hq : q ≤ o + 2^n) (hmono : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hs : ∀ j ∈ Finset.Ico o q, s j ≤ σ → s j ∈ Icc a b)
    (hY : ∀ j ∈ Finset.Ico o q, s j ≤ σ → SmoothSlice (Y j t))
    (hω : ∀ r : ℤ, o ≤ r → r ≤ q → (∀ j ∈ Finset.Ico o r, s j ≤ σ) →
      abelMass o r (fun j => ω j t) ≤ W) :
    SmoothSlice (prefixSolution L r₀ v a b (Finset.Ico o q) s ω Y σ t) ∧
    sliceNorm L d k ∞ (prefixSolution L r₀ v a b (Finset.Ico o q) s ω Y σ t) ≤
      ENNReal.ofReal ((W * (n+1 : ℝ) * (normCost k).toReal * K) *
        Scale.τ B * (d^2)⁻¹ * sigma d *
        Real.exp (-(c / bandTime d (√B)⁻¹ * (t-σ)))) := by
  have hτ := Scale.τ_pos hB
  have hsig := sigma_pos hd
  obtain ⟨hsm,hb⟩ := hv.prefix_top hL hd hr hk hσ ht (by positivity)
    (div_nonneg hc (bandTime_pos hd (by positivity)).le) hsel ho hq hmono hs hY hω
  refine ⟨hsm, hb.trans_eq ?_⟩
  congr 1
  ring

end CriticalNS.Damped
