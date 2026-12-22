module

public import CriticalNS.Foundation.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! 公开 (4.26) 和 (4.27)。测度论部分独立于涡的实现和时间尺度。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped Topology

/-- 逼近误差的平方积分。使用时须有对应的 L² 假设。 -/
def sqError (u v : Slice) : ℝ := ∫ x, ‖u x - v x‖ ^ 2 ∂dx

theorem error_chebyshev {u v : Slice} (h : MemLp (u - v) 2 dx) (r : ℝ) (hr : 0 ≤ r) :
    r ^ 2 * dx.real {x | r ≤ ‖u x - v x‖} ≤ sqError u v := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r))
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all dx (fun x => sq_nonneg _)) hi (r ^ 2))
  intro x hx
  exact pow_le_pow_left₀ hr hx 2

/-- 任意峰值区域上的损失与 L² 误差的精确关系。 -/
theorem peak_measure {u v : Slice} {r : ℝ} {A : Set Torus} (hr : 0 < r)
    (h : MemLp (u - v) 2 dx) (hp : ∀ x ∈ A, 3 * r ≤ ‖v x‖) :
    (2 * r) ^ 2 * (dx.real A - superlevel u r) ≤ sqError u v := by
  have hs : A ⊆ {x | r < ‖u x‖} ∪ {x | 2 * r ≤ ‖u x - v x‖} := by
    intro x hx
    by_cases hu : r < ‖u x‖
    · exact Or.inl hu
    · right
      change 2 * r ≤ ‖u x - v x‖
      rw [norm_sub_rev]
      linarith [hp x hx, norm_sub_norm_le (v x) (u x)]
  have hm := (measureReal_mono (μ := dx) hs).trans (measureReal_union_le _ _)
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hm)
    (sq_nonneg (2 * r))).trans (error_chebyshev h _ (by positivity))

/-- 公开 (4.27) 之前的半测度结论。严格超水平集不包含等号层。 -/
theorem half_survives {u v : Slice} {r : ℝ} {A : Set Torus} (hr : 0 < r)
    (h : MemLp (u - v) 2 dx) (hp : ∀ x ∈ A, 3 * r ≤ ‖v x‖)
    (he : sqError u v ≤ 2 * r ^ 2 * dx.real A) :
    dx.real A / 2 ≤ superlevel u r := by
  apply le_of_mul_le_mul_left _ (show 0 < (2 * r) ^ 2 by positivity)
  linarith [peak_measure hr h hp]

/-- 命题 4.2 的任意阈值上界。 -/
theorem cubic_upper {u v : Slice} {r : ℝ} (hr : 0 < r)
    (h : MemLp (u - v) 2 dx) (hv : ∀ x, ‖v x‖ ≤ r / 2) :
    r ^ 3 * superlevel u r ≤ 4 * r * sqError u v := by
  have hs : {x | r < ‖u x‖} ⊆ {x | r / 2 ≤ ‖u x - v x‖} := by
    intro x hx
    change r < ‖u x‖ at hx
    change r / 2 ≤ ‖u x - v x‖
    linarith [norm_sub_norm_le (u x) (v x), hv x]
  have ht := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := dx) hs)
    (sq_nonneg (r / 2))).trans (error_chebyshev h _ (by positivity))
  unfold superlevel
  linarith [mul_le_mul_of_nonneg_left ht hr.le]

theorem not_weakThree_of_divergence {u : Slice} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hd : Tendsto (fun n => r n ^ 3 * superlevel u (r n)) atTop atTop) :
    ¬ WeakThree u := by
  rintro ⟨_, C, hC⟩
  obtain ⟨n, hn, hbig⟩ := (hr.and (hd.eventually (eventually_gt_atTop C))).exists
  exact (not_lt_of_ge (hC (r n) hn)) hbig

/-- 峰值、体积与下一步能量缺口之间的缩放。 -/
theorem peak_scale {a b B L : ℝ} (hB : 0 < B) (hL : 0 < L) :
    2 * (a * B ^ 2 / L) ^ 2 * (b * (L / B) ^ 3) = 2 * a ^ 2 * b * (B * L) ∧
    (a * B ^ 2 / L) ^ 3 * (b * (L / B) ^ 3 / 2) = a ^ 3 * b / 2 * B ^ 3 := by
  constructor <;> field_simp

/-- 允许峰值只在依赖当前时间的某步以后成立。 -/
theorem cubic_lower {u v : Slice} {a b B L : ℝ} {A : Set Torus}
    (ha : 0 < a) (hB : 0 < B) (hL : 0 < L)
    (h : MemLp (u - v) 2 dx) (hp : ∀ x ∈ A, 3 * (a * B ^ 2 / L) ≤ ‖v x‖)
    (hm : b * (L / B) ^ 3 ≤ dx.real A)
    (he : sqError u v ≤ 2 * a ^ 2 * b * (B * L)) :
    a ^ 3 * b / 2 * B ^ 3 ≤ (a * B ^ 2 / L) ^ 3 * superlevel u (a * B ^ 2 / L) := by
  obtain ⟨hs, ht⟩ := peak_scale (a := a) (b := b) hB hL
  rw [← hs] at he
  rw [← ht]
  have hl := half_survives (by positivity) h hp
    (he.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hm (by norm_num)).trans hl)
    (by positivity)


/-- 在每个固定正能量时刻使用。B 为集中参数，L 为长度单位。
峰值只需最终存在，A 可逐步选取，无须球心关于时间可测。 -/
theorem cubic_diverges_of_peaks {u : Slice} {v : ℕ → Slice} {B L : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : Tendsto B atTop atTop)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (h : ∀ᶠ n in atTop, MemLp (u - v n) 2 dx)
    (hp : ∀ᶠ n in atTop, ∃ A : Set Torus,
      b * (L n / B n) ^ 3 ≤ dx.real A ∧
      ∀ x ∈ A, 3 * (a * B n ^ 2 / L n) ≤ ‖v n x‖)
    (he : Tendsto (fun n => sqError u (v n) / (B n * L n)) atTop (𝓝 0)) :
    Tendsto (fun n => (a * B n ^ 2 / L n) ^ 3 * superlevel u (a * B n ^ 2 / L n))
      atTop atTop ∧ ¬ WeakThree u := by
  have hB' := hB.eventually (eventually_gt_atTop 0)
  have hsmall := he.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * a ^ 2 * b by positivity))
  have hbase : Tendsto (fun n => a ^ 3 * b / 2 * B n ^ 3) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hB)
  have hbound : Tendsto
      (fun n => (a * B n ^ 2 / L n) ^ 3 * superlevel u (a * B n ^ 2 / L n))
      atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hbase
    filter_upwards [hB', hL, h, hp, hsmall] with n hBn hLn hn hpn hen
    obtain ⟨A, hm, hpeak⟩ := hpn
    exact cubic_lower ha hBn hLn hn hpeak hm
      (le_of_lt ((div_lt_iff₀ (mul_pos hBn hLn)).mp hen))
  refine ⟨hbound, not_weakThree_of_divergence ?_ hbound⟩
  filter_upwards [hB', hL] with n hBn hLn
  exact div_pos (mul_pos ha (pow_pos hBn 2)) hLn

/-- 命题 4.2 中最小步选出后，由 L² 尾估计直接得 B³ 上界。 -/
theorem cubic_upper_scale {u v : Slice} {r B L C D : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hB : 0 < B) (hD : 0 ≤ D)
    (h : MemLp (u - v) 2 dx) (hv : ∀ x, ‖v x‖ ≤ r / 2)
    (he : sqError u v ≤ D * (B * L)) (ht : r ≤ C * B ^ 2 / L) :
    r ^ 3 * superlevel u r ≤ 4 * C * D * B ^ 3 := by
  calc
    _ ≤ 4 * r * sqError u v := cubic_upper hr h hv
    _ ≤ 4 * r * (D * (B * L)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ 4 * (C * B ^ 2 / L) * (D * (B * L)) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
    _ = _ := by field_simp

/-- 用非负剩余量控制所有尾和，避免指定递推的闭式。 -/
theorem dist_le_remaining {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {u : X}
    {w : ℕ → ℝ} {n : ℕ} (ht : Tendsto x atTop (𝓝 u))
    (hw : ∀ k ≥ n, 0 ≤ w k)
    (hd : ∀ k ≥ n, dist (x k) (x (k + 1)) ≤ w k - w (k + 1)) :
    dist (x n) u ≤ w n := by
  have hf (k : ℕ) (hk : n ≤ k) : dist (x n) (x k) ≤ w n - w k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih => linarith [dist_triangle (x n) (x k) (x (k + 1)), hd k hk]
  apply le_of_tendsto (tendsto_const_nhds.dist ht)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (hf k hk).trans (sub_le_self _ (hw k hk))

/-- 若尺度比趋零，最终每项平方根至多为前一项的一半。
对有限个初始步没有条件。 -/
theorem sqrt_ratio_half {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Real.sqrt (δ (n + 1)) ≤ Real.sqrt (δ n) / 2 := by
  filter_upwards [hδ, hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
    with n hn h
  have h' : δ (n + 1) < 1 / 4 * δ n := (div_lt_iff₀ hn).mp h
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt hn.le]⟩

theorem dist_sq_tail {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {u : X}
    {δ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ht : Tendsto x atTop (𝓝 u))
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, dist (x n) (x (n + 1)) ≤ C * Real.sqrt (δ n)) :
    ∀ᶠ n in atTop, dist (x n) u ^ 2 ≤ 4 * C ^ 2 * δ n := by
  have hh := sqrt_ratio_half hδ hr
  filter_upwards [hδ, eventually_forall_ge_atTop.mpr (hh.and hi)] with n hn h
  have hs : dist (x n) u ≤ 2 * C * Real.sqrt (δ n) := by
    refine dist_le_remaining (w := fun k => 2 * C * Real.sqrt (δ k)) ht
      (fun k _ => by positivity) ?_
    intro k hk
    obtain ⟨h1, h2⟩ := h k hk
    linarith [mul_le_mul_of_nonneg_left h1 hC]
  calc
    _ ≤ (2 * C * Real.sqrt (δ n)) ^ 2 := pow_le_pow_left₀ dist_nonneg hs _
    _ = _ := by rw [mul_pow, Real.sq_sqrt hn.le]; ring

theorem relative_tail {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {u : X}
    {δ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ht : Tendsto x atTop (𝓝 u))
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, dist (x n) (x (n + 1)) ≤ C * Real.sqrt (δ n)) :
    Tendsto (fun n => dist (x (n + 1)) u ^ 2 / δ n) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => 4 * C ^ 2 * (δ (n + 1) / δ n)) atTop (𝓝 0) := by
    simpa using hr.const_mul (4 * C ^ 2)
  refine squeeze_zero' ?_ ?_ hm
  · filter_upwards [hδ] with n hn
    exact div_nonneg (sq_nonneg _) hn.le
  · filter_upwards [hδ, (tendsto_add_atTop_nat 1).eventually (dist_sq_tail hC ht hδ hr hi)]
      with n hn h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hn.le

theorem sqError_eq_dist_sq {u v : Slice} (hu : MemLp u 2 dx) (hv : MemLp v 2 dx) :
    sqError u v = dist (hv.toLp v) (hu.toLp u) ^ 2 := by
  rw [dist_comm, dist_eq_norm, ← hu.toLp_sub hv, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hu.sub hv).coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
  rfl

/-- 公开 (4.23) 在 q = 2 时即可供给 (4.27) 所需的尾误差。 -/
theorem relative_L2_tail {u : Slice} {v : ℕ → Slice} {δ : ℕ → ℝ} {C : ℝ}
    (hu : MemLp u 2 dx) (hv : ∀ n, MemLp (v n) 2 dx)
    (hC : 0 ≤ C) (ht : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hu.toLp u)))
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, dist ((hv n).toLp (v n)) ((hv (n + 1)).toLp (v (n + 1)))
      ≤ C * Real.sqrt (δ n)) :
    Tendsto (fun n => sqError u (v (n + 1)) / δ n) atTop (𝓝 0) := by
  simp_rw [fun n => sqError_eq_dist_sq hu (hv (n + 1))]
  exact relative_tail (X := Lp Vec 2 dx) (x := fun n => (hv n).toLp (v n))
    (u := hu.toLp u) (δ := δ) hC ht hδ hr hi


end CriticalNS
