module

public import CriticalNS.Foundation.TorusFourier
public import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
三维单位环面的 Fourier 反演。频率取整数三元组的上确界范数。
在各同心立方壳上直接计数，结合 Parseval 恒等式，控制 p 次权重仅需 p+2 阶纯偏导。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real

/-- 频率指标的闭立方体。-/
def frequencyCube (n : ℕ) : Finset (Axis → ℤ) :=
  Fintype.piFinset fun _ : Axis => Finset.Icc (-(n : ℤ)) n

theorem mem_frequencyCube {n : ℕ} {k : Axis → ℤ} :
    k ∈ frequencyCube n ↔ ‖k‖ ≤ (n : ℝ) := by
  rw [frequencyCube, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  simp only [Finset.mem_Icc, ← abs_le, Int.norm_eq_abs, ← Int.cast_abs]
  exact forall_congr' fun _ => by norm_cast

theorem frequencyCube_mono : Monotone frequencyCube := by
  intro n m h k hk
  exact mem_frequencyCube.mpr ((mem_frequencyCube.mp hk).trans (Nat.cast_le.mpr h))

theorem card_frequencyCube (n : ℕ) : (frequencyCube n).card = (2 * n + 1) ^ 3 := by
  simp only [frequencyCube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Axis, Fintype.card_fin]
  congr 1
  omega

theorem norm_eq_of_mem_shell {n : ℕ} {k : Axis → ℤ}
    (hk : k ∈ frequencyCube (n + 1) \ frequencyCube n) : ‖k‖ = (n : ℝ) + 1 := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hk
  refine le_antisymm (by simpa using mem_frequencyCube.mp hu) ?_
  simp only [frequencyCube, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le, not_forall,
    not_le] at hl
  obtain ⟨j, hj⟩ := hl
  refine le_trans ?_ (norm_le_pi_norm k j)
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.add_one_le_of_lt hj

theorem frequencyCube_exhausts (s : Finset (Axis → ℤ)) : ∃ n, s ⊆ frequencyCube n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ k ∈ s, ‖k‖)
  exact ⟨n, fun k hk => mem_frequencyCube.mpr
    ((Finset.single_le_sum (fun i _ => norm_nonneg i) hk).trans hn.le)⟩

theorem shell_inv_pow_four_le (n : ℕ) :
    (∑ k ∈ frequencyCube (n + 1) \ frequencyCube n, 1 / (1 + ‖k‖) ^ 4) ≤
      24 / ((n : ℝ) + 1) - 24 / ((n : ℝ) + 2) := by
  have h : frequencyCube n ⊆ frequencyCube (n + 1) := frequencyCube_mono (Nat.le_succ n)
  have hs : ∀ k ∈ frequencyCube (n + 1) \ frequencyCube n,
      1 / (1 + ‖k‖) ^ 4 = 1 / ((n : ℝ) + 2) ^ 4 := by
    intro k hk
    rw [norm_eq_of_mem_shell hk]
    ring
  rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset h,
    Nat.cast_sub (Finset.card_le_card h), card_frequencyCube, card_frequencyCube]
  push_cast
  calc
    _ = (24 * ((n : ℝ) + 1) ^ 2 + 2) / ((n : ℝ) + 2) ^ 4 := by ring
    _ ≤ (24 * ((n : ℝ) + 2) ^ 2) / ((n : ℝ) + 2) ^ 4 := by
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    _ = 24 / ((n : ℝ) + 2) ^ 2 := by field_simp
    _ ≤ 24 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      rw [sq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by field_simp; ring

theorem sum_cube_inv_pow_four_le (n : ℕ) :
    (∑ k ∈ frequencyCube n, 1 / (1 + ‖k‖) ^ 4) ≤ 25 - 24 / ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    have hz : frequencyCube 0 = {0} := by ext k; simp [mem_frequencyCube]
    norm_num [hz]
  | succ n ih =>
    rw [← Finset.sum_sdiff (frequencyCube_mono (Nat.le_succ n))]
    push_cast
    refine (add_le_add (shell_inv_pow_four_le n) ih).trans ?_
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

theorem sum_inv_pow_four_le (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, 1 / (1 + ‖k‖) ^ 4) ≤ 25 := by
  obtain ⟨n, h⟩ := frequencyCube_exhausts s
  exact (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans
    ((sum_cube_inv_pow_four_le n).trans (sub_le_self _ (by positivity)))

theorem summable_inv_pow_four : Summable (fun k : Axis → ℤ => 1 / (1 + ‖k‖) ^ 4) :=
  summable_of_sum_le (fun _ => by positivity) sum_inv_pow_four_le

theorem hasSum_sq_mFourierCoeff_real {f : Torus → ℝ} (hf : MemLp f 2 dx) :
    HasSum (fun k => ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2) (∫ x, f x ^ 2 ∂dx) := by
  have h : MemLp (fun x => (f x : ℂ)) 2 dx := hf.continuousLinearMap_comp Complex.ofRealCLM
  let F := h.toLp (fun x => (f x : ℂ))
  have he : F =ᵐ[dx] fun x => (f x : ℂ) := h.coeFn_toLp
  have hi : (∫ x, ‖F x‖ ^ 2 ∂dx) = ∫ x, f x ^ 2 ∂dx := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc (k : Axis → ℤ) : mFourierCoeff F k = mFourierCoeff (fun x => (f x : ℂ)) k := by
    rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx]
    exact integral_congr_ae (he.mul Filter.EventuallyEq.rfl)
  rw [← hi]
  simp_rw [← hc]
  exact hasSum_sq_mFourierCoeff (d := Axis) F

theorem sum_sq_mFourierCoeff_real_le {f : Torus → ℝ} (hf : MemLp f 2 dx)
    (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2) ≤ ∫ x, f x ^ 2 ∂dx := by
  have h := hasSum_sq_mFourierCoeff_real hf
  exact (h.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

theorem smooth_iterate_partialX {f : Torus → ℝ} (hf : SmoothScalar f) (j : Axis) (n : ℕ) :
    SmoothScalar ((partialX j)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.partialX j

theorem mFourierCoeff_iterate_partialX {f : Torus → ℝ} (hf : SmoothScalar f)
    (k : Axis → ℤ) (j : Axis) (n : ℕ) :
    mFourierCoeff (fun x => ((partialX j)^[n] f x : ℂ)) k =
      (2 * (π : ℂ) * Complex.I * k j) ^ n * mFourierCoeff (fun x => (f x : ℂ)) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mFourierCoeff_partialX (smooth_iterate_partialX hf j n),
      ih, pow_succ', ← mul_assoc]

theorem exists_axis_norm_ge {k : Axis → ℤ} (hk : k ≠ 0) :
    ∃ j : Axis, 1 + ‖k‖ ≤ ‖2 * (π : ℂ) * Complex.I * k j‖ := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => ‖k i‖) Finset.univ_nonempty
  have he : ‖k‖ = ‖k j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonempty k).mpr (fun i => hj i (Finset.mem_univ _))) (norm_le_pi_norm k j)
  have hne : k j ≠ 0 := by
    intro h
    exact hk (norm_eq_zero.mp (by rw [he, h, norm_zero]))
  have hj₁ : 1 ≤ ‖k j‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  refine ⟨j, ?_⟩
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
    Complex.norm_intCast, ← Int.norm_eq_abs, he]
  nlinarith [Real.two_le_pi]

/-- 只需三个纯偏导的系数恒等式。此处允许 f 及其弱偏导仅属于 L²。 -/
theorem sum_weighted_sq_le_of_coeff {f : Torus → ℝ} {g : Axis → Torus → ℝ}
    (hf : MemLp f 2 dx) (hg : ∀ j, MemLp (g j) 2 dx) (n : ℕ)
    (hd : ∀ j (k : Axis → ℤ), mFourierCoeff (fun x => (g j x : ℂ)) k =
      (2 * (π : ℂ) * Complex.I * k j) ^ n * mFourierCoeff (fun x => (f x : ℂ)) k)
    (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, ((1 + ‖k‖) ^ n * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) ^ 2) ≤
      (∫ x, f x ^ 2 ∂dx) + ∑ j, ∫ x, g j x ^ 2 ∂dx := by
  calc
    _ ≤ ∑ k ∈ s, (‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2 +
        ∑ j, ‖mFourierCoeff (fun x => (g j x : ℂ)) k‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k = 0
      · simp only [hk, norm_zero, add_zero, one_pow, one_mul]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      obtain ⟨j, hj⟩ := exists_axis_norm_ge hk
      apply le_add_of_nonneg_of_le (sq_nonneg _)
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j))
      rw [hd, norm_mul, norm_pow]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj n) (norm_nonneg _)) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := s) (t := Finset.univ)]
      exact add_le_add (sum_sq_mFourierCoeff_real_le hf s)
        (Finset.sum_le_sum fun j _ => sum_sq_mFourierCoeff_real_le (hg j) s)

/-- 频率权重的两阶损失来自四次幂倒数的求和。保留有限集上的因子以便估计尾项。 -/
theorem sum_weighted_le_sqrt_mul_sqrt (c : (Axis → ℤ) → ℝ)
    (p : ℕ) (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, (1 + ‖k‖) ^ p * c k) ≤
      √(∑ k ∈ s, 1 / (1 + ‖k‖) ^ 4) *
      √(∑ k ∈ s, ((1 + ‖k‖) ^ (p + 2) * c k) ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun k => 1 / (1 + ‖k‖) ^ 2)
    (fun k => (1 + ‖k‖) ^ (p + 2) * c k)
  have h₁ (k : Axis → ℤ) :
      1 / (1 + ‖k‖) ^ 2 * ((1 + ‖k‖) ^ (p + 2) * c k) = (1 + ‖k‖) ^ p * c k := by
    rw [pow_add]
    field_simp
  have h₂ (k : Axis → ℤ) : (1 / (1 + ‖k‖) ^ 2) ^ 2 = 1 / (1 + ‖k‖) ^ 4 := by
    rw [div_pow, one_pow, ← pow_mul]
  simpa only [h₁, h₂] using h

theorem sum_weighted_mFourierCoeff_le {f : Torus → ℝ} (hf : SmoothScalar f)
    (p : ℕ) (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, (1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) ≤
      5 * √((∫ x, f x ^ 2 ∂dx) + ∑ j, ∫ x, ((partialX j)^[p + 2] f x) ^ 2 ∂dx) := by
  have hs := sum_weighted_sq_le_of_coeff (hf.memLp 2)
    (fun j => (smooth_iterate_partialX hf j (p + 2)).memLp 2) (p + 2)
    (fun j k => mFourierCoeff_iterate_partialX hf k j (p + 2)) s
  apply (sum_weighted_le_sqrt_mul_sqrt _ p s).trans
  have h₅ : √25 = (5 : ℝ) := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact mul_le_mul ((Real.sqrt_le_sqrt (sum_inv_pow_four_le s)).trans_eq h₅)
    (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (by norm_num)

theorem summable_weighted_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) (p : ℕ) :
    Summable (fun k => (1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) :=
  summable_of_sum_le (fun _ => by positivity) (sum_weighted_mFourierCoeff_le hf p)

theorem tsum_weighted_mFourierCoeff_le {f : Torus → ℝ} (hf : SmoothScalar f) (p : ℕ) :
    (∑' k, (1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) ≤
      5 * √((∫ x, f x ^ 2 ∂dx) + ∑ j, ∫ x, ((partialX j)^[p + 2] f x) ^ 2 ∂dx) :=
  (summable_weighted_mFourierCoeff hf p).tsum_le_of_sum_le (sum_weighted_mFourierCoeff_le hf p)

theorem summable_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) :
    Summable (mFourierCoeff (fun x => (f x : ℂ))) := by
  apply Summable.of_norm
  simpa only [pow_zero, one_mul] using summable_weighted_mFourierCoeff hf 0

theorem hasSum_mFourier_uniform {f : Torus → ℝ} (hf : SmoothScalar f) :
    HasSum (fun k => mFourierCoeff (fun x => (f x : ℂ)) k • mFourier k)
      (⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf.continuous⟩ : C(Torus, ℂ)) :=
  hasSum_mFourier_series_of_summable (summable_mFourierCoeff hf)

theorem hasSum_mFourier_apply {f : Torus → ℝ} (hf : SmoothScalar f) (x : Torus) :
    HasSum (fun k => mFourierCoeff (fun y => (f y : ℂ)) k * mFourier k x) (f x : ℂ) :=
  hasSum_mFourier_series_apply_of_summable
    (f := ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp hf.continuous⟩)
    (summable_mFourierCoeff hf) x

theorem hasSum_mFourier_iterate_partialX {f : Torus → ℝ} (hf : SmoothScalar f)
    (j : Axis) (n : ℕ) (x : Torus) :
    HasSum (fun k : Axis → ℤ => (2 * (π : ℂ) * Complex.I * k j) ^ n *
      mFourierCoeff (fun y => (f y : ℂ)) k * mFourier k x) ((partialX j)^[n] f x : ℂ) := by
  simpa only [mFourierCoeff_iterate_partialX hf] using
    hasSum_mFourier_apply (smooth_iterate_partialX hf j n) x

end CriticalNS.Fourier
