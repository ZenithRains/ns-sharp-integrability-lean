module

public import CriticalNS.Correction.DampedColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 归一化列反解回真实二进块

热龄 w 可取任何非负实数。空间分量在块内先有符号求和，
再恢复物理带权 L∞ 范数。各阶只用自身的 d/L 权重。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set
open scoped ENNReal

variable {L d r₀ ν τ p a b u C : ℝ} {o : ℤ} {h : ℕ} {v : Velocity}
  {I : Finset ℤ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice}

theorem card_words (k : ℕ) : (words k).card = ∑ n ∈ Finset.range (k+1), 3^n := by
  unfold words
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro l hi hj
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hi
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hj
    have he := congrArg List.length (hf.trans hg.symm)
    exact hij (by simpa only [List.length_ofFn] using he)

@[simp] theorem card_words_three : (words 3).card = 40 := by
  norm_num [card_words, Finset.sum_range_succ]

theorem column_decode_scalar (hd : 0 < d) (hτ : 0 < τ) (P X v : ℝ)
    (h : |columnScale d τ * Real.exp v * X| ≤ P) :
    |X| ≤ P * τ * (d^2)⁻¹ * sigma d * Real.exp (-v) := by
  have hs := sigma_pos hd
  have hc := mul_pos (columnScale_pos hd hτ) (Real.exp_pos v)
  rw [abs_mul, abs_of_pos hc] at h
  rw [← mul_le_mul_iff_right₀ hc]
  refine h.trans_eq ?_
  rw [columnScale, Real.exp_neg]
  field_simp

theorem lastTime_mem {z : Index} (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hsub : block o z ⊆ I) : lastTime o z s ∈ Icc a b := by
  obtain ⟨j,hj⟩ := block_nonempty o z
  exact hs _ (hsub (block_last o z j hj).1)

theorem le_lastTime {z : Index} (hm : MonotoneOn s (↑I : Set ℤ)) (hsub : block o z ⊆ I)
    {j : ℤ} (hj : j ∈ block o z) : s j ≤ lastTime o z s :=
  hm (hsub hj) (hsub (block_last o z j hj).1) (block_last o z j hj).2

/-- 对每个压缩热龄的有符号分量界足以恢复单时间块选择接口。 -/
theorem selectedBlocks_of_samples
    (hL : 0 < L) (hd : 0 < d) (hr : 0 < r₀) (hν : 0 < ν)
    (hτ : 0 < τ) (hp : 0 < p) (hC : 0 ≤ C)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, ∀ t, SmoothSlice (Y j t))
    (hb : ∀ z ∈ indices h, block o z ⊆ I → ∀ l ∈ words 3, ∀ i : Axis,
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |∑ j ∈ block o z,
        scaledEntry (d/L) l i (ageColumn L d r₀ ν τ p v a b (s j) (lastTime o z s) (Y j) t) x| ≤ C) :
    SelectedBlocks o h I L d r₀ 3 v a b s Y
      ((40 * √3 * C) * τ * (d^2)⁻¹ * sigma d) (p / bandTime d ν) := by
  intro z hz hsub w hw
  let u := lastTime o z s
  let r := p / bandTime d ν * w
  let J := block o z
  let V (j : ℤ) := transportedAtom L r₀ v a b s Y u (u+w) j
  let U := ∑ j ∈ J, V j
  have ht := lastTime_mem hs hsub
  have hV (j : ℤ) (hj : j ∈ J) : SmoothSlice (V j) :=
    smooth_dyadic_solution hL hr hv ht (hs j (hsub hj)) (hY j (hsub hj) _)
  have hU : SmoothSlice U := smoothSlice_sum _ hV
  have hr' : 0 ≤ r := mul_nonneg (div_pos hp (bandTime_pos hd hν)).le hw
  have he : Real.exp (-r) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr')⟩
  have hs' := sigma_pos hd
  have hc (l : List Axis) (hl : l ∈ words 3) (i : Axis) (x : Torus) :
      |scaledEntry (d/L) l i U x| ≤ C * τ * (d^2)⁻¹ * sigma d * Real.exp (-r) := by
    have h := hb z hz hsub l hl i _ he x
    apply column_decode_scalar hd hτ
    rw [show U = ∑ j ∈ J, V j from rfl, scaledEntry_sum hV, Finset.sum_apply, Finset.mul_sum]
    refine (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))).trans h
    intro j hj
    change columnScale d τ * Real.exp r * scaledEntry (d/L) l i (V j) x =
      scaledEntry (d/L) l i (ageColumn L d r₀ ν τ p v a b (s j) u (Y j)
        (Real.exp (-(p / bandTime d ν * w)))) x
    rw [ageColumn_decode hd hν hp]
    exact congrFun (scaledEntry_smul (hV j hj) (d/L) l i
      (columnScale d τ * Real.exp r)).symm x
  refine (sliceNorm_top_of_entries hL hd.le hU (by positivity) hc).trans_eq ?_
  rw [card_words_three, Nat.cast_ofNat]
  change ENNReal.ofReal _ = ENNReal.ofReal ((40 * √3 * C) * τ * (d^2)⁻¹ * sigma d * Real.exp (-r))
  congr 1
  ring

end CriticalNS.Damped
