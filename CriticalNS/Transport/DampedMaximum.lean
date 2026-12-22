module

public import CriticalNS.Foundation.Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-!
# 有限个分量的最大值原理

沿每条轨道单独比较加权偏导的平方。取时空最大值前减去任意小的正斜率，
使得右端点的单侧导数也足够。该方法在偏导过零时不要求绝对值可微。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set Filter
open scoped Topology

variable {ι : Type*} {s t : ℝ}

private theorem slope_at_max {f : ℝ → ℝ} {q r : ℝ}
    (hr : r ∈ Ioc s t) (hmax : IsMaxOn f (Icc s t) r)
    (hd : HasDerivWithinAt f q (Icc s t) r) : 0 ≤ q := by
  have hleft : Icc s t ∈ 𝓝[<] r :=
    mem_of_superset (Icc_mem_nhdsLT hr.1) (Icc_subset_Icc_right hr.2)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r by simp)).mp
    (hd.mono_of_mem_nhdsWithin hleft)
  apply ge_of_tendsto hlim
  filter_upwards [hleft, self_mem_nhdsWithin] with p hp hpr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax hp)) (sub_nonpos.mpr (le_of_lt hpr))

/-- 只需在当前达到最大值的分量上控制导数，允许多个分量同时达到。 -/
theorem finite_maximum {S : Finset ι} {Y : ι → ℝ → ℝ} {A : ℝ}
    (hst : s ≤ t) (hc : ∀ i ∈ S, ContinuousOn (Y i) (Icc s t))
    (h0 : ∀ i ∈ S, Y i s ≤ A)
    (hd : ∀ i ∈ S, ∀ r ∈ Ioc s t, (∀ j ∈ S, Y j r ≤ Y i r) →
      ∃ q ≤ 0, HasDerivWithinAt (Y i) q (Icc s t) r) :
    ∀ i ∈ S, Y i t ≤ A := by
  intro i hi
  rcases hst.eq_or_lt with rfl | hst
  · exact h0 i hi
  by_contra! h
  let ε := (Y i t - A) / (2 * (t - s))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hε' : ε * (2 * (t - s)) = Y i t - A :=
    div_mul_cancel₀ _ (by linarith)
  let F (j : ι) (r : ℝ) := Y j r - ε * (r - s)
  have hlarge : A < F i t := by unfold F; linarith
  have hmax (j : ι) (hj : j ∈ S) : ∃ r ∈ Icc s t, IsMaxOn (F j) (Icc s t) r :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst.le)
      ((hc j hj).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  choose! r hr hm using hmax
  obtain ⟨j, hj, hjmax⟩ := S.exists_max_image (fun j => F j (r j)) ⟨i, hi⟩
  have hsuper : A < F j (r j) :=
    hlarge.trans_le ((hm i hi (right_mem_Icc.mpr hst.le)).trans (hjmax i hi))
  have hrs : s < r j := by
    refine lt_of_le_of_ne (hr j hj).1 ?_
    intro e
    rw [← e] at hsuper
    exact (h0 j hj).not_gt (by simpa [F] using hsuper)
  obtain ⟨q, hq, hder⟩ := hd j hj (r j) ⟨hrs, (hr j hj).2⟩ fun l hl => by
    have hle : F l (r j) ≤ F j (r j) := (hm l hl (hr j hj)).trans (hjmax l hl)
    exact (sub_le_sub_iff_right _).mp hle
  have hF : HasDerivWithinAt (F j) (q - ε * 1) (Icc s t) (r j) :=
    hder.sub (((hasDerivWithinAt_id _ _).sub_const s).const_mul ε)
  have := slope_at_max ⟨hrs, (hr j hj).2⟩ (hm j hj) hF
  linarith


/-- 设每个分量都满足同一阻尼系数 κ 的方程。若余项的绝对值至多为 μ
乘上当前最大模，则沿这条轨道保留 κ 减 μ 的全部衰减。 -/
theorem damped_maximum {S : Finset ι} {Y : ι → ℝ → ℝ} {A : ℝ}
    {κ μ P : ℝ → ℝ} (hst : s ≤ t) (hP0 : P s = 0)
    (hP : ∀ r ∈ Icc s t, HasDerivWithinAt P (κ r - μ r) (Icc s t) r)
    (h0 : ∀ i ∈ S, |Y i s| ≤ A)
    (hd : ∀ i ∈ S, ∀ r ∈ Icc s t, ∃ q,
      HasDerivWithinAt (Y i) (q - κ r * Y i r) (Icc s t) r ∧
      (∀ B, (∀ j ∈ S, |Y j r| ≤ B) → |q| ≤ μ r * B)) :
    ∀ i ∈ S, Real.exp (P t) * |Y i t| ≤ A := by
  let W (i : ι) (r : ℝ) := (Real.exp (P r) * Y i r) ^ 2
  have hc (i : ι) (hi : i ∈ S) : ContinuousOn (W i) (Icc s t) := by
    intro r hr
    obtain ⟨q, hq, _⟩ := hd i hi r hr
    exact (((hP r hr).exp.mul hq).pow 2).continuousWithinAt
  have h0' (i : ι) (hi : i ∈ S) : W i s ≤ A ^ 2 := by
    simpa [W, hP0, sq_le_sq] using (h0 i hi).trans (le_abs_self A)
  have hd' (i : ι) (hi : i ∈ S) (r : ℝ) (hr : r ∈ Ioc s t)
      (hmax : ∀ j ∈ S, W j r ≤ W i r) :
      ∃ q ≤ 0, HasDerivWithinAt (W i) q (Icc s t) r := by
    have hr' := Ioc_subset_Icc_self hr
    obtain ⟨q, hq, hbound⟩ := hd i hi r hr'
    refine ⟨_, ?_, (((hP r hr').exp.mul hq).pow 2)⟩
    have hmax' (j : ι) (hj : j ∈ S) : |Y j r| ≤ |Y i r| := by
      have hw := sq_le_sq.mp (hmax j hj)
      rwa [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        mul_le_mul_iff_right₀ (Real.exp_pos _)] at hw
    have hq' : Y i r * q ≤ μ r * (Y i r) ^ 2 := calc
      _ ≤ |Y i r * q| := le_abs_self _
      _ = |Y i r| * |q| := abs_mul _ _
      _ ≤ |Y i r| * (μ r * |Y i r|) :=
        mul_le_mul_of_nonneg_left (hbound _ hmax') (abs_nonneg _)
      _ = _ := by rw [mul_left_comm, ← sq, sq_abs]
    simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    convert mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 * (Real.exp (P r)) ^ 2 by positivity)
      (sub_nonpos.mpr hq') using 1
    ring
  intro i hi
  have hs := sq_le_sq.mp (finite_maximum hst hc h0' hd' i hi)
  rwa [abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg ((abs_nonneg _).trans (h0 i hi))] at hs

/-- 连续系数情形。指数中只需沿本条轨道积分，没有空间的全局上确界。 -/
theorem damped_integral {S : Finset ι} {Y : ι → ℝ → ℝ} {A : ℝ}
    {κ μ : ℝ → ℝ} (hst : s ≤ t) (hc : ContinuousOn (κ - μ) (Icc s t))
    (h0 : ∀ i ∈ S, |Y i s| ≤ A)
    (hd : ∀ i ∈ S, ∀ r ∈ Icc s t, ∃ q,
      HasDerivWithinAt (Y i) (q - κ r * Y i r) (Icc s t) r ∧
      (∀ B, (∀ j ∈ S, |Y j r| ≤ B) → |q| ≤ μ r * B)) :
    ∀ i ∈ S, Real.exp (∫ r in s..t, κ r - μ r) * |Y i t| ≤ A := by
  refine damped_maximum (P := fun u => ∫ r in s..u, (κ - μ) r) hst
    (intervalIntegral.integral_same) ?_ h0 hd
  intro r hr
  have : Fact (r ∈ Icc s t) := ⟨hr⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr hst) hr)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)

end CriticalNS.Damped
