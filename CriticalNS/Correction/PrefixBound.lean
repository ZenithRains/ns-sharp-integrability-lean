module

public import CriticalNS.Correction.PrefixIntegral
public import CriticalNS.Vortex.DampedPrefixNorm
import CriticalNS.Correction.WeightedIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 第三节。交换项的时间积分，保留有限时间窗和两个端点不同的衰减率。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier CriticalNS.Scheme
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {a b t L r₀ d z ν B U A rate p q : ℝ}
  {v : Velocity} {Y : ι → ℝ → Slice} {ω : ι → ℝ → ℝ} {k : ℕ}

theorem integral_past_exp (hrate : 0 < rate) (hat : a ≤ t) :
    (∫ r in Icc a t, Real.exp (-(rate * (t-r)))) =
      (1 - Real.exp (-(rate * (t-a)))) / rate := by
  let E (r : ℝ) := Real.exp (-(rate * (t-r)))
  have hd (r : ℝ) : HasDerivAt (fun y => E y / rate) (E r) r := by
    have he := (((((hasDerivAt_const r t).sub (hasDerivAt_id' r)).const_mul rate).neg).exp).div_const rate
    refine he.congr_deriv ?_
    change E r * -(rate * (0 - 1)) / rate = E r
    simp [hrate.ne']
  have hc : Continuous E := by unfold E; fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (hc.intervalIntegrable _ _)]
  simp [E, sub_div]

theorem interpolation_exp (hU : 0 ≤ U) (hA : 0 ≤ A) (p q x : ℝ) :
    (U * Real.exp (-(p*x))) ^ (2/3 : ℝ) * (A * Real.exp (-(q*x))) ^ (1/3 : ℝ) =
      (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) * Real.exp (-(((2*p+q)/3)*x)) := by
  rw [Real.mul_rpow hU (Real.exp_pos _).le, Real.mul_rpow hA (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

def commutatorConstant (k : ℕ) (z : ℝ) : ℝ :=
  (normCost k).toReal * (commutatorCost k).toReal *
    (midConstant * z + farConstant * (z ^ 2)⁻¹)

theorem commutatorConstant_nonneg (k : ℕ) (hz : 0 ≤ z) : 0 ≤ commutatorConstant k z := by
  unfold commutatorConstant
  have hm := midConstant_nonneg
  have hf := farConstant_nonneg
  positivity

/-- 两个输入端点可以有不同的热衰减率。 -/
theorem TransportOn.commutatorProfile_bound (hv : TransportOn v a b) {r : ℝ}
    (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀) (hz : 0 < z) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a t)
    (hΔ : L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ Real.sqrt B)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hf : SmoothSlice (prefixSolution L r₀ v a b I s ω Y r t))
    (htop : sliceNorm L d (2 + k) ∞ (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (U * Real.exp (-(p * (t-r)))))
    (hone : sliceNorm L d (2 + k) 1 (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (A * Real.exp (-(q * (t-r))))) :
    ENNReal.ofReal (d ^ 2) * sliceNorm L d k 1 (commutatorProfile L r₀ v a b I s ω Y t r) ≤
      ENNReal.ofReal (commutatorConstant k z * Real.sqrt B * (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) *
        Real.exp (-(((2*p+q)/3) * (t-r)))) := by
  have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
  have h := solution_commutator_bound hz hL hd h₀ hv.continuous hv.smooth hv.div hr' ht hr.2
    hk hΔ hf (mul_nonneg hU (Real.exp_pos _).le) (mul_nonneg hA (Real.exp_pos _).le) htop hone
  rw [ENNReal.ofReal_pow hd.le]
  refine h.trans_eq ?_
  rw [interpolation_exp hU hA]
  rw [← ENNReal.ofReal_toReal (normCost_finite k),
    ← ENNReal.ofReal_toReal (commutatorCost_ne_top k),
    ← ENNReal.ofReal_mul (ENNReal.toReal_nonneg (a := commutatorCost k)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, commutatorConstant]
  congr 1
  ring

theorem prefix_filter (I : Finset ι) (s : ι → ℝ) {r : ℝ} (hr : r ≤ t) :
    (I.filter (fun j => s j ≤ t)).filter (fun j => s j ≤ r) =
      I.filter (fun j => s j ≤ r) := by
  ext j
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hr⟩, h.2⟩⟩

/-- 两个热衰减率的加权平均只需严格为正。起点晚于 t 的列无需任何假设。 -/
theorem TransportOn.commutator_integral_bound (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀) (hz : 0 < z) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ≤ t → a ≤ s j)
    (hY : ∀ j ∈ I, s j ≤ t → SmoothSlice (Y j t))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ Real.sqrt B)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hpq : 0 < (2*p+q)/3)
    (htop : ∀ r ∈ Icc a t, sliceNorm L d (2 + k) ∞ (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (U * Real.exp (-(p * (t-r)))))
    (hone : ∀ r ∈ Icc a t, sliceNorm L d (2 + k) 1 (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (A * Real.exp (-(q * (t-r))))) (ν : ℝ) :
    ENNReal.ofReal (d ^ 2) * sliceNorm L d k 1 (commutatorError ν L r₀ v a b I s ω Y t) ≤
      ENNReal.ofReal (|ν| * (commutatorConstant k z * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ))) *
        ((1 - Real.exp (-(((2*p+q)/3) * (t-a)))) / ((2*p+q)/3))) := by
  let J := I.filter (fun j => s j ≤ t)
  let C := commutatorConstant k z * Real.sqrt B * (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ))
  let E (r : ℝ) := Real.exp (-(((2*p+q)/3) * (t-r)))
  let F (r : ℝ) (j : List Axis) := partialsSlice j (commutatorProfile L r₀ v a b J s ω Y t r)
  have hr₀ := hd.trans_le h₀
  have hC : 0 ≤ C := by
    have h := commutatorConstant_nonneg k hz.le
    unfold C
    positivity
  have hsJ (j : ι) (hj : j ∈ J) : s j ∈ Icc a b := by
    obtain ⟨hi, hst⟩ := Finset.mem_filter.mp hj
    exact ⟨hs j hi hst, hst.trans ht.2⟩
  have hYJ (j : ι) (hj : j ∈ J) : SmoothSlice (Y j t) := by
    obtain ⟨hi, hst⟩ := Finset.mem_filter.mp hj
    exact hY j hi hst
  have he : commutatorError ν L r₀ v a b J s ω Y t =
      commutatorError ν L r₀ v a b I s ω Y t := by
    rw [commutatorError, commutatorError, show J.filter (fun j => s j ≤ t) = J from
      prefix_filter I s le_rfl]
  have hi : IntegrableOn (fun r => C * E r) (Icc a t) :=
    (show Continuous (fun r => C * E r) by unfold E; fun_prop).continuousOn.integrableOn_Icc
  have hb : ∀ᵐ r ∂volume.restrict (Icc a t), ENNReal.ofReal (d ^ 2) *
      physicalNorm L d k 1 (F r) ≤ ENNReal.ofReal (C * E r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
    have hP : prefixSolution L r₀ v a b J s ω Y r t = prefixSolution L r₀ v a b I s ω Y r t := by
      unfold prefixSolution J
      rw [prefix_filter I s hr.2]
    have hf : SmoothSlice (prefixSolution L r₀ v a b J s ω Y r t) := by
      refine smooth_negative (smoothSlice_sum _ fun j hj => ?_)
      have hj' := (Finset.mem_filter.mp hj).1
      exact (smooth_dyadic_solution hL hr₀ hv.continuous hr' (hsJ j hj') (hYJ j hj')).smul _
    exact hv.commutatorProfile_bound hL hd h₀ hz hk ht hr (hΔ r hr) hU hA hf
      (hP.symm ▸ htop r hr) (hP.symm ▸ hone r hr)
  rw [← he]
  refine (physicalNorm_integral_le (F := F) (ν := ν) hL hd.le (sq_nonneg d)
    (fun j _ => integrable_commutatorProfile hL hr₀ hv.continuous ht hsJ hYJ ω j)
    (fun j _ => commutatorError_integral hL hr₀ hv.continuous ht hsJ hYJ ω ν j)
    hi (.of_forall fun r => mul_nonneg hC (Real.exp_pos _).le) hb).trans_eq ?_
  rw [integral_const_mul, ← mul_assoc]
  unfold E
  rw [integral_past_exp hpq ht.1]

/-- 积分换成热时间后保留的精确有限窗因子。 -/
def heatWindow (d ν c a t : ℝ) : ℝ :=
  (1 - Real.exp (-(c / bandTime d ν * (t-a)))) / c

theorem heatWindow_le_inv {c : ℝ} (hc : 0 < c) (d ν a t : ℝ) :
    heatWindow d ν c a t ≤ c⁻¹ :=
  (div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hc.le).trans_eq
    (one_div _)

theorem heatWindow_nonneg {c : ℝ} (hc : 0 < c) (hd : 0 < d) (hν : 0 < ν) (hat : a ≤ t) :
    0 ≤ heatWindow d ν c a t :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (div_pos hc (bandTime_pos hd hν)).le (sub_nonneg.mpr hat))))) hc.le

/-- νT₀=d² 精确消去扩散尺度。连续时间窗内只花费加权平均衰减率的倒数。 -/
theorem TransportOn.commutator_heat_bound (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀) (hz : 0 < z) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ≤ t → a ≤ s j)
    (hY : ∀ j ∈ I, s j ≤ t → SmoothSlice (Y j t))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ Real.sqrt B)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hpq : 0 < (2*p+q)/3) (hν : 0 < ν)
    (htop : ∀ r ∈ Icc a t, sliceNorm L d (2 + k) ∞ (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (U * Real.exp (-(p / bandTime d ν * (t-r)))))
    (hone : ∀ r ∈ Icc a t, sliceNorm L d (2 + k) 1 (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (A * Real.exp (-(q / bandTime d ν * (t-r))))) :
    sliceNorm L d k 1 (commutatorError ν L r₀ v a b I s ω Y t) ≤
      ENNReal.ofReal (commutatorConstant k z * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) * heatWindow d ν ((2*p+q)/3) a t) := by
  have hav : (2 * (p / bandTime d ν) + q / bandTime d ν) / 3 =
      ((2*p+q)/3) / bandTime d ν := by ring
  have hp' := hav.symm ▸ div_pos hpq (bandTime_pos hd hν)
  have hh := hv.commutator_integral_bound hL hd h₀ hz hk ht hs hY hΔ hU hA hp' htop hone ν
  rw [hav, abs_of_pos hν] at hh
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hd 2)).ne'
    ENNReal.ofReal_ne_top).mp (hh.trans_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg d), heatWindow]
  congr 1
  generalize 1 - Real.exp _ = e
  unfold bandTime
  field_simp

end CriticalNS.Damped
