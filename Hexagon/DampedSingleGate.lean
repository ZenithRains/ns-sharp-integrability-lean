module

public import Hexagon.ExtendedRadius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 全环面的时间门

把非负光滑函数的导数与能量平方根比较，导数界的根号常数为 √(2K)。
由此开关的变化率含有 D^(-3/2)，刚好抵消从物理 L² 到 L¹ 的体积损失。
空间局域构造使用的 Lipschitz 数据不必有这一性质。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Scale

open Set Filter MeasureTheory
open scoped Real NNReal Topology ContDiff

variable {E : ℝ → ℝ} {K b a q t : ℝ}

theorem quadratic_upper (hd : Differentiable ℝ E)
    (hl : ∀ x y, |deriv E y - deriv E x| ≤ K * |y-x|) (x z : ℝ) :
    E (x+z) ≤ E x + deriv E x * z + K/2*z^2 := by
  let F := fun s : ℝ => E (x+s*z) - s * deriv E x * z - K/2*s^2*z^2
  have hf (s : ℝ) : HasDerivAt F ((deriv E (x+s*z) - deriv E x)*z - K*s*z^2) s := by
    have h₁ : HasDerivAt (fun r : ℝ => x+r*z) z s := by
      simpa using (((hasDerivAt_id' s).mul_const z).const_add x)
    have h₂ := ((hasDerivAt_id' s).mul_const (deriv E x)).mul_const z
    have h₃ := (((hasDerivAt_id' s).pow 2).const_mul (K/2)).mul_const (z^2)
    refine ((((hd _).hasDerivAt.comp s h₁).sub h₂).sub h₃).congr_deriv ?_
    norm_num
    ring
  have hfd : Differentiable ℝ F := fun s => (hf s).differentiableAt
  have hm : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hfd.continuous.continuousOn
      hfd.differentiableOn (fun s hs => ?_)
    have hs' : 0 ≤ s := interior_subset hs
    rw [(hf s).deriv,sub_nonpos]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (hl _ _) (abs_nonneg z)).trans_eq ?_
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hs',mul_assoc,mul_assoc,abs_mul_abs_self]
    ring
  have := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (show (1:ℝ) ∈ Ici 0 from zero_le_one) zero_le_one
  simp [F] at this
  linarith

theorem glaeser (he : ∀ x, 0 ≤ E x) (hd : Differentiable ℝ E) (hK : 0 < K)
    (hl : ∀ x y, |deriv E y - deriv E x| ≤ K * |y-x|) (x : ℝ) :
    deriv E x ^ 2 ≤ 2*K*E x := by
  have h := (he _).trans (quadratic_upper hd hl x (-(deriv E x)/K))
  field_simp at h
  linarith

theorem glaeser_constant (he : ∀ x, 0 ≤ E x) (hd : ContDiff ℝ 2 E)
    (hs : HasCompactSupport E) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, deriv E x ^ 2 ≤ 2*K*E x := by
  have h₁ : ContDiff ℝ 1 (deriv E) := ContDiff.deriv' hd
  obtain ⟨C,hC⟩ := hs.deriv.deriv.exists_bound_of_continuous (h₁.continuous_deriv le_rfl)
  let K := max 1 C
  have hK : 0 < K := lt_max_of_lt_left zero_lt_one
  have hL : LipschitzWith ⟨K,hK.le⟩ (deriv E) :=
    lipschitzWith_of_nnNorm_deriv_le (h₁.differentiable one_ne_zero) fun x =>
      NNReal.coe_le_coe.mp ((hC x).trans (le_max_right _ _))
  refine ⟨K,hK,glaeser he (hd.differentiable (by norm_num)) hK ?_⟩
  intro x y
  rw [← Real.dist_eq,← Real.dist_eq]
  exact hL.dist_le_mul y x

def gateConstant (K : ℝ) := transition_bound.choose * √(10*K) / 3

theorem gateConstant_nonneg (K : ℝ) : 0 ≤ gateConstant K :=
  div_nonneg (mul_nonneg transition_bound.choose_spec.1 (Real.sqrt_nonneg _)) (by norm_num)

theorem gateTime_deriv (hd : Differentiable ℝ E) (b a q t : ℝ) :
    let T := timeUnit b (a/b)
    let r := (energyTime E b a t / q - 2)/3
    HasDerivAt (gateTime E b a q)
      (deriv Real.smoothTransition r * (deriv E (T*t)*T/a/q/3)) t := by
  intro T r
  have hT : HasDerivAt (fun s => T*s) T t := by simpa using (hasDerivAt_id' t).const_mul T
  have h₁ := ((((hd _).hasDerivAt.comp t hT).div_const a).div_const q).sub_const 2
  exact HasDerivAt.comp (h := fun x => (energyTime E b a x / q - 2)/3) t
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero r).hasDerivAt
    (h₁.div_const 3)

theorem gateTime_flat (hq : 0 < q) (h : 5*q ≤ energyTime E b a t) :
    gateTime E b a q t = 1 ∧ deriv (gateTime E b a q) t = 0 := by
  have he : gateTime E b a q t = 1 := switch_one hq h
  exact ⟨he,IsLocalMax.deriv_eq_zero (.of_forall fun s =>
    (switch_mem (energyTime E b a) q s).2.trans_eq he.symm)⟩

theorem gateTime_bound (hd : Differentiable ℝ E) (hK : 0 ≤ K)
    (hr : ∀ x, deriv E x ^ 2 ≤ 2*K*E x)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (t : ℝ) :
    |deriv (gateTime E b a q) t| ≤
      gateConstant K * timeUnit b (a/b) / √(a*q) := by
  have hT := timeUnit_pos hb (div_pos ha hb)
  have hθ := transition_bound.choose_spec
  by_cases he : 5*q ≤ energyTime E b a t
  · rw [(gateTime_flat hq he).2,abs_zero]
    exact div_nonneg (mul_nonneg (gateConstant_nonneg _) hT.le) (Real.sqrt_nonneg _)
  let T := timeUnit b (a/b)
  have hh : E (T*t) ≤ 5*q*a := (div_le_iff₀ ha).mp (le_of_not_ge he)
  have hv : |deriv E (T*t)| ≤ √(10*K) * √(a*q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact (hr _).trans ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*K)).trans_eq (by ring))
  rw [(gateTime_deriv hd b a q t).deriv,abs_mul,abs_div,abs_div,abs_div,abs_mul,abs_of_pos hT,
    abs_of_pos ha,abs_of_pos hq,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  refine (mul_le_mul (hθ.2 _) (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv hT.le) ha.le) hq.le)
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity) hθ.1).trans_eq ?_
  have hsq := Real.sq_sqrt (mul_pos ha hq).le
  rw [gateConstant]
  field_simp
  rw [hsq,mul_assoc _ a q]

theorem gateTime_scale (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    √((b/a)^3) * (timeUnit b (a/b) / √(a*q)) = 1/(b * √q) := by
  have h := div_pos hb ha
  rw [show (b/a)^3 = (b/a)^2*(b/a) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le,
    Real.sqrt_div hb.le,Real.sqrt_mul ha.le,timeUnit,U]
  field_simp
  rw [Real.sq_sqrt ha.le]

theorem gateTime_volume_bound (hd : Differentiable ℝ E) (hK : 0 ≤ K)
    (hr : ∀ x, deriv E x ^ 2 ≤ 2*K*E x)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (t : ℝ) :
    √((b/a)^3) * |deriv (gateTime E b a q) t| ≤ gateConstant K / (b * √q) := by
  refine (mul_le_mul_of_nonneg_left (gateTime_bound hd hK hr hb ha hq t)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_div_assoc,mul_left_comm,gateTime_scale hb ha hq,mul_one_div]

end Hexagon.Scale
