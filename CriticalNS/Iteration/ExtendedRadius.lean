module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.EnergySwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 第 5.4 节全时间局域化。对目标能量作常值下截断，沿用平方半径的
Lipschitz 常数。下截断对时间开关无影响，故在零能量附近也可直接取导。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

variable (pace : Pace)

open Set Filter
open scoped Topology NNReal


open MeasureTheory
variable {b a c s t q : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

def extendedRadius (E : ℝ → ℝ) (c b a q : ℝ) :=
  shellRadius (fun u => max (E u) (a*q)) c b a

def gateTime (E : ℝ → ℝ) (b a q : ℝ) := switch (energyTime E b a) q

theorem clipEnergy_lip (hK : LipschitzWith K E) (d : ℝ) :
    LipschitzWith K (fun u => max (E u) d) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq]
  exact (abs_max_sub_max_le_abs _ _ d).trans (by rw [← Real.dist_eq]; exact hK.dist_le_mul _ _)

theorem extendedRadius_floor (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (E : ℝ → ℝ) (t : ℝ) :
    0 < c*(b/a)*√(a*q) ∧ c*(b/a)*√(a*q) ≤ extendedRadius E c b a q t :=
  ⟨by positivity, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _))
    (by positivity)⟩

theorem extendedRadius_upper (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : a*q ≤ 1 + supEnergy E) (t : ℝ) :
    extendedRadius E c b a q t ≤ c*(b/a)*√(1+supEnergy E) ∧
      c*(b/a)*√(1+supEnergy E) < (b/a)/40 := by
  refine ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (max_le ?_ hq)) (by positivity),?_⟩
  · exact (le_supEnergy hE _).trans (le_add_of_nonneg_left zero_le_one)
  · linarith [mul_lt_mul_of_pos_right hsmall (div_pos hb ha)]

theorem extendedRadius_eq (ha : 0 < a) (ht : q ≤ energyTime E b a t) (c : ℝ) :
    extendedRadius E c b a q t = shellRadius E c b a t := by
  have h := (le_div_iff₀ ha).mp ht
  rw [mul_comm q] at h
  simp only [extendedRadius, shellRadius, max_eq_left h]

theorem gateTime_clip (E : ℝ → ℝ) (ha : 0 < a) (hq : 0 < q) (b : ℝ) :
    gateTime E b a q = switch (energyTime (fun u => max (E u) (a*q)) b a) q := by
  funext t
  have h : energyTime (fun u => max (E u) (a*q)) b a t = max (energyTime E b a t) q := by
    simp only [energyTime, div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr ha.le)]
    rw [mul_comm a q, mul_inv_cancel_right₀ ha.ne']
  rcases le_total q (energyTime E b a t) with ht|ht
  · simp only [gateTime, switch, h, max_eq_left ht]
  · exact (switch_zero hq (ht.trans (by linarith))).trans
      (switch_zero hq (by rw [h, max_eq_right ht]; linarith)).symm


theorem extendedRadius_lip (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (s t : ℝ) :
    let R := extendedRadius E c b a q
    let L := c^2 * b^(-(1/2:ℝ)) * K
    |R s - R t| ≤ L * |s-t| / (R s + R t) ∧
    L * |s-t| / (R s + R t) ≤ L / (2*c*(b/a)*√(a*q)) * |s-t| := by
  intro R L
  have hs := extendedRadius_floor hc hb ha hq E s
  have ht := extendedRadius_floor hc hb ha hq E t
  have hsum : 2*c*(b/a)*√(a*q) ≤ R s + R t := by
    rw [mul_assoc 2, mul_assoc 2, two_mul]
    exact add_le_add hs.2 ht.2
  have hp : 0 < R s + R t := lt_of_lt_of_le (by positivity) hsum
  constructor
  · rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, mul_comm (R s - R t), ← sq_sub_sq]
    exact shellRadius_sq_lip (fun u => (mul_pos ha hq).le.trans (le_max_right (E u) _))
      (clipEnergy_lip hK _) hb ha c s t
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by unfold L; positivity) (by positivity) hsum

theorem extendedRadius_lipschitz (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    LipschitzWith ⟨c^2 * b^(-(1/2:ℝ)) * K / (2*c*(b/a)*√(a*q)), by positivity⟩
      (extendedRadius E c b a q) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq,Real.dist_eq]
  have h := extendedRadius_lip hK hc hb ha hq s t
  exact h.1.trans h.2

theorem gateTime_lipschitz (he : ∀ u, 0 ≤ E u) (hK : LipschitzWith K E)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    ∃ C, LipschitzWith C (gateTime E b a q) := by
  obtain ⟨H,hH,hh⟩ := Energy.transition_lip
  let m := (1:ℝ)^2*b^2/a*q
  have hm : 0 < m := by unfold m; positivity
  refine ⟨⟨H * (1^2*b^(-(1/2:ℝ))*K) / (3*m), by positivity⟩, ?_⟩
  rw [gateTime, switch_sq he zero_lt_one hb ha]
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq,Real.dist_eq]
  exact switch_lip hm hH hh (shellRadius_sq_lip he hK hb ha 1) s t

theorem extendedRadius_step (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) {g : ℝ} (hg : 0 ≤ g) (N n : ℕ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d g N n
    let D := b/a
    let r := c*D*√(pace.δ d g N (n+1))
    0 < r ∧ ∀ t, r ≤ extendedRadius E c b a (η b g) t ∧
      extendedRadius E c b a (η b g) t ≤ c*D*√d ∧ c*D*√d < D/40 := by
  intro d b a D r
  have hd := start_pos hE
  have hb : 0 < b := pace.B_pos N n
  have ha : 0 < a := pace.δ_pos hd g N n
  have hq := η_pos hb g
  have he : pace.δ d g N (n+1) = a*η b g := pace.δ_succ d g N n
  have hh : a*η b g ≤ d := he ▸ pace.δ_le_start hd hg N (n+1)
  unfold r
  rw [he]
  exact ⟨by unfold D; positivity, fun t => ⟨(extendedRadius_floor hc hb ha hq E t).2,
    extendedRadius_upper hE hc hsmall hb ha hh t⟩⟩


theorem gateTime_on (ha : 0 < a) (hq : 0 < q)
    (ht : gateTime E b a q t ≠ 0) (c : ℝ) :
    2*q < energyTime E b a t ∧ extendedRadius E c b a q t = shellRadius E c b a t := by
  have h : 2*q < energyTime E b a t := lt_of_not_ge (fun he => ht (switch_zero hq he))
  exact ⟨h, extendedRadius_eq ha (by linarith) c⟩

theorem gateTime_off (hq : 0 < q) (ht : energyTime E b a t ≤ 2*q) :
    gateTime E b a q t = 0 ∧ deriv (gateTime E b a q) t = 0 := by
  have h : gateTime E b a q t = 0 := switch_zero hq ht
  exact ⟨h, IsLocalMin.deriv_eq_zero (.of_forall fun s =>
    h.trans_le (switch_mem (energyTime E b a) q s).1)⟩

/-- 常数仅依赖固定开关。半径在静止区也有导数界，开关项无阈值分母。 -/
theorem extendedRadius_rate (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    let G := gateTime E b a q
    let R := extendedRadius E c b a q
    let L := c^2 * b^(-(1/2:ℝ)) * K
    let H := transition_bound.choose
    ∀ᵐ t, DifferentiableAt ℝ G t ∧ DifferentiableAt ℝ R t ∧
      |deriv G t| ≤ 5/3*H*(L/R t^2) ∧
      |deriv R t|/R t ≤ L/(2*R t^2) ∧
      |deriv G t| + |deriv R t|/R t ≤ (5/3*H + 1/2)*(L/R t^2) := by
  intro G R L H
  let E' := fun u => max (E u) (a*q)
  have he : ∀ u, 0 ≤ E' u := fun u => (mul_pos ha hq).le.trans (le_max_right _ _)
  have hK' : LipschitzWith K E' := clipEnergy_lip hK _
  have hL : 0 ≤ L := by unfold L; positivity
  have hl : LipschitzWith ⟨L,hL⟩ (fun t => R t ^ 2) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact shellRadius_sq_lip he hK' hb ha c s t
  have hH := transition_bound.choose_spec
  have hh : 0 ≤ H := hH.1
  have hG : G = switch (fun s => R s ^ 2) (c^2*b^2/a * q) :=
    (gateTime_clip E ha hq b).trans (switch_sq he hc hb ha q)
  filter_upwards [hl.ae_differentiableAt_real, shellRadius_rate he hK' hc hb ha] with t ht hr
  have hp := extendedRadius_floor hc hb ha hq E t
  have hpos : 0 < R t := hp.1.trans_le hp.2
  have hd := hr hpos
  have hg := switch_rate (show 0 < c^2*b^2/a*q by positivity) hH.1 ht.hasDerivAt
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) hH.2 transition_flat
  have hv : |deriv (fun s => R s ^ 2) t| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hl
  have h₁ : |deriv G t| ≤ 5/3*H*(L/R t^2) := by
    rw [hG]
    exact (hg.2.2 (sq_pos_of_pos hpos)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv (sq_nonneg _)) (by positivity))
  have h₂ : |deriv R t| / R t ≤ L/(2*R t^2) := hd.2
  refine ⟨hG.symm ▸ hg.1, hd.1, h₁, h₂, (add_le_add h₁ h₂).trans_eq ?_⟩
  ring


end CriticalNS.Scale
