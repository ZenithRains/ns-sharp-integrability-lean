module

public import CriticalNS.Iteration.AdvectionBalance
public import CriticalNS.Iteration.AdvectionMix
public import CriticalNS.Iteration.LocalDyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 从两种有效范围重叠的逐带估计得到非线性交换项的总价。分界 X 可以随两侧常数调整，内球与外区各自保留系数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped CriticalNS.Fourier
variable {b d D R I O G X : ℝ}

def switchCost (b R I O G X d : ℝ) :=
  if d ≤ X then I * advShort b R d + O * advFar b R d else G * advLong b R d

def switchSum (b R I O G X : ℝ) :=
  2 * ((I * (1/R + b/R^2) + 2*O/R) * X) + 8/7 * (G * (b⁻¹*R^2 / X^3))

theorem switchCost_nonneg (hb : 0 < b) (hr : 0 < R) (hd : 0 < d)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) (X : ℝ) :
    0 ≤ switchCost b R I O G X d := by
  unfold switchCost
  split
  · exact add_nonneg (mul_nonneg hi (advShort_nonneg hb hr hd)) (mul_nonneg ho (advFar_nonneg hb hr hd))
  exact mul_nonneg hg (advLong_nonneg hb R hd)

theorem advection_far_exact (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    advFar b R d = d / R * (d * sigma d + sigma d) := by
  have hp := Real.sqrt_pos.mpr hb
  unfold advFar advLocal bandMass
  field_simp

theorem advection_far_linear (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    advFar b R d ≤ 2*d/R := by
  rw [advection_far_exact hb hr hd, mul_div_assoc, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [sigma_le_one d,mul_sigma_le_one hd])
    (by positivity)

theorem advection_short_linear (hb : 0 < b) (hr : 0 < R) (hd : 0 < d)
    (hi : 0 ≤ I) (ho : 0 ≤ O) :
    I * advShort b R d + O * advFar b R d ≤
      (I * (1/R + b/R^2) + 2*O/R) * d := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (advection_mass_inner hb hr hd) hi)
    (mul_le_mul_of_nonneg_left (advection_far_linear hb hr hd) ho)).trans_eq ?_
  ring

theorem switch_sum (hb : 0 < b) (hr : 0 < R) (hD : 0 < D)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) (hx : 0 < X) (J : Finset ℕ) :
    (∑ i ∈ J, switchCost b R I O G X (wavelength D i)) ≤ switchSum b R I O G X := by
  let A := I * (1/R + b/R^2) + 2*O/R
  have ha : 0 ≤ A := by unfold A; positivity
  rw [← Finset.sum_filter_add_sum_filter_not J (fun i => wavelength D i ≤ X)]
  apply add_le_add
  · refine (Finset.sum_le_sum (g := fun i => A * wavelength D i) fun i h => ?_).trans ?_
    · rw [switchCost,ite_eq_left (Finset.mem_filter.mp h).2]
      exact advection_short_linear hb hr (wavelength_pos hD i) hi ho
    change _ ≤ 2 * (A * X)
    rw [show (2:ℝ) = 2/(2-1) by norm_num]
    exact sum_geometric_falling (by norm_num : (1:ℝ) < 2)
      (fun i => mul_nonneg ha (wavelength_pos hD i).le)
      (fun i => by rw [wavelength_succ]; ring) (mul_nonneg ha hx.le)
      (fun i h => mul_le_mul_of_nonneg_left (Finset.mem_filter.mp h).2 ha)
  · refine (Finset.sum_le_sum (g := fun i => G * (b⁻¹*R^2 / (wavelength D i)^3))
      fun i h => ?_).trans ?_
    · rw [switchCost,ite_eq_right (Finset.mem_filter.mp h).2,advLong,advection_large hb (wavelength_pos hD i)]
    rw [show (8/7:ℝ) = 8/(8-1) by norm_num]
    exact sum_geometric_rising (by norm_num : (1:ℝ) < 8)
      (fun i => by have := wavelength_pos hD i; positivity)
      (fun i => by have := wavelength_pos hD i; rw [wavelength_succ]; field_simp; ring)
      (by positivity)
      (fun i h => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ hx.le (le_of_not_ge (Finset.mem_filter.mp h).2) 3)) hg)


def advSwitch (b R : ℝ) := R / (b*(R+b))^((1:ℝ)/4)

def advFactor (b R I O G : ℝ) := 2 * (I + (2*O)*R/(R+b)) + 8/7 * G

def advCost (b R I O G : ℝ) :=
  advFactor b R I O G * ((R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)))

theorem switch_balanced (hb : 0 < b) (hr : 0 < R) (I O G : ℝ) :
    switchSum b R I O G (advSwitch b R) = advCost b R I O G := by
  obtain ⟨_,hp,hq,_⟩ := balance_crossing hb hr (d := 1) zero_lt_one
  have hf : I * (1 / R + b / R^2) + 2*O/R =
      (I + 2*O*R/(R+b)) * (1/R + b/R^2) := by
    have := add_pos hr hb
    field_simp
  dsimp only at hp hq
  unfold switchSum advSwitch advCost advFactor
  rw [hf, mul_assoc (I + _), ← hp, hq]
  ring

theorem advFactor_nonneg (hb : 0 < b) (hr : 0 < R) (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    0 ≤ advFactor b R I O G := by unfold advFactor; positivity

theorem advFactor_upper (hb : 0 < b) (hr : 0 < R) (ho : 0 ≤ O) (I G : ℝ) :
    advFactor b R I O G ≤ 2 * (I + 2*O) + 8/7 * G := by
  have h : 2*O*R/(R+b) ≤ 2*O := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (add_pos hr hb)).mpr (by linarith))
  unfold advFactor
  linarith

theorem advCost_active {κ : ℝ} (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    advCost b R I O G ≤ (2*(I + 2*O) + 8/7 * G) *
      (((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹) := by
  have hr' := (mul_pos hk hb).trans_le hr
  exact mul_le_mul (advFactor_upper hb hr' ho I G) (active_crossing_bound hb hk hr)
    (by positivity) (by positivity)

theorem switch_bands {ℓ : ℝ} (hb : 0 < b) (hr : 0 < R) (hD : 0 < D)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    (∑ w : Bands D ℓ, switchCost b R I O G (advSwitch b R) (wavelength D w)) ≤
      advCost b R I O G := by
  have hx : 0 < advSwitch b R := by unfold advSwitch; positivity
  rw [Finset.sum_coe_sort (retained D ℓ)
    (fun i => switchCost b R I O G (advSwitch b R) (wavelength D i)),
    ← switch_balanced hb hr]
  exact switch_sum hb hr hD hi ho hg hx _


end CriticalNS.Scale
