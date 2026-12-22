module

public import CriticalNS.Iteration.LocalGain
public import CriticalNS.Transport.DampedDyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 每带的应力系数在两条几何曲线下方。分别按递减和递增的一侧求和，
总常数 2 + 8/7，不依赖最大与最小频率之比。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b d D R : ℝ}

theorem min_profiles (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    min (d/R) (R^2 / (b^2*d^3)) ≤ (√b)⁻¹ * R^(-(1/4:ℝ)) := by
  have hp : 0 < min (d/R) (R^2 / (b^2*d^3)) := lt_min (by positivity) (by positivity)
  apply (pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : 4 ≠ 0)).mp
  rw [pow_succ (min _ _)]
  refine (mul_le_mul (pow_le_pow_left₀ hp.le (min_le_left _ _) 3)
    (min_le_right _ _) hp.le (by positivity)).trans_eq ?_
  rw [mul_pow ((√b)⁻¹),inv_pow,show √b ^ 4 = b^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hb.le],
    ← Real.rpow_mul_natCast hr.le,show -(1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
  field_simp

theorem linearStress_profiles (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ d/R ∧ linearStress b R d ≤ R^2 / (b^2*d^3) :=
  ⟨linearStress_le hb hr hd,linearStress_peak hb hr hd⟩


theorem sum_two_profiles {α : Type*} (I : Finset α) {f g u : α → ℝ} {A B M : ℝ}
    (hf : ∀ J : Finset α, J ⊆ I → (∀ j ∈ J, f j ≤ M) → ∑ j ∈ J, f j ≤ A*M)
    (hg : ∀ J : Finset α, J ⊆ I → (∀ j ∈ J, g j ≤ M) → ∑ j ∈ J, g j ≤ B*M)
    (hu : ∀ j ∈ I, u j ≤ f j ∧ u j ≤ g j) (hm : ∀ j ∈ I, min (f j) (g j) ≤ M) :
    ∑ j ∈ I, u j ≤ (A+B)*M := by
  rw [← Finset.sum_filter_add_sum_filter_not I (fun j => f j ≤ M),add_mul]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun j hj => (hu j (Finset.mem_filter.mp hj).1).1).trans ?_
    exact hf _ (Finset.filter_subset _ I) (fun _ hj => (Finset.mem_filter.mp hj).2)
  · refine (Finset.sum_le_sum fun j hj => (hu j (Finset.mem_filter.mp hj).1).2).trans ?_
    refine hg _ (Finset.filter_subset _ I) ?_
    intro j hj
    obtain ⟨hI,hf'⟩ := Finset.mem_filter.mp hj
    exact (min_le_iff.mp (hm j hI)).resolve_left hf'

theorem sum_linearStress (hb : 0 < b) (hr : 0 < R) (hD : 0 < D) (I : Finset ℕ) :
    (∑ i ∈ I, linearStress b R (wavelength D i)) ≤
      22/7 * ((√b)⁻¹ * R^(-(1/4:ℝ))) := by
  rw [show (22/7:ℝ) = 2/(2-1)+8/(8-1) by norm_num]
  refine sum_two_profiles I (f := fun i => wavelength D i/R)
    (g := fun i => R^2/(b^2*wavelength D i^3)) ?_ ?_
    (fun i _ => linearStress_profiles hb hr (wavelength_pos hD i))
    (fun i _ => min_profiles hb hr (wavelength_pos hD i))
  · intro J _ hJ
    exact sum_geometric_falling (by norm_num : (1:ℝ) < 2)
      (fun i => div_nonneg (wavelength_pos hD i).le hr.le)
      (fun i => by rw [wavelength_succ]; ring) (by positivity) hJ
  · intro J _ hJ
    exact sum_geometric_rising (by norm_num : (1:ℝ) < 8)
      (fun i => by have hi := wavelength_pos hD i; positivity)
      (fun i => by have hi := wavelength_pos hD i; rw [wavelength_succ]; field_simp; norm_num)
      (by positivity) hJ


theorem linearStress_diff (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d / d ≤ d / R ∧
      linearStress b R d / d ≤ ((√b)⁻¹ * R^(-(1/4:ℝ))) / d := by
  refine ⟨?_,div_le_div_of_nonneg_right (linearStress_uniform hb hr hd) hd.le⟩
  refine (div_le_div_of_nonneg_right (linearStress_mass hb hr hd) hd.le).trans ?_
  rw [show d^2 * sigma d / R / d = d/R * sigma d by field_simp]
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

theorem sum_linearStress_diff (hb : 0 < b) (hr : 0 < R) (hD : 0 < D) (I : Finset ℕ) :
    (∑ i ∈ I, linearStress b R (wavelength D i) / wavelength D i) ≤
      4 * √(((√b)⁻¹ * R^(-(1/4:ℝ)))/R) := by
  let M := (√b)⁻¹ * R^(-(1/4:ℝ))
  have hM : 0 < M := by unfold M; positivity
  change _ ≤ 4 * √(M/R)
  rw [show (4:ℝ) = 2/(2-1)+2/(2-1) by norm_num]
  refine sum_two_profiles I (f := fun i => wavelength D i/R) (g := fun i => M/wavelength D i)
    ?_ ?_ (fun i _ => linearStress_diff hb hr (wavelength_pos hD i)) ?_
  · intro J _ hJ
    exact sum_geometric_falling (by norm_num : (1:ℝ) < 2)
      (fun i => div_nonneg (wavelength_pos hD i).le hr.le)
      (fun i => by rw [wavelength_succ]; ring) (by positivity) hJ
  · intro J _ hJ
    exact sum_geometric_rising (by norm_num : (1:ℝ) < 2)
      (fun i => div_nonneg hM.le (wavelength_pos hD i).le)
      (fun i => by have hi := wavelength_pos hD i; rw [wavelength_succ]; field_simp)
      (by positivity) hJ
  · intro i _
    have hi := wavelength_pos hD i
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    refine (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (by positivity)
      (by positivity)) (by positivity)).trans_eq ?_
    change wavelength D i/R * (M/wavelength D i) = M/R
    field_simp

theorem sum_linearForce (hb : 0 < b) (hr : 0 < R) (hD : 0 < D) (I : Finset ℕ) :
    let M := (√b)⁻¹ * R^(-(1/4:ℝ))
    (∑ i ∈ I, linearForce b R (wavelength D i)) ≤
      (22/7*M) / R + min (I.card / R) (4 * √(M/R)) := by
  intro M
  simp only [linearForce_eq,mul_add,← div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_div]
  refine add_le_add (div_le_div_of_nonneg_right (sum_linearStress hb hr hD I) hr.le)
    (le_min ?_ (sum_linearStress_diff hb hr hD I))
  calc
    _ ≤ ∑ _i ∈ I, (1:ℝ)/R := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := wavelength_pos hD i
      exact (div_le_div_of_nonneg_right (linearStress_le hb hr hi) hi.le).trans_eq (by field_simp)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]


end CriticalNS.Scale
