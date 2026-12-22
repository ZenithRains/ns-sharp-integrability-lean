module

public import CriticalNS.Iteration.AdvectionDyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 能量配对只使用速度，不损失导数。按短带与长带系数的加权几何平均计价，两个系数都允许为零。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal

open Real Damped
theorem energy_profile_bound {b R d I G : ℝ} (hb : 0 < b) (hr : 0 < R) (hd : 0 < d)
    (hi : 0 ≤ I) (hg : 0 ≤ G) :
    min (I * (d/R)) (G * (b⁻¹ * R^2 / d^3)) ≤
      (I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4) := by
  set m := min (I * (d / R)) (G * (b⁻¹ * R ^ 2 / d ^ 3))
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  have hm1 : m ≤ I * (d / R) := min_le_left _ _
  have hm2 : m ≤ G * (b⁻¹ * R ^ 2 / d ^ 3) := min_le_right _ _
  have hm3 := pow_le_pow_left₀ hm0 hm1 3
  have hm4 : m ^ 4 ≤ (I ^ 3 * G) * (b * R)⁻¹ := by
    rw [pow_succ]
    refine (mul_le_mul hm3 hm2 hm0 (by positivity)).trans_eq ?_
    field_simp
  have hh := Real.rpow_le_rpow (by positivity) hm4 (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast m 4, ← Real.rpow_mul hm0, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_neg_one (b*R), ← Real.rpow_mul (by positivity)] at hh
  norm_num at hh
  simpa only [neg_div] using hh

theorem energy_cost_scaled {b R κ m I G A Z : ℝ} {p q : ℕ}
    (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R) (hm : 0 < m)
    (hi : 0 ≤ I) (hg : 0 ≤ G) (ha : 0 ≤ A) (hz : 0 ≤ Z)
    (hi' : I ≤ A*m^p) (hg' : G ≤ Z*m^q) :
    (I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4) ≤
      (A^3 * Z / κ)^((1:ℝ)/4) * m^(((3:ℝ)*p+q)/4) * (√b)⁻¹ := by
  have h1 : I^3 * G ≤ (A * m^p)^3 * (Z * m^q) := by
    have hi3 : I^3 ≤ (A * m^p)^3 := pow_le_pow_left₀ hi hi' 3
    exact mul_le_mul hi3 hg' hg (by positivity)
  have h1' : (I^3 * G)^((1:ℝ)/4) ≤ ((A * m^p)^3 * (Z * m^q))^((1:ℝ)/4) :=
    rpow_le_rpow (by positivity) h1 (by norm_num)
  have h2 : b * (κ * b) ≤ b * R := mul_le_mul_of_nonneg_left hr hb.le
  have hbR : 0 ≤ b * R := le_trans (by positivity) h2
  have h2' : (b * R)^(-(1:ℝ)/4) ≤ (b * (κ * b))^(-(1:ℝ)/4) :=
    rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
  have hmul : (I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4) ≤
      ((A * m^p)^3 * (Z * m^q))^((1:ℝ)/4) * (b * (κ * b))^(-(1:ℝ)/4) :=
    mul_le_mul h1' h2' (rpow_nonneg hbR _) (by positivity)
  refine hmul.trans_eq ?_
  have hAZ : (A * m^p)^3 * (Z * m^q) = (A^3 * Z) * m^(p * 3 + q) := by
    rw [pow_add, pow_mul]
    ring
  have hnum : ((A * m^p)^3 * (Z * m^q))^((1:ℝ)/4) =
      (A^3 * Z)^((1:ℝ)/4) * m^(((3:ℝ)*p+q)/4) := by
    rw [hAZ, mul_rpow (by positivity) (by positivity), ← rpow_natCast m, ← rpow_mul hm.le]
    congr 2
    push_cast
    ring
  have hden : (b * (κ * b))^(-(1:ℝ)/4) = (κ^((1:ℝ)/4))⁻¹ * (√b)⁻¹ := by
    have hb2 : b * (κ * b) = κ * b ^ (2 : ℕ) := by ring
    have hexp : -(1:ℝ)/4 = -((1:ℝ)/4) := by ring
    rw [hb2, hexp, rpow_neg (by positivity), mul_rpow hk.le (by positivity),
      ← rpow_natCast b, ← rpow_mul hb.le, mul_inv, sqrt_eq_rpow]
    norm_num
  rw [hnum, hden, div_rpow (by positivity) hk.le, div_eq_mul_inv]
  ring

def pairPrice (b R I G : ℝ) := 22/7 * ((I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4))

def pairProfile (b R I G d : ℝ) := min (I * (d/R)) (G * (b⁻¹ * R^2 / d^3))

theorem sum_pairProfile {D ℓ b R I G : ℝ} (hb : 0 < b) (hr : 0 < R)
    (hD : 0 < D) (hi : 0 ≤ I) (hg : 0 ≤ G) :
    (∑ w : Bands D ℓ, pairProfile b R I G (wavelength D w)) ≤ pairPrice b R I G := by
  rw [Finset.sum_coe_sort (retained D ℓ) (fun i => pairProfile b R I G (wavelength D i)),
    pairPrice,show (22/7:ℝ) = 2/(2-1)+8/(8-1) by norm_num]
  refine sum_two_profiles _ (f := fun i => I * (wavelength D i/R))
    (g := fun i => G * (b⁻¹ * R^2 / (wavelength D i)^3)) ?_ ?_
    (fun i _ => ⟨min_le_left _ _,min_le_right _ _⟩)
    (fun i _ => energy_profile_bound hb hr (wavelength_pos hD i) hi hg)
  · intro J _ hJ
    exact sum_geometric_falling (by norm_num : (1:ℝ) < 2)
      (fun i => by have := wavelength_pos hD i; positivity)
      (fun i => by rw [wavelength_succ]; ring) (by positivity) hJ
  · intro J _ hJ
    exact sum_geometric_rising (by norm_num : (1:ℝ) < 8)
      (fun i => by have := wavelength_pos hD i; positivity)
      (fun i => by have := wavelength_pos hD i; rw [wavelength_succ]; field_simp; ring)
      (by positivity) hJ


end CriticalNS.Scale
