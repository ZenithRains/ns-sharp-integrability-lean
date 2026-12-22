module

public import CriticalNS.Scales.Interpolation

public import CriticalNS.Foundation.CoreGeometry
public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Transport.EnergyStep
public import CriticalNS.Transport.HillAverage
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 正能量时刻的单个脉冲核。分离仅用于控制其余新脉冲。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Scale

def separation (b : ℝ) := b ^ (-(1/10:ℝ))

variable {b a l r d C A : ℝ}

theorem separation_pos (hb : 0 < b) : 0 < separation b := Real.rpow_pos_of_pos hb _

theorem radius_small (hb : 1 ≤ b) : b⁻¹ ≤ separation b := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)

theorem far_exponent (hb : 0 < b) : τ b / separation b ^ 3 = b ^ (-(6/5:ℝ)) := by
  rw [τ_rpow hb, separation, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb]
  norm_num

theorem far_small (hb : 1 ≤ b) : τ b / separation b ^ 3 ≤ 1 := by
  rw [far_exponent (by linarith : 0 < b)]
  exact η_le_one hb (by norm_num : (0:ℝ) ≤ 6/5)

theorem far_of_separated (hl : 0 < l) {x y z : Torus}
    (hsep : l*d ≤ flatDist y z) (hx : flatDist x y ≤ l*d/2) :
    d/2 ≤ flatDist x z / l := by
  have h := flatDist_triangle y x z
  rw [flatDist_comm y x] at h
  rw [le_div_iff₀ hl]
  linarith

theorem tail_scaled {s : ℝ} {W : Vec} (hr : 0 < r)
    (ht : ‖W‖ ≤ C / (1 + s / r) ^ 3) : ‖W‖ ≤ C * r^3 / (r + s)^3 := by
  refine ht.trans (le_of_eq ?_)
  rw [show 1 + s/r = (r+s)/r by field_simp, div_pow, div_div_eq_mul_div]

theorem single_far {s : ℝ} {W : Vec} (hr : 0 < r) (hd : 0 < d) (hc : 0 ≤ C)
    (ha : 0 ≤ A) (hA : A*r^3 ≤ C * τ b) (hs : d/2 ≤ s)
    (ht : ‖W‖ ≤ C * r^3 / (r + s)^3) :
    ‖A • W‖ ≤ 8*C^2 * (τ b / d^3) := by
  rw [norm_smul, Real.norm_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left ht ha).trans ?_
  have hds : (d/2)^3 ≤ (r+s)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ = C * (A*r^3) / (r+s)^3 := by ring
    _ ≤ C * (A*r^3) / (d/2)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hds
    _ ≤ C * (C*τ b) / (d/2)^3 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA hc) (by positivity)
    _ = _ := by ring

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {i : ι}
    {amps rad : ι → ℝ} {center : ι → Torus} {W : ι → Slice} {x : Torus}

theorem sum_other (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 ≤ C)
    (hcount : I.card ≤ 96) (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ 0 < rad j ∧
      amps j * rad j ^ 3 ≤ C * τ b)
    (hsep : ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (center i) (center j))
    (ht : ∀ j ∈ I, ‖W j x‖ ≤ C * rad j ^ 3 / (rad j + flatDist x (center j)/l)^3)
    (hx : flatDist x (center i) ≤ l / b / 4) :
    ‖∑ j ∈ I.erase i, amps j • W j x‖ ≤ 768 * C^2 * (τ b / separation b ^ 3) := by
  have hb' : 0 < b := by linarith
  have hd := separation_pos hb'
  have hx' : flatDist x (center i) ≤ l * separation b / 2 := by
    rw [div_eq_mul_inv l b] at hx
    linarith [mul_le_mul_of_nonneg_left (radius_small hb) hl.le, flatDist_nonneg x (center i)]
  have hj (j : ι) (hj : j ∈ I.erase i) :
      ‖amps j • W j x‖ ≤ 8 * C^2 * (τ b / separation b ^ 3) := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
    obtain ⟨ha,hr,hA⟩ := hamp j hm
    exact single_far hr hd hc ha hA (far_of_separated hl (hsep _ hm hne) hx') (ht j hm)
  have hn : ((I.erase i).card : ℝ) ≤ 96 := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset i I)).trans hcount
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hj).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hτ := τ_pos hb'
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans (le_of_eq (by ring))

/-- 当别的脉冲与修正速度之和小于本项振幅一半时，保留一个完整振幅。 -/
theorem dominant {u : ι → Vec} {z : Vec} (hi : i ∈ I)
    (hh : 3/2 * A ≤ ‖u i‖) (ht : ‖∑ j ∈ I.erase i, u j‖ + ‖z‖ ≤ A/2) :
    A ≤ ‖(∑ j ∈ I, u j) + z‖ := by
  rw [← Finset.add_sum_erase I u hi, add_assoc]
  have h := norm_sub_le (u i + ((∑ j ∈ I.erase i, u j) + z)) ((∑ j ∈ I.erase i, u j) + z)
  rw [add_sub_cancel_right] at h
  linarith [norm_add_le (∑ j ∈ I.erase i, u j) z]

def loss (C : ℝ) := 768 * C^2 + C

theorem inverse_τ_ge (hb : 1 ≤ b) : b ≤ (τ b)⁻¹ := by
  rw [τ, inv_inv]
  exact le_mul_of_one_le_right (by linarith) (Real.one_le_sqrt.mpr hb)

theorem absorb_others (hb : 1 ≤ b) (ha : 0 < a) (hsize : 2*loss C/a ≤ b)
    (hA : a * (τ b)⁻¹ ≤ A) :
    768 * C^2 * (τ b / separation b ^ 3) + C ≤ A/2 := by
  have h := (div_le_iff₀ ha).mp (hsize.trans (inverse_τ_ge hb))
  unfold loss at h
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 768*C^2) (far_small hb)]

def packet (b l : ℝ) (I : Finset ι) (amps : ι → ℝ) (W : ι → Slice) (z : Slice) : Slice :=
  fun x => U b l • ((∑ j ∈ I, amps j • W j x) + z x)

theorem packet_lower (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 ≤ C)
    (ha : 0 < a) (hsize : 2*loss C/a ≤ b)
    (hcount : I.card ≤ 96) (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ 0 < rad j ∧
      amps j * rad j ^ 3 ≤ C * τ b)
    (hi : i ∈ I) (hA : a * (τ b)⁻¹ ≤ amps i)
    (hsep : ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (center i) (center j))
    (ht : ∀ j ∈ I, ‖W j x‖ ≤ C * rad j ^ 3 / (rad j + flatDist x (center j)/l)^3)
    (hx : flatDist x (center i) ≤ l / b / 4)
    (hcore : 3/2 ≤ ‖W i x‖) {z : Slice} (hz : ‖z x‖ ≤ C) :
    a * (b^2/l) ≤ ‖packet b l I amps W z x‖ := by
  have hb' : 0 < b := by linarith
  have hh : 3/2 * amps i ≤ ‖amps i • W i x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hamp i hi).1, mul_comm (3/2:ℝ)]
    exact mul_le_mul_of_nonneg_left hcore (hamp i hi).1
  have hj := sum_other hb hl hc hcount hamp hsep ht hx
  have h := dominant (u := fun j => amps j • W j x) hi hh
    ((add_le_add hj hz).trans (absorb_others hb ha hsize hA))
  rw [packet, norm_smul, Real.norm_of_nonneg (U_pos hb' hl).le, ← U_peak hb',
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hA.trans h) (U_pos hb' hl).le

omit [DecidableEq ι] in
theorem packet_upper (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 ≤ C)
    (hcount : I.card ≤ 96) (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ amps j ≤ C * (τ b)⁻¹)
    (ht : ∀ j ∈ I, ‖W j x‖ ≤ C) {z : Slice} (hz : ‖z x‖ ≤ C) :
    ‖packet b l I amps W z x‖ ≤ (96*C^2+C) * (b^2/l) := by
  have hb' : 0 < b := by linarith
  have hn : (I.card : ℝ) ≤ 96 := by exact_mod_cast hcount
  have ht' := hb.trans (inverse_τ_ge hb)
  have hp : 0 < (τ b)⁻¹ := by linarith
  have H (j : ι) (hj : j ∈ I) : ‖amps j • W j x‖ ≤ C * (τ b)⁻¹ * C := by
    rw [norm_smul, Real.norm_of_nonneg (hamp j hj).1]
    exact mul_le_mul (hamp j hj).2 (ht j hj) (norm_nonneg _) (by positivity)
  have hs := (norm_sum_le _ _).trans (Finset.sum_le_sum H)
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  rw [packet, norm_smul, Real.norm_of_nonneg (U_pos hb' hl).le, ← U_peak hb', mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    ((add_le_add hs hz).trans ?_)) (U_pos hb' hl).le
  linarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ C * (τ b)⁻¹ * C),
    le_mul_of_one_le_right hc ht']


end CriticalNS.Pulse
