module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Vortex.RadiusRate
public import CriticalNS.Correction.PlacementScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 长度 4τ 的窗口。利用平方半径正比于 e，比较相对误差时 c 与空间缩放完全消去。
保留本步 δ。活跃阈值取 2η 时损失 2，取 6η 时可降至 2/3。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

variable (pace : Pace)

open Set Filter
open scoped Topology NNReal


open Radial
variable {E : ℝ → ℝ} {K : ℝ≥0} {b a c d g s t : ℝ}

def windowRate (K b a g : ℝ) := K * a * b^(-(4-g))

theorem windowRate_eq (K : ℝ) (hb : 0 < b) (a g : ℝ) :
    windowRate K b a g * η b g = K * a / b^4 := by
  rw [windowRate,η,mul_assoc (K*a),← Real.rpow_add hb,
    show -(4-g) + -g = -(4:ℝ) by ring,Real.rpow_neg hb.le,
    show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]

theorem windowRate_nonneg (K : ℝ≥0) (hb : 0 < b) (ha : 0 < a) (g : ℝ) :
    0 ≤ windowRate K b a g := by unfold windowRate; positivity

theorem energy_window (hK : LipschitzWith K E) (hb : 0 < b) (ha : 0 < a)
    (hst : |s-t| ≤ 4 * τ b) (g : ℝ) :
    |energyTime E b a s - energyTime E b a t| ≤ 4 * windowRate K b a g * η b g := by
  refine (energyTime_lip hK hb ha s t).trans ?_
  rw [mul_assoc,windowRate_eq _ hb,mul_comm 4]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (τ_pos hb)).mpr hst) (by positivity)

theorem energy_window_active (hK : LipschitzWith K E) (hb : 0 < b) (ha : 0 < a)
    (hst : |s-t| ≤ 4 * τ b) (h : windowRate K b a g < 1)
    (ht : 6 * η b g ≤ energyTime E b a t) : 2 * η b g < energyTime E b a s := by
  have hm := (abs_le.mp (energy_window hK hb ha hst g)).1
  linarith [mul_lt_mul_of_pos_right h (η_pos hb g)]

theorem relative_of_square {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (he : |x^2-y^2| ≤ q * y^2) : |x-y| / y ≤ q := by
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos_of_nonneg_of_pos hx hy),mul_comm (x+y)] at he
  apply (div_le_iff₀ hy).mpr
  apply (mul_le_mul_iff_left₀ hy).mp
  rw [mul_assoc,← sq]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (abs_nonneg _)) he

theorem radius_window {w : ℝ} (hw : 0 < w) (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hst : |s-t| ≤ 4 * τ b)
    (ht : w * η b g ≤ energyTime E b a t) :
    let R := shellRadius E c b a
    |R s - R t| / R t ≤ 4 / w * windowRate K b a g := by
  intro R
  have hp : 0 < R t := by
    have h : 0 < R t ^ 2 := by
      rw [shellRadius_sq_energy he ha]
      exact mul_pos (by positivity) ((mul_pos hw (η_pos hb g)).trans_le ht)
    exact lt_of_le_of_ne (shellRadius_nonneg hc.le hb ha E _) fun h0 => by
      rw [show R t = 0 from h0.symm] at h
      norm_num at h
  apply relative_of_square (shellRadius_nonneg hc.le hb ha E _) hp
  rw [shellRadius_sq_energy he ha,shellRadius_sq_energy he ha,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < c^2*b^2/a), mul_left_comm (4/w * _)]
  refine mul_le_mul_of_nonneg_left ((energy_window hK hb ha hst g).trans ?_) (by positivity)
  have hq := windowRate_nonneg K hb ha g
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 4/w * windowRate K b a g))
  field_simp


theorem window_margin : 4 - γ₁ = (3999/1000:ℝ) ∧
    (4 - γ₁) - 39/10 = (99/1000:ℝ) := by norm_num [γ₁]

theorem zeta_small (n : ℕ) : zeta n ≤ 1/160 := by
  rw [zeta,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [show (0:ℝ) ≤ n by positivity]

theorem inv_zeta_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) : (zeta n)⁻¹ ≤ 160 * m N n ^ 2 := by
  rw [zeta_inv,m]
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ 80 * (N + (n:ℝ)) * (2*(N+(n:ℝ))) := by
      gcongr 80 * ?_ * ?_ <;> linarith [show (0:ℝ) ≤ n by positivity]
    _ = _ := by ring

theorem eventually_shell_power {C p ε : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * pace.B N n ^ (-p) < ε * zeta n := by
  filter_upwards [eventually_ge_atTop 1,
    pace.polynomial_rpow_lt hp (show 0 ≤ 160*C by positivity) 2 hε] with N hN h
  intro n
  rw [← div_lt_iff₀ (zeta_pos n), div_eq_mul_inv]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (inv_zeta_le hN n)
    (mul_nonneg hC (Real.rpow_pos_of_pos (pace.B_pos N n) _).le)) ?_
  have hh := h n
  rw [Real.rpow_two] at hh
  convert hh using 1
  ring

theorem eventually_window_rate (K : ℝ≥0) (hd : 0 < d) (hg : 0 ≤ g) (h4 : g < 4) :
    ∀ᶠ N in atTop, ∀ n : ℕ, windowRate K (pace.B N n) (pace.δ d g N n) g < zeta n / 20 := by
  filter_upwards [eventually_shell_power (pace := pace) (show 0 ≤ (K:ℝ)*d by positivity)
    (sub_pos.mpr h4) (by norm_num : (0:ℝ) < 1/20)] with N hN
  intro n
  have h := hN n
  rw [windowRate, show zeta n / 20 = 1/20 * zeta n by ring]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pace.δ_le_start hd hg N n) K.coe_nonneg)
      (Real.rpow_pos_of_pos (pace.B_pos N n) _).le) h


theorem active_window (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) {n : ℕ}
    (h : windowRate K b a g < zeta n/20)
    {I : Set ℝ} (hlen : ∀ s ∈ I, ∀ t ∈ I, |s-t| ≤ 4 * τ b)
    (hact : ∃ t ∈ I, 6 * η b g ≤ energyTime E b a t) :
    (∀ s ∈ I, 2 * η b g < energyTime E b a s) ∧
      ∀ s ∈ I, ∀ t ∈ I,
        |shellRadius E c b a s - shellRadius E c b a t| / shellRadius E c b a t < zeta n/10 := by
  obtain ⟨u,hu,he'⟩ := hact
  have hp (s) (hs : s ∈ I) :=
    energy_window_active hK hb ha (hlen s hs u hu) (by linarith [zeta_small n]) he'
  refine ⟨hp,?_⟩
  intro s hs t ht
  exact (radius_window (by norm_num : (0:ℝ) < 2) he hK hc hb ha
    (hlen s hs t ht) (hp t ht).le).trans_lt (by linarith)


theorem eventually_radius_gain (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hd : 0 < d)
    (hg : 0 ≤ g) {p A : ℝ} (hp : p < 1 - g/2) (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ t,
      2 * η (pace.B N n) g ≤ energyTime E (pace.B N n) (pace.δ d g N n) t →
      A * pace.B N n ^ p < zeta n * shellRadius E c (pace.B N n) (pace.δ d g N n) t := by
  filter_upwards [eventually_shell_power (pace := pace) hA (sub_pos.mpr hp)
    (by positivity : 0 < √(2*c^2/d))] with N hN
  intro n t ht
  have hb := pace.B_pos N n
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (shellRadius_floor he hc hb (pace.δ_pos hd g N n) (pace.δ_le_start hd hg N n) ht) (zeta_pos n).le)
  rw [← mul_assoc,← div_lt_iff₀ (Real.rpow_pos_of_pos hb (1-g/2)),mul_div_assoc,
    ← Real.rpow_sub hb,show p - (1-g/2) = -(1-g/2-p) by ring, mul_comm (zeta n)]
  exact hN n

theorem eventually_radius_min (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ t,
      2 * η (pace.B N n) γ₁ ≤ energyTime E (pace.B N n) (pace.δ d γ₁ N n) t →
      pace.B N n ^ (19/20:ℝ) ≤ shellRadius E c (pace.B N n) (pace.δ d γ₁ N n) t := by
  filter_upwards [eventually_radius_gain (pace := pace) he hc hd γ₁_pos.le
    (by norm_num [γ₁] : (19/20:ℝ) < 1 - γ₁/2) zero_le_one] with N hN
  intro n t ht
  have h := hN n t ht
  rw [one_mul] at h
  exact h.le.trans (mul_le_of_le_one_left (shellRadius_nonneg hc.le (pace.B_pos N n)
    (pace.δ_pos hd γ₁ N n) E t) ((zeta_small n).trans (by norm_num)))


end CriticalNS.Scale
