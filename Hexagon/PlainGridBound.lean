module

public import Hexagon.PlainGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 来源层的旧核系数。保留有限和因子 1−B₀/Bₙ，以及单个旧核的实际对数。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {N n : ℕ} {d c C F H R : ℝ} {κ : Type} {I : Finset κ}
    {level : κ → Fin n} {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec}
    {Y : κ → Torus} {u y : Slice} {ι : Type} {J : Finset ℤ}
    {z : ↥J → OptionSpace ι} {t : ℝ} {X : GridIndex J → ℝ → Vec}

theorem oldLog_scale (hd : 0 < d) (hc : 0 < c) (hm : 1 ≤ m N n) :
    oldLog (L d γ₁ N n) (B N n) c ≤ logBase d c * m N n ^ 4 := by
  have hb := B_pos N n
  have hl := L_pos hd γ₁ N n
  have h1 := one_le_pow₀ hm (n := 4)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have hp : P (m N n) - P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have hlog := log_domain hd γ₁ N n
  rw [one_div,Real.log_inv] at hlog
  have hd' := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.log d))
  have hc' := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.log c))
  rw [oldLog,Real.log_div hb.ne' (mul_pos hl hc).ne',
    Real.log_mul hl.ne' hc.ne',show Real.log (B N n) = m N n ^ 3 from Real.log_exp _]
  unfold logBase
  rw [add_max]
  apply max_le
  · exact (add_zero _).trans_le (h1.trans
      (le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg (Real.log d),abs_nonneg (Real.log c),γ₁_pos])))
  · linarith [neg_le_abs (Real.log d),neg_le_abs (Real.log c),
      mul_le_mul_of_nonneg_left hp γ₁_pos.le]

theorem oldLog_at (hd : 0 < d) (hc : 0 < c) (hN : 2 ≤ N) (i : Fin n) :
    oldLog (L d γ₁ N i) (B N i) c ≤ logBase d c * m N n ^ 4 :=
  (oldLog_scale hd hc (adv_m_ge_one hN i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (m_nonneg N i)
      (add_le_add_right (Nat.cast_le.mpr i.isLt.le) _) 4) (logBase_pos d c).le)

theorem oldLog_rescale {l l₀ b r : ℝ} (hl : 0 < l) (hl₀ : 0 < l₀)
    (hc : 0 < c) (hr : 0 < r) (h : c ≤ b*r) (hs : l₀*r ≤ 1/100) :
    profileLog (l*(l₀/l*r)) ≤ oldLog l₀ b c := by
  rw [old_radius_unit hl]
  have h' := mul_pos hl₀ hr
  refine (profileLog_le h' (by linarith)).trans
    (add_le_add le_rfl ((Real.log_le_log (one_div_pos.mpr h') ?_).trans (le_max_right _ _)))
  rw [div_le_div_iff₀ h' (mul_pos hl₀ hc),one_mul,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left h hl₀.le

theorem weight_precise {k : ℕ} (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ k)
    (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ j ∈ I, a * (B N (level j) / B N n)) ≤
      k * a * (1 - B N 0 / B N n) := by
  rw [← Finset.sum_fiberwise' I level (fun i => a * (B N i / B N n))]
  refine le_trans (b := (k:ℝ) * ∑ i ∈ Finset.range n, a * (B N i / B N n)) ?_ ?_
  · rw [← Fin.sum_univ_eq_sum_range (fun i => a * (B N i / B N n)), Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI i)
      (mul_nonneg ha (div_pos (B_pos N i) (B_pos N n)).le)
  rw [← Finset.mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (earlier_ratio_precise N n) (by positivity)

theorem weight {k : ℕ} (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ k)
    (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ j ∈ I, a * (B N (level j) / B N n)) ≤ (k:ℝ) * a :=
  (weight_precise hI N ha).trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (div_pos (B_pos N 0) (B_pos N n)).le))

theorem weight_96 (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 96) (N : ℕ)
    (c C : ℝ) :
    (∑ j ∈ I, ampFactor c C * (B N (level j) / B N n)) ≤ 96 * ampFactor c C := by
  simpa using weight hI N (ampFactor_nonneg c C)

theorem OldSmallAt.mass (h : OldSmallAt d c C N n I level r A K ξ) (hd : 0 < d)
    (hc : 0 < c) (hN : 2 ≤ N) (Y : κ → Torus) :
    let l := L d γ₁ N n
    let b := B N n
    let Z := 96 * ampFactor c C
    let J := logBase d c * m N n ^ 4
    let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
    (∫ x, ‖v x‖ ∂boxVolume l) ≤ 4*π * velocityCost * (Z*J) * b^(-(2/5:ℝ)) ∧
    (∫ x, ‖spatialGradient l⁻¹ v x‖ ∂boxVolume l) ≤ profileSlopeCost * Z * b^((1/20:ℝ)) :=
  small_sum_uniform (L_pos hd γ₁ N n) (B_pos N n) (fun j hj => (h.radius j hj).1)
    (fun j hj => (h.radius j hj).2.1) h.kernel h.direction (fun j hj => (h.radius j hj).2.2)
    h.amplitude (weight_96 h.count N c C)
    (mul_nonneg (logBase_pos d c).le (pow_nonneg (m_nonneg _ _) _))
    (fun j hj => (h.log j hj).trans (oldLog_at hd hc hN (level j))) Y

def oldCoreCost (c C : ℝ) := 2^3 * valueTailCost greenCost * (96 * ampFactor c C)

theorem oldCoreCost_pos (hc : 0 < c) (hC : 0 < C) : 0 < oldCoreCost c C := by
  have hv := value_cost_pos
  have ho := ampFactor_pos hc hC
  unfold oldCoreCost
  positivity

theorem OldSmallAt.on_core {x t : Torus} (h : OldSmallAt d c C N n I level r A K ξ)
    (hd : 0 < d) (hsep : ∀ j ∈ I, L d γ₁ N n * separation (B N n) ≤ flatDist x (Y j))
    (ht : flatDist t x ≤ L d γ₁ N n * separation (B N n)/2) :
    ‖(∑ j ∈ I, A j • profile (L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) t‖ ≤
      oldCoreCost c C * B N n^(-(1/10:ℝ)) := by
  have hv := value_cost_pos
  exact (old_family_on_core (L_pos hd γ₁ N n) (B_pos N n) h.radius h.kernel
    h.direction h.amplitude hsep ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weight_96 h.count N c C) (by positivity))
      (Real.rpow_pos_of_pos (B_pos N n) _).le)

theorem OldSmallAt.open_core (h : OldSmallAt d c C N n I level r A K ξ) (hd : 0 < d)
    (hsep : ∀ p ∈ openOrbits (B N n) z t, ∀ j ∈ I,
      L d γ₁ N n * separation (B N n) ≤ flatDist (scaledWrap (L d γ₁ N n) (X p t)) (Y j))
    (hu : ∀ x, ‖u x‖ ≤ F * B N n^((19/20:ℝ))) (hy : ∀ x, ‖y x‖ ≤ R) :
    let l := L d γ₁ N n
    let b := B N n
    let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
    ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤ l * separation b/2 →
      ‖(u+v+y) x‖ ≤ F * b^((19/20:ℝ)) + oldCoreCost c C * b^(-(1/10:ℝ)) + R := by
  intro l b v i hi x hx
  have hs := hsep i hi
  simp only [Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hu x) (h.on_core hd hs hx))) (hy x))

end Hexagon.Positive.Plain
