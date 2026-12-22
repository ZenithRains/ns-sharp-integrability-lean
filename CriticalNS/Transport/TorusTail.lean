module

public import CriticalNS.Transport.RadialMass
public import CriticalNS.Foundation.Chart
public import CriticalNS.Transport.Interaction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 从物理单位环面的点态包络恢复归一化区域的质量及一阶导数积分。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open scoped Real
open Pulse

variable {a r l A F : ℝ} {f : Torus → ℝ} {c : Torus}

/-- 只需半轴连续。保留原球面积分的完整余项，不提前把对数吸收到 m 的幂中。 -/
theorem torus_radial_le {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0))
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (c : Torus) :
    (∫ x, g (flatDist x c) ∂dx) ≤ ∫ x in Metric.closedBall (0 : Vec) 1, g ‖x‖ := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have ht (x : Torus) : flatDist x c = flatDist (x+ -c) 0 := by
    rw [← sub_eq_add_neg, ← flatDist_sub x c c, sub_self]
  simp_rw [ht]
  rw [integral_add_right_eq_self (fun x => g (flatDist x 0)),
    integral_wrap (fun x => g (flatDist x 0)),
    setIntegral_congr_fun (g := fun y => g ‖y‖) cube_measurable
      (fun y hy => congrArg g (wrap_flatDist hy))]
  have h : Continuous (fun x : Vec => g ‖x‖) :=
    hc.comp_continuous continuous_norm (fun x => norm_nonneg x)
  refine setIntegral_mono_set (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (ae_of_all _ (fun x => hg _ (norm_nonneg x))) (ae_of_all _ fun y hy => ?_)
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact cube_norm_le hy)

theorem tail_nonneg (ha : 0 < a) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tail a j s := by
  unfold tail
  positivity

theorem torus_mass (ha : 0 < a) (c : Torus) :
    (∫ x, tail a 3 (flatDist x c) ∂dx) ≤
      4*π * (a^3 * (Real.log ((a+1)/a) - 1/(a+1) - (1/(a+1))^2/2)) :=
  (torus_radial_le (tail_continuous ha 3) (fun _ h => tail_nonneg ha _ h) c).trans_eq
    (ball_mass ha zero_le_one)

theorem torus_gradient (ha : 0 < a) (c : Torus) :
    (∫ x, tail a 4 (flatDist x c) ∂dx) ≤ 4*π * (a^2/3 * (1/(a+1))^3) :=
  (torus_radial_le (tail_continuous ha 4) (fun _ h => tail_nonneg ha _ h) c).trans_eq
    (ball_gradient ha zero_le_one)

theorem tail_moment (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    t * tail a 4 t ≤ tail a 3 t := by
  have hp := add_pos_of_pos_of_nonneg ha ht
  unfold tail
  field_simp
  linarith


/-- 在单位环面描述边长 1/l 的归一化空间。 -/
def boxVolume (l : ℝ) : Measure Torus := ENNReal.ofReal (l^3)⁻¹ • dx

instance boxVolume_finite (l : ℝ) : IsFiniteMeasure (boxVolume l) := by
  constructor
  rw [boxVolume, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem integral_boxVolume (hl : 0 < l) (f : Torus → ℝ) :
    (∫ x, f x ∂boxVolume l) = (l^3)⁻¹ * ∫ x, f x ∂dx := by
  rw [boxVolume, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem tail_scale (hl : 0 < l) (r t : ℝ) (k : ℕ) :
    tail r k (t/l) = l^k / l^3 * tail (l*r) k t := by
  unfold tail
  rw [show r+t/l = (l*r+t)/l by field_simp, div_pow, mul_pow, div_div_eq_mul_div]
  field_simp

theorem scaled_tail_mass_le (hl : 0 < l) (hr : 0 < r)
    (hf : Continuous f) (k : ℕ)
    (h : ∀ t, |f t| ≤ A * (F * r^3 / (r + flatDist t c / l)^k)) :
    mass (boxVolume l) f ≤ (l^3)⁻¹ * (A * F * (l^k/l^3)) *
      ∫ x, tail (l*r) k (flatDist x c) ∂dx := by
  have htc : Continuous (fun x => tail (l*r) k (flatDist x c)) :=
    (tail_continuous (mul_pos hl hr) k).comp_continuous (continuous_flatDist c)
      (fun x => flatDist_nonneg x c)
  have hi : Integrable (fun x => tail (l*r) k (flatDist x c)) dx :=
    htc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  rw [mass, integral_boxVolume hl, mul_assoc (l^3)⁻¹,
    ← integral_const_mul (A * F * (l^k/l^3))]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_abs _ hf) (hi.const_mul (A * F * (l^k/l^3))) fun t => (h t).trans_eq ?_)
    (by positivity)
  rw [mul_assoc (A * F), ← tail_scale hl]
  unfold tail
  ring


theorem scaled_mass (hl : 0 < l) (hr : 0 < r) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hf : Continuous f)
    (h : ∀ t, |f t| ≤ A * (F * r^3 / (r + flatDist t c / l)^3)) :
    mass (boxVolume l) f ≤
      4*π * A * F * r^3 * (Real.log ((l*r+1)/(l*r)) - 1/(l*r+1) - (1/(l*r+1))^2/2) := by
  refine (scaled_tail_mass_le hl hr hf 3 h).trans
    ((mul_le_mul_of_nonneg_left (torus_mass (mul_pos hl hr) c) (by positivity)).trans_eq ?_)
  field_simp

theorem scaled_gradient (hl : 0 < l) (hr : 0 < r) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hf : Continuous f)
    (h : ∀ t, |f t| ≤ A * (F * r^3 / (r + flatDist t c / l)^4)) :
    mass (boxVolume l) f ≤ 4*π/3 * A * F * r^2 * (1/(l*r+1))^3 := by
  refine (scaled_tail_mass_le hl hr hf 4 h).trans
    ((mul_le_mul_of_nonneg_left (torus_gradient (mul_pos hl hr) c) (by positivity)).trans_eq ?_)
  field_simp


end CriticalNS.Chart
