module

public import CriticalNS.Vortex.PathAverage
public import CriticalNS.Transport.DampedEnvelope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 直接用带权 Bernstein 不等式控制短平移。距离损失精确到一次，保留局部慢变因子。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {h Q C r : ℝ} {A f : Torus → ℝ} {p : ℕ} {S : Finset Freq}

def freqBall (h Q : ℝ) : Finset Freq :=
  (frequencyCube ⌊Q / (2 * π * h)⌋₊).filter fun k => ‖scaledFrequency h k‖ ≤ Q

theorem mem_freqBall (hh : 0 < h) {k : Freq} :
    k ∈ freqBall h Q ↔ ‖scaledFrequency h k‖ ≤ Q := by
  rw [freqBall, Finset.mem_filter]
  exact ⟨And.right, fun hk => ⟨cube_of_radius hh hk, hk⟩⟩

theorem mem_freq_band (hh : 0 < h) :
    f ∈ band (freqBall h Q) ↔ SmoothScalar f ∧ ∀ k, Q < ‖scaledFrequency h k‖ → coeff f k = 0 := by
  simp only [mem_band, mem_freqBall hh, not_le]

def Slow (A : Torus → ℝ) (h : ℝ) (p : ℕ) : Prop :=
  ∀ x y, A y ≤ (1 + flatDist x y / h)^p * A x

theorem axis_op_bound {T : Vec →L[ℝ] ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, |T (Hill.axis i)| ≤ C) : ‖T‖ ≤ 3*C := by
  refine T.opNorm_le_bound (by positivity) fun x => ?_
  conv_lhs => rw [← axes_sum x, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Axis => ‖x‖ * C) (fun i _ => ?_)).trans_eq ?_)
  · rw [map_smul, norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le x i) (by simpa only [Real.norm_eq_abs] using hb i)
      (norm_nonneg _) (norm_nonneg _)
  · simp [Axis]
    ring

theorem weighted_gradient (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    (hf : f ∈ band (freqBall h Q)) (hC : 0 ≤ C) (hb : Dominated A C f) (z : Vec) :
    ‖fderiv ℝ (f ∘ wrap) z‖ ≤ 3 * ((Q * momentMax p 1) * (C * A (wrap z)) / h) := by
  obtain ⟨hsm,hsp⟩ := (mem_freq_band hh).mp hf
  have h0 := momentMax_nonneg p 1
  have hQ0 := zero_le_one.trans hQ
  have hx := hA (wrap z)
  refine axis_op_bound (by positivity) fun i => ?_
  rw [← partialX_lift (g := f) (v := f ∘ wrap) (fun _ => rfl)
    ((smooth_wrap hsm).differentiable (by simp)), le_div_iff₀ hh, mul_comm]
  have hw (y : Torus) : |f y| ≤ (1 + flatDist (wrap z) y / h)^p * (C * A (wrap z)) :=
    (hb _).trans ((mul_le_mul_of_nonneg_left (hs _ _) hC).trans_eq (mul_left_comm _ _ _))
  simpa [bernsteinCosts, mul_assoc] using
    uniform_bernstein hh hQ hC hx hsm hsp (wrap z) hw [i] (by simp)

/-- 平移 z 的真实长度因子为 ‖z‖/h，r 限制整段上权的变化。 -/
theorem short_shift (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    (hf : f ∈ band (freqBall h Q)) (hC : 0 ≤ C) (hb : Dominated A C f)
    (x y : Torus) (hy : flatDist y 0 ≤ r*h) :
    |f (x-y) - f x| ≤ (3 * (Q * momentMax p 1) * (1+r)^p *
      (flatDist y 0 / h)) * C * A x := by
  let a := rep x
  let b := a - rep y
  let M := 3 * (Q * momentMax p 1) * (1+r)^p * C * A x / h
  have hsm := (smooth_wrap hf.1).differentiable (by simp)
  have ha : wrap a = x := wrap_rep x
  have hdist : dist b a = flatDist y 0 := by
    rw [dist_eq_norm, show b - a = -rep y by unfold b; abel, norm_neg, rep_norm]
  have hx : a ∈ Metric.closedBall a (r*h) :=
    Metric.mem_closedBall_self ((flatDist_nonneg _ _).trans hy)
  have hb' : b ∈ Metric.closedBall a (r*h) := Metric.mem_closedBall.mpr (hdist.trans_le hy)
  have hgrad (z : Vec) (hz : z ∈ Metric.closedBall a (r*h)) : ‖fderiv ℝ (f ∘ wrap) z‖ ≤ M := by
    have hdz : flatDist x (wrap z) / h ≤ r := by
      rw [div_le_iff₀ hh, ← ha]
      exact (flatDist_wrap_le a z).trans (by rw [dist_comm]; exact Metric.mem_closedBall.mp hz)
    have hval : A (wrap z) ≤ (1+r)^p * A x :=
      (hs _ _).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) hh.le))
          (add_le_add_right hdz _) _) (hA x))
    refine (weighted_gradient hh hQ hA hs hf hC hb z).trans ?_
    have hq := zero_le_one.trans hQ
    have ht := momentMax_nonneg p 1
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hval hC) (mul_nonneg hq ht)) hh.le)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by unfold M; ring)
  have he := (convex_closedBall a (r*h)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hsm z) hgrad hx hb'
  have hbwrap : wrap b = x-y := by rw [show b = a - rep y from rfl, wrap_sub, ha, wrap_rep]
  rw [Function.comp_apply, Function.comp_apply, hbwrap, ha, Real.norm_eq_abs,
    ← dist_eq_norm, hdist] at he
  exact he.trans_eq (by unfold M; ring)


def shiftCost (Q : ℝ) (p : ℕ) (r : ℝ) := 3 * (Q * momentMax p 1) * (1+r)^p * r

theorem path_close (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    {μ : Measure Torus} [IsProbabilityMeasure μ] (hr : 0 ≤ r)
    (hμ : ∀ᵐ y ∂μ, flatDist y 0 ≤ r*h) :
    CloseToId (pathMap (freqBall h Q) μ) A (shiftCost Q p r) := by
  intro f C hC hb x
  change |(∫ y, f.val (x-y) ∂μ) - f.val x| ≤ _
  have he : (∫ y, f.val (x-y) - f.val x ∂μ) = (∫ y, f.val (x-y) ∂μ) - f.val x := by
    rw [integral_sub (shifted_integrable μ f.property.1.continuous x) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [← he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := shiftCost Q p r * C * A x) ?_).trans ?_
  · filter_upwards [hμ] with y hy
    rw [Real.norm_eq_abs]
    have hq := zero_le_one.trans hQ
    have hm := momentMax_nonneg p 1
    unfold shiftCost
    exact (short_shift hh hQ hA hs f.property hC hb x y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mpr hy) (by positivity)) hC) (hA x))
  · rw [probReal_univ, mul_one]


def allowedShift (Q : ℝ) (p : ℕ) := (1/6:ℝ) / (1 + 3 * (Q * momentMax p 1) * 2^p)

theorem allowedShift_pos (hQ : 1 ≤ Q) (p : ℕ) : 0 < allowedShift Q p := by
  have hM := momentMax_nonneg p 1
  have hq := zero_lt_one.trans_le hQ
  unfold allowedShift
  positivity

theorem shiftCost_small (hQ : 1 ≤ Q) (p : ℕ) :
    shiftCost Q p (allowedShift Q p) < 1/6 := by
  have hM := momentMax_nonneg p 1
  have hq := zero_lt_one.trans_le hQ
  have hr := allowedShift_pos hQ p
  have hden : 0 ≤ 3 * (Q * momentMax p 1) * 2^p := by positivity
  have hr1 : allowedShift Q p ≤ 1 :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 1/6) (le_add_of_nonneg_right hden)).trans (by norm_num)
  have ht : (1+allowedShift Q p)^p ≤ 2^p :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have he : (1 + 3 * (Q * momentMax p 1) * 2^p) * allowedShift Q p = 1/6 :=
    mul_div_cancel₀ _ (by positivity)
  exact (mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 * (Q * momentMax p 1))).trans_lt
      (lt_add_of_pos_left _ zero_lt_one)) hr).trans_eq he

theorem short_path_close (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    {μ : Measure Torus} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, flatDist y 0 ≤ allowedShift Q p * h) :
    CloseToId (pathMap (freqBall h Q) μ) A (1/6) :=
  (path_close hh hQ hA hs (allowedShift_pos hQ p).le hμ).mono hA (shiftCost_small hQ p).le


end CriticalNS.Scheme
