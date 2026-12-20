module

public import Hexagon.Closure
public import Hexagon.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从增量的两个端点估计得到连续性及任意中间指数的强范数估计。 -/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem continuousLp_of_joint {u : Velocity} (h : Continuous (Function.uncurry u))
    {p : ℝ} (hp : 1 ≤ p) : ContinuousLp p u := by
  let v : C(ℝ × Torus, Vec) := ⟨_, h⟩
  let P := ENNReal.ofReal p
  have : Fact (1 ≤ P) := ⟨by simpa [P] using ENNReal.ofReal_le_ofReal hp⟩
  have hm (t : ℝ) : MemLp (u t) P dx :=
    (v.curry t).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hm, fun t => ?_⟩
  have hc : Continuous (fun s => (hm s).toLp (u s)) := by
    exact (ContinuousMap.toLp (E := Vec) P dx ℝ).continuous.comp v.curry.continuous
  simpa only [Lp.edist_toLp_toLp] using tendsto_iff_edist_tendsto_0.mp (hc.tendsto t)

section
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
variable {f : X → F} {p q A D : ℝ}

theorem lp_rpow_eq_integral (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hi _),
    Real.rpow_inv_rpow hi hp.ne']

theorem integral_norm_power (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- p 与无穷端点的插值，允许 p = q。 -/
theorem lp_interpolate (hp : 0 < p) (hpq : p ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ha : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ A)
    (hd : ∀ᵐ x ∂μ, ‖f x‖ ≤ D)
    (hf' : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤ A ^ (p / q) * D ^ (1 - p / q) := by
  have hq := hp.trans_le hpq
  have hp' := sub_nonneg.mpr hpq
  have hi : (∫ x, ‖f x‖ ^ q ∂μ) ≤ (∫ x, ‖f x‖ ^ p ∂μ) * D ^ (q - p) := by
    rw [← integral_mul_const]
    refine integral_mono_ae (integral_norm_power hq hf)
      ((integral_norm_power hp hf').mul_const _) ?_
    filter_upwards [hd] with x hx
    have he : ‖f x‖ ^ q = ‖f x‖ ^ p * ‖f x‖ ^ (q - p) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hp.le hp', add_sub_cancel]
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx hp') (by positivity)
  apply (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity) hq).mp
  rw [lp_rpow_eq_integral hq hf, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hA, ← Real.rpow_mul hD, div_mul_cancel₀ _ hq.ne',
    sub_mul, one_mul, div_mul_cancel₀ _ hq.ne']
  rw [← lp_rpow_eq_integral hp hf'] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg ha hp.le)
    (by positivity))

end

theorem interpolate_powers {C B L p q : ℝ} (a b s : ℝ)
    (hc : 0 < C) (hb : 0 < B) (hl : 0 < L) (hp : 0 < p) (hq : 0 < q) :
    (C * (B ^ a * L ^ (3 / p - s))) ^ (p / q) *
      (C * (B ^ b * L ^ (-s))) ^ (1 - p / q) =
      C * (B ^ (a * (p / q) + b * (1 - p / q)) * L ^ (3 / q - s)) := by
  have he : (3 / p - s) * (p / q) + (-s) * (1 - p / q) = 3 / q - s := by
    field_simp
    ring
  have h₁ : C ^ (p / q) * C ^ (1 - p / q) = C := by
    rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
  rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow hc.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add hb, ← he, Real.rpow_add hl]
  simp only [Real.rpow_mul hb.le, Real.rpow_mul hl.le]
  conv => rhs; lhs; rw [← h₁]
  ring

/-- 物理变量的 Lᵖ 端点与一致上界按同一条插值公式使用。
s 等于一时用于速度，等于二时用于一阶导数。 -/
theorem interpolate_slice {f : Slice} {C B L p q a b s : ℝ}
    (hf : Continuous f) (hc : 0 < C) (hb : 0 < B) (hl : 0 < L)
    (hp : 0 < p) (hpq : p ≤ q)
    (ha : (eLpNorm f (ENNReal.ofReal p) dx).toReal ≤ C * (B ^ a * L ^ (3 / p - s)))
    (hd : ∀ x, ‖f x‖ ≤ C * (B ^ b * L ^ (-s))) :
    (eLpNorm f (ENNReal.ofReal q) dx).toReal ≤
      C * (B ^ (a * (p / q) + b * (1 - p / q)) * L ^ (3 / q - s)) := by
  rw [← interpolate_powers a b s hc hb hl hp (hp.trans_le hpq)]
  have hm (r : ℝ≥0∞) : MemLp f r dx :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  exact lp_interpolate hp hpq (hm _) (by positivity) (by positivity) ha (ae_of_all dx hd) (hm _)


open Scale

theorem velocity_gain {f : Slice} {C B L q : ℝ}
    (hf : Continuous f) (hc : 0 < C) (hb : 0 < B) (hl : 0 < L) (hq : 2 ≤ q)
    (ha : (eLpNorm f 2 dx).toReal ≤ C * Real.sqrt (B * L))
    (hs : ∀ x, ‖f x‖ ≤ C * (B ^ 2 / L)) :
    (eLpNorm f (ENNReal.ofReal q) dx).toReal ≤
      C * (B ^ (2 - 3 / q) * L ^ (3 / q - 1)) := by
  have he : (1 : ℝ) / 2 * (2 / q) + 2 * (1 - 2 / q) = 2 - 3 / q := by ring
  rw [← he]
  refine interpolate_slice hf hc hb hl (by norm_num) hq ?_ ?_
  · rw [ENNReal.ofReal_ofNat, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
      ← Real.mul_rpow hb.le hl.le, ← Real.sqrt_eq_rpow]
    exact ha
  · simpa only [Real.rpow_ofNat, Real.rpow_neg hl.le, Real.rpow_one, div_eq_mul_inv] using hs

/-- 一阶导数只需 L¹ 和一致上界。两端对 B 的幂次可任意指定。 -/
theorem derivative_gain {f : Slice} {C B L p a b : ℝ}
    (hf : Continuous f) (hc : 0 < C) (hb : 0 < B) (hl : 0 < L) (hp : 1 ≤ p)
    (ha : (eLpNorm f 1 dx).toReal ≤ C * (B ^ a * L))
    (hs : ∀ x, ‖f x‖ ≤ C * (B ^ b / L ^ 2)) :
    (eLpNorm f (ENNReal.ofReal p) dx).toReal ≤
      C * (B ^ (a * (1 / p) + b * (1 - 1 / p)) * L ^ (3 / p - 2)) := by
  refine interpolate_slice hf hc hb hl zero_lt_one hp ?_ ?_
  · simpa only [ENNReal.ofReal_one, show (3 : ℝ) / 1 - 2 = 1 by norm_num,
      Real.rpow_one] using ha
  · simpa only [Real.rpow_neg hl.le, Real.rpow_ofNat, div_eq_mul_inv] using hs

theorem gradient_powers {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 3 / 2) :
    0 * (1 / p) + 3 * (1 - 1 / p) ≤ 1 ∧
    1 * (1 / p) + (1 / 2) * (1 - 1 / p) ≤ 1 := by
  have h : 0 < p := by linarith
  constructor <;> field_simp <;> linarith

theorem gradient_split {f g : Slice} {C B L p : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hc : 0 < C) (hb : 1 ≤ B) (hl : 0 < L)
    (hp : 1 ≤ p) (hp' : p ≤ 3 / 2)
    (hfa : (eLpNorm f 1 dx).toReal ≤ C * L)
    (hfs : ∀ x, ‖f x‖ ≤ C * (B ^ 3 / L ^ 2))
    (hga : (eLpNorm g 1 dx).toReal ≤ C * (B * L))
    (hgs : ∀ x, ‖g x‖ ≤ C * (Real.sqrt B / L ^ 2)) :
    (eLpNorm (f + g) (ENNReal.ofReal p) dx).toReal ≤ 2 * C * (B * L ^ (3 / p - 2)) := by
  have hb' : 0 < B := by linarith
  have h₁ := derivative_gain (a := 0) (b := 3) hf hc hb' hl hp
    (by simpa using hfa) (by simpa using hfs)
  have h₂ := derivative_gain (a := 1) (b := 1 / 2) hg hc hb' hl hp
    (by simpa using hga) (by simpa only [Real.sqrt_eq_rpow] using hgs)
  have hmono (a : ℝ) (ha : a ≤ 1) : C * (B ^ a * L ^ (3 / p - 2)) ≤
      C * (B * L ^ (3 / p - 2)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hb ha
    rw [Real.rpow_one] at h
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) hc.le
  obtain ⟨h₃, h₄⟩ := gradient_powers hp hp'
  have h5 := add_le_add (h₁.trans (hmono _ h₃)) (h₂.trans (hmono _ h₄))
  have h6 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have h7 : eLpNorm f (ENNReal.ofReal p) dx ≠ ∞ :=
    (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).eLpNorm_ne_top
  have h8 : eLpNorm g (ENNReal.ofReal p) dx ≠ ∞ :=
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)).eLpNorm_ne_top
  have h9 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h7, h8⟩) (eLpNorm_add_le h6)
  rw [ENNReal.toReal_add h7 h8] at h9
  exact h9.trans (h5.trans (by apply le_of_eq; ring))


variable {w : ℕ → Velocity} {d g C : ℝ} {N : ℕ}

/-- 对速度只输入两个端点。q 可以在完成所有构造后选定。 -/
theorem summable_velocity (hd : 0 < d) (hg : 0 < g) (hc : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (δ d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * (B N n ^ 2 / L d g N n)) :
    ∀ q : ℝ, 2 ≤ q → q < 3 → SummableIn q w := by
  intro q hq hq'
  refine ⟨fun n => continuousLp_of_joint (hw n) (by linarith), _,
    (velocity_summable hd hg N hq hq').mul_left C, ?_⟩
  intro n t
  have hf : Continuous (w n t) := (hw n).comp (continuous_const.prodMk continuous_id)
  exact velocity_gain hf hc (B_pos _ _) (L_pos hd _ _ _) hq
    (by rw [B_mul_L]; exact ha n t) (hs n t)

/-- 极限构造可直接估计合并后的一阶导数，无须分别追踪两个分量。 -/
theorem summable_derivative {a b : ℝ} (hd : 0 < d) (hg : 0 < g) (hc : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 1 dx).toReal ≤ C * (B N n ^ a * L d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * (B N n ^ b / L d g N n ^ 2)) :
    ∀ p : ℝ, 1 ≤ p → p < 3 / 2 → SummableIn p w := by
  intro p hp hp'
  refine ⟨fun n => continuousLp_of_joint (hw n) hp, _,
    (gain_summable hd hg (a * (1 / p) + b * (1 - 1 / p)) (θ_gradient hp hp') N).mul_left C, ?_⟩
  intro n t
  have hf : Continuous (w n t) := (hw n).comp (continuous_const.prodMk continuous_id)
  exact derivative_gain hf hc (B_pos _ _) (L_pos hd _ _ _) hp (ha n t) (hs n t)


end Hexagon
