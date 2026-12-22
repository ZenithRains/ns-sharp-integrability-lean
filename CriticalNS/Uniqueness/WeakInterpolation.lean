module

public import CriticalNS.Uniqueness.WeakBalance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 有限体积弱三次界、二次强型界与三次弱型界的插值。C 表示弱拟范数的三次方。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f g : X → F} {q C D r : ℝ}

structure Cubic (μ : Measure X) (f : X → F) (C : ℝ) : Prop where
  finite : FiniteLevels μ f
  bound : ∀ r : ℝ, 0 < r → r^3 * μ.real {x | r < ‖f x‖} ≤ C

theorem torus_cubic {v : Slice} : Cubic dx v C ↔ WeakThreeBound v C :=
  ⟨fun h => h.bound,fun h => ⟨fun _ _ => measure_ne_top _ _,h⟩⟩

theorem cube_nonneg (hf : Cubic μ f C) : 0 ≤ C :=
  le_trans (mul_nonneg (by positivity) measureReal_nonneg) (hf.bound 1 zero_lt_one)

theorem cubic_bound (hf : Cubic μ f C) (r : ℝ) (hr : 0 < r) :
    r^(3:ℝ) * μ.real {x | r < ‖f x‖} ≤ C := by
  simpa only [Real.rpow_ofNat] using hf.bound r hr

theorem finite_volume_power [IsProbabilityMeasure μ] (hm : AEStronglyMeasurable f μ)
    (hf : Cubic μ f C) (hq : 0 < q) (hs : q < 3) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤ 3/(3-q) * C^(q/3) := by
  obtain ⟨h1,h2⟩ := weak_power hf.finite hm hq hq hs zero_le_one (cube_nonneg hf)
    (fun _ _ => by rw [Real.rpow_zero,one_mul]; exact measureReal_le_one)
    (cubic_bound hf)
  rw [sub_zero,sub_zero,Real.one_rpow,mul_one,div_self hq.ne'] at h2
  have h : 1+q/(3-q) = 3/(3-q) := by
    have := (sub_pos.mpr hs).ne'
    field_simp
    ring
  rw [h] at h2
  exact ⟨h1,h2⟩

theorem weak_memLp {v : Slice} (hf : WeakThree v) (hq : 0 < q) (hs : q < 3) :
    MemLp v (ENNReal.ofReal q) dx := by
  obtain ⟨hm,_,hc⟩ := hf
  exact (finite_volume_power hm (torus_cubic.mpr hc) hq hs).1

theorem interpolation_power (hm : MemLp f 2 μ) (hf : Cubic μ f C)
    (hp : 2 < q) (hs : q < 3) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        (q/(q-2)+q/(3-q)) * (eLpNorm f 2 μ).toReal ^ (6-2*q) * C^(q-2) := by
  obtain ⟨h1,h2⟩ := weak_power hf.finite hm.aestronglyMeasurable (zero_lt_two.trans hp) hp hs
    (sq_nonneg _) (cube_nonneg hf) (quadratic_bound hm) (cubic_bound hf)
  norm_num only [show (3:ℝ)-2 = 1 by norm_num,div_one] at h2
  rw [← Real.rpow_two,← Real.rpow_mul ENNReal.toReal_nonneg,
    show 2*(3-q)=6-2*q by ring] at h2
  exact ⟨h1,h2⟩

/-- 分布常数 C 的指数 (q-2)/q 与弱三次拟范数的指数 1-λ 对应。 -/
theorem interpolation (hm : MemLp f 2 μ) (hf : Cubic μ f C)
    (hp : 2 < q) (hs : q < 3) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤
      (q/(q-2)+q/(3-q))^(1/q) * (eLpNorm f 2 μ).toReal^(6/q-2) * C^((q-2)/q) := by
  have hq := zero_lt_two.trans hp
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr hs
  have hC := cube_nonneg hf
  have hh := Real.rpow_le_rpow (by positivity) (interpolation_power hm hf hp hs).2
    (inv_nonneg.mpr hq.le)
  rw [Real.rpow_rpow_inv (by positivity) hq.ne',
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg,← Real.rpow_mul hC,
    show (6-2*q)*q⁻¹=6/q-2 by field_simp,
    show (q-2)*q⁻¹=(q-2)/q by ring,← one_div q] at hh
  exact hh

theorem cubic_interpolation (hm : MemLp f 2 μ) {K : ℝ} (hK : 0 ≤ K)
    (hf : Cubic μ f (K^3)) (hp : 2 < q) (hs : q < 3) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤
      (q/(q-2)+q/(3-q))^(1/q) * (eLpNorm f 2 μ).toReal^(6/q-2) * K^(1-(6/q-2)) := by
  have hq := zero_lt_two.trans hp
  have h := interpolation hm hf hp hs
  rw [← Real.rpow_ofNat,← Real.rpow_mul hK,
    show 3*((q-2)/q)=1-(6/q-2) by field_simp; ring] at h
  exact h

end CriticalNS.Distribution
