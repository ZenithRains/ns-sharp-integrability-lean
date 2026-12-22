module

public import CriticalNS.Uniqueness.LayerPower
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 弱型估计按两个上界的交点截断。保留任意两端指数以及范数为零的情形。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} {p q s A B : ℝ}

theorem balance_low (hp : p < s) (hA : 0 < A) (hB : 0 < B) :
    A * ((B/A)^((s-p)⁻¹))^(q-p) = A^((s-q)/(s-p))*B^((q-p)/(s-p)) := by
  have h := (sub_pos.mpr hp).ne'
  rw [← Real.rpow_mul (by positivity),show (s-p)⁻¹ * (q-p) = (q-p)/(s-p) by ring,
    Real.div_rpow hB.le hA.le,
    show (s-q)/(s-p) = 1-(q-p)/(s-p) by field_simp; ring,
    Real.rpow_sub hA,Real.rpow_one]
  ring

theorem balance_high (hp : p < s) (hA : 0 < A) (hB : 0 < B) :
    B * ((B/A)^((s-p)⁻¹))^(q-s) = A^((s-q)/(s-p))*B^((q-p)/(s-p)) := by
  have h := (sub_pos.mpr hp).ne'
  rw [← Real.rpow_mul (by positivity),show (s-p)⁻¹ * (q-s) = -((s-q)/(s-p)) by ring,
    Real.rpow_neg (by positivity),Real.div_rpow hB.le hA.le,
    show (q-p)/(s-p) = 1-(s-q)/(s-p) by field_simp; ring,
    Real.rpow_sub hB,Real.rpow_one, inv_div]
  ring

theorem balanced_power (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ) (hq : 0 < q)
    (hp : p < q) (hs : q < s) (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r^s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        (q/(q-p)+q/(s-q))*A^((s-q)/(s-p))*B^((q-p)/(s-p)) := by
  let R := (B/A)^((s-p)⁻¹)
  obtain ⟨hm,hh⟩ := split_power hμ hf hq hp hs (R := R) (by unfold R; positivity) hA.le hB.le ha hb
  refine ⟨hm,hh.trans_eq ?_⟩
  calc
    _ = q/(q-p)*(A*R^(q-p)) + q/(s-q)*(B*R^(q-s)) := by ring
    _ = _ := by
      unfold R
      rw [balance_low (hp.trans hs) hA hB, balance_high (hp.trans hs) hA hB]
      ring

theorem weak_power (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ) (hq : 0 < q)
    (hp : p < q) (hs : q < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r^s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        (q/(q-p)+q/(s-q))*A^((s-q)/(s-p))*B^((q-p)/(s-p)) := by
  refine ⟨(split_power hμ hf hq hp hs zero_lt_one hA hB ha hb).1,?_⟩
  have h₁ := (div_pos (sub_pos.mpr hs) (sub_pos.mpr (hp.trans hs))).le
  have h₂ := (div_pos (sub_pos.mpr hp) (sub_pos.mpr (hp.trans hs))).le
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (((ht.const_add A).rpow_const (Or.inr h₁)).const_mul
    (q/(q-p)+q/(s-q))).mul ((ht.const_add B).rpow_const (Or.inr h₂))
  simp only [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht₀ : 0 < t := ht'
  exact (balanced_power hμ hf hq hp hs (add_pos_of_nonneg_of_pos hA ht₀)
    (add_pos_of_nonneg_of_pos hB ht₀)
    (fun r hr => (ha r hr).trans (le_add_of_nonneg_right ht₀.le))
    (fun r hr => (hb r hr).trans (le_add_of_nonneg_right ht₀.le))).2

end CriticalNS.Distribution
