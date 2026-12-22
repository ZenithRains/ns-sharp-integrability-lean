module

public import CriticalNS.Scales.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 有限正指数间的插值。允许两个端点及目标指数重合，不要求底空间测度有限。 -/
@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory
open scoped ENNReal NNReal

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {f : X → F} {p q r β : ℝ}

theorem lp_interpolate_weighted (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (he : β / p + (1-β) / r = 1 / q)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ ^ β * eLpNorm f (ENNReal.ofReal r) μ ^ (1-β) := by
  rcases hβ.eq_or_lt with heq | hb
  · subst β
    have h : q = r := by simpa [eq_comm] using he
    simp [h]
  rcases hβ'.eq_or_lt with heq | hb'
  · subst β
    have h : q = p := by simpa [eq_comm] using he
    simp [h]
  have ha := sub_pos.mpr hb'
  have hh : Real.HolderTriple (p/β) (r/(1-β)) q := by
    refine ⟨?_, by positivity, by positivity⟩
    simpa [inv_div, one_div] using he
  have hl : AEStronglyMeasurable (fun x => ‖f x‖ ^ β) μ :=
    (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hu : AEStronglyMeasurable (fun x => ‖f x‖ ^ (1-β)) μ :=
    (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have h := eLpNorm'_le_eLpNorm'_mul_eLpNorm' (fun x y : ℝ => x*y) 1 hl hu
    (ae_of_all _ fun x => by simp) hh
  have hprod : (fun x => ‖f x‖ ^ β * ‖f x‖ ^ (1-β)) = (fun x => ‖f x‖) := by
    funext x
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hb.le ha.le, add_sub_cancel, Real.rpow_one]
  rw [hprod, eLpNorm'_norm, ENNReal.coe_one, one_mul, eLpNorm'_norm_rpow _ _ _ hb,
    eLpNorm'_norm_rpow _ _ _ ha, div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ ha.ne'] at h
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hr.le]
  exact h

theorem lp_interpolate_bound {A D : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (he : β / p + (1-β) / r = 1 / q)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp f (ENNReal.ofReal r) μ)
    (ha : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ A)
    (hd : (eLpNorm f (ENNReal.ofReal r) μ).toReal ≤ D) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤ A ^ β * D ^ (1-β) := by
  have h := lp_interpolate_weighted hp hq hr hβ hβ' he hf.aestronglyMeasurable
  have hβ₁ := sub_nonneg.mpr hβ'
  have ht := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hβ hf.eLpNorm_lt_top.ne) (ENNReal.rpow_ne_top_of_nonneg hβ₁ hg.eLpNorm_lt_top.ne)
  apply (ENNReal.toReal_mono ht h).trans
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
  exact mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg ha hβ)
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hd hβ₁) (by positivity)
    (Real.rpow_nonneg (ENNReal.toReal_nonneg.trans ha) _)

theorem lp_weights (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) :
    let β := p*(r-q)/(q*(r-p))
    0 ≤ β ∧ β ≤ 1 ∧ β/p+(1-β)/r = 1/q := by
  have hq := hp.trans_le hpq
  have hr := hq.trans_le hqr
  rcases (hpq.trans hqr).eq_or_lt with h | h
  · have hp' := hpq.antisymm (hqr.trans h.ge)
    subst p r
    simp
  have h₁ := sub_nonneg.mpr hqr
  have h₂ := sub_pos.mpr h
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hpq hr.le]
  field_simp
  ring

theorem lp_interpolate_finite {A D : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp f (ENNReal.ofReal r) μ)
    (ha : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ A)
    (hd : (eLpNorm f (ENNReal.ofReal r) μ).toReal ≤ D) :
    let β := p*(r-q)/(q*(r-p))
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤ A ^ β * D ^ (1-β) := by
  obtain ⟨h₀,h₁,he⟩ := lp_weights hp hpq hqr
  exact lp_interpolate_bound hp (hp.trans_le hpq) ((hp.trans_le hpq).trans_le hqr)
    h₀ h₁ he hf hg ha hd

theorem memLp_interpolate (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp f (ENNReal.ofReal r) μ) :
    MemLp f (ENNReal.ofReal q) μ := by
  obtain ⟨h₀,h₁,he⟩ := lp_weights hp hpq hqr
  have h := lp_interpolate_weighted hp (hp.trans_le hpq) ((hp.trans_le hpq).trans_le hqr)
    h₀ h₁ he hf.aestronglyMeasurable
  exact h.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg h₀ hf.eLpNorm_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr h₁) hg.eLpNorm_lt_top.ne)))

theorem lp_interpolate_one_two {A D : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hf : MemLp f 1 μ) (hg : MemLp f 2 μ)
    (ha : (eLpNorm f 1 μ).toReal ≤ A)
    (hd : (eLpNorm f 2 μ).toReal ≤ D) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ A ^ (2/p - 1) * D ^ (1-(2/p-1)) := by
  have h₀ := zero_lt_one.trans_le hp
  have h₁ : 0 ≤ 2/p-1 := sub_nonneg.mpr ((one_le_div h₀).mpr hp')
  have h₂ : 2/p-1 ≤ 1 := sub_le_iff_le_add.mpr
    ((div_le_iff₀ h₀).mpr (by linarith))
  have he : (2/p-1)/1+(1-(2/p-1))/2 = 1/p := by ring
  exact lp_interpolate_bound zero_lt_one h₀ (by norm_num) h₁ h₂ he
    (by simpa using hf) (by simpa using hg) (by simpa using ha) (by simpa using hd)

end CriticalNS
