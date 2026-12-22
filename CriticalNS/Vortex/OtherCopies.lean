module

public import CriticalNS.Transport.Period
public import CriticalNS.Vortex.ExteriorTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 从周期和扣去中心项。其他格点对 L¹ 误差的贡献由欧氏基本域外的质量控制。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open scoped Real

variable {F : Type*} [NormedAddCommGroup F] {f : Vec → F}

theorem ae_period_summable (hf : Integrable f) :
    ∀ᵐ x ∂volume.restrict cube, Summable (fun k : Index => ‖f (x + lattice k)‖) := by
  have hm (k : Index) :
      AEMeasurable (fun x => ‖f (x + lattice k)‖ₑ) (volume.restrict cube) :=
    (hf.comp_add_right (lattice k)).restrict.aestronglyMeasurable.eNorm
  have hi : (∫⁻ x in cube, ∑' k : Index, ‖f (x + lattice k)‖ₑ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    exact period_lintegral_norm hf
  exact (ae_lt_top' (AEMeasurable.tsum hm) hi).mono
    fun _ h => tsum_eNorm_ne_top_iff_summable_norm.mp h.ne

variable [CompleteSpace F]

theorem norm_tsum_sub_term {ι : Type*} [DecidableEq ι] {g : ι → F}
    (hs : Summable fun i => ‖g i‖) (j : ι) :
    ‖(∑' i, g i) - g j‖ ≤ (∑' i, ‖g i‖) - ‖g j‖ := by
  have ht : Summable (fun i => ‖if i = j then 0 else g i‖) := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    by_cases hi : i = j <;> simp [hi]
  rw [hs.of_norm.tsum_eq_add_tsum_ite j, hs.tsum_eq_add_tsum_ite j,
    add_sub_cancel_left, add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm ht).trans_eq
  exact tsum_congr fun i => by by_cases hi : i = j <;> simp [hi]

theorem other_copies_le (hf : Integrable f) :
    (∫ x in cube, ‖periodSum f x - f x‖) ≤ ∫ x in cubeᶜ, ‖f x‖ := by
  have hi : IntegrableOn (periodSum f) cube := integrable_rep.mp (integrable_period hf)
  have hj : IntegrableOn (periodSum (fun x => ‖f x‖)) cube :=
    integrable_rep.mp (integrable_period hf.norm)
  have hsum : (∫ x in cube, periodSum (fun y => ‖f y‖) x) = ∫ x, ‖f x‖ := by
    rw [← integral_rep]
    exact integral_period hf.norm
  rw [setIntegral_compl cube_measurable hf.norm, ← hsum, ← integral_sub hj hf.norm.restrict]
  refine integral_mono_ae (hi.sub hf.restrict).norm (hj.sub hf.norm.restrict) ?_
  filter_upwards [ae_period_summable hf] with x hx
  simpa only [map_zero, add_zero, Pi.sub_apply, periodSum] using
    norm_tsum_sub_term (g := fun k => f (x + lattice k)) hx 0


theorem cube_compl_ae : cubeᶜ ≤ᵐ[volume] (Metric.closedBall (0 : Vec) (1/2))ᶜ := by
  have hn : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : Vec) (1/2) :=
    ae_iff.mpr (by
      simp only [not_not, ofPred_mem_eq]
      exact Measure.addHaar_sphere volume (0 : Vec) (1/2))
  filter_upwards [hn] with x hx
  intro hy hz
  rw [Metric.mem_sphere, dist_zero_right] at hx
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  exact hy (cube_of_norm_lt (lt_of_le_of_ne hz hx))

theorem other_copies_decay {C : ℝ} (hf : Integrable f) (n : ℕ)
    (hd : ∀ x : Vec, 1/2 < ‖x‖ → ‖f x‖ ≤ C / ‖x‖^(n+4)) :
    (∫ x in cube, ‖periodSum f x - f x‖) ≤
      C * (4*π / (((n:ℝ)+1)*(1/2:ℝ)^(n+1))) := by
  refine (other_copies_le hf).trans ((setIntegral_mono_set hf.norm.integrableOn
    (ae_of_all _ fun x => norm_nonneg _) cube_compl_ae).trans ?_)
  rw [← exterior_mass (by norm_num : (0:ℝ) < 1/2) n, ← integral_const_mul]
  refine setIntegral_mono_on hf.norm.integrableOn
    ((exterior_integrable (by norm_num : (0:ℝ) < 1/2) n).const_mul C)
    Metric.isClosed_closedBall.measurableSet.compl (fun x hx => ?_)
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simpa only [← mul_div_assoc, mul_one] using hd x hx

theorem other_scaled_decay {C a : ℝ} (ha : 0 < a) (hf : Integrable f)
    (n : ℕ) (hc : 0 ≤ C) (hd : ∀ x, ‖f x‖ ≤ C / Hill.R x^(n+4)) :
    (∫ x in cube, ‖periodSum (scaled a f) x - scaled a f x‖) ≤
      C * a^(n+4) * (4*π / (((n:ℝ)+1)*(1/2:ℝ)^(n+1))) := by
  have hfi : Integrable (scaled a f) volume := by
    unfold scaled
    exact hf.comp_smul (inv_ne_zero ha.ne')
  apply other_copies_decay hfi n
  intro x hx
  have hp : 0 < ‖x‖ := by linarith
  have h0 : 0 < ‖a⁻¹ • x‖ := by rw [norm_smul, Real.norm_eq_abs]; positivity
  refine (hd _).trans ((div_le_div_of_nonneg_left hc (pow_pos h0 _)
    (pow_le_pow_left₀ h0.le (Hill.norm_le_R _) _)).trans_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow]
  field_simp


end CriticalNS.Chart
