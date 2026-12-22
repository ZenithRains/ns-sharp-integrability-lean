module

public import CriticalNS.Correction.BogovskiiRayNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对沿线段衰减的测试场，位移长度由衰减尺度代替，保留反正切端点。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory CriticalNS.Fourier
open scoped Real ContDiff

variable {t b r M : ℝ} {u y x : Vec} {φ : Vec → Vec}

def angleSpan (t W Y : ℝ) := Real.arctan ((W-Y)/t) - Real.arctan (-Y/t)

theorem angleSpan_le (t W Y : ℝ) : angleSpan t W Y ≤ π := by
  unfold angleSpan
  linarith [Real.arctan_lt_pi_div_two ((W-Y)/t),Real.neg_pi_div_two_lt_arctan (-Y/t)]

theorem integral_line_decay (ht : 0 < t) (W Y M : ℝ) :
    (∫ s in (0:ℝ)..1, (1+((W*s-Y)/t)^2)⁻¹ * M * W) = angleSpan t W Y * t * M := by
  have h := intervalIntegral.smul_integral_comp_mul_sub (a := 0) (b := 1)
    (fun q : ℝ => (1+q^2)⁻¹) (W/t) (Y/t)
  rw [smul_eq_mul,mul_zero,zero_sub,mul_one,← sub_div,← neg_div,integral_inv_one_add_sq] at h
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,angleSpan,← h]
  simp_rw [show ∀ s : ℝ, W/t*s-Y/t = (W*s-Y)/t from fun s => by ring]
  field_simp

theorem line_distance_le {s : ℝ} (hs : 0 ≤ s) (u y x : Vec) :
    |‖y-u‖*s-‖x-u‖| ≤ ‖(1-s) • u + s • y - x‖ := by
  have h := abs_norm_sub_norm_le (s • (y-u)) (x-u)
  rw [norm_smul,Real.norm_of_nonneg hs,mul_comm,show s • (y-u) - (x-u) =
    (1-s) • u + s • y - x by module] at h
  exact h

theorem norm_ray_decay (ht : 0 < t) (hu : ‖u‖ ≤ b) (hy : ‖y‖ ≤ b)
    (hφ : ∀ z, ‖z‖ ≤ b → (1+(‖z-x‖/t)^2)*‖φ z‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖ray φ y u s‖ ≤ (1+((‖y-u‖*s-‖x-u‖)/t)^2)⁻¹ * M * ‖y-u‖ := by
  have hg := hφ _ (ray_inside hy hu hs)
  have hq := div_le_div_of_nonneg_right (line_distance_le hs.1 u y x) ht.le
  rw [← abs_of_pos ht,← abs_div] at hq
  rw [abs_of_pos ht] at hq
  have hs' := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at hs'
  rw [ray,norm_smul,Real.norm_of_nonneg hs.1]
  refine ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (norm_crossVec_le _ _)).trans ?_
  refine mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ (by positivity)).mpr ?_) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs') (norm_nonneg _)).trans hg

theorem norm_rayIntegral_decay_exact (ht : 0 < t) (hu : ‖u‖ ≤ b) (hy : ‖y‖ ≤ b)
    (hφ : ∀ z, ‖z‖ ≤ b → (1+(‖z-x‖/t)^2)*‖φ z‖ ≤ M) :
    ‖rayIntegral φ y u‖ ≤ angleSpan t ‖y-u‖ ‖x-u‖ * t * M := by
  have hc : Continuous (fun s : ℝ => (1+((‖y-u‖*s-‖x-u‖)/t)^2)⁻¹ * M * ‖y-u‖) := by
    fun_prop (disch := intros; positivity)
  rw [rayIntegral,← integral_line_decay ht]
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun s hs => norm_ray_decay ht hu hy hφ (Ioc_subset_Icc_self hs))
    (hc.intervalIntegrable _ _)

theorem norm_curlLift_decay (hr : 0 < r) (hb : r/16 ≤ b) (ht : 0 < t)
    (hM : 0 ≤ M) (hy : ‖y‖ ≤ b)
    (hφ : ∀ z, ‖z‖ ≤ b → (1+(‖z-x‖/t)^2)*‖φ z‖ ≤ M) :
    ‖curlLift (density hr) φ y‖ ≤ π * t * M := by
  rw [curlLift_restrict (density_tsupport hr).subset]
  refine norm_density_average hr (fun u hu => ?_)
  exact (norm_rayIntegral_decay_exact ht (hu.trans hb) hy hφ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (angleSpan_le _ _ _) ht.le) hM)
end CriticalNS.Bogovskii
