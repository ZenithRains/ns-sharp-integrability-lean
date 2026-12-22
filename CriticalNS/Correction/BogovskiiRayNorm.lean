module

public import CriticalNS.Correction.BogovskiiCurlRay
public import CriticalNS.Transport.HeatProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! 沿线段的位移和导数估计。两个权重分别积分，不先用 t ≤ 1。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set MeasureTheory Metric CriticalNS.Fourier ContinuousLinearMap
open scoped ContDiff

variable {R b W M N : ℝ} {φ : Vec → Vec} {y u : Vec}

theorem norm_integral_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ} {f : ℝ → E} (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ t*A + t^2*B) :
    ‖∫ t in (0:ℝ)..1, f t‖ ≤ A/2 + B/3 := by
  have h₁ : Continuous (fun t : ℝ => t*A) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => t^2*B) := by fun_prop
  have he : (∫ t in (0:ℝ)..1, t*A + t^2*B) = A/2 + B/3 := by
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,integral_id,integral_pow]
    norm_num
    ring
  rw [← he,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  refine norm_integral_le_of_norm_le
    ((h₁.add h₂).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h t (Ioc_subset_Icc_self ht)

theorem norm_rayIntegral_le (hW : ‖y-u‖ ≤ W)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖φ ((1-t) • u + t • y)‖ ≤ M) :
    ‖rayIntegral φ y u‖ ≤ M*W/2 := by
  have hM₀ := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have h := norm_integral_quadratic (f := ray φ y u) (A := M*W) (B := 0) (by
    intro t ht
    rw [ray,norm_smul,Real.norm_of_nonneg ht.1,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left ((norm_crossVec_le _ _).trans
      (mul_le_mul (hM _ ht) hW (norm_nonneg _) hM₀)) ht.1)
  simpa only [rayIntegral,zero_div,add_zero] using h

theorem norm_dir_ray_le (hφ : ContDiff ℝ ∞ φ) (v : Vec) (hW : ‖y-u‖ ≤ W)
    {t : ℝ} (ht : 0 ≤ t) (hM : ‖φ ((1-t) • u + t • y)‖ ≤ M)
    (hN : ‖dir v φ ((1-t) • u + t • y)‖ ≤ N) :
    ‖dir v (fun z => ray φ z u t) y‖ ≤ t*(M*‖v‖) + t^2*(N*W) := by
  rw [dir,fderiv_ray hφ,smul_apply,add_apply,smul_apply,comp_apply,flip_apply,
    crossL_apply,crossL_apply,norm_smul,Real.norm_of_nonneg ht]
  have hN₀ := (norm_nonneg _).trans hN
  have h₁ := (norm_crossVec_le (φ ((1-t) • u + t • y)) v).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have h₂ := (norm_crossVec_le (dir v φ ((1-t) • u + t • y)) (y-u)).trans
    (mul_le_mul hN hW (norm_nonneg _) hN₀)
  rw [show t*(M*‖v‖)+t^2*(N*W) = t*(M*‖v‖+t*(N*W)) by ring]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ ?_)) ht
  rw [norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left h₂ ht

theorem dir_rayIntegral (hφ : ContDiff ℝ ∞ φ) (v y u : Vec) :
    dir v (fun z => rayIntegral φ z u) y =
      ∫ t in (0:ℝ)..1, dir v (fun z => ray φ z u t) y := by
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => ray φ p.1 u p.2) :=
    (contDiff_ray hφ).comp (f := fun p : Vec × ℝ => ((p.1,u),p.2)) (by fun_prop)
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (x₀ := y) (μ := volume)
    (a := 0) (b := 1) (f := fun z => ray φ z u) Filter.univ_mem (h.of_le (by simp)).contDiffOn
  have hc := continuous_partial_fderiv h y
  unfold dir rayIntegral
  rw [hd.fderiv]
  exact ((ContinuousLinearMap.apply ℝ Vec v).intervalIntegral_comp_comm
    (hc.intervalIntegrable 0 1)).symm

theorem norm_dir_rayIntegral_le (hφ : ContDiff ℝ ∞ φ) (v : Vec) (hW : ‖y-u‖ ≤ W)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖φ ((1-t) • u + t • y)‖ ≤ M)
    (hN : ∀ t ∈ Icc (0:ℝ) 1, ‖dir v φ ((1-t) • u + t • y)‖ ≤ N) :
    ‖dir v (fun z => rayIntegral φ z u) y‖ ≤ M*‖v‖/2 + N*W/3 := by
  rw [dir_rayIntegral hφ]
  exact norm_integral_quadratic fun t ht => norm_dir_ray_le hφ v hW ht.1 (hM t ht) (hN t ht)

theorem dir_curlLift {ρ : Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hsρ : tsupport ρ ⊆ closedBall 0 R) (hφ : ContDiff ℝ ∞ φ) (v y : Vec) :
    dir v (curlLift ρ φ) y = ∫ u in closedBall (0 : Vec) R,
      ρ u • dir v (fun z => rayIntegral φ z u) y := by
  have h : ContDiff ℝ ∞ (fun p : Vec × Vec => ρ p.2 • rayIntegral φ p.1 p.2) :=
    (hρ.comp contDiff_snd).smul (contDiff_rayIntegral hφ)
  have hC := isCompact_closedBall (0 : Vec) R
  have hd := hasFDerivAt_integral_of_contDiffOn (x₀ := y) (μ := volume)
    (f := fun z u => ρ u • rayIntegral φ z u) Filter.univ_mem hC hC.measure_lt_top.ne
    Subset.rfl (h.of_le (by simp)).contDiffOn
  have hc := continuous_partial_fderiv h y
  let L := ContinuousLinearMap.apply ℝ Vec v
  change L (fderiv ℝ (curlLift ρ φ) y) = _
  rw [show curlLift ρ φ = _ from funext (curlLift_restrict hsρ φ),hd.fderiv,
    ← L.integral_comp_comm (hc.continuousOn.integrableOn_compact hC)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hU : ContDiff ℝ ∞ (fun z => rayIntegral φ z u) :=
    (contDiff_rayIntegral hφ).comp (f := fun z : Vec => (z,u)) (by fun_prop)
  change L (fderiv ℝ (ρ u • (fun z => rayIntegral φ z u)) y) = _
  rw [((hU.differentiable (by simp) y).hasFDerivAt.const_smul (ρ u)).fderiv,map_smul]
  rfl

theorem norm_density_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hR : 0 < R) {f : Vec → E} (h : ∀ u, ‖u‖ ≤ R/16 → ‖f u‖ ≤ M) :
    ‖∫ u in closedBall (0 : Vec) (R/16), density hR u • f u‖ ≤ M := by
  have hi := (density_smooth hR).continuous.integrable_of_hasCompactSupport
    (μ := volume) (density_compact hR)
  have hI : (∫ u in closedBall (0 : Vec) (R/16), density hR u) = 1 := by
    rw [← density_unit hR]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    exact image_eq_zero_of_notMem_tsupport (by rwa [density_tsupport])
  refine (norm_integral_le_of_norm_le ((hi.restrict (s := closedBall 0 (R/16))).mul_const M)
    ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with u hu
    rw [mem_closedBall,dist_zero_right] at hu
    rw [norm_smul,Real.norm_of_nonneg (density_nonneg hR _)]
    exact mul_le_mul_of_nonneg_left (h u hu) (density_nonneg hR _)
  rw [integral_mul_const,hI,one_mul]

theorem ray_inside (hy : ‖y‖ ≤ b) (hu : ‖u‖ ≤ b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖(1-t) • u + t • y‖ ≤ b := by
  have ht₀ := sub_nonneg.mpr ht.2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht₀,Real.norm_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ht₀)
    (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

theorem norm_curlLift_le (hR : 0 < R) (hb : R/16 ≤ b)
    (hM : ∀ z, ‖z‖ ≤ b → ‖φ z‖ ≤ M) (hy : ‖y‖ ≤ b) :
    ‖curlLift (density hR) φ y‖ ≤ M * (‖y‖ + R/16) / 2 := by
  rw [curlLift_restrict (density_tsupport hR).subset]
  refine norm_density_average hR (fun u hu => ?_)
  exact norm_rayIntegral_le ((norm_sub_le _ _).trans (add_le_add le_rfl hu))
    (fun _ ht => hM _ (ray_inside hy (hu.trans hb) ht))

theorem norm_dir_curlLift_le (hR : 0 < R) (hb : R/16 ≤ b)
    (hφ : ContDiff ℝ ∞ φ) (v : Vec) (hM : ∀ z, ‖z‖ ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, ‖z‖ ≤ b → ‖dir v φ z‖ ≤ N) (hy : ‖y‖ ≤ b) :
    ‖dir v (curlLift (density hR) φ) y‖ ≤ M*‖v‖/2 + N*(‖y‖+R/16)/3 := by
  rw [dir_curlLift (density_smooth hR) (density_tsupport hR).subset hφ]
  refine norm_density_average hR (fun u hu => ?_)
  exact norm_dir_rayIntegral_le hφ v ((norm_sub_le _ _).trans (add_le_add le_rfl hu))
    (fun _ ht => hM _ (ray_inside hy (hu.trans hb) ht))
    (fun _ ht => hN _ (ray_inside hy (hu.trans hb) ht))
end CriticalNS.Bogovskii
