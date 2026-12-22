module

public import CriticalNS.Correction.BogovskiiCurlKernel
public import CriticalNS.Correction.BogovskiiChange
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.Ring

/-! 测试向量的平均旋度原像和其转置的精确积分配对。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory Fourier
open scoped ContDiff RealInnerProductSpace

variable {ρ : Vec → ℝ} {f φ : Vec → Vec} {A B : ℝ}

def ray (φ : Vec → Vec) (y u : Vec) (t : ℝ) : Vec :=
  t • crossVec (φ ((1-t) • u + t • y)) (y-u)

def rayIntegral (φ : Vec → Vec) (y u : Vec) : Vec :=
  ∫ t in (0:ℝ)..1, ray φ y u t

def curlLift (ρ : Vec → ℝ) (φ : Vec → Vec) (y : Vec) : Vec :=
  ∫ u, ρ u • rayIntegral φ y u

theorem contDiff_ray (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : (Vec × Vec) × ℝ => ray φ p.1.1 p.1.2 p.2) := by
  have he : ContDiff ℝ ∞ (fun p : (Vec × Vec) × ℝ =>
      (φ ((1-p.2) • p.1.2 + p.2 • p.1.1), p.1.1-p.1.2)) := by fun_prop
  exact contDiff_snd.smul (contDiff_cross.comp he)

theorem contDiff_rayIntegral (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (rayIntegral φ).uncurry :=
  (contDiff_ray hφ).parametric_intervalIntegral

theorem continuous_ray_time (hφ : ContDiff ℝ ∞ φ) (y u : Vec) :
    Continuous (ray φ y u) :=
  (contDiff_ray hφ).continuous.comp (f := fun t : ℝ => ((y,u),t))
    (continuous_const.prodMk continuous_id)

theorem integrable_rayIntegral (hρ : Continuous ρ) (hsρ : HasCompactSupport ρ)
    (hφ : ContDiff ℝ ∞ φ) (y : Vec) :
    Integrable (fun u => ρ u • rayIntegral φ y u) := by
  have hc : Continuous (rayIntegral φ y) :=
    (contDiff_rayIntegral hφ).continuous.comp (f := fun u : Vec => (y,u))
      (continuous_const.prodMk continuous_id)
  refine (hρ.smul hc).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro hsρ.isCompact fun u hu => ?_
  have hz : ρ u = 0 := by
    by_contra hn
    exact hu (subset_tsupport _ hn)
  change ρ u • rayIntegral φ y u = 0
  rw [hz,zero_smul]

theorem curlLift_restrict (hsρ : tsupport ρ ⊆ closedBall 0 A) (φ : Vec → Vec) (y : Vec) :
    curlLift ρ φ y = ∫ u in closedBall 0 A, ρ u • rayIntegral φ y u := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  have hz : ρ u = 0 := by
    by_contra hn
    exact hu (hsρ (subset_tsupport _ hn))
  rw [hz, zero_smul]

theorem contDiff_curlLift (hρ : ContDiff ℝ ∞ ρ) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (curlLift ρ φ) := by
  have hC := isCompact_closedBall (0 : Vec) A
  rw [show curlLift ρ φ = _ from funext (curlLift_restrict hsρ φ)]
  exact ContDiff.parametric_integral (μ := volume) (f := fun y u => ρ u • rayIntegral φ y u)
    hC Subset.rfl hC.measure_lt_top.ne ((hρ.comp contDiff_snd).smul (contDiff_rayIntegral hφ))

private def dualIntegrand (ρ : Vec → ℝ) (f φ : Vec → Vec) (t : ℝ) (p : Vec × Vec) :=
  ρ p.1 * ⟪f p.2, ray φ p.2 p.1 t⟫

private theorem integrable_dualIntegrand (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hsρ : HasCompactSupport ρ) (hsf : HasCompactSupport f) :
    Integrable (dualIntegrand ρ f φ).uncurry
      ((volume.restrict (Ioc 0 1)).prod (volume.prod volume)) := by
  have hc : Continuous (fun p : ℝ × Vec × Vec => ray φ p.2.2 p.2.1 p.1) :=
    (contDiff_ray hφ).continuous.comp (f := fun p : ℝ × Vec × Vec => ((p.2.2,p.2.1),p.1))
      (by fun_prop)
  refine integrable_time_compact (hsρ.isCompact.prod hsf.isCompact) ?_ ?_
  · exact (hρ.continuous.comp (continuous_fst.comp continuous_snd)).mul
      ((hf.continuous.comp (continuous_snd.comp continuous_snd)).inner hc)
  · intro t _ p hp
    refine ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩
    · intro hz
      exact hp (by simp [dualIntegrand,hz])
    · intro hz
      exact hp (by simp [dualIntegrand,hz])

private theorem pairing_curlLift (hρ : Continuous ρ) (hφ : ContDiff ℝ ∞ φ)
    (hsρ : HasCompactSupport ρ) (f : Vec → Vec) (y : Vec) :
    ⟪f y, curlLift ρ φ y⟫ =
      ∫ u, ∫ t in (0:ℝ)..1, dualIntegrand ρ f φ t (u,y) := by
  let L : Vec →L[ℝ] ℝ := innerSL ℝ (f y)
  change L (∫ u, ρ u • rayIntegral φ y u) = _
  rw [← L.integral_comp_comm (integrable_rayIntegral hρ hsρ hφ y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change L (ρ u • rayIntegral φ y u) = _
  rw [map_smul,rayIntegral,
    ← L.intervalIntegral_comp_comm ((continuous_ray_time hφ y u).intervalIntegrable _ _),
    smul_eq_mul,← intervalIntegral.integral_const_mul]
  rfl

private theorem pairing_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (φ : Vec → Vec) (x : Vec) :
    ⟪φ x, curlAdj ρ f x⟫ =
      ∫ t in (0:ℝ)..1, ∫ z, dualIntegrand ρ f φ t (x+t • z,x+(t-1) • z) := by
  let L : Vec →L[ℝ] ℝ := innerSL ℝ (φ x)
  have hc : Continuous (fun t => t • curlSlab ρ f t x) :=
    continuous_id.smul (continuous_curlSlab hρ hf hsρ hsf x)
  change L (curlAdj ρ f x) = _
  rw [curlAdj_integral hρ hf hsρ hsf,← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [map_smul,curlSlab,← L.integral_comp_comm
    (integrable_curlFiber hρ.continuous hf.continuous hsρ hsf t x),← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [dualIntegrand,ray,affine_ends,real_inner_smul_right,curlFiber,map_smul,
    smul_eq_mul,L,innerSL_apply_apply]
  have hp := cross_pairing (φ x) (f (x+(t-1) • z)) (x+(t-1) • z) (x+t • z)
  rw [ends_sub] at hp
  rw [hp]
  ring

/-- 旋度原像转置公式。φ 无需紧支撑，也无需先满足无散条件。 -/
theorem integral_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪φ x, curlAdj ρ f x⟫) = ∫ y, ⟪f y, curlLift ρ φ y⟫ := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  simp_rw [pairing_curlAdj hρ hf hsρ hsf,pairing_curlLift hρ.continuous hφ hρc]
  exact integral_segment_unit (integrable_dualIntegrand hρ hf hφ hρc hfc)

end CriticalNS.Bogovskii
