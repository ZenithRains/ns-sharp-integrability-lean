module

public import CriticalNS.Correction.BogovskiiRateMass
public import CriticalNS.Correction.BogovskiiCurlKernel
public import CriticalNS.Transport.HeatProjection
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 直接估计叉积向量，保留线段长度及 t 权重，避免六个分量代价。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory Filter CriticalNS.Fourier
open scoped ContDiff

variable {r A B : ℝ} {ρ : Vec → ℝ} {f : Vec → Vec}

theorem curlFiber_ne_zero {t : ℝ} {x z : Vec} (h : curlFiber ρ f t x z ≠ 0) :
    (x+t • z) ∈ tsupport ρ ∧ (x+(t-1) • z) ∈ tsupport f := by
  refine ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩
  · intro he
    exact h (by rw [curlFiber,he,zero_smul])
  · intro he
    have hz : crossVec 0 z = 0 := by
      ext j
      simp [cross_coord]
    exact h (by rw [curlFiber,he,hz,smul_zero])

theorem curlFiber_displacement (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B)
    {t : ℝ} {x z : Vec} (h : curlFiber ρ f t x z ≠ 0) : ‖z‖ ≤ A + B := by
  have hx := hsρ (curlFiber_ne_zero h).1
  have hy := hsf (curlFiber_ne_zero h).2
  rw [mem_closedBall,dist_zero_right] at hx hy
  calc
    _ = ‖x + t • z - (x + (t-1) • z)‖ := by rw [ends_sub]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hx hy)

theorem integral_norm_curlSlab (hρ : Integrable ρ) (hf : Integrable f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (t : ℝ) :
    (∫ x, ‖curlSlab ρ f t x‖) ≤ (mass ρ * mass f) * (A+B) := by
  let g := fun p : Vec × Vec => (‖ρ p.1‖ * ‖f p.2‖) * (A+B)
  have hg : Integrable g (volume.prod volume) := (hρ.norm.mul_prod hf.norm).mul_const _
  have he : (∫ u, ∫ y, g (u,y)) = (mass ρ * mass f) * (A+B) := by
    rw [← integral_prod g hg]
    unfold g mass
    rw [integral_mul_const,integral_prod_mul (fun u => ‖ρ u‖) (fun y => ‖f y‖)]
  rw [← he,← integral_ends t g hg]
  have hp := (measurePreserving_endPoints t).integrable_comp_of_integrable hg
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hp.integral_prod_left
  filter_upwards [hp.prod_right_ae] with x hx
  refine norm_integral_le_of_norm_le hx (Eventually.of_forall fun z => ?_)
  change ‖curlFiber ρ f t x z‖ ≤ (‖ρ (x+t • z)‖ * ‖f (x+(t-1) • z)‖) * (A+B)
  by_cases hz : curlFiber ρ f t x z = 0
  · rw [hz,norm_zero]
    positivity
  rw [curlFiber,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_crossVec_le _ _).trans
    (mul_le_mul_of_nonneg_left (curlFiber_displacement hsρ hsf hz) (norm_nonneg _))) (norm_nonneg _)

theorem continuous_curlSlab_pair (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) :
    Continuous (Function.uncurry (curlSlab ρ f)) := by
  have hi (i j : Axis) : Continuous (fun p : ℝ × Vec => slab ρ (fun y => f y i) id p.1 p.2 j) :=
    (EuclideanSpace.proj j).continuous.comp
      ((contDiff_slab hρ ((contDiff_piLp 2).mp hf i) hsρ
        ((tsupport_coord _ i).trans hsf) contDiff_id).continuous.comp continuous_swap)
  have he : Continuous (fun p : ℝ × Vec => (curlSlab ρ f p.1 p.2).ofLp) := by
    apply continuous_pi
    intro i
    simp_rw [curlSlab_apply hρ hf hsρ hsf]
    exact (hi _ _).sub (hi _ _)
  exact (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp he

theorem support_curlSlab (ρ : Vec → ℝ) (f : Vec → Vec) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Function.support (curlSlab ρ f t) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  intro x hx
  by_contra h
  have he (z : Vec) : curlFiber ρ f t x z = 0 := by
    by_contra hn
    exact h ⟨((x+t • z,x+(t-1) • z),t),⟨curlFiber_ne_zero hn,ht⟩,affine_ends x z t⟩
  exact hx (by simp [curlSlab,he])

theorem mass_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) :
    mass (curlAdj ρ f) ≤ (1/2) * (A+B) * mass ρ * mass f := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  have hc : Continuous (Function.uncurry fun (t : ℝ) (x : Vec) => t • curlSlab ρ f t x) :=
    continuous_fst.smul (continuous_curlSlab_pair hρ hf hsρ hsf)
  rw [mass]
  simp_rw [curlAdj_integral hρ hf hsρ hsf]
  refine le_trans (integral_norm_time zero_le_one hc (isCompact_segJoin hρc hfc) ?_) ?_
  · intro t ht x hx
    apply support_curlSlab ρ f (Ioc_subset_Icc_self ht)
    intro he
    exact hx (by simp only [he,smul_zero])
  · rw [show (1/2) * (A+B) * mass ρ * mass f =
        (∫ t in (0:ℝ)..1, ‖id t‖) * ((mass ρ * mass f) * (A+B)) by
          rw [integral_weight_id]; ring,
      intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      integral_nonneg (fun _ => norm_nonneg _))
      ((continuous_id.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _) ?_
    filter_upwards with t
    simp only [norm_smul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_curlSlab
      (hρ.continuous.integrable_of_hasCompactSupport hρc)
      (hf.continuous.integrable_of_hasCompactSupport hfc) hsρ hsf hAB t) (norm_nonneg _)

theorem mass_curlAdj_rate (hr : 0 < r) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 r) :
    mass (curlAdj (densityRate hr) f) ≤ 17/32 * r * densityRateMass * mass f := by
  refine (mass_curlAdj (densityRate_smooth hr) hf (densityRate_tsupport hr) hs
    (by positivity)).trans_eq ?_
  rw [mass_densityRate]
  ring

theorem mass_curlAdj_density (hr : 0 < r) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 r) :
    mass (curlAdj (density hr) f) ≤ 17/32 * r * mass f := by
  refine (mass_curlAdj (density_smooth hr) hf (density_tsupport hr).subset hs
    (by positivity)).trans_eq ?_
  rw [show mass (density hr) = 1 from integral_norm_density hr]
  ring
end CriticalNS.Bogovskii
