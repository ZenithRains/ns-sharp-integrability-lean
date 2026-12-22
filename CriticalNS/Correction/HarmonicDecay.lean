module

public import CriticalNS.Correction.HarmonicLeray
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 投影后的紧支撑测试核的远场衰减。保留可选平均半径和三次衰减。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {K : Vec → ℝ} {t a : ℝ} {x z : Torus}

theorem integral_norm_profile (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) :
    (∫ z, ‖profile K t x z‖ ∂dx) = t^3 * mass K := by
  have hn := (tsupport_comp_subset (g := fun c : ℝ => ‖c‖) norm_zero K).trans hs
  have h := integral_profile_smul ht ht' hn (fun _ => (1:ℝ)) x
  simp only [profile_eq ht ht' hn,mean,smul_eq_mul,mul_one] at h
  simpa only [profile_eq ht ht' hs,mass,Function.comp_apply] using h

theorem integral_norm_bump (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    (∫ z, ‖bump K t x v z‖ ∂dx) = t^3 * mass K * ‖v‖ := by
  simp only [bump,norm_smul,integral_mul_const,integral_norm_profile ht ht' hs]

theorem laplacian_leray_vanish (hu : SmoothSlice u) (h : ∀ y, flatDist y x < a → u y = 0) :
    ∀ y, flatDist y x < a → laplacianSlice (leray u) y = 0 := by
  intro y hy
  apply norm_le_zero_iff.mp
  refine (norm_laplacian_leray_vec hu (M := 0) (fun i j => ?_)).trans_eq (mul_zero _)
  rw [partial_slice_vanish (fun _ hz => partial_slice_vanish h j hz) i hy,norm_zero]

theorem bump_vanish (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (v : Vec) (h : t < flatDist z x) :
    bump K t x v z = 0 := by
  rw [bump,profile_eq ht ht' hs,scaled_zero ht hs (by rwa [rep_dist]),zero_smul]

theorem norm_leray_bump_far (ht : 0 < t) (ht' : t < 1/2)
    (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (ha : 0 < a) (ha' : a < 1/2) (hz : t+a ≤ flatDist z x) (v : Vec) :
    ‖leray (bump K t x v) z‖ ≤ projectedCost weight * mass K * ‖v‖ * (t/a)^3 := by
  have hu := bump_smooth ht ht' hK hs x v
  have hv : ∀ y, flatDist y z < a → bump K t x v y = 0 := by
    intro y hy
    apply bump_vanish ht ht' hs
    rw [flatDist_comm] at hy
    linarith [flatDist_triangle z y x]
  have he := laplacian_leray_vanish hu hv
  refine (norm_leray_local (x := z) ha ha' hu (M := 0)
    (fun y hy => by rw [he y hy,norm_zero])).trans_eq ?_
  rw [integral_norm_bump ht ht' hs,mul_zero,mul_zero,add_zero,div_pow]
  ring

def decayCost (K : Vec → ℝ) :=
  5 * max (projectedCost K) (projectedCost weight * mass K)

theorem decayCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    0 ≤ decayCost K :=
  mul_nonneg (by norm_num) ((projectedCost_nonneg hK hs).trans (le_max_left _ _))

theorem norm_leray_bump_decay (ht : 0 < t) (ht' : t < 1/2)
    (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (hz : flatDist z x < 1) (v : Vec) :
    (1 + (flatDist z x / t)^2) * ‖leray (bump K t x v) z‖ ≤ decayCost K * ‖v‖ := by
  let d := flatDist z x
  have hd : 0 ≤ d := by rw [show d = flatDist z x from rfl,← rep_dist]; exact norm_nonneg _
  unfold decayCost
  rcases le_or_gt d (2*t) with h | h
  · have he : 1 + (d/t)^2 ≤ 5 := by
      have h' := (div_le_iff₀ ht).mpr h
      nlinarith [div_nonneg hd ht.le]
    refine (mul_le_mul he (norm_leray_bump ht ht' hK hs x v z) (norm_nonneg _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      (norm_nonneg _)
  have hd0 : 0 < d := by linarith
  have ha : d/2 < 1/2 := by dsimp [d]; linarith
  have he := norm_leray_bump_far ht ht' hK hs (half_pos hd0) ha
    (x := x) (z := z) (by change t + d/2 ≤ d; linarith) v
  have he' : (1+(d/t)^2) * (t/(d/2))^3 ≤ 5 := by
    have h₁ : (1+(d/t)^2) * (t/(d/2))^3 = (2*t/d)^3 + 4*(2*t/d) := by
      field_simp
      ring
    have h₂ : 2*t/d ≤ 1 := (div_le_one hd0).mpr h.le
    rw [h₁]
    linarith [pow_le_pow_left₀ (by positivity) h₂ 3]
  have hw := projectedCost_nonneg weight_smooth weight_tsupport.subset
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+(d/t)^2)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he' (mul_nonneg (mul_nonneg hw (mass_nonneg _))
    (norm_nonneg _))).trans ?_
  rw [mul_comm _ (5:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    (norm_nonneg _)
end CriticalNS.HarmonicMean
