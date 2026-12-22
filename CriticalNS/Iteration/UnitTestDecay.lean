module

public import CriticalNS.Iteration.BogovskiiDecay
public import CriticalNS.Correction.HarmonicDecay
public import CriticalNS.Correction.UnitTestDual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 截断作用于投影测试核时，代价仅含测试半径乘截断梯度。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {K : Vec → ℝ} {χ : Torus → ℝ} {t r b G : ℝ} {x : Torus}

def rayCost (G : ℝ) (K : Vec → ℝ) := projectedCost K + π * G * decayCost K

theorem rayCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (hG : 0 ≤ G) : 0 ≤ rayCost G K :=
  add_nonneg (projectedCost_nonneg hK hs)
    (mul_nonneg (mul_nonneg Real.pi_pos.le hG) (decayCost_nonneg hK hs))

theorem norm_curlLift_projected_bump (hr : 0 < r) (h₀ : r/16 ≤ b)
    (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hx : b + flatDist x 0 < 1/2)
    (v : Vec) {y : Torus} (hy : flatDist y 0 ≤ b) :
    ‖curlLift (density hr) (leray (bump K t x v) ∘ wrap) (rep y)‖ ≤
      π * t * (decayCost K * ‖v‖) := by
  refine norm_curlLift_decay (x := rep x) hr h₀ ht
    (mul_nonneg (decayCost_nonneg hK hs) (norm_nonneg _)) (by rwa [rep_norm]) ?_
  intro z hz
  have hd := (norm_sub_le z (rep x)).trans_lt ((add_le_add hz (rep_norm x).le).trans_lt hx)
  have he : flatDist (wrap z) x = ‖z-rep x‖ := by
    rw [← rep_dist,← rep_wrap (cube_of_norm_lt hd),wrap_sub,wrap_rep]
  have hh : flatDist (wrap z) x < 1 := by rw [he]; linarith
  rw [Function.comp_apply,← he]
  exact norm_leray_bump_decay ht ht' hK hs hh v

theorem norm_unitTest_sub_bump (hr : 0 < r) (h₀ : r/16 ≤ b)
    (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hx : b + flatDist x 0 < 1/2)
    (hc : ∀ y, b < flatDist y 0 → χ y = 0) (hm : ∀ y, χ y ∈ Icc (0:ℝ) 1)
    (hG : 0 ≤ G) (hg : ∀ y, t * ‖gradientX χ y‖ ≤ G) (v : Vec) (y : Torus) :
    ‖unitTest hr χ (leray (bump K t x v)) y - leray (bump K t x v) y‖ ≤ rayCost G K * ‖v‖ := by
  let φ := leray (bump K t x v)
  have hd := decayCost_nonneg hK hs
  have hb : ‖φ y‖ ≤ projectedCost K * ‖v‖ := norm_leray_bump ht ht' hK hs x v y
  rw [rayCost,add_mul]
  rcases le_or_gt (flatDist y 0) b with hy | hy
  · have he : unitTest hr χ φ y - φ y =
        (χ y - 1) • φ y + crossVec (gradientX χ y) (curlLift (density hr) (φ ∘ wrap) (rep y)) := by
      rw [unitTest,sub_smul,one_smul,add_sub_right_comm]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ⟨by linarith [(hm y).1],by linarith [(hm y).2]⟩)).trans hb
    refine (norm_crossVec_le _ _).trans
      ((mul_le_mul_of_nonneg_left
        (norm_curlLift_projected_bump hr h₀ ht ht' hK hs hx v hy) (norm_nonneg _)).trans ?_)
    calc
      _ = π * (t * ‖gradientX χ y‖) * decayCost K * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg y) Real.pi_pos.le) hd)
        (norm_nonneg _)
  rw [unitTest_outside hr hc _ y hy,zero_sub,norm_neg]
  exact hb.trans (le_add_of_nonneg_right (by positivity))

theorem paired_unitLocal_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ y, b < flatDist y 0 → χ y = 0)
    (hu : SmoothSlice u) {φ : Slice} (hφ : SmoothSlice φ) :
    (∫ y, ⟪φ y,(unitLocal hr χ u - u) y⟫ ∂dx) =
      ∫ y, ⟪u y,unitTest hr χ φ y - φ y⟫ ∂dx := by
  have hv := unitLocal_smooth hr h₀ hb hχ hc hu
  have hw := unitTest_smooth hr hb hχ hc hφ
  simp only [Pi.sub_apply,inner_sub_right,inner_sub_left,real_inner_comm _ (φ _)]
  rw [integral_sub (integrable_inner_slice hv hφ) (integrable_inner_slice hu hφ),
    integral_sub (integrable_inner_slice hu hw) (integrable_inner_slice hu hφ),
    integral_unitLocal hr h₀ hb hχ hc hu hφ]

theorem norm_mean_leray_unitLocal_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hx : b + flatDist x 0 < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ y, b < flatDist y 0 → χ y = 0)
    (hm : ∀ y, χ y ∈ Icc (0:ℝ) 1) (hG : 0 ≤ G) (hg : ∀ y, t * ‖gradientX χ y‖ ≤ G)
    (hu : SmoothSlice u) :
    ‖mean K t (leray (unitLocal hr χ u - u)) x‖ ≤
      rayCost G K * ((∫ y, ‖u y‖ ∂dx) / t^3) := by
  have hv := (unitLocal_smooth hr h₀ hb hχ hc hu).sub hu
  have ht3 := pow_pos ht 3
  let v := t^3 • mean K t (leray (unitLocal hr χ u - u)) x
  have hmain : ‖v‖ ≤ rayCost G K * ∫ y, ‖u y‖ ∂dx := by
    rcases (norm_nonneg v).eq_or_lt with he | hpos
    · rw [← he]
      exact mul_nonneg (rayCost_nonneg hK hs hG) (integral_nonneg fun _ => norm_nonneg _)
    refine (mul_le_mul_iff_right₀ hpos).mp ?_
    have he : ⟪v,v⟫ = ∫ y, ⟪u y,unitTest hr χ (leray (bump K t x v)) y -
        leray (bump K t x v) y⟫ ∂dx :=
      (mean_leray_pairing ht ht' hK hs hv x v).trans (paired_unitLocal_sub hr h₀ hb hχ hc hu
        (smooth_leray (bump_smooth ht ht' hK hs x v)))
    rw [real_inner_self_eq_norm_sq] at he
    rw [← sq,← Real.norm_of_nonneg (sq_nonneg ‖v‖),he,← mul_assoc,mul_comm ‖v‖,← integral_const_mul]
    refine norm_integral_le_of_norm_le (hu.integrable.norm.const_mul _) (ae_of_all _ fun y => ?_)
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left
        (norm_unitTest_sub_bump hr h₀ ht ht' hK hs hx hc hm hG hg v y)
        (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [← mul_div_assoc,le_div_iff₀ ht3,mul_comm]
  simpa only [v,norm_smul,Real.norm_of_nonneg ht3.le] using hmain
end CriticalNS.HarmonicMean
