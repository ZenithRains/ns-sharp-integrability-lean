module

public import CriticalNS.Correction.HarmonicOuter
public import CriticalNS.Correction.HarmonicRemainder
public import CriticalNS.Vortex.BogovskiiDirections
import CriticalNS.Vortex.DampedOrders
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 缩放测试核的零均值 Leray 投影。使用 L² 收缩和局部 Laplacian 控制。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {K : Vec → ℝ} {t M : ℝ} {x : Torus}

/-- 逐分量保留二阶导数界，双旋度只有四项。 -/
theorem norm_laplacian_leray (hu : SmoothSlice u)
    (h : ∀ i j k, |partialX i (partialX j (fun y => u y k)) x| ≤ M) :
    ‖laplacianSlice (leray u) x‖ ≤ 4*√3 * M := by
  have hM := (abs_nonneg _).trans (h 0 0 0)
  rw [← neg_curlX_curlX hu,Pi.neg_apply,norm_neg]
  refine (Damped.norm_le_sqrt_three (by positivity : 0 ≤ (M+M)+(M+M)) ?_).trans_eq (by ring)
  intro i
  rw [curlX_apply,partialX_curlX_apply hu,partialX_curlX_apply hu]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sub _ _).trans (add_le_add (h _ _ _) (h _ _ _))
  · exact (abs_sub _ _).trans (add_le_add (h _ _ _) (h _ _ _))

theorem norm_laplacian_leray_vec (hu : SmoothSlice u)
    (h : ∀ i j, ‖partialSlice i (partialSlice j u) x‖ ≤ M) :
    ‖laplacianSlice (leray u) x‖ ≤ 4*√3 * M :=
  norm_laplacian_leray hu fun i j k =>
    (coord_le (partialSlice i (partialSlice j u) x) k).trans (h i j)

def profileTop (K : Vec → ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (fun y => ‖iteratedFDeriv ℝ n K y‖))

theorem le_profileTop (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (n : ℕ) (y : Vec) : ‖iteratedFDeriv ℝ n K y‖ ≤ profileTop K n := by
  have hc : HasCompactSupport (iteratedFDeriv ℝ n K) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans ((tsupport_iteratedFDeriv_subset n).trans hs))
  have h := (hc.comp_left (g := fun z => ‖z‖) norm_zero).isCompact_range
    (hK.continuous_iteratedFDeriv (by simp : (n : WithTop ℕ∞) ≤ ∞)).norm
  exact le_csSup h.bddAbove ⟨y,rfl⟩

theorem profileTop_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1)
    (n : ℕ) : 0 ≤ profileTop K n :=
  (norm_nonneg _).trans (le_profileTop hK hs n 0)

theorem profile_partial_two (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x z : Torus) (i j : Axis) :
    partialX i (partialX j (profile K t x)) z =
      (t^2)⁻¹ * profile (dir (axis i) (dir (axis j) K)) t x z := by
  have hd := contDiff_dir (axis j) hK
  have hs' := (tsupport_dir (axis j) K).trans hs
  rw [profile_partial ht ht' hK hs,
    partialX_const_mul (profile_smooth ht ht' hd hs' x),
    profile_partial ht ht' hd hs']
  dsimp only
  rw [← mul_assoc,← sq,inv_pow]

theorem profile_partial_two_le (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x z : Torus) (i j : Axis) :
    |partialX i (partialX j (profile K t x)) z| ≤ (t^2)⁻¹ * profileTop K 2 := by
  have hs' := (tsupport_dir (axis i) (dir (axis j) K)).trans ((tsupport_dir _ _).trans hs)
  rw [profile_partial_two ht ht' hK hs,profile_eq ht ht' hs',abs_mul,
    abs_of_pos (by positivity : 0 < (t^2)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    ((norm_dirs_unit hK (l := [axis i,axis j]) (by simp) _).trans (le_profileTop hK hs 2 _))
    (by positivity)

def bump (K : Vec → ℝ) (t : ℝ) (x : Torus) (v : Vec) : Slice :=
  fun z => profile K t x z • v

theorem bump_smooth (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    SmoothSlice (bump K t x v) := by
  intro i
  exact ContDiff.mul (profile_smooth ht ht' hK hs x) contDiff_const

theorem bump_bound (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) (z : Torus) :
    ‖laplacianSlice (leray (bump K t x v)) z‖ ≤
      4*√3 * ((t^2)⁻¹ * profileTop K 2 * ‖v‖) := by
  have hp := profile_smooth ht ht' hK hs x
  apply norm_laplacian_leray (bump_smooth ht ht' hK hs x v)
  intro i j k
  have he : (fun y => bump K t x v y k) = fun y => v k * profile K t x y := by
    funext y
    simp only [bump,PiLp.smul_apply,smul_eq_mul,mul_comm]
  rw [he,partialX_const_mul hp,partialX_const_mul (hp.partialX j),abs_mul,mul_comm]
  exact mul_le_mul (profile_partial_two_le ht ht' hK hs x z i j) (coord_le v k)
    (abs_nonneg _) (mul_nonneg (by positivity) (profileTop_nonneg hK hs _))

theorem integral_bump_sq (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    (∫ z, ‖bump K t x v z‖^2 ∂dx) = t^3 * (∫ y, ‖K y‖^2) * ‖v‖^2 := by
  simp only [bump,norm_smul,mul_pow,integral_mul_const,integral_profile_sq ht ht' hs]

theorem localScale_leray_bump (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) :
    localScale t (leray (bump K t x v)) ≤ profileL2 K * ‖v‖ := by
  unfold localScale
  refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (integral_norm_sq_leray_le (bump_smooth ht ht' hK hs x v))) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [integral_bump_sq ht ht' hs,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (by positivity), profileL2]
  field_simp

def projectedCost (K : Vec → ℝ) :=
  profileL2 weight * profileL2 K + 2*√3 * mass potential * profileTop K 2

theorem projectedCost_nonneg (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    0 ≤ projectedCost K :=
  add_nonneg (mul_nonneg (profileL2_nonneg _) (profileL2_nonneg _))
    (mul_nonneg (mul_nonneg (by positivity) (mass_nonneg _)) (profileTop_nonneg hK hs _))

theorem norm_leray_bump (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (v : Vec) (z : Torus) :
    ‖leray (bump K t x v) z‖ ≤ projectedCost K * ‖v‖ := by
  have hu := smooth_leray (bump_smooth ht ht' hK hs x v)
  refine (norm_slice_le_mean hu ht (fun y _ => bump_bound ht ht' hK hs x v y)).trans ?_
  have h₁ := norm_mean_le_sq ht ht' weight_smooth weight_tsupport.subset hu.continuous z
  have h₂ := mul_le_mul_of_nonneg_left (localScale_leray_bump ht ht' hK hs x v)
    (profileL2_nonneg weight)
  refine (add_le_add (h₁.trans h₂) le_rfl).trans_eq ?_
  unfold projectedCost
  field_simp
  ring
end CriticalNS.HarmonicMean
