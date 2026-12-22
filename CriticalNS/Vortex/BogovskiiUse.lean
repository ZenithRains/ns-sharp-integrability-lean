module

public import CriticalNS.Vortex.BogovskiiKernel
public import CriticalNS.Transport.RadialKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 第五节。无奇异核的支撑、三维归一化与非零均值修正。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set MeasureTheory Metric
open scoped ContDiff

variable {d : ℕ} {w f : EuclideanSpace ℝ (Fin d) → ℝ}

theorem segJoin_subset_convex {K L U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : Convex ℝ U) (hK : K ⊆ U) (hL : L ⊆ U) :
    segJoin K L ⊆ U := by
  rintro _ ⟨⟨⟨x, y⟩, t⟩, ⟨⟨hx, hy⟩, ht⟩, rfl⟩
  exact hU (hK hx) (hL hy) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem tsupport_bogovskiiOp_subset (hw : HasCompactSupport w) (hf : HasCompactSupport f) :
    tsupport (bogovskiiOp w f) ⊆ segJoin (tsupport f) (tsupport w) := by
  refine closure_minimal ?_ (isCompact_segJoin hf hw).isClosed
  intro x hx
  by_contra h
  have h' : x ∉ segJoin (tsupport w) (tsupport f) := by rwa [segJoin_comm]
  have ha : bogovskiiA f w x = 0 := not_not.mp (mt (@support_bogovskiiA_subset d f w x) h)
  have hb : bogovskiiA w f x = 0 := not_not.mp (mt (@support_bogovskiiA_subset d w f x) h')
  exact hx (by rw [bogovskiiOp_apply, ha, hb, sub_self])

theorem compact_bogovskiiOp (hw : HasCompactSupport w) (hf : HasCompactSupport f) :
    HasCompactSupport (bogovskiiOp w f) :=
  (isCompact_segJoin hf hw).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_bogovskiiOp_subset hw hf)

theorem tsupport_bogovskiiOp_subset_convexHull (hw : HasCompactSupport w)
    (hf : HasCompactSupport f) :
    tsupport (bogovskiiOp w f) ⊆ convexHull ℝ (tsupport f ∪ tsupport w) :=
  (tsupport_bogovskiiOp_subset hw hf).trans (segJoin_subset_convex (convex_convexHull _ _)
    (subset_union_left.trans (subset_convexHull _ _))
    (subset_union_right.trans (subset_convexHull _ _)))

theorem contDiff_bogovskiiOp (hw : ContDiff ℝ ∞ w) (hsw : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (hsf : HasCompactSupport f) :
    ContDiff ℝ ∞ (bogovskiiOp w f) :=
  (contDiff_bogovskiiA hf hw.continuous hsw).sub (contDiff_bogovskiiA hw hf.continuous hsf)

variable {R : ℝ}

/-- 核的半径取 R/16，闭支撑严格包含在 B(0,R/8) 内。 -/
def density (hR : 0 < R) : Vec → ℝ :=
  (Hill.bump (show 0 < R / 16 by positivity)).normed volume

theorem density_smooth (hR : 0 < R) : ContDiff ℝ ∞ (density hR) :=
  (Hill.bump _).contDiff_normed (n := ⊤)

theorem density_nonneg (hR : 0 < R) (x : Vec) : 0 ≤ density hR x :=
  (Hill.bump _).nonneg_normed x

theorem density_unit (hR : 0 < R) : (∫ x, density hR x) = 1 :=
  (Hill.bump _).integral_normed

theorem density_compact (hR : 0 < R) : HasCompactSupport (density hR) :=
  (Hill.bump _).hasCompactSupport_normed

theorem density_support (hR : 0 < R) : tsupport (density hR) ⊆ ball 0 (R / 8) := by
  rw [density, tsupport, Hill.Kernel.support_normed_eq, closure_ball _ (ne_of_gt (Hill.bump _).rOut_pos)]
  exact closedBall_subset_ball (show R / 16 < R / 8 by linarith)

theorem density_radial (hR : 0 < R) (g : Vec ≃ₗᵢ[ℝ] Vec) (x : Vec) :
    density hR (g x) = density hR x :=
  Hill.bump_normed_isometry _ g x

theorem density_rescale (hR : 0 < R) (x : Vec) :
    density hR x = (R ^ 3)⁻¹ * density zero_lt_one (R⁻¹ • x) := by
  rw [density, density, Hill.normed_dilation, Hill.normed_dilation, smul_smul, ← mul_assoc]
  congr 1
  · field_simp
  · congr 2
    field_simp

theorem div_normalized (hR : 0 < R) {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (bogovskiiOp (density hR) g) x).toLinearMap =
      g x - density hR x * ∫ z, g z := by
  rw [trace_fderiv_bogovskiiOp (d := 3) (by decide) (density_smooth hR) (density_compact hR)
    hg hs, density_unit, mul_one]

theorem support_normalized (hR : 0 < R) {g : Vec → ℝ} (hs : tsupport g ⊆ ball 0 R) :
    tsupport (bogovskiiOp (density hR) g) ⊆ ball 0 R := by
  have hc : HasCompactSupport g :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport g)
      (hs.trans ball_subset_closedBall)
  exact (tsupport_bogovskiiOp_subset (density_compact hR) hc).trans
    (segJoin_subset_convex (convex_ball _ _) hs
      ((density_support hR).trans (ball_subset_ball (by linarith))))

end CriticalNS.Bogovskii
