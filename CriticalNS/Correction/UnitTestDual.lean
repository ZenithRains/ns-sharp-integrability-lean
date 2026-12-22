module

public import CriticalNS.Correction.UnitTest
import Mathlib.Tactic.Ring

/-! 局域算子的转置与投影。配对公式先对一般光滑场证明。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set MeasureTheory Metric Chart Bogovskii
open scoped RealInnerProductSpace

variable {r b : ℝ} {χ : Torus → ℝ} {φ u v : Slice}

theorem integral_local_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec → E} (hb : b < 1/2) (hg : ∀ y, b < ‖y‖ → g y = 0) :
    (∫ x, g (rep x) ∂dx) = ∫ y, g y := by
  rw [integral_rep]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact hg y (lt_of_lt_of_le hb (le_of_not_gt fun h => hy (cube_of_norm_lt h)))

theorem integral_unitCurlAdj (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (hφ : SmoothSlice φ) :
    (∫ x, ⟪φ x,unitCurlAdj hr u x⟫ ∂dx) =
      ∫ x, ⟪u x,curlLift (density hr) (φ ∘ wrap) (rep x)⟫ ∂dx := by
  let F := compactVectorLift u
  let U := curlAdj (density hr) F
  let V := curlLift (density hr) (φ ∘ wrap)
  have hF : tsupport F ⊆ closedBall 0 b := compactVectorLift_support hs
  have hU : tsupport U ⊆ closedBall 0 b := curlAdj_lift_support hr h₀ hs
  have hL := integral_local_rep (g := fun y => ⟪φ (wrap y), U y⟫) hb (by
    intro y hy
    have h : y ∉ tsupport U := fun hm => hy.not_ge (by
      simpa only [mem_closedBall,dist_zero_right] using hU hm)
    rw [image_eq_zero_of_notMem_tsupport h,inner_zero_right])
  have hR := integral_local_rep (g := fun y => ⟪F y,V y⟫) hb (by
    intro y hy
    have h : y ∉ tsupport F := fun hm => hy.not_ge (by
      simpa only [mem_closedBall,dist_zero_right] using hF hm)
    rw [image_eq_zero_of_notMem_tsupport h,inner_zero_left])
  simp only [wrap_rep] at hL
  have he (x : Torus) : F (rep x) = u x := compactVectorLift_rep hb hs x
  simp only [he] at hR
  simp_rw [unitCurlAdj_eq_rep hr h₀ hb hs]
  exact hL.trans ((integral_curlAdj (density_smooth hr) (compactVectorLift_smooth hb hu hs)
    (density_tsupport hr).subset hF (smooth_slice_wrap hφ)).trans hR.symm)

theorem cross_inner_cyclic (u v w : Vec) :
    ⟪crossVec u v,w⟫ = ⟪u,crossVec v w⟫ := by
  simp [PiLp.inner_apply, Axis, Fin.sum_univ_three, crossVec, crossProduct]
  ring

theorem integral_unitLocal (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (hφ : SmoothSlice φ) :
    (∫ x, ⟪unitLocal hr χ u x, φ x⟫ ∂dx) = ∫ x, ⟪u x, unitTest hr χ φ x⟫ ∂dx := by
  let V := curlLift (density hr) (φ ∘ wrap)
  have hχu : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  have hχφ : SmoothSlice (fun x => χ x • φ x) := fun i => ContDiff.mul hχ (hφ i)
  have hA := cutoffCross_smooth hχ hu
  have hB := cutoffCross_outside hc u
  have hC := unitCurlAdj_smooth hr h₀ hb hA hB
  have hD : SmoothSlice (fun x => crossVec (gradientX χ x) (V (rep x))) := by
    have h := (unitTest_smooth hr hb hχ hc hφ).sub hχφ
    simpa only [show unitTest hr χ φ - (fun x => χ x • φ x) =
        (fun x => crossVec (gradientX χ x) (V (rep x))) from
      funext fun x => by rw [Pi.sub_apply,unitTest,add_sub_cancel_left]] using h
  simp only [unitLocal,unitTest,inner_add_left,inner_add_right]
  rw [integral_add (integrable_inner_slice hχu hφ) (integrable_inner_slice hC hφ),
    integral_add (integrable_inner_slice hu hχφ) (integrable_inner_slice hu hD)]
  congr 1
  · simp only [real_inner_smul_left,real_inner_smul_right]
  · simp_rw [real_inner_comm _ (unitCurlAdj _ _ _)]
    rw [integral_unitCurlAdj hr h₀ hb hA hB hφ]
    simp only [cutoffCross,cross_inner_cyclic,V]

theorem eq_of_inner_slice (hu : SmoothSlice u) (hv : SmoothSlice v)
    (h : ∀ φ : Slice, SmoothSlice φ →
      (∫ x, ⟪u x,φ x⟫ ∂dx) = ∫ x, ⟪v x,φ x⟫ ∂dx) : u = v := by
  have hd := hu.sub hv
  have hi : (∫ x, ‖(u - v) x‖ ^ 2 ∂dx) = 0 := by
    simp only [← real_inner_self_eq_norm_sq]
    have he (x : Torus) : ⟪(u-v) x,(u-v) x⟫ =
        ⟪u x,(u-v) x⟫ - ⟪v x,(u-v) x⟫ := inner_sub_left _ _ _
    simp_rw [he]
    rw [integral_sub (integrable_inner_slice hu hd) (integrable_inner_slice hv hd),h _ hd,sub_self]
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_norm_sq_slice hd)).mp hi
  apply sub_eq_zero.mp
  have hz : u - v =ᵐ[dx] (0 : Slice) := by
    filter_upwards [ha] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  exact Measure.eq_of_ae_eq hz hd.continuous continuous_const

theorem leray_unitLocal_leray (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) :
    leray (unitLocal hr χ (leray u)) = leray (unitLocal hr χ u) := by
  have hL := unitLocal_smooth hr h₀ hb hχ hc (smooth_leray hu)
  have hR := unitLocal_smooth hr h₀ hb hχ hc hu
  refine eq_of_inner_slice (smooth_leray hL) (smooth_leray hR) (fun φ hφ => ?_)
  have hv := smooth_leray hφ
  have hd := divergenceX_leray hφ
  rw [integral_inner_leray_self_adjoint hL hφ, integral_inner_leray_self_adjoint hR hφ,
    integral_unitLocal hr h₀ hb hχ hc (smooth_leray hu) hv,integral_unitLocal hr h₀ hb hχ hc hu hv,
    integral_inner_leray_eq hu (unitTest_smooth hr hb hχ hc hv)
      (unitTest_integral hr hb hχ hc hv hd) (unitTest_divergence hr hb hχ hc hv hd)]

theorem unitCurlAdj_zero (hr : 0 < r) : unitCurlAdj hr 0 = 0 := by
  simpa only [zero_smul] using unitCurlAdj_smul hr 0 0

theorem unitLocal_of_support (hr : 0 < r)
    (h : ∀ x, u x ≠ 0 → χ x = 1 ∧ gradientX χ x = 0) : unitLocal hr χ u = u := by
  have he : cutoffCross χ u = 0 := by
    funext x
    rw [cutoffCross,← crossL_apply]
    by_cases hz : u x = 0
    · rw [hz,map_zero]
      rfl
    · rw [(h x hz).2,map_zero]
      rfl
  funext x
  rw [unitLocal,he,unitCurlAdj_zero,Pi.zero_apply,add_zero]
  by_cases hz : u x = 0
  · rw [hz,smul_zero]
  · rw [(h x hz).1,one_smul]

theorem unitLocal_inside (hr : 0 < r) {a : ℝ}
    (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hs : ∀ x, a ≤ flatDist x 0 → u x = 0) : unitLocal hr χ u = u := by
  refine unitLocal_of_support hr (fun x hx => ?_)
  have h := lt_of_not_ge (fun he => hx (hs x he))
  exact ⟨hi x h,gradientX_inside hi h⟩

theorem leray_unitLocal_inside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    {a : ℝ} (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hu : SmoothSlice u) (hs : ∀ x, a ≤ flatDist x 0 → u x = 0) :
    leray (unitLocal hr χ (leray u)) = leray u := by
  rw [leray_unitLocal_leray hr h₀ hb hχ hc hu,unitLocal_inside hr hi hs]

theorem curlX_outside (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus)
    (hx : b < flatDist x 0) : curlX u x = 0 := by
  ext i
  rw [curlX_apply,partialX_outside (component_outside hs _) hx,
    partialX_outside (component_outside hs _) hx,sub_zero]
  rfl

theorem curlX_leray_unitLocal_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (x : Torus) (hx : b < flatDist x 0) :
    curlX (leray (unitLocal hr χ u)) x = 0 := by
  rw [curlX_leray (unitLocal_smooth hr h₀ hb hχ hc hu)]
  exact curlX_outside (unitLocal_outside hr h₀ hb hc u) x hx

theorem eq_on_flat_closedBall {a : ℝ} (ha : 0 < a)
    {E : Type*} [TopologicalSpace E] [T2Space E] {f g : Torus → E}
    (hf : Continuous f) (hg : Continuous g) (hi : ∀ x, flatDist x 0 < a → f x = g x)
    (x : Torus) (hx : flatDist x 0 ≤ a) : f x = g x := by
  have h : ball (0 : Vec) a ⊆ {y | f (wrap y) = g (wrap y)} := by
    intro y hy
    apply hi
    have he := Rotations.flatDist_wrap_le y 0
    rw [wrap_zero] at he
    exact he.trans_lt (mem_ball.mp hy)
  have hc := closure_minimal h (isClosed_eq (hf.comp wrap_continuous) (hg.comp wrap_continuous))
  rw [closure_ball _ ha.ne'] at hc
  have hy : rep x ∈ closedBall (0 : Vec) a := by
    rw [mem_closedBall,dist_zero_right,rep_norm]
    exact hx
  simpa only [wrap_rep] using (show f (wrap (rep x)) = g (wrap (rep x)) from hc hy)

theorem cutoff_closed_inside {a : ℝ} (ha : 0 < a) (hχ : SmoothScalar χ)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1) (x : Torus) (hx : flatDist x 0 ≤ a) :
    χ x = 1 ∧ gradientX χ x = 0 :=
  ⟨eq_on_flat_closedBall ha hχ.continuous continuous_const hi x hx,
   eq_on_flat_closedBall ha (smooth_gradientX hχ).continuous continuous_const
     (fun _ hy => gradientX_inside hi hy) x hx⟩

theorem unitTest_closed_inside (hr : 0 < r) {a : ℝ} (ha : 0 < a)
    (hχ : SmoothScalar χ) (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (φ : Slice) (x : Torus) (hx : flatDist x 0 ≤ a) : unitTest hr χ φ x = φ x := by
  obtain ⟨hv,hg⟩ := cutoff_closed_inside ha hχ hi x hx
  rw [unitTest,hv,one_smul,hg,← crossL_apply,map_zero]
  exact add_zero _

theorem unitLocal_closed_inside (hr : 0 < r) {a : ℝ} (ha : 0 < a)
    (hχ : SmoothScalar χ) (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hs : ∀ x, a < flatDist x 0 → u x = 0) : unitLocal hr χ u = u :=
  unitLocal_of_support hr fun x hx =>
    cutoff_closed_inside ha hχ hi x (le_of_not_gt fun he => hx (hs x he))

theorem leray_unitLocal_closed_inside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    {a : ℝ} (ha : 0 < a) (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hu : SmoothSlice u) (hs : ∀ x, a < flatDist x 0 → u x = 0) :
    leray (unitLocal hr χ (leray u)) = leray u := by
  rw [leray_unitLocal_leray hr h₀ hb hχ hc hu,unitLocal_closed_inside hr ha hχ hi hs]
end CriticalNS.Fourier
