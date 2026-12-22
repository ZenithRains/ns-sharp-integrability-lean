module

public import CriticalNS.Correction.BogovskiiCurlJet
public import CriticalNS.Correction.UnitCurlGap
public import CriticalNS.Vortex.BogovskiiCoords
public import CriticalNS.Vortex.SliceMass
import Mathlib.Tactic.Positivity

/-! 单位环面的线段旋度转置。紧支撑提升及周期化在任意阶保持质量。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open Set Metric MeasureTheory Chart Bogovskii
open scoped Real ContDiff

variable {b r : ℝ} {u : Slice}

theorem partialsSlice_outside (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis) :
    ∀ x, b < flatDist x 0 → partialsSlice js u x = 0 := by
  intro x hx
  ext i
  rw [partialsSlice_apply,partials_outside (component_outside hs i) js x hx,PiLp.zero_apply]

theorem dirs_compactVectorLift (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (l : List Axis) :
    dirs (l.map Hill.axis) (compactVectorLift u) = compactVectorLift (partialsSlice l u) := by
  ext x i
  rw [← congrFun (dirs_coord (compactVectorLift_smooth hb hu hs) _ i) x]
  change dirs _ (compactLift (fun y => u y i)) x = compactLift (fun y => partialsSlice l u y i) x
  rw [← coordDerivs_eq_dirs,coordDerivs_compactLift hb (hu i) (component_outside hs i)]
  simp only [partialsSlice_apply]

theorem mass_dirs_compactVectorLift (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (l : List Axis) :
    mass (dirs (l.map Hill.axis) (compactVectorLift u)) = sliceMass l u := by
  rw [dirs_compactVectorLift hb hu hs,compactVectorLift_mass hb (partialsSlice_outside hs l)]
  rfl

theorem norm_dirs_compactVectorLift (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (l : List Axis) (x : Vec) :
    ‖dirs (l.map Hill.axis) (compactVectorLift u) x‖ ≤ ‖partialsSlice l u (wrap x)‖ := by
  rw [dirs_compactVectorLift hb hu hs,compactVectorLift_apply]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem unitCurlAdj_jet_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (js : List Axis) (N : ℕ → ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length → sliceMass ks u ≤ N ks.length) :
    sliceMass js (unitCurlAdj hr u) ≤ curlJetCost r curlMassFactor N js.length := by
  have hc := compactVectorLift_smooth hb hu hs
  have hv := compactVectorLift_support hs
  have ht := curlAdj_lift_support hr h₀ hs
  have hg := contDiff_curlAdj (density_smooth hr) hc (density_tsupport hr).subset hv
  rw [sliceMass,unitCurlAdj_eq_period hr h₀ hb hs,partialsSlice_period_mass hb ht hg,
    coordDerivs_eq_dirs]
  refine (mass_curlAdj_on axes_norm_le hr hc (hv.trans (closedBall_subset_closedBall hbr))
    (map_axes_mem js) N ?_).trans_eq (by rw [List.length_map])
  intro l hl he
  obtain ⟨ks,rfl⟩ := list_axes_map l he
  simp only [List.length_map] at hl
  rw [mass_dirs_compactVectorLift hb hu hs,List.length_map]
  exact hN ks hl

theorem unitCurlAdj_jet_point (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (js : List Axis) (N : ℕ → ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x, ‖partialsSlice ks u x‖ ≤ N ks.length)
    (x : Torus) :
    ‖partialsSlice js (unitCurlAdj hr u) x‖ ≤ curlJetCost r curlTopFactor N js.length := by
  have hc := compactVectorLift_smooth hb hu hs
  have hv := compactVectorLift_support hs
  have ht := curlAdj_lift_support hr h₀ hs
  have hg := contDiff_curlAdj (density_smooth hr) hc (density_tsupport hr).subset hv
  rw [unitCurlAdj_eq_period hr h₀ hb hs,partialsSlice_period hb ht hg,
    period_eq_rep hb ((support_coordDerivs _ _).trans ht),coordDerivs_eq_dirs]
  refine (norm_curlAdj_on axes_norm_le hr hc (hv.trans (closedBall_subset_closedBall hbr))
    (map_axes_mem js) N ?_ (rep x)).trans_eq (by rw [List.length_map])
  intro l hl he y
  obtain ⟨ks,rfl⟩ := list_axes_map l he
  simp only [List.length_map] at hl
  rw [List.length_map]
  exact (norm_dirs_compactVectorLift hb hu hs ks y).trans (hN ks hl _)

end CriticalNS.Fourier
