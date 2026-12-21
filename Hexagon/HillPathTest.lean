module

public import Hexagon.PathTorus

/-! 缩放环面上理想脉冲的原始测度恒等式，测试向量场允许有散度与非零均值。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open MeasureTheory Set Hexagon.Fourier Chart Rotations
open scoped RealInnerProductSpace ContDiff

variable {a b : ℝ} {A : ℝ → ℝ} {X : ℝ → Vec} {ξ : Vec} {φ : Slice}

def orbitTest (D : ℝ) (y : Torus) (φ : Slice) (x : Vec) : Vec :=
  φ (y + scaledWrap D⁻¹ x)

theorem orbitTest_lift (D : ℝ) (y : Torus) (φ : Slice) :
    orbitTest D y φ = (φ ∘ wrap) ∘ (fun x => rep y + D⁻¹ • x) := by
  ext x
  simp [orbitTest, wrap_add, wrap_rep, scaledWrap]

theorem orbitTest_smooth (hφ : SmoothSlice φ) (D : ℝ) (y : Torus) :
    ContDiff ℝ ∞ (orbitTest D y φ) := by
  have h : ContDiff ℝ ∞ (φ ∘ wrap) :=
    ContDiff.comp (g := fun v => φ (project v)) hφ.contDiff PiLp.contDiff_ofLp
  rw [orbitTest_lift]
  exact h.comp (contDiff_const.add (contDiff_id.const_smul _))

theorem orbitTest_gradient (hφ : SmoothSlice φ) (D : ℝ) (y : Torus) (x : Vec) :
    testMatrix (fderiv ℝ (orbitTest D y φ) x) = spatialGradient D φ (y + scaledWrap D⁻¹ x) := by
  have h : ContDiff ℝ ∞ (φ ∘ wrap) :=
    ContDiff.comp (g := fun v => φ (project v)) hφ.contDiff PiLp.contDiff_ofLp
  have hF : HasFDerivAt (fun z : Vec => rep y + D⁻¹ • z)
      (D⁻¹ • ContinuousLinearMap.id ℝ Vec) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul D⁻¹).const_add (rep y)
  rw [orbitTest_lift, (((h.differentiable (by simp)) _).hasFDerivAt.comp x hF).fderiv]
  ext j : 1
  simp only [testMatrix, WithLp.ofLp_toLp, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul,
    fderiv_wrap_axis hφ, wrap_add, wrap_rep, spatialGradient_apply, scaledWrap]

theorem orbitPath_eq_div (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    (D m : ℝ) (y : Torus) (hφ : SmoothSlice φ) :
    vectorPairing (impulseMeasure hab (orbitPath D y X) A ξ m) φ =
      vectorPairing (pathStress hab (orbitPath D y X) A ξ m) (-spatialGradient D φ) := by
  have ht := orbitTest_smooth hφ D y
  have hf := impulse_eq_div hab hX hA ha hb m (ht.of_le (by simp))
  have hc := ht.continuous_fderiv (by simp)
  have hm : Continuous (fun x => -testMatrix (fderiv ℝ (orbitTest D y φ) x)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Axis => Vec)).comp (continuous_pi fun j =>
      hc.clm_apply (continuous_const (y := Hill.axis j)))).neg
  rw [impulseMeasure_pair hab (motion_continuous hX) hA ξ m ht.continuous,
    pathStress_pair hab (motion_continuous hX) hA ξ m hm] at hf
  rw [impulseMeasure_pair hab (orbitPath_continuous hX D y) hA ξ m hφ.continuous,
    pathStress_pair hab (orbitPath_continuous hX D y) hA ξ m (continuous_spatialGradient D hφ).neg]
  simp_rw [orbitTest_gradient hφ] at hf
  exact hf

end Hexagon.Pulse
