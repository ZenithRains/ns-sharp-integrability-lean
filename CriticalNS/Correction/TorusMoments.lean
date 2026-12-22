module

public import CriticalNS.Correction.UnitTestDual

/-!
局域球上的一阶矩。坐标分支 rep 在基本胞边缘有跳跃，
只在紧支撑因子相乘后作微分。无散场的 Laplacian 消去仿射矩只需涡量支撑。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric
open scoped Real ContDiff

variable {b : ℝ} {f : Torus → ℝ} {u : Slice}

def coordProduct (i : Axis) (f : Torus → ℝ) (x : Torus) : ℝ := rep x i * f x

theorem coordProduct_lift (i : Axis) :
    compactLift (coordProduct i f) = fun y => y i * compactLift f y := by
  funext y
  by_cases hy : ‖y‖ < 1/2
  · simp only [compactLift, ite_eq_left hy, coordProduct, rep_wrap (cube_of_norm_lt hy)]
  · simp only [compactLift, ite_eq_right hy, mul_zero]

theorem coordProduct_outside (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis)
    (x : Torus) (hx : b < flatDist x 0) : coordProduct i f x = 0 := by
  rw [coordProduct, hs x hx, mul_zero]

theorem coordProduct_lift_smooth (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis) :
    ContDiff ℝ ∞ (compactLift (coordProduct i f)) := by
  rw [coordProduct_lift]
  exact (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.mul (compactLift_smooth hb hf hs)

theorem smooth_coordProduct (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis) :
    SmoothScalar (coordProduct i f) := by
  rw [← compactLift_period hb (coordProduct_outside hs i)]
  exact contDiff_local_period hb (compactLift_support (coordProduct_outside hs i))
    (coordProduct_lift_smooth hb hf hs i)

theorem partialX_coordProduct (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i j : Axis) (x : Torus) :
    partialX j (coordProduct i f) x =
      coordProduct i (partialX j f) x + f x * Hill.axis j i := by
  rw [← compactLift_period hb (coordProduct_outside hs i),
    partialX_local_period hb (compactLift_support (coordProduct_outside hs i))
      (coordProduct_lift_smooth hb hf hs i), coordProduct_lift]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := L.hasFDerivAt.mul
    (((compactLift_smooth hb hf hs).differentiable (by simp) (rep x)).hasFDerivAt)
  change fderiv ℝ ((L : Vec → ℝ) * compactLift f) (rep x) (Hill.axis j) = _
  rw [h.fderiv]
  change rep x i * dir (Hill.axis j) (compactLift f) (rep x) +
    compactLift f (rep x) * Hill.axis j i = _
  rw [dir_compactLift hb hf hs, compactLift_rep hb (fun y hy => partialX_outside hs hy j),
    compactLift_rep hb hs, coordProduct]

theorem integral_coordProduct_partialX (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i j : Axis) :
    (∫ x, coordProduct i (partialX j f) x ∂dx) = -(∫ x, f x ∂dx) * Hill.axis j i := by
  have h := integral_partialX_zero (smooth_coordProduct hb hf hs i) j
  have hi := ((smooth_coordProduct hb (hf.partialX j)
    (fun y hy => partialX_outside hs hy j) i).memLp 1).integrable le_rfl
  have hj := ((hf.memLp 1).integrable le_rfl).mul_const (Hill.axis j i)
  simp_rw [partialX_coordProduct hb hf hs] at h
  rw [integral_add hi hj, integral_mul_const] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h

theorem smooth_coord_slice (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (i : Axis) :
    SmoothSlice (fun x => rep x i • u x) :=
  fun j => smooth_coordProduct hb (hu j) (component_outside hs j) i

theorem integral_component_of_zero (hu : Integrable u dx) (hz : (∫ x, u x ∂dx) = 0) (i : Axis) :
    (∫ x, u x i ∂dx) = 0 := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change (∫ x, L (u x) ∂dx) = 0
  rw [L.integral_comp_comm hu, hz, map_zero]

theorem integral_coord_curlX (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (hz : (∫ x, u x ∂dx) = 0) (i : Axis) :
    (∫ x, rep x i • curlX u x ∂dx) = 0 := by
  have h (j l : Axis) := integral_coordProduct_partialX hb (hu j) (component_outside hs j) i l
  have hi (j l : Axis) := ((smooth_coordProduct hb ((hu j).partialX l)
    (fun _ hx => partialX_outside (component_outside hs j) hx l) i).memLp 1).integrable le_rfl
  have he (j l : Axis) :
      (∫ x, coordProduct i (partialX l (fun y => u y j)) x ∂dx) = 0 := by
    rw [h j l, integral_component_of_zero hu.integrable hz j, neg_zero, zero_mul]
  ext j
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  change L (∫ x, rep x i • curlX u x ∂dx) = 0
  rw [← L.integral_comp_comm (smooth_coord_slice hb (smooth_curlX hu) (curlX_outside hs) i).integrable]
  change (∫ x, rep x i * curlX u x j ∂dx) = 0
  simp_rw [curlX_apply, mul_sub]
  change (∫ x, coordProduct i (partialX (j+1) (fun y => u y (j+2))) x -
    coordProduct i (partialX (j+2) (fun y => u y (j+1))) x ∂dx) = 0
  rw [integral_sub (hi _ _) (hi _ _), he, he, sub_zero]

theorem laplacianSlice_eq_neg_curl (hu : SmoothSlice u) (hd : divergenceX u = 0) :
    laplacianSlice u = -curlX (curlX u) := by
  rw [curlX_curlX hu, hd, gradientX_zero, zero_sub, neg_neg]

theorem laplacianSlice_outside (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (hs : ∀ x, b < flatDist x 0 → curlX u x = 0)
    (x : Torus) (hx : b < flatDist x 0) : laplacianSlice u x = 0 := by
  rw [laplacianSlice_eq_neg_curl hu hd, Pi.neg_apply, curlX_outside hs x hx, neg_zero]

theorem integral_laplacianSlice (hu : SmoothSlice u) :
    (∫ x, laplacianSlice u x ∂dx) = 0 := by
  simp_rw [laplacianSlice, Finset.sum_apply]
  rw [integral_finsetSum _ (fun j _ =>
    (smooth_partialSlice (smooth_partialSlice hu j) j).integrable)]
  exact Finset.sum_eq_zero fun j _ => integral_partialSlice (smooth_partialSlice hu j) j

theorem integral_coord_laplacianSlice (hb : b < 1/2) (hu : SmoothSlice u)
    (hd : divergenceX u = 0) (hs : ∀ x, b < flatDist x 0 → curlX u x = 0) (i : Axis) :
    (∫ x, rep x i • laplacianSlice u x ∂dx) = 0 := by
  simp_rw [laplacianSlice_eq_neg_curl hu hd, Pi.neg_apply, smul_neg, integral_neg,
    integral_coord_curlX hb (smooth_curlX hu) hs (integral_curlX hu), neg_zero]

end CriticalNS.Fourier
