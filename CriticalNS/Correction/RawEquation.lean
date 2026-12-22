module

public import CriticalNS.Correction.LambForm
public import CriticalNS.Correction.DampedLowEquation
public import CriticalNS.Correction.LocalSource
public import CriticalNS.Vortex.TensorRotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 5 节的原始残差。时间斜率先在投影前计算。只在无散零均值测试上使用压力消去，保留物理长度和黏性系数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped RealInnerProductSpace

variable {u w X Y : Slice} {D ν : ℝ} {F : Residual}

def momentum (D ν : ℝ) (u X : Slice) :=
  X - ν • physicalLaplace D u + physicalDiv D (outerTensor u u)

def compactMomentum (D ν : ℝ) (w Y : Slice) :=
  Y - ν • physicalLaplace D w + lamb D (leray w) (leray w)

theorem momentum_smooth (hu : SmoothSlice u) (hX : SmoothSlice X) (D ν : ℝ) :
    SmoothSlice (momentum D ν u X) :=
  (hX.sub ((smooth_physicalLaplace hu D).smul _)).add ((smooth_outerTensor hu hu).div.smul _)

theorem compactMomentum_smooth (hw : SmoothSlice w) (hY : SmoothSlice Y) (D ν : ℝ) :
    SmoothSlice (compactMomentum D ν w Y) :=
  (hY.sub ((smooth_physicalLaplace hw D).smul _)).add
    (lamb_smooth (smooth_leray hw) (smooth_leray hw) D)

theorem boxPair_leray (hD : 0 < D) (φ : SpatialTest) (hu : SmoothSlice u) :
    boxPair D φ (leray u) = boxPair D φ u := by
  rw [boxPair,boxPair,integral_boxVolume (inv_pos.mpr hD),integral_boxVolume (inv_pos.mpr hD)]
  have he (x y : Vec) : ⟪x,y⟫ = ⟪y,x⟫ := real_inner_comm _ _
  simp_rw [he (φ.val _)]
  rw [integral_inner_leray_eq hu (test_smooth φ) (test_mean_zero φ) (test_divergence_zero φ)]

theorem boxPair_smul (D : ℝ) (φ : SpatialTest) (u : Slice) (c : ℝ) :
    boxPair D φ (c • u) = c * boxPair D φ u := by
  simp only [boxPair, Pi.smul_apply, real_inner_smul_right, integral_const_mul]

theorem boxPair_gradient (hD : 0 < D) (φ : SpatialTest) {p : Torus → ℝ} (hp : SmoothScalar p) :
    boxPair D φ (gradientX p) = 0 := by
  rw [← boxPair_leray hD φ (smooth_gradientX hp),leray_gradientX hp]
  simp [boxPair]

theorem boxPair_square (hD : 0 < D) (φ : SpatialTest) (hu : SmoothSlice u)
    (hd : divergenceX u = 0) :
    boxPair D φ (physicalDiv D (outerTensor u u)) = boxPair D φ (lamb D u u) := by
  rw [physicalDiv_outer hu hu hd,advection_lamb hu,boxPair_add D φ (lamb_smooth hu hu _)
    ((smooth_gradientX (scalarProduct_smooth hu hu)).smul _),
    boxPair_smul,boxPair_gradient hD φ (scalarProduct_smooth hu hu),mul_zero,add_zero]

theorem boxPair_laplace (hD : 0 < D) (φ : SpatialTest) (hw : SmoothSlice w) :
    boxPair D φ (physicalLaplace D (leray w)) = boxPair D φ (physicalLaplace D w) := by
  rw [physicalLaplace,physicalLaplace,← leray_laplacianSlice hw,boxPair_smul,
    boxPair_smul,boxPair_leray hD φ (smooth_laplacianSlice hw)]

theorem raw_equation (hD : 0 < D) (hw : SmoothSlice w) (hY : SmoothSlice Y)
    (ν : ℝ) (φ : SpatialTest) :
    boxPair D φ (momentum D ν (leray w) (leray Y)) = boxPair D φ (compactMomentum D ν w Y) := by
  have hu := smooth_leray hw
  have hX := smooth_leray hY
  have hv := smooth_physicalLaplace hu D
  have hz := smooth_physicalLaplace hw D
  have hs : SmoothSlice (physicalDiv D (outerTensor (leray w) (leray w))) :=
    (smooth_outerTensor hu hu).div.smul _
  rw [momentum,compactMomentum,
    boxPair_add D φ (hX.sub (hv.smul _)) hs,
    boxPair_square hD φ hu (divergenceX_leray hw),
    boxPair_add D φ (hY.sub (hz.smul _)) (lamb_smooth hu hu _),
    boxPair_sub D φ hX (hv.smul _),boxPair_sub D φ hY (hz.smul _),
    boxPair_leray hD φ hY,boxPair_smul,boxPair_smul,boxPair_laplace hD φ hw]

def StepEquation (D ν : ℝ) (u X : Slice) (F : Residual) : Prop :=
  ∀ φ : SpatialTest, F φ = boxPair D φ (momentum D ν u X)

theorem StepEquation.raw (h : StepEquation D ν (leray w) (leray Y) F) (hD : 0 < D)
    (hw : SmoothSlice w) (hY : SmoothSlice Y) (φ : SpatialTest) :
    F φ = boxPair D φ (compactMomentum D ν w Y) :=
  (h φ).trans (raw_equation hD hw hY ν φ)


theorem laplace_off {r : ℝ} (hs : ∀ x, r < flatDist x 0 → w x = 0)
    (D : ℝ) (x : Torus) (hx : r < flatDist x 0) : physicalLaplace D w x = 0 := by
  have h : laplacianSlice w x = 0 := by
    rw [laplacianSlice,Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => partialSlice_outside (partialSlice_outside hs j) j x hx
  rw [physicalLaplace,Pi.smul_apply,h,smul_zero]

theorem compactMomentum_off {r : ℝ} (hw : SmoothSlice w)
    (hs : ∀ x, r < flatDist x 0 → w x = 0) (ht : ∀ x, r < flatDist x 0 → Y x = 0)
    (D ν : ℝ) (x : Torus) (hx : r < flatDist x 0) : compactMomentum D ν w Y x = 0 := by
  have hz (u : Vec) : crossVec 0 u = 0 := by
    ext i
    simp [Bogovskii.cross_coord]
  rw [compactMomentum,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,ht x hx,laplace_off hs D x hx,
    lamb,curlX_leray hw,curlX_outside hs x hx,hz,smul_zero,smul_zero,sub_zero,zero_add]

theorem StepEquation.localAt (h : StepEquation D ν (leray w) (leray Y) F)
    (hD : 0 < D) (hw : SmoothSlice w) (hY : SmoothSlice Y) {r : ℝ}
    (hs : ∀ x, r < flatDist x 0 → w x = 0)
    (ht : ∀ x, r < flatDist x 0 → Y x = 0) : LocalResidualAt r F := by
  intro φ ψ he
  rw [h.raw hD hw hY φ,h.raw hD hw hY ψ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : flatDist x 0 ≤ r
  · rw [he x hx]
  rw [compactMomentum_off hw hs ht _ _ x (lt_of_not_ge hx),inner_zero_right,inner_zero_right]

theorem StepEquation.zero (h : StepEquation D ν (leray w) (leray Y) F) (hD : 0 < D)
    (hw : SmoothSlice w) (hY : SmoothSlice Y) (hs : w = 0) (ht : Y = 0) : F = 0 := by
  ext φ
  have he : LocalResidualAt (-1) F :=
    h.localAt hD hw hY (fun x _ => congrFun hs x) (fun x _ => congrFun ht x)
  exact (he φ 0 (fun x hx => False.elim (by linarith [flatDist_nonneg x 0]))).trans (map_zero F)


end CriticalNS.Scheme
