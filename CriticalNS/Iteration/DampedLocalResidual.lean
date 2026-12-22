module

public import CriticalNS.Iteration.DampedGatedLayer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 局域化后的动量方程

旧残差和理想脉冲分别先低通后局域化。修正误差只作局域化。
对流项由双线性叠加，二次项使用总场的张量平方。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations CriticalNS.Scheme MeasureTheory Set
open scoped Real

variable {D R ℓ ν g : ℝ} {u v z w X Z W y : Slice} {A F G T : Residual}

namespace Fourier

def localResidual (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hℓ : 0 < ℓ)
    (g : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hy : SmoothSlice y) (F G T : Residual) : Residual :=
  let C := gatedLayer n hR hD g
  (-C (lowResidual hℓ F)) - C (lowResidual hℓ G) + C T +
    sliceResidual D hy + advectionCommutator n hR hD hv hz hw +
    stressResidual D (smooth_outerTensor hw hw) -
    C (stressResidual D (smooth_outerTensor hz hz))

theorem rawMomentum_box (D ν : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hZ : SmoothSlice Z) (φ : SpatialTest) :
    boxPair D φ (rawMomentum D ν v z Z) =
      boxPair D φ (Z - ν • physicalLaplace D z) +
        stressResidual D (smooth_advectiveStress hv hz) φ +
        stressResidual D (smooth_outerTensor hz hz) φ := by
  have ha := smooth_advectiveStress hv hz
  have hb := smooth_outerTensor hz hz
  have ha' : SmoothSlice (physicalDiv D (advectiveStress v z)) := ha.div.smul D⁻¹
  have hb' : SmoothSlice (physicalDiv D (outerTensor z z)) := hb.div.smul D⁻¹
  rw [rawMomentum,physicalDiv_add ha hb,
    boxPair_add D φ (hZ.sub ((smooth_physicalLaplace hz D).smul ν))
      (ha'.add hb'),boxPair_add D φ ha' hb',
    boxPair_Div D φ ha,boxPair_Div D φ hb,add_assoc]

theorem rawMomentum_residual (D ν : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hZ : SmoothSlice Z) (hℓ : 0 < ℓ)
    (h : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v z Z) =
      -lowResidual hℓ F φ - lowResidual hℓ G φ + T φ) :
    sliceResidual D (hZ.sub ((smooth_physicalLaplace hz D).smul ν)) =
      -lowResidual hℓ F - lowResidual hℓ G + T -
        stressResidual D (smooth_advectiveStress hv hz) -
        stressResidual D (smooth_outerTensor hz hz) := by
  ext φ
  simp only [sliceResidual_apply,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.add_apply]
  rw [← h φ,rawMomentum_box D ν hv hz hZ]
  abel

theorem linear_projected_residual (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (g : ℝ)
    (hu : SmoothSlice u) (hy : SmoothSlice y)
    (hl : X = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (fun x => g * layerCut n D R 13 17 x) u) + leray y) (φ : SpatialTest) :
    boxPair D φ X = gatedLayer n hR hD g (sliceResidual D hu) φ + sliceResidual D hy φ := by
  have hd : 0 < D := by linarith
  have ha := layerCut_smooth n hR hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num)
  have hw := unitLocal_smooth (div_pos hR hd)
    (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
    (layer_small n hR hD (by norm_num) (by norm_num)) ha
    (layerCut_outside n hR hd (by norm_num)) hu
  have hW : SmoothSlice (unitLocal (div_pos hR hd) (fun x => g * layerCut n D R 13 17 x) u) := by
    rw [unitLocal_const_mul _ ha]
    exact hw.smul g
  rw [hl,boxPair_add D φ (smooth_leray hW) (smooth_leray hy),gatedLayer_projected n hR hD g hu,
    boxPair_leray hd φ hy,sliceResidual_apply]

theorem raw_localres (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hℓ : 0 < ℓ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hZ : SmoothSlice Z) (hW : SmoothSlice W) (hy : SmoothSlice y)
    (hg : g = 1 ∨ v = 0)
    (h : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v z Z) =
      -lowResidual hℓ F φ - lowResidual hℓ G φ + T φ)
    (hl : W - ν • physicalLaplace D w =
      leray (unitLocal (div_pos hR (by linarith : 0 < D))
        (fun x => g * layerCut n D R 13 17 x) (Z - ν • physicalLaplace D z)) + leray y)
    (φ : SpatialTest) :
    boxPair D φ (rawMomentum D ν v w W) = localResidual n hR hD hℓ g hv hz hw hy F G T φ := by
  have ht := hZ.sub ((smooth_physicalLaplace hz D).smul ν)
  rw [rawMomentum_box D ν hv hw hW,linear_projected_residual n hR hD g ht hy hl φ,
    rawMomentum_residual D ν hv hz hZ hℓ h,advection_gated n hR hD hv hz hw hg]
  simp only [localResidual,map_sub,map_add,map_neg,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearMap.add_apply]
  abel

theorem sliceResidual_sum_of_eq {ι : Type} [Fintype ι] {Y : ι → Slice}
    (D : ℝ) (hY : ∀ i, SmoothSlice (Y i)) (hy : SmoothSlice y) (he : ∑ i, Y i = y) :
    (∑ i, sliceResidual D (hY i)) = sliceResidual D hy := by
  ext φ
  rw [LinearMap.sum_apply,sliceResidual_apply,← he,boxPair_finset D φ (fun i _ => hY i)]
  rfl

theorem localResidual_sum {ι : Type} [Fintype ι] {Z W Y : ι → Slice}
    (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hℓ : 0 < ℓ) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (hZ : ∀ i, SmoothSlice (Z i)) (hW : ∀ i, SmoothSlice (W i)) (hY : ∀ i, SmoothSlice (Y i))
    (ez : ∑ i, Z i = z) (ew : ∑ i, W i = w) (ey : ∑ i, Y i = y) (F G T : Residual) :
    let C := gatedLayer n hR hD g
    localResidual n hR hD hℓ g hv hz hw hy F G T =
      -C (lowResidual hℓ F) - C (lowResidual hℓ G) + C T +
        (∑ i, sliceResidual D (hY i)) +
        (∑ i, advectionCommutator n hR hD hv (hZ i) (hW i)) +
        stressResidual D (smooth_outerTensor hw hw) -
        C (stressResidual D (smooth_outerTensor hz hz)) := by
  subst z w y
  rw [sliceResidual_sum_of_eq D hY hy rfl,← advectionCommutator_sum n hR hD hv hZ hW]
  rfl

end Fourier

namespace Scheme

theorem momentum_update (D ν : ℝ) (hv : SmoothSlice v) (hw : SmoothSlice w)
    (X W : Slice) :
    momentum D ν (v+w) (X+W) = momentum D ν v X + rawMomentum D ν v w W := by
  have he : outerTensor (v+w) (v+w) =
      outerTensor v v + (advectiveStress v w + outerTensor w w) := by
    ext i j x
    simp only [outerTensor,advectiveStress,Pi.add_apply,PiLp.add_apply]
    ring
  rw [momentum,momentum,rawMomentum,physicalLaplace_add hv hw,he,
    physicalDiv_add (smooth_outerTensor hv hv)
      (smoothTensor_add (smooth_advectiveStress hv hw) (smooth_outerTensor hw hw)),smul_add]
  abel

theorem StepEquation.add_raw (h : StepEquation D ν v X A)
    (hv : SmoothSlice v) (hw : SmoothSlice w) (hX : SmoothSlice X) (hW : SmoothSlice W)
    (hr : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v w W) = T φ) :
    StepEquation D ν (v+w) (X+W) (A+T) := by
  intro φ
  rw [LinearMap.add_apply,momentum_update D ν hv hw,
    boxPair_add D φ (momentum_smooth hv hX D ν) (smooth_rawMomentum hv hw hW D ν),h φ,hr]

theorem StepEquation.localres (hold : StepEquation D ν v X A)
    (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hℓ : 0 < ℓ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hX : SmoothSlice X) (hZ : SmoothSlice Z) (hW : SmoothSlice W) (hy : SmoothSlice y)
    (hg : g = 1 ∨ v = 0)
    (h : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v z Z) =
      -lowResidual hℓ F φ - lowResidual hℓ G φ + T φ)
    (hl : W - ν • physicalLaplace D w =
      leray (unitLocal (div_pos hR (by linarith : 0 < D))
        (fun x => g * layerCut n D R 13 17 x) (Z - ν • physicalLaplace D z)) + leray y) :
    StepEquation D ν (v+w) (X+W) (A + localResidual n hR hD hℓ g hv hz hw hy F G T) :=
  hold.add_raw hv hw hX hW (raw_localres n hR hD hℓ hv hz hw hZ hW hy hg h hl)

end Scheme
end CriticalNS
