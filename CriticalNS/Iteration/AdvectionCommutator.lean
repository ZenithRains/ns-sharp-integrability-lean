module

public import CriticalNS.Correction.LayerDual
public import CriticalNS.Correction.DampedFrobenius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 5 节混合应力局域化的消去。测试场只需在闭内球内取值相同。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Rotations
open scoped Real RealInnerProductSpace ENNReal

variable {D R i j b : ℝ} {F : TensorField} {χ : Torus → ℝ} {v z w : Slice}

theorem tensorDiv_outside (hF : ∀ x, b < flatDist x 0 → ∀ i j, F i j x = 0)
    {x : Torus} (hx : b < flatDist x 0) : tensorDiv F x = 0 := by
  ext i
  rw [tensorDiv_apply]
  exact Finset.sum_eq_zero (fun j _ => partialX_outside (fun y hy => hF y hy i j) hx j)

theorem stressResidual_agree (D : ℝ) (hF : SmoothTensor F)
    (hs : ∀ x, b < flatDist x 0 → ∀ i j, F i j x = 0)
    (φ ψ : SpatialTest) (h : ∀ x, flatDist x 0 ≤ b → φ.val x = ψ.val x) :
    stressResidual D hF φ = stressResidual D hF ψ := by
  rw [stressResidual_apply,stressResidual_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rcases le_or_gt (flatDist x 0) b with hx | hx
  · rw [h x hx]
  · rw [tensorDiv_outside hs hx,smul_zero,inner_zero_right,inner_zero_right]

theorem layerLocalize_stress_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hF : SmoothTensor F) (hb : b ≤ layer n R i / D)
    (hs : ∀ x, b < flatDist x 0 → ∀ i j, F i j x = 0) :
    layerLocalize n hR hD hi hij hj (stressResidual D hF) = stressResidual D hF := by
  ext φ
  exact layerLocalize_apply_of_agree n hR hD hi hij hj hb (stressResidual_agree D hF hs) φ

theorem outerTensor_push (g : Gamma) (v z : Slice) :
    pushTensor g (outerTensor v z) = outerTensor (push g v) (push g z) := by
  ext i j x
  rw [pushTensor_apply]
  simp only [outerTensor,push,rotate_apply]
  ring

theorem advectiveStress_push (g : Gamma) (v z : Slice) :
    pushTensor g (advectiveStress v z) = advectiveStress (push g v) (push g z) := by
  rw [advectiveStress,map_add,outerTensor_push,outerTensor_push,advectiveStress]

theorem equivariant_advectiveStress (hv : Equivariant v) (hz : Equivariant z) :
    EquivariantTensor (advectiveStress v z) := by
  intro g
  rw [advectiveStress_push,(equivariant_iff_push _).mp hv g,(equivariant_iff_push _).mp hz g]

theorem advectiveStress_sub (v w z : Slice) :
    advectiveStress v (w-z) = advectiveStress v w - advectiveStress v z := by
  ext i j x
  simp only [advectiveStress,outerTensor,Pi.add_apply,Pi.sub_apply,PiLp.sub_apply]
  ring

theorem cutoffTensor_compl (χ : Torus → ℝ) (F : TensorField) :
    cutoffTensor (1-χ) F = F - cutoffTensor χ F := by
  ext i j x
  simp only [cutoffTensor,Pi.sub_apply,Pi.one_apply]
  ring

theorem smooth_compl_cutoff (hχ : SmoothScalar χ) : SmoothScalar (1-χ) :=
  (contDiff_const (c := (1:ℝ))).sub hχ

theorem layerLocalize_compl (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hF : SmoothTensor F) (hχ : SmoothScalar χ) (hb : b ≤ layer n R i / D)
    (hs : ∀ x, b < flatDist x 0 → χ x = 0) :
    let L := layerLocalize n hR hD hi hij hj
    let G := stressResidual D hF
    let H := stressResidual D (smooth_cutoffTensor (smooth_compl_cutoff hχ) hF)
    G - L G = H - L H := by
  have he : stressResidual D (smooth_cutoffTensor (smooth_compl_cutoff hχ) hF) =
      stressResidual D (hF.sub (smooth_cutoffTensor hχ hF)) := by
    ext φ
    rw [stressResidual_apply,stressResidual_apply,cutoffTensor_compl]
  dsimp only
  rw [he,stressResidual_sub D hF (smooth_cutoffTensor hχ hF),map_sub,layerLocalize_stress_inside n hR hD hi hij hj
    (smooth_cutoffTensor hχ hF) hb (cutoffTensor_outside hs F)]
  abel

def activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) : Residual →ₗ[ℝ] Residual :=
  layerLocalize n hR hD (i:=13) (j:=17) (by norm_num) (by norm_num) (by norm_num)

def outerCut (n : ℕ) (D R : ℝ) : Torus → ℝ := 1 - layerCut n D R 3 7

theorem smooth_outerCut (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) : SmoothScalar (outerCut n D R) :=
  smooth_compl_cutoff (layerCut_smooth n hR hD (by norm_num) (by norm_num) (by norm_num))

theorem outerCut_act (n : ℕ) (D R : ℝ) (g : Gamma) (x : Torus) :
    outerCut n D R (act g x) = outerCut n D R x := by
  simp only [outerCut,layerCut,Pi.sub_apply,Pi.one_apply,cutoff_act]

theorem activeLayer_inner (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hF : SmoothTensor F) :
    let K := stressResidual D (smooth_cutoffTensor
      (layerCut_smooth n hR hD (i:=3) (j:=7) (by norm_num) (by norm_num) (by norm_num)) hF)
    activeLayer n hR hD K = K := by
  have hd : 0 < D := by linarith
  exact layerLocalize_stress_inside n hR hD (by norm_num) (by norm_num) (by norm_num) _
    (div_le_div_of_nonneg_right ((layer_strict n hR).monotone (by norm_num : (7:ℝ) ≤ 13)) hd.le)
    (cutoffTensor_outside (layerCut_outside n hR hd (by norm_num)) _)

theorem activeLayer_outer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hF : SmoothTensor F) :
    let L := activeLayer n hR hD
    let G := stressResidual D hF
    let H := stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD) hF)
    G - L G = H - L H := by
  have hd : 0 < D := by linarith
  exact layerLocalize_compl n hR hD (by norm_num) (by norm_num) (by norm_num) hF
    (layerCut_smooth n hR hD (by norm_num) (by norm_num) (by norm_num))
    (div_le_div_of_nonneg_right ((layer_strict n hR).monotone (by norm_num : (7:ℝ) ≤ 13)) hd.le)
    (layerCut_outside n hR hd (by norm_num))

def advectionCommutator (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) : Residual :=
  stressResidual D (smooth_advectiveStress hv hw) -
    activeLayer n hR hD (stressResidual D (smooth_advectiveStress hv hz))

theorem advectionCommutator_split (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) :
    let H := stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))
    advectionCommutator n hR hD hv hz hw =
      stressResidual D (smooth_advectiveStress hv (hw.sub hz)) + (H - activeLayer n hR hD H) := by
  have he : stressResidual D (smooth_advectiveStress hv (hw.sub hz)) =
      stressResidual D ((smooth_advectiveStress hv hw).sub (smooth_advectiveStress hv hz)) := by
    ext φ
    rw [stressResidual_apply,stressResidual_apply,advectiveStress_sub]
  dsimp only
  rw [advectionCommutator,← activeLayer_outer n hR hD (smooth_advectiveStress hv hz),
    he,stressResidual_sub D (smooth_advectiveStress hv hw) (smooth_advectiveStress hv hz)]
  abel

theorem advectionCommutator_equivariant (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) (hew : Equivariant w) :
    EquivariantResidual (advectionCommutator n hR hD hv hz hw) := by
  have hd : 0 < D := by linarith
  have h₁ := (equivariant_advectiveStress hev hew).residual hd (smooth_advectiveStress hv hw)
  have h₂ := EquivariantResidual.layer n hR hD (i:=13) (j:=17) (by norm_num) (by norm_num)
    (by norm_num) ((equivariant_advectiveStress hev hez).residual hd (smooth_advectiveStress hv hz))
  intro g
  rw [advectionCommutator,activeLayer,map_sub,h₁ g,h₂ g]
end CriticalNS.Fourier
