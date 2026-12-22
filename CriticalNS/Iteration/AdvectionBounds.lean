module

public import CriticalNS.Iteration.MixOuter
import CriticalNS.Correction.OrbitImpulse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 交互交换子的两条独立路线。小带用内球消去，大带直接估计全场。
此处暂不指定两条路线之间的频率分界，允许以后按参数优化。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Rotations CriticalNS.Scheme
open scoped Real ENNReal

variable {D R a b : ℝ} {G : Residual} {v z w : Slice}

theorem activeForce_pos (n : ℕ) : 0 < layerForceCost n 13 17 :=
  layerForceCost_pos n (by norm_num) (by norm_num) (by norm_num)

theorem activeStress_pos (n : ℕ) : 0 < layerStressCost n 13 17 :=
  layerStressCost_pos n (by norm_num) (by norm_num) (by norm_num)

theorem forceNorm_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hG : forceNorm G ≤ ENNReal.ofReal a) :
    forceNorm (activeLayer n hR hD G) ≤ ENNReal.ofReal (layerForceCost n 13 17 * a) := by
  rw [ENNReal.ofReal_mul (activeForce_pos n).le]
  exact (forceNorm_layerLocalize n hR hD (i:=13) (j:=17)
    (by norm_num) (by norm_num) (by norm_num) G).trans
      (mul_le_mul_of_nonneg_left hG (by positivity))

theorem stressNorm_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (he : EquivariantResidual G) (hG : stressNorm D G ≤ ENNReal.ofReal a) :
    stressNorm D (activeLayer n hR hD G) ≤ ENNReal.ofReal (layerStressCost n 13 17 * a) := by
  rw [ENNReal.ofReal_mul (activeStress_pos n).le]
  exact (stressNorm_layerLocalize n hR hD (i:=13) (j:=17)
    (by norm_num) (by norm_num) (by norm_num) he).trans
      (mul_le_mul_of_nonneg_left hG (by positivity))

theorem forceNorm_sub_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (ha : 0 ≤ a) (hG : forceNorm G ≤ ENNReal.ofReal a) :
    forceNorm (G - activeLayer n hR hD G) ≤
      ENNReal.ofReal ((1 + layerForceCost n 13 17) * a) := by
  rw [add_mul,one_mul]
  exact dual_sub ha (mul_nonneg (activeForce_pos n).le ha) hG (forceNorm_activeLayer n hR hD hG)

theorem stressNorm_sub_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (he : EquivariantResidual G) (ha : 0 ≤ a) (hG : stressNorm D G ≤ ENNReal.ofReal a) :
    stressNorm D (G - activeLayer n hR hD G) ≤
      ENNReal.ofReal ((1 + layerStressCost n 13 17) * a) := by
  rw [add_mul,one_mul]
  exact dual_sub ha (mul_nonneg (activeStress_pos n).le ha) hG
    (stressNorm_activeLayer n hR hD he hG)

theorem advection_large_stress (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) :
    stressNorm D (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (2 * (mixMass D univ v w + layerStressCost n 13 17 * mixMass D univ v z)) := by
  have hd : 0 < D := by linarith
  have he := (equivariant_advectiveStress hev hez).residual hd (smooth_advectiveStress hv hz)
  have h := stressNorm_activeLayer n hR hD he (stressNorm_advectiveStress hd hv hz)
  refine (dual_sub (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _))
    (mul_nonneg (activeStress_pos n).le (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _)))
    (stressNorm_advectiveStress hd hv hw) h).trans_eq ?_
  congr 1
  ring

theorem advection_large_force (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D univ v w + layerForceCost n 13 17 * mixSlope D univ v z) :=
  dual_sub (mixSlope_nonneg _ _ _ _) (mul_nonneg (activeForce_pos n).le (mixSlope_nonneg _ _ _ _))
    (forceNorm_advectiveStress D hv hw hv₀ hw₀)
    (forceNorm_activeLayer n hR hD (forceNorm_advectiveStress D hv hz hv₀ hz₀))

theorem advection_small_stress_input (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) :
    stressNorm D (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (2 * mixMass D univ v (w-z) +
        (1 + layerStressCost n 13 17) * (2 * mixMass D (mixExterior n D R) v z)) := by
  have hd : 0 < D := by linarith
  have he := ((equivariant_advectiveStress hev hez).cutoff (outerCut_act n D R)).residual hd
    (smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz))
  rw [advectionCommutator_split]
  have hp := activeStress_pos n
  exact dual_add (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _))
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _)))
    (stressNorm_advectiveStress hd hv (hw.sub hz)) (stressNorm_sub_activeLayer n hR hD he
      (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _)) (stressNorm_outer n hR hD hv hz))

theorem advection_small_force_input (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D univ v (w-z) + (1 + layerForceCost n 13 17) *
        (mixSlope D (mixExterior n D R) v z +
          2 * (layerCutCost n 3 7 1/R) * mixMass D (mixAnnulus n D R) v z)) := by
  have h₀ : divergenceX (w-z) = 0 := by
    rw [divergenceX_sub hw hz,hw₀,hz₀]
    ext x
    exact sub_zero (0:ℝ)
  have hp := activeForce_pos n
  have hk := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  have hm := mixMass_nonneg D (mixAnnulus n D R) v z
  have hs := mixSlope_nonneg D (mixExterior n D R) v z
  rw [advectionCommutator_split]
  exact dual_add (mixSlope_nonneg _ _ _ _) (by positivity)
    (forceNorm_advectiveStress D hv (hw.sub hz) hv₀ h₀)
    (forceNorm_sub_activeLayer n hR hD (by positivity) (forceNorm_outer n hR hD hv hz hv₀ hz₀))

theorem advection_small_stress (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) :
    let I := mixInterior n D R
    let J := mixExterior n D R
    stressNorm D (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (2 * mixMass D I v (w-z) +
        2 * (mixMass D J v w + (2 + layerStressCost n 13 17) * mixMass D J v z)) := by
  have h := mixMass_diff D hv hz hw (measurable_mixInterior n D R) (mix_cover n D hR)
  exact (advection_small_stress_input n hR hD hv hz hw hev hez).trans
    (ENNReal.ofReal_le_ofReal ((add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
      le_rfl).trans_eq (by ring)))

theorem advection_small_force_annulus (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    let I := mixInterior n D R
    let J := mixExterior n D R
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D I v (w-z) + mixSlope D J v w + (2 + layerForceCost n 13 17) * mixSlope D J v z +
        2 * (1 + layerForceCost n 13 17) * (layerCutCost n 3 7 1/R) *
          mixMass D (mixAnnulus n D R) v z) := by
  have h := mixSlope_diff D hv hz hw (measurable_mixInterior n D R) (mix_cover n D hR)
  exact (advection_small_force_input n hR hD hv hz hw hv₀ hz₀ hw₀).trans
    (ENNReal.ofReal_le_ofReal ((add_le_add h le_rfl).trans_eq (by ring)))

theorem advection_small_force (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    let I := mixInterior n D R
    let J := mixExterior n D R
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D I v (w-z) + mixSlope D J v w + (2 + layerForceCost n 13 17) * mixSlope D J v z +
        2 * (1 + layerForceCost n 13 17) * (layerCutCost n 3 7 1/R) * mixMass D J v z) := by
  have hp := activeForce_pos n
  have hk := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  exact (advection_small_force_annulus n hR hD hv hz hw hv₀ hz₀ hw₀).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mixMass_mono D hv hz (mixAnnulus_subset n D hR)) (by positivity))))
end CriticalNS.Fourier
