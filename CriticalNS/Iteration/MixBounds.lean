module

public import CriticalNS.Correction.DampedFrobenius
public import CriticalNS.Vortex.PositionResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 局域化交互项的两种积。两场无散时，行散度用方向导数估计，无需迹损失。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Damped
open scoped Real RealInnerProductSpace ENNReal

variable {D R : ℝ} {v z w : Slice} {s t : Set Torus}

def mixValue (v z : Slice) (x : Torus) := ‖v x‖ * ‖z x‖

def mixDerivative (D : ℝ) (v z : Slice) (x : Torus) :=
  ‖v x‖ * ‖spatialGradient D z x‖ + ‖z x‖ * ‖spatialGradient D v x‖

def mixMass (D : ℝ) (s : Set Torus) (v z : Slice) :=
  ∫ x in s, mixValue v z x ∂boxVolume D⁻¹

def mixSlope (D : ℝ) (s : Set Torus) (v z : Slice) :=
  ∫ x in s, mixDerivative D v z x ∂boxVolume D⁻¹

theorem mixValue_nonneg (v z : Slice) (x : Torus) : 0 ≤ mixValue v z x :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem mixDerivative_nonneg (D : ℝ) (v z : Slice) (x : Torus) : 0 ≤ mixDerivative D v z x := by
  unfold mixDerivative
  positivity

theorem mixMass_nonneg (D : ℝ) (s : Set Torus) (v z : Slice) : 0 ≤ mixMass D s v z :=
  integral_nonneg (mixValue_nonneg _ _)

theorem mixSlope_nonneg (D : ℝ) (s : Set Torus) (v z : Slice) : 0 ≤ mixSlope D s v z :=
  integral_nonneg (mixDerivative_nonneg _ _ _)

theorem integrable_mixValue (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) :
    Integrable (mixValue v z) (boxVolume D⁻¹) :=
  (hv.continuous.norm.mul hz.continuous.norm).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_mixDerivative (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) :
    Integrable (mixDerivative D v z) (boxVolume D⁻¹) :=
  ((hv.continuous.norm.mul (continuous_spatialGradient D hz).norm).add
    (hz.continuous.norm.mul (continuous_spatialGradient D hv).norm)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem mixMass_comm (D : ℝ) (s : Set Torus) (v z : Slice) :
    mixMass D s v z = mixMass D s z v := by
  simp only [mixMass,mixValue,mul_comm]

theorem mixSlope_comm (D : ℝ) (s : Set Torus) (v z : Slice) :
    mixSlope D s v z = mixSlope D s z v := by
  simp only [mixSlope,mixDerivative,add_comm]

theorem mixMass_mono (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (h : s ⊆ t) :
    mixMass D s v z ≤ mixMass D t v z :=
  setIntegral_mono_set (integrable_mixValue D hv hz).integrableOn
    (ae_of_all _ (mixValue_nonneg _ _)) (Filter.Eventually.of_forall h)

theorem mixSlope_mono (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (h : s ⊆ t) :
    mixSlope D s v z ≤ mixSlope D t v z :=
  setIntegral_mono_set (integrable_mixDerivative D hv hz).integrableOn
    (ae_of_all _ (mixDerivative_nonneg _ _ _)) (Filter.Eventually.of_forall h)

theorem spatialGradient_sub (D : ℝ) (hw : SmoothSlice w) (hz : SmoothSlice z) (x : Torus) :
    spatialGradient D (w-z) x = spatialGradient D w x - spatialGradient D z x := by
  ext j i
  rw [PiLp.sub_apply,spatialGradient_apply,spatialGradient_apply,spatialGradient_apply,
    partialSlice_sub hw hz,Pi.sub_apply,smul_sub]

theorem mixMass_sub_le (D : ℝ) (s : Set Torus)
    (hv : SmoothSlice v) (hw : SmoothSlice w) (hz : SmoothSlice z) :
    mixMass D s v (w-z) ≤ mixMass D s v w + mixMass D s v z := by
  have hw' := (integrable_mixValue D hv hw).integrableOn (s := s)
  have hz' := (integrable_mixValue D hv hz).integrableOn (s := s)
  rw [mixMass,mixMass,mixMass,← integral_add hw' hz']
  refine integral_mono (integrable_mixValue D hv (hw.sub hz)).integrableOn (hw'.add hz') fun x => ?_
  simp only [mixValue,Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

theorem mixSlope_sub_le (D : ℝ) (s : Set Torus)
    (hv : SmoothSlice v) (hw : SmoothSlice w) (hz : SmoothSlice z) :
    mixSlope D s v (w-z) ≤ mixSlope D s v w + mixSlope D s v z := by
  have hw' := (integrable_mixDerivative D hv hw).integrableOn (s := s)
  have hz' := (integrable_mixDerivative D hv hz).integrableOn (s := s)
  rw [mixSlope,mixSlope,mixSlope,← integral_add hw' hz']
  refine integral_mono (integrable_mixDerivative D hv (hw.sub hz)).integrableOn
    (hw'.add hz') fun x => ?_
  simp only [mixDerivative,Pi.sub_apply,spatialGradient_sub D hw hz]
  rw [add_add_add_comm (‖v x‖ * _),← mul_add,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))

theorem norm_physicalDiv_advectiveStress (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (x : Torus) :
    ‖physicalDiv D (advectiveStress v z) x‖ ≤ mixDerivative D v z x := by
  rw [physicalDiv_advectiveStress hv hz hv₀ hz₀,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_advection _ _ _ _) (norm_advection _ _ _ _))

theorem stressNorm_advectiveStress (hD : 0 < D) (hv : SmoothSlice v) (hz : SmoothSlice z) :
    stressNorm D (stressResidual D (smooth_advectiveStress hv hz)) ≤
      ENNReal.ofReal (2 * mixMass D univ v z) := by
  refine (stressResidual_stressNorm hD (smooth_advectiveStress hv hz)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mixMass,setIntegral_univ,tensorMass,← integral_const_mul]
  refine integral_mono ((continuous_tensorValue (smooth_advectiveStress hv hz)).norm
    |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_mixValue D hv hz).const_mul 2) fun x => ?_
  exact (norm_advectiveStress v z x).trans_eq (mul_assoc _ _ _)

theorem forceNorm_advectiveStress (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) :
    forceNorm (stressResidual D (smooth_advectiveStress hv hz)) ≤
      ENNReal.ofReal (mixSlope D univ v z) := by
  refine (stressResidual_forceNorm D (smooth_advectiveStress hv hz)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mixSlope,setIntegral_univ]
  exact integral_mono
    (smooth_integrable_finite ((smooth_advectiveStress hv hz).div.smul D⁻¹)).norm
    (integrable_mixDerivative D hv hz) (norm_physicalDiv_advectiveStress D hv hz hv₀ hz₀)

theorem mixMass_cover (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixMass D univ v z ≤ mixMass D s v z + mixMass D t v z := by
  refine le_trans ?_ (add_le_add le_rfl (mixMass_mono D hv hz ht))
  simp only [mixMass,setIntegral_univ,integral_add_compl hs (integrable_mixValue D hv hz),le_refl]

theorem mixSlope_cover (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixSlope D univ v z ≤ mixSlope D s v z + mixSlope D t v z := by
  refine le_trans ?_ (add_le_add le_rfl (mixSlope_mono D hv hz ht))
  simp only [mixSlope,setIntegral_univ,integral_add_compl hs (integrable_mixDerivative D hv hz),le_refl]

theorem mixMass_diff (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixMass D univ v (w-z) ≤ mixMass D s v (w-z) + (mixMass D t v w + mixMass D t v z) :=
  (mixMass_cover D hv (hw.sub hz) hs ht).trans (add_le_add le_rfl (mixMass_sub_le D t hv hw hz))

theorem mixSlope_diff (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixSlope D univ v (w-z) ≤ mixSlope D s v (w-z) + (mixSlope D t v w + mixSlope D t v z) :=
  (mixSlope_cover D hv (hw.sub hz) hs ht).trans (add_le_add le_rfl (mixSlope_sub_le D t hv hw hz))
end CriticalNS.Fourier
