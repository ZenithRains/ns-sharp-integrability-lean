module

public import CriticalNS.Iteration.AdvectionCommutator
public import CriticalNS.Iteration.MixBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 外区截断的行散度。截断梯度的额外质量只在第 3 至 7 层之间计入。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped
open scoped Real RealInnerProductSpace ENNReal

variable {D R A : ℝ} {v z w : Slice} {s t : Set Torus} {χ : Torus → ℝ}

theorem tensorApply_advectiveStress (v z u : Slice) (x : Torus) :
    tensorApply (advectiveStress v z) u x =
      ⟪z x,u x⟫ • v x + ⟪v x,u x⟫ • z x := by
  ext i
  change (∑ j, (v x i * z x j + z x i * v x j) * u x j) =
    ⟪z x,u x⟫ * v x i + ⟪v x,u x⟫ * z x i
  simp only [Hill.inner_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem norm_tensorApply_advectiveStress (D : ℝ) (v z u : Slice) (x : Torus) :
    ‖D⁻¹ • tensorApply (advectiveStress v z) u x‖ ≤
      2 * ‖D⁻¹ • u x‖ * mixValue v z x := by
  rw [tensorApply_advectiveStress,norm_smul,norm_smul,mixValue]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)))
    (norm_nonneg _)).trans_eq ?_
  ring

theorem norm_physicalDiv_cutoff_advectiveStress (D : ℝ) (hχ : SmoothScalar χ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0)
    (x : Torus) :
    ‖physicalDiv D (cutoffTensor χ (advectiveStress v z)) x‖ ≤
      |χ x| * mixDerivative D v z x + 2 * ‖D⁻¹ • gradientX χ x‖ * mixValue v z x := by
  rw [physicalDiv,tensorDiv_cutoff hχ (smooth_advectiveStress hv hz),Pi.smul_apply]
  rw [smul_add,smul_comm D⁻¹ (χ x)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tensorApply_advectiveStress D v z _ x))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_physicalDiv_advectiveStress D hv hz hv₀ hz₀ x) (abs_nonneg _)

theorem outerCut_abs (n : ℕ) (D R : ℝ) (x : Torus) : |outerCut n D R x| ≤ 1 := by
  have h : layerCut n D R 3 7 x ∈ Icc (0:ℝ) 1 := cutoff_mem _ _ _ x
  rw [outerCut,Pi.sub_apply,Pi.one_apply,abs_of_nonneg (sub_nonneg.mpr h.2)]
  exact sub_le_self _ h.1

theorem gradientX_outerCut (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) :
    gradientX (outerCut n D R) = -gradientX (layerCut n D R 3 7) := by
  have he : gradientX (fun _ => (1:ℝ)) = 0 := by
    ext x i
    simp [gradientX,partialX]
  exact (gradientX_sub (f:=fun _ => (1:ℝ)) contDiff_const
    (layerCut_smooth n hR hD (i:=3) (j:=7) (by norm_num) (by norm_num) (by norm_num))).trans
    (by rw [he,zero_sub])

theorem outerCut_gradient (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (x : Torus) :
    ‖D⁻¹ • gradientX (outerCut n D R) x‖ ≤ layerCutCost n 3 7 1 / R := by
  rw [gradientX_outerCut n hR hD,Pi.neg_apply,smul_neg,norm_neg]
  exact layerCut_gradient n hR hD (by norm_num) (by norm_num) (by norm_num) x

theorem outerCut_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (x : Torus)
    (hx : D * flatDist x 0 ≤ layer n R 3) :
    outerCut n D R x = 0 ∧ gradientX (outerCut n D R) x = 0 := by
  have hd : 0 < D := by linarith
  have ha := (half_pos hR).trans_le
    (layer_range n hR (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).1
  have h := cutoff_closed_inside (div_pos ha hd)
    (layerCut_smooth n hR hD (i:=3) (j:=7) (by norm_num) (by norm_num) (by norm_num))
    (fun y hy => layerCut_inside n hR hd (by norm_num) y hy.le)
    x ((le_div_iff₀' hd).mpr hx)
  rw [gradientX_outerCut n hR hD,Pi.neg_apply,h.2,neg_zero,outerCut,Pi.sub_apply,
    Pi.one_apply,h.1,sub_self]
  exact ⟨rfl,rfl⟩

def mixInterior (n : ℕ) (D R : ℝ) : Set Torus := {x | D * flatDist x 0 ≤ layer n R 8}
def mixExterior (n : ℕ) (D R : ℝ) : Set Torus := {x | layer n R 2 ≤ D * flatDist x 0}
def mixAnnulus (n : ℕ) (D R : ℝ) : Set Torus :=
  {x | layer n R 3 < D * flatDist x 0 ∧ D * flatDist x 0 ≤ layer n R 7}

theorem measurable_mixInterior (n : ℕ) (D R : ℝ) : MeasurableSet (mixInterior n D R) :=
  (isClosed_le (continuous_const.mul (continuous_flatDist _)) continuous_const).measurableSet

theorem measurable_mixExterior (n : ℕ) (D R : ℝ) : MeasurableSet (mixExterior n D R) :=
  (isClosed_le continuous_const (continuous_const.mul (continuous_flatDist _))).measurableSet

theorem measurable_mixAnnulus (n : ℕ) (D R : ℝ) : MeasurableSet (mixAnnulus n D R) :=
  ((isOpen_lt continuous_const (continuous_const.mul (continuous_flatDist _))).measurableSet).inter
    (isClosed_le (continuous_const.mul (continuous_flatDist _)) continuous_const).measurableSet

theorem mix_cover (n : ℕ) (D : ℝ) (hR : 0 < R) :
    (mixInterior n D R)ᶜ ⊆ mixExterior n D R :=
  fun _ hx => ((layer_strict n hR) (by norm_num : (2:ℝ) < 8)).le.trans (le_of_not_ge hx)

theorem mixAnnulus_subset (n : ℕ) (D : ℝ) (hR : 0 < R) :
    mixAnnulus n D R ⊆ mixExterior n D R :=
  fun _ hx => ((layer_strict n hR) (by norm_num : (2:ℝ) < 3)).le.trans hx.1.le

theorem outerCut_off_exterior (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (x : Torus)
    (hx : x ∉ mixExterior n D R) : outerCut n D R x = 0 :=
  (outerCut_inside n hR hD x ((le_of_not_ge hx).trans
    ((layer_strict n hR) (by norm_num : (2:ℝ) < 3)).le)).1

theorem outerCut_gradient_off_annulus (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (x : Torus)
    (hx : x ∉ mixAnnulus n D R) : gradientX (outerCut n D R) x = 0 := by
  have hd : 0 < D := by linarith
  rcases le_or_gt (D * flatDist x 0) (layer n R 3) with h | h
  · exact (outerCut_inside n hR hD x h).2
  have ho : layer n R 7 < D * flatDist x 0 := lt_of_not_ge (fun hy => hx ⟨h,hy⟩)
  rw [gradientX_outerCut n hR hD,Pi.neg_apply,
    gradientX_outside (layerCut_outside n hR hd (by norm_num : (3:ℝ)<7)) ((div_lt_iff₀' hd).mpr ho),
    neg_zero]

theorem outerCut_weight_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (f : Torus → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Torus) :
    |outerCut n D R x| * f x ≤ (mixExterior n D R).indicator f x := by
  by_cases hx : x ∈ mixExterior n D R
  · rw [indicator_of_mem hx]
    exact mul_le_of_le_one_left (hf x) (outerCut_abs _ _ _ _)
  rw [indicator_of_notMem hx,outerCut_off_exterior n hR hD x hx,abs_zero,zero_mul]

theorem outerCut_gradient_weight_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (f : Torus → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Torus) :
    2 * ‖D⁻¹ • gradientX (outerCut n D R) x‖ * f x ≤
      (2 * (layerCutCost n 3 7 1/R)) * (mixAnnulus n D R).indicator f x := by
  by_cases hx : x ∈ mixAnnulus n D R
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (outerCut_gradient n hR hD x) (by norm_num)) (hf x)
  rw [indicator_of_notMem hx,outerCut_gradient_off_annulus n hR hD x hx,
    smul_zero,norm_zero,mul_zero,mul_zero,zero_mul]

theorem stressNorm_outer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) :
    stressNorm D (stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))) ≤ ENNReal.ofReal (2 * mixMass D (mixExterior n D R) v z) := by
  have hF := smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz)
  refine (stressResidual_stressNorm (by linarith : 0 < D) hF).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mixMass,← integral_indicator (measurable_mixExterior n D R),← integral_const_mul,tensorMass]
  refine integral_mono ((continuous_tensorValue hF).norm.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((integrable_mixValue D hv hz).indicator
      (measurable_mixExterior n D R)).const_mul 2) fun x => ?_
  dsimp only
  rw [tensorValue_cutoff,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_advectiveStress v z x) (abs_nonneg _)).trans ?_
  rw [mul_assoc (2:ℝ),mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (outerCut_weight_le n hR hD _ (mixValue_nonneg _ _) x) (by norm_num)

theorem forceNorm_outer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) :
    forceNorm (stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))) ≤ ENNReal.ofReal
        (mixSlope D (mixExterior n D R) v z +
          2 * (layerCutCost n 3 7 1/R) * mixMass D (mixAnnulus n D R) v z) := by
  have hF := smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz)
  have hA := (integrable_mixDerivative D hv hz).indicator (measurable_mixExterior n D R)
  have hB := ((integrable_mixValue D hv hz).indicator
    (measurable_mixAnnulus n D R)).const_mul (2 * (layerCutCost n 3 7 1/R))
  refine (stressResidual_forceNorm D hF).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mixSlope,mixMass,← integral_indicator (measurable_mixExterior n D R),
    ← integral_indicator (measurable_mixAnnulus n D R),← integral_const_mul,← integral_add hA hB]
  refine integral_mono (smooth_integrable_finite (hF.div.smul D⁻¹)).norm (hA.add hB) fun x => ?_
  exact (norm_physicalDiv_cutoff_advectiveStress D (smooth_outerCut n hR hD) hv hz hv₀ hz₀ x).trans
    (add_le_add (outerCut_weight_le n hR hD _ (mixDerivative_nonneg _ _ _) x)
      (outerCut_gradient_weight_le n hR hD _ (mixValue_nonneg _ _) x))

theorem forceNorm_outer_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) :
    forceNorm (stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))) ≤ ENNReal.ofReal
        (mixSlope D (mixExterior n D R) v z +
          2 * (layerCutCost n 3 7 1/R) * mixMass D (mixExterior n D R) v z) := by
  have hk := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  exact (forceNorm_outer n hR hD hv hz hv₀ hz₀).trans (ENNReal.ofReal_le_ofReal
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mixMass_mono D hv hz (mixAnnulus_subset n D hR)) (by positivity))))
end CriticalNS.Fourier
