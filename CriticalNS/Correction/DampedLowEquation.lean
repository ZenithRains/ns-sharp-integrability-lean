module

public import CriticalNS.Correction.DampedEvolution
import Mathlib.Tactic.Abel

/-!
# 速度方程的两份低通源

末带波长 ℓ=L/2ⁿ 时，全部 n+1 带在物理体积上的投影测试作用恰为一份
低通。F_* 本身若已做低通，此处仍施加另一份。源项与压力投影不交换次序。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {L ℓ ν a b : ℝ} {u f : Slice} {F G : Residual}

def bandsEquiv (hL : 0 < L) (n : ℕ) : Fin (n+1) ≃ Bands L (wavelength L n) where
  toFun j := ⟨j.val,(mem_retained (wavelength_pos hL n)).mpr
    ((wavelength_strictAnti hL).antitone (Nat.le_of_lt_succ j.isLt))⟩
  invFun j := ⟨j.val,Nat.lt_succ_of_le ((wavelength_strictAnti hL).le_iff_ge.mp
    ((mem_retained (wavelength_pos hL n)).mp j.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem bands_card (hL : 0 < L) (n : ℕ) : Fintype.card (Bands L (wavelength L n)) = n+1 :=
  (Fintype.card_congr (bandsEquiv hL n)).symm.trans (Fintype.card_fin _)

def boxPair (L : ℝ) (φ : SpatialTest) (f : Slice) :=
  ∫ x, ⟪φ.val x,f x⟫ ∂boxVolume L⁻¹

theorem boxPair_sub (L : ℝ) (φ : SpatialTest) (hu : SmoothSlice u) (hf : SmoothSlice f) :
    boxPair L φ (u-f) = boxPair L φ u - boxPair L φ f := by
  simp only [boxPair,Pi.sub_apply,inner_sub_right]
  exact integral_sub
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite hu))
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite hf))

theorem boxPair_add (L : ℝ) (φ : SpatialTest) (hu : SmoothSlice u) (hf : SmoothSlice f) :
    boxPair L φ (u+f) = boxPair L φ u + boxPair L φ f := by
  simp only [boxPair,Pi.add_apply,inner_add_right]
  exact integral_add
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite hu))
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite hf))

theorem boxPair_Div (L : ℝ) (φ : SpatialTest) {R : TensorField} (hR : SmoothTensor R) :
    boxPair L φ (physicalDiv L R) = stressResidual L hR φ := rfl

theorem boxPair_band_sum (hL : 0 < L) (n : ℕ) (h : forceNorm F ≠ ∞) (φ : SpatialTest) :
    boxPair L φ (∑ w : Bands L (wavelength L n), residualBand (wavelength_pos hL w) hL F) =
      lowResidual (div_pos (wavelength_pos hL n) hL) F φ := by
  rw [← Equiv.sum_comp (bandsEquiv hL n) (fun w => residualBand (wavelength_pos hL w) hL F)]
  exact residualBand_sum_action hL h n φ

theorem boxPair_sources (hL : 0 < L) (n : ℕ)
    (hF : forceNorm F ≠ ∞) (hG : forceNorm G ≠ ∞) (φ : SpatialTest) :
    boxPair L φ (∑ w : Bands L (wavelength L n),
      (residualBand (wavelength_pos hL w) hL F + residualBand (wavelength_pos hL w) hL G)) =
    lowResidual (div_pos (wavelength_pos hL n) hL) F φ +
      lowResidual (div_pos (wavelength_pos hL n) hL) G φ := by
  rw [Finset.sum_add_distrib,
    boxPair_add _ _ (smoothSlice_sum Finset.univ (fun i : Bands L (wavelength L n) => fun _ => smooth_residualBand (wavelength_pos hL i) hL hF))
      (smoothSlice_sum Finset.univ (fun i : Bands L (wavelength L n) => fun _ => smooth_residualBand (wavelength_pos hL i) hL hG)),
    boxPair_band_sum hL n hF,boxPair_band_sum hL n hG]

theorem forceNorm_sum_finite {ι : Type} [Fintype ι] {U : ι → Residual}
    (hU : ∀ i, forceNorm (U i) ≠ ∞) : forceNorm (∑ i, U i) ≠ ∞ := by
  have hA : 0 ≤ ∑ i, (forceNorm (U i)).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((forceNorm_le_iff hA).mpr ?_)
  intro φ hφ
  rw [LinearMap.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (forceNorm_le_iff ENNReal.toReal_nonneg).mp
    (by rw [ENNReal.ofReal_toReal (hU i)]) φ hφ

def rawMomentum (L ν : ℝ) (v z X : Slice) :=
  X - ν • physicalLaplace L z + physicalDiv L (advectiveStress v z + outerTensor z z)

theorem projected_equation (hL : 0 < L) {R : TensorField} (hR : SmoothTensor R)
    (hF : forceNorm F ≠ ∞) (hG : forceNorm G ≠ ∞) (n : ℕ)
    {z v X : Slice} (he : rawMomentum L ν v z X = physicalDiv L R -
      ∑ w : Bands L (wavelength L n),
        (residualBand (wavelength_pos hL w) hL F + residualBand (wavelength_pos hL w) hL G))
    (φ : SpatialTest) :
    boxPair L φ (rawMomentum L ν v z X) =
      -lowResidual (div_pos (wavelength_pos hL n) hL) F φ -
        lowResidual (div_pos (wavelength_pos hL n) hL) G φ + stressResidual L hR φ := by
  have hi (w : Bands L (wavelength L n)) :=
    (smooth_residualBand (wavelength_pos hL w) hL hF).add
      (smooth_residualBand (wavelength_pos hL w) hL hG)
  rw [he,boxPair_sub L φ (show SmoothSlice (physicalDiv L R) from hR.div.smul L⁻¹)
    (smoothSlice_sum Finset.univ (fun i _ => hi i)),
    boxPair_Div L φ hR,boxPair_sources hL n hF hG]
  abel

def velocitySource (hL : 0 < L) (F G : ℝ → Residual) (ℓ : ℝ)
    (w : Bands L ℓ) (t : ℝ) : Slice :=
  residualBand (wavelength_pos hL w) hL (F t) + residualBand (wavelength_pos hL w) hL (G t)

theorem BandEvolution.projected {v : Velocity} {F G : ℝ → Residual}
    {P H E : Bands L (wavelength L n) → Velocity} {r : Bands L (wavelength L n) → ℝ}
    (hL : 0 < L) (hv : ∀ t ∈ Icc a b, SmoothSlice (v t))
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (h : ∀ w, BandEvolution L ν (r w) a b v (P w) (H w) (E w)
      (velocitySource hL F G (wavelength L n) w)) :
    let z := totalVelocity L P
    let X := totalVelocity L H
    let R := totalStress L r v P E
    let hℓ := div_pos (wavelength_pos hL n) hL
    (∀ t ∈ Icc a b, SmoothSlice (z t) ∧ (∫ x,z t x ∂dx) = 0 ∧
      divergenceX (z t) = 0 ∧ SmoothTensor (R t)) ∧
    (∀ l x, TimePrimitive (fun t => partialsSlice l (z t) x)
      (fun t => partialsSlice l (X t) x) a b) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ hR : SmoothTensor (R t), ∀ φ : SpatialTest,
        boxPair L φ (rawMomentum L ν (v t) (z t) (X t)) =
          -lowResidual hℓ (F t) φ - lowResidual hℓ (G t) φ + stressResidual L hR φ) := by
  obtain ⟨hs,hp,he⟩ := BandEvolution.sum hL hv h
  refine ⟨hs,hp,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,he,ae_restrict_of_ae hF,ae_restrict_of_ae hG]
    with t ht he' hf hg
  have hr := (hs t ht).2.2.2
  exact ⟨hr,projected_equation hL hr hf hg n he'⟩

end CriticalNS.Damped
