module

public import CriticalNS.Iteration.DampedRotatePDE
import Mathlib.Tactic.Positivity

/-!
# 时间修正的等变选取

对每带的势、时间导数和势误差作群平均。旧速度等变使输运项与平均交换。
最后的二次应力由平均后的速度直接构造，保留同一组定量常数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter Rotations
open scoped ENNReal NNReal RealInnerProductSpace

variable {a b L r ν B ℓ ρ P Q K : ℝ} {v V H E J : Velocity}

theorem BandEvolution.average (h : BandEvolution L ν r a b v V H E J)
    (hL : 0 < L) (hv : TransportOn v a b)
    (he : ∀ t ∈ Icc a b, Equivariant (v t))
    (hj : ∀ᵐ t ∂volume.restrict (Icc a b), Equivariant (J t)) :
    BandEvolution L ν r a b v (averageVelocity V) (averageVelocity H) (averageVelocity E) J := by
  refine ⟨fun t ht => smooth_average (h.smooth t ht),
    h.slope.mono fun _ ht => smooth_average ht,fun t ht => smooth_average (h.error t ht),
    timePrimitive_average h.smooth h.slope h.primitive,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.slope,h.equation,hj] with t ht hH hq hJ
  have hV := h.smooth t ht
  have hE := h.error t ht
  have hu := hv.smooth t ht
  have hz := hv.div t ht
  have hx := smooth_transportPart (smooth_coarse hL r (v t)) hV L ν
  have hd := hE.sub (hH.add hx)
  have h₀ : physicalCurl L (E t - (H t + transportPart L ν (coarseVelocity L r (v t)) (V t))) =
      J t := sub_right_inj.mp ((correction_balance hL hu hz hV hH hE r ν).symm.trans hq)
  have ha : averageVelocity E t - (averageVelocity H t +
      transportPart L ν (coarseVelocity L r (v t)) (averageVelocity V t)) =
      Rotations.average (E t - (H t + transportPart L ν (coarseVelocity L r (v t)) (V t))) := by
    rw [averageVelocity,averageVelocity,averageVelocity,
      transportPart_average hV (equivariant_coarse hL (he t ht) r)]
    change averageSlice (E t) - (averageSlice (H t) + averageSlice _) = averageSlice _
    rw [map_sub,map_add]
  dsimp only
  rw [correction_balance hL hu hz (show SmoothSlice (averageVelocity V t) from smooth_average hV)
    (show SmoothSlice (averageVelocity H t) from smooth_average hH)
    (show SmoothSlice (averageVelocity E t) from smooth_average hE),
    ha,physicalCurl_average hd,h₀,hJ.average_eq_self]

theorem BandPrices.average {V E : Bands L ℓ → Velocity} {t : ℝ}
    (h : BandPrices L ℓ B P Q K V E t) :
    BandPrices L ℓ B P Q K (fun w => averageVelocity (V w)) (fun w => averageVelocity (E w)) t := by
  refine ⟨fun w => (h.potential w).average, fun w => smooth_average (h.smooth w), fun w => ?_⟩
  have hs := sliceNorm_average (h.smooth w) L (wavelength L w) 1 le_rfl
  exact ⟨hs.trans (h.error w).1,(mul_le_mul_right hs _).trans (h.error w).2⟩

variable {ι : Type} [Fintype ι] {F G : ℝ → Residual}

theorem totalVelocity_average {V : ι → Velocity} {t : ℝ}
    (h : ∀ i, SmoothSlice (V i t)) (L : ℝ) :
    totalVelocity L (fun i => averageVelocity (V i)) t =
      averageVelocity (totalVelocity L V) t := by
  simp only [totalVelocity,averageVelocity,physicalCurl_average (h _)]
  exact (map_sum averageSlice (fun i => physicalCurl L (V i t)) Finset.univ).symm

theorem equivariant_velocitySource (hL : 0 < L) {t : ℝ}
    (hF : EquivariantResidual (F t)) (hG : EquivariantResidual (G t))
    (ℓ : ℝ) (w : Bands L ℓ) : Equivariant (velocitySource hL F G ℓ w t) := by
  rw [velocitySource,equivariant_iff_push]
  intro g
  rw [push_add,(equivariant_iff_push _).mp (hF.band (wavelength_pos hL w) hL),
    (equivariant_iff_push _).mp (hG.band (wavelength_pos hL w) hL)]

theorem equivariant_sum {U : ι → Slice} (h : ∀ j, Equivariant (U j)) :
    Equivariant (∑ j, U j) := by
  rw [equivariant_iff_push]
  intro g
  rw [push_sum]
  exact Finset.sum_congr rfl fun j _ => (equivariant_iff_push _).mp (h j) g

theorem equivariant_totalVelocity {V : ι → Velocity} {t : ℝ}
    (h : ∀ i, SmoothSlice (V i t)) (he : ∀ i, Equivariant (V i t)) (L : ℝ) :
    Equivariant (totalVelocity L V t) :=
  equivariant_sum fun i => equivariant_physicalCurl (h i) (he i) L

theorem equivariant_totalDiv {V E : ι → Velocity} {t : ℝ}
    (hL : 0 < L) (hv : SmoothSlice (v t)) (hz : divergenceX (v t) = 0)
    (hu : Equivariant (v t)) (hf : ∀ i, SmoothSlice (V i t)) (hE : ∀ i, SmoothSlice (E i t))
    (he : ∀ i, Equivariant (V i t)) (hg : ∀ i, Equivariant (E i t)) (r : ι → ℝ) :
    Equivariant (physicalDiv L (totalStress L r v V E t)) := by
  have ht := smooth_totalVelocity L hf
  have hs (i) := smooth_correctionStress hL hv (hf i) (hE i) (r i)
  have h₀ := equivariant_totalVelocity hf he L
  have h₁ := equivariant_physicalAdvection ht h₀ h₀ L
  have h₂ := equivariant_sum fun i => equivariant_correction_div hL hv hz
    (hf i) (hE i) hu (he i) (hg i) (r i)
  rw [totalStress,physicalDiv_add (smooth_outerTensor ht ht) (smoothTensor_sum hs),
    physicalDiv_outer ht ht (totalVelocity_solenoidal L hf),physicalDiv_sum hs,equivariant_iff_push]
  intro g
  rw [push_add,(equivariant_iff_push _).mp h₁,(equivariant_iff_push _).mp h₂]


theorem equivariant_stressResidual {R : TensorField}
    (hL : 0 < L) (hR : SmoothTensor R) (he : Equivariant (physicalDiv L R)) :
    EquivariantResidual (stressResidual L hR) := by
  intro g
  rw [stressResidual,pushResidual_force_box hL (hR.div.smul L⁻¹)]
  ext φ
  change (∫ x, ⟪φ.val x,push g (physicalDiv L R) x⟫ ∂boxVolume L⁻¹) =
    ∫ x, ⟪φ.val x,physicalDiv L R x⟫ ∂boxVolume L⁻¹
  rw [(equivariant_iff_push _).mp he]

section Correction

variable {n : ℕ} {hL : 0 < L}
  {V H E : Bands L (wavelength L n) → Velocity}

theorem TimeCorrection.average
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hv : TransportOn v a b) (he : ∀ t ∈ Icc a b, Equivariant (v t))
    (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hm : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (heF : ∀ᵐ t ∂volume.restrict (Icc a b), EquivariantResidual (F t))
    (heG : ∀ᵐ t ∂volume.restrict (Icc a b), EquivariantResidual (G t)) :
    TimeCorrection hL n B ρ P Q K a b v F G
      (fun i => averageVelocity (V i)) (fun i => averageVelocity (H i))
      (fun i => averageVelocity (E i)) := by
  refine TimeCorrection.of_prices hv hL hB hℓ hρ hP hQ hK hm hΔ hF hG
    (fun w => (h.evolution w).average hL hv he ?_) (fun t ht => (h.bands t ht).average)
  filter_upwards [heF,heG] with t ht hu
  exact equivariant_velocitySource hL ht hu _ w

theorem TimeCorrection.equivariant
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hv : TransportOn v a b) (hu : ∀ t ∈ Icc a b, Equivariant (v t))
    (he : ∀ t ∈ Icc a b, ∀ w, Equivariant (V w t))
    (hg : ∀ t ∈ Icc a b, ∀ w, Equivariant (E w t)) :
    (∀ t ∈ Icc a b, (∀ w, Equivariant (physicalCurl L (V w t))) ∧
      Equivariant (totalVelocity L V t) ∧
      Equivariant (physicalDiv L (totalStress L (radii L (wavelength L n) B) v V E t))) ∧
    (∀ t, EquivariantResidual (h.residual t)) := by
  have hf (t) (ht : t ∈ Icc a b) (w) := (h.evolution w).smooth t ht
  have h₀ (t) (ht : t ∈ Icc a b) := equivariant_totalDiv hL (hv.smooth t ht) (hv.div t ht)
    (hu t ht) (hf t ht) (fun w => (h.evolution w).error t ht) (he t ht) (hg t ht)
    (radii L (wavelength L n) B)
  refine ⟨fun t ht => ⟨fun w => equivariant_physicalCurl (hf t ht w) (he t ht w) L,
    equivariant_totalVelocity (hf t ht) (he t ht) L,h₀ t ht⟩,fun t => ?_⟩
  by_cases ht : t ∈ Icc a b
  · rw [h.residual_eq ht]
    exact equivariant_stressResidual hL _ (h₀ t ht)
  intro g
  simp [residual,ht]

theorem TimeCorrection.average_equivariant
    (h : TimeCorrection hL n B ρ P Q K a b v F G
      (fun i => averageVelocity (V i)) (fun i => averageVelocity (H i))
      (fun i => averageVelocity (E i)))
    (hv : TransportOn v a b) (hu : ∀ t ∈ Icc a b, Equivariant (v t)) :
    (∀ t ∈ Icc a b, (∀ w, Equivariant (physicalCurl L (averageVelocity (V w) t))) ∧
      Equivariant (totalVelocity L (fun i => averageVelocity (V i)) t)) ∧
    (∀ t, EquivariantResidual (h.residual t)) := by
  have he := h.equivariant hv hu (fun _ _ _ => Rotations.average_equivariant _)
    (fun _ _ _ => Rotations.average_equivariant _)
  exact ⟨fun t ht => ⟨(he.1 t ht).1,(he.1 t ht).2.1⟩,he.2⟩

end Correction
end CriticalNS.Damped
