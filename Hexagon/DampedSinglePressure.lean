module

public import Hexagon.DampedGatePrice
public import Hexagon.LocalizedBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 全环面时间门的代价

时间门的导数乘修正速度。力范数使用总能量。应力范数用势的能量。
在物理波长超过一时，单带势能量中的 d σ(d) 不再增长。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Set Pulse
open scoped ENNReal Real RealInnerProductSpace

variable {L d B ρ P Q K a b t C g : ℝ} {f : Slice}

theorem physicalL1_le_energy (hL : 0 < L) (hf : Continuous f) :
    physicalL1 L f ≤ √(L^3) * √(physicalEnergy L f) := by
  have e : physicalEnergy L (fun _ => (1:ℝ)) = L^3 := by
    rw [physicalEnergy,integral_boxVolume (inv_pos.mpr hL)]
    simp
  have h := physicalEnergy_product (continuous_const (y := (1:ℝ))) hf L
  rw [e] at h
  rw [physicalL1_boxVolume hL]
  simpa only [norm_one,one_mul] using h

theorem PotentialBounds.energy (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    physicalEnergy L f ≤ (P*Q/B) * (d*sigma d) := by
  have hτ := Scale.τ_pos hB
  have hs := sigma_pos hd
  have h₁ := physicalL1_of_norm hL hd.le h.smooth (by positivity) h.one
  rw [physicalL1_boxVolume hL] at h₁
  refine (physicalEnergy_le_peak_mass h.smooth.continuous
    (norm_of_top hL hd.le h.smooth (by positivity) h.top) h₁).trans_eq ?_
  have hs' := Real.sqrt_pos.mpr hB
  unfold Scale.τ
  field_simp

theorem PotentialBounds.energy_le (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    physicalEnergy L f ≤ P*Q/B :=
  (h.energy hL hd hB hP hQ).trans (mul_le_of_le_one_right (by positivity)
    ((mul_le_mul_of_nonneg_left (min_le_right 1 d⁻¹) hd.le).trans_eq (mul_inv_cancel₀ hd.ne')))

variable {hL : 0 < L} {n : ℕ} {v : Velocity} {F G : ℝ → Residual}
    {V H E : Bands L (wavelength L n) → Velocity}

theorem TimeCorrection.velocity_price
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : t ∈ Icc a b) :
    DualPrice L (sliceResidual L (h.total t ht).smooth)
      (√(L^3) * √(squareMass B (wavelength L n) P Q))
      (√(L^3) * (√2 * (n+1:ℝ) * √(P*Q/B))) := by
  have hV (w) := (h.zall w ht).1
  have hR (w) := smooth_skewMatrix (hV w).smooth
  let R := ∑ w, skewMatrix (V w t)
  have hZ : physicalDiv L R = totalVelocity L V t := by
    rw [physicalDiv_sum hR,totalVelocity]
    exact Finset.sum_congr rfl fun i _ => physicalDiv_skewMatrix (hV i).smooth L
  have hm (w) : tensorMass (boxVolume L⁻¹) (skewMatrix (V w t)) ≤
      √2 * (√(L^3) * √(P*Q/B)) := by
    simp only [tensorMass,skewMatrix_norm,integral_const_mul]
    rw [← physicalL1_boxVolume hL]
    exact mul_le_mul_of_nonneg_left
      ((physicalL1_le_energy hL (hV w).smooth.continuous).trans
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((hV w).energy_le hL (wavelength_pos hL w) hB hP hQ))
          (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  have he : sliceResidual L (h.total t ht).smooth = stressResidual L (smoothTensor_sum hR) := by
    ext φ
    rw [sliceResidual_apply,← boxPair_Div,← hZ]
  rw [he]
  refine DualPrice.of_stress hL ⟨smoothTensor_sum hR,?_,?_⟩
  · refine (tensorMass_sum_le L hR).trans ((Finset.sum_le_sum (fun w _ => hm w)).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,bands_card hL,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [hZ]
  exact (physicalL1_le_energy hL (h.total t ht).smooth.continuous).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.total t ht).energy) (Real.sqrt_nonneg _))

theorem TimeCorrection.gate_price (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht : t ∈ Icc a b)
    (hg : √(L^3) * |g| ≤ C) :
    DualPrice L (g • sliceResidual L (h.total t ht).smooth)
      (C * √(squareMass B (wavelength L n) P Q))
      (C * (√2 * (n+1:ℝ) * √(P*Q/B))) := by
  refine ((h.velocity_price hB hP hQ ht).smul g).mono ?_ ?_
  · rw [mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _)
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg (by positivity)

end Hexagon.Damped
