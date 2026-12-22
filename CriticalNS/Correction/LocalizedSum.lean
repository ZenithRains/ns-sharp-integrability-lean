module

public import CriticalNS.Correction.LocalizedBounds
public import CriticalNS.Correction.LocalMass
public import CriticalNS.Correction.DampedTotal
public import CriticalNS.Vortex.TensorSums
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 局域化修正的逐带估计与总和。先在单个频带上插值，保留实际频带权重。
总和无需正交性，平方可积估计和点值估计没有额外频带数因子。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open Scale Damped
variable {D ℓ R b d P M : ℝ} {u : Slice} {U : Bands D ℓ → Slice}

abbrev LocalizedBand (D R b d P M : ℝ) (u : Slice) :=
  LocalizedBounds D (min d R) (P * bandPeak b d) (M * localMass b R d) u

theorem local_energy_one (hD : 0 < D) (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (h : LocalizedBand D R b d P M u) :
    physicalEnergy D u ≤ P*M * (1/(b*d)) ∧
    physicalEnergy D (spatialGradient D u) ≤ P*M * (1/(b*d^3)) := by
  have h₀ : P * bandPeak b d * (M * localMass b R d) =
      P*M * (bandPeak b d * localMass b R d) := by ring
  obtain ⟨h₁,h₂⟩ := localMass_energy hb hr hd
  refine ⟨(h.energy hD).trans ?_,h.gradientEnergy.trans ?_⟩
  · rw [h₀]
    exact mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp hm)
  rw [h₀,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hm)

theorem local_energy_sum (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 1 ≤ b) (hr : 1 ≤ R)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (h : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P M (U w)) :
    physicalEnergy D (∑ w, U w) ≤ P*M * (sqrtBandFactor 0)^2 * (1/(b*ℓ)) ∧
    physicalEnergy D (spatialGradient D (∑ w, U w)) ≤
      P*M * (sqrtBandFactor 1)^2 * (1/(b*ℓ^3)) := by
  have hb' := zero_lt_one.trans_le hb
  have H (w : Bands D ℓ) := local_energy_one hD hb hr (wavelength_pos hD w) hp hm (h w)
  rw [spatialGradient_sum (fun w => (h w).smooth)]
  constructor
  · simpa using sum_energy_bound hb' hD hℓ 0 (mul_nonneg hp hm)
      (U := U) (fun w => (h w).smooth.continuous) (by intro w; simpa using (H w).1)
  exact sum_energy_bound hb' hD hℓ 1 (mul_nonneg hp hm)
    (fun w => continuous_spatialGradient D (h w).smooth) (fun w => (H w).2)

theorem local_top_sum (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 0 < b) (hr : ℓ ≤ R)
    (hp : 0 ≤ P) (h : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P M (U w)) (x : Torus) :
    let z := ∑ w, U w
    let T := P * τ b * (inverseBandFactor 3 * (ℓ^3)⁻¹)
    ‖z x‖ ≤ T ∧ ℓ * ‖spatialGradient D z x‖ ≤ T := by
  intro z T
  have hτ := τ_pos hb
  have H : (∑ w : Bands D ℓ, P * bandPeak b (wavelength D w)) ≤ T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_bands hD hℓ (by decide : 0 < 3))
      (by positivity : 0 ≤ P * τ b))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => by rw [bandPeak,div_eq_mul_inv,mul_assoc]
  unfold z
  rw [spatialGradient_sum (fun w => (h w).smooth),Finset.sum_apply,Finset.sum_apply]
  constructor
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => (h w).value x).trans H)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hℓ.le).trans (le_trans ?_ H)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hh := le_min ((mem_retained hℓ).mp w.property) hr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
    ((le_div_iff₀ (hℓ.trans_le hh)).mp ((h w).gradient x))

theorem local_derivatives_mass (hD : 0 < D) (hb : 1 ≤ b) (hr : 1 ≤ R)
    (hm : 0 ≤ M) (h : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P M (U w)) :
    let z := ∑ w, U w
    let T := Fintype.card (Bands D ℓ) * (M * √b)
    (∫ x, ‖spatialGradient D z x‖ ∂boxVolume D⁻¹) ≤ T ∧
    physicalL1 D (physicalLaplace D z) ≤ T := by
  intro z T
  have H (w : Bands D ℓ) := localMass_derivatives hb hr (wavelength_pos hD w)
  have hs (w) := (h w).smooth
  unfold z
  rw [spatialGradient_sum hs,physicalLaplace_sum hs]
  have he : T = ∑ _w : Bands D ℓ, M * √b := by simp [T]
  rw [he]
  constructor
  · simp only [Finset.sum_apply]
    refine (integral_norm_sum_le (fun w => continuous_spatialGradient D (hs w)) _).trans ?_
    refine Finset.sum_le_sum fun w _ => (h w).gradientMass.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (H w).1 hm
  refine (physicalL1_sum_le hD (fun w => (smooth_physicalLaplace (hs w) D).integrable)).trans ?_
  refine Finset.sum_le_sum fun w _ => (h w).laplace.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (H w).2 hm


end CriticalNS.Fourier
