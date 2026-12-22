module

public import CriticalNS.Vortex.PositivePaths
public import CriticalNS.Vortex.WindowMass
public import CriticalNS.Vortex.PulseImpulse
public import CriticalNS.Transport.PulseEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 实际主脉冲沿理想轨迹的平移分布。D 是空间周期，d 和 ℓ 均是物理长度。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse

variable {Q d D τ ℓ : ℝ}

theorem travel_le_one (Q : ℝ) : travel Q ≤ 1 := by
  have hQ := (majorantRadius_ge Q).trans' zero_le_one
  have hM := momentMax_nonneg 36 1
  have hd : 0 ≤ 3 * (majorantRadius Q * momentMax 36 1) * 2^36 := by positivity
  exact (div_le_self (by norm_num : (0:ℝ) ≤ 1/6) (le_add_of_nonneg_right hd)).trans (by norm_num)

def travelLength (Q d : ℝ) := travel Q * min d 1

theorem travelLength_pos (Q : ℝ) (hd : 0 < d) : 0 < travelLength Q d :=
  mul_pos (travel_pos _) (lt_min hd zero_lt_one)

theorem travelLength_le (Q d : ℝ) : travelLength Q d ≤ travel Q * d :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) (travel_pos _).le

theorem travelLength_unit (Q : ℝ) (hd : 0 < d) : travelLength Q d ∈ Icc (0:ℝ) 1 :=
  ⟨(travelLength_pos _ hd).le, (mul_le_of_le_one_right (travel_pos _).le (min_le_right d 1)).trans
    (travel_le_one _)⟩

def excursion (ℓ : ℝ) (e : Dir) (s : ℝ) := (ℓ * primitive s) • direction e

def shift (D ℓ : ℝ) (e : Dir) (s : ℝ) : Torus := scaledWrap D⁻¹ (excursion ℓ e s)

theorem excursion_continuous (ℓ : ℝ) (e : Dir) : Continuous (excursion ℓ e) :=
  (continuous_const.mul primitive_continuous).smul continuous_const

theorem shift_continuous (D ℓ : ℝ) (e : Dir) : Continuous (shift D ℓ e) :=
  wrap_continuous.comp ((excursion_continuous ℓ e).const_smul D⁻¹)

theorem shift_le (hD : 0 < D) (hℓ : 0 ≤ ℓ) (e : Dir) (s : ℝ) :
    flatDist (shift D ℓ e s) 0 ≤ (5/12) * (ℓ/D) := by
  have hp := primitive_bounds s
  have h := flatDist_scaledWrap_le (inv_pos.mpr hD) (excursion ℓ e s) 0
  rw [show scaledWrap D⁻¹ 0 = 0 by simp [scaledWrap,wrap_zero], dist_zero_right,
    excursion, norm_smul, direction_norm, mul_one, Real.norm_of_nonneg (mul_nonneg hℓ hp.1)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.2 hℓ)
    (inv_pos.mpr hD).le).trans_eq (by ring))

def pathLaw (D ℓ : ℝ) (e : Dir) := densityLaw volume primarySq (shift D ℓ e)

instance pathLaw_prob (D ℓ : ℝ) (e : Dir) : IsProbabilityMeasure (pathLaw D ℓ e) :=
  densityLaw_probability (shift_continuous _ _ _).measurable primarySq_int primarySq_nonneg c₂_pos

theorem pathLaw_short (hD : 0 < D) (hd : 0 < d) (Q : ℝ) (e : Dir) :
    ∀ᵐ y ∂pathLaw D (travelLength Q d) e, flatDist y 0 ≤ travel Q * (d/D) := by
  refine ae_densityLaw _ _ (shift_continuous _ _ _).measurable
    (isClosed_le (continuous_flatDist 0) continuous_const).measurableSet fun s => ?_
  exact (shift_le hD (travelLength_pos _ hd).le e s).trans
    ((mul_le_of_le_one_left (div_nonneg (travelLength_pos _ hd).le hD.le)
      (by norm_num : (5:ℝ)/12 ≤ 1)).trans ((div_le_div_of_nonneg_right
        (travelLength_le Q d) hD.le).trans_eq (mul_div_assoc _ _ _)))

theorem pathMean_eq (D ℓ : ℝ) (e : Dir) {f : Torus → ℝ} (hf : Continuous f) (x : Torus) :
    pathMean (pathLaw D ℓ e) f x =
      c₂⁻¹ * ∫ s, primaryWindow s ^ 2 * f (x - shift D ℓ e s) := by
  exact integral_densityLaw (shift_continuous D ℓ e).measurable primarySq_measurable
    primarySq_nonneg c₂_pos (f := fun y => f (x-y))
    (hf.comp (continuous_const.sub continuous_id)).stronglyMeasurable

def waveAmplitude (ℓ τ s₀ t : ℝ) := primaryAmp ℓ τ (primaryWindow ((t-s₀)/τ))

def wavePath (ℓ τ s₀ : ℝ) (e : Dir) (y : Vec) (t : ℝ) :=
  y + excursion ℓ e ((t-s₀)/τ)

theorem wave_motion (ℓ τ s₀ : ℝ) (e : Dir) (y : Vec) (I : Set ℝ) :
    IdealMotion I (waveAmplitude ℓ τ s₀) (direction e) (wavePath ℓ τ s₀ e y) := by
  intro t _
  have hd : HasDerivAt (fun z => (z-s₀)/τ) (1/τ) t :=
    ((hasDerivAt_id' t).sub_const s₀).div_const τ
  have hp := (primitive_deriv ((t-s₀)/τ)).comp t hd
  have hv := (((hp.const_mul ℓ).smul_const (direction e)).const_add y)
  rw [show ℓ * (primaryWindow ((t-s₀)/τ) * (1/τ)) = waveAmplitude ℓ τ s₀ t by
    unfold waveAmplitude primaryAmp; ring] at hv
  exact hv.hasDerivWithinAt

theorem wave_initial (hτ : 0 < τ) (ℓ s₀ : ℝ) (e : Dir) (y : Vec)
    {t : ℝ} (ht : t ≤ s₀ - τ/4) : wavePath ℓ τ s₀ e y t = y := by
  have h : (t-s₀)/τ ≤ -(1/4:ℝ) := (div_le_iff₀ hτ).mpr (by linarith)
  simp [wavePath, excursion, primitive_zero h]

theorem wave_in_box (ℓ τ D s₀ : ℝ) (e : Dir) (y : Vec) (t : ℝ) :
    scaledWrap D⁻¹ (wavePath ℓ τ s₀ e y t) =
      scaledWrap D⁻¹ y + shift D ℓ e ((t-s₀)/τ) :=
  scaledWrap_add _ _ _


end CriticalNS.Scheme
