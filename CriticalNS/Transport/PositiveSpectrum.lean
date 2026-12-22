module

public import CriticalNS.Foundation.LowKernel
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 低通截断的 Fourier 变换取模平方，得到频谱半径为四的非负 Schwartz 函数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate Convolution SchwartzMap

def bump : 𝓢(Vec, ℂ) := compactSupport_lowProfile.toSchwartzMap smooth_lowProfile

def seed (x : Vec) : ℝ := ‖𝓕 lowProfile x‖^2

def seedSpectrum : 𝓢(Vec, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bump bump

theorem seed_nonneg (x : Vec) : 0 ≤ seed x := sq_nonneg _

theorem conj_low (x : Vec) : conj (𝓕 lowProfile x) = 𝓕 lowProfile x := by
  have he : 𝓕⁻ lowProfile = 𝓕 lowProfile := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    congr 1
    funext z
    rw [lowProfile, lowProfile, cutoff_eq, cutoff_eq, norm_neg]
  refine Eq.trans (b := 𝓕⁻ lowProfile x) ?_ (congrFun he x)
  rw [Real.fourier_eq', ← integral_conj, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [smul_eq_mul, lowProfile, ← Complex.exp_conj, map_ofNat]

theorem seed_as_fourier : (fun x => (seed x : ℂ)) = (𝓕 seedSpectrum : 𝓢(Vec, ℂ)) := by
  rw [seedSpectrum, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply]
  funext x
  change (↑(‖𝓕 lowProfile x‖ ^ 2) : ℂ) = 𝓕 lowProfile x * 𝓕 lowProfile x
  rw [Complex.ofReal_pow, ← Complex.conj_mul', conj_low]

theorem seed_continuous : Continuous seed :=
  (show Continuous (𝓕 lowProfile) from (𝓕 bump).continuous).norm.pow 2

theorem seed_zero : 0 < seed 0 := by
  have hpos : 0 < ∫ z, cutoff z :=
    smooth_cutoff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero compactSupport_cutoff
      cutoff_nonneg (x := 0) (by rw [(cutoff_eq_one_iff _).mpr (by simp)]; norm_num)
  have he : 𝓕 lowProfile 0 = ↑(∫ z, cutoff z) := by
    simp [Real.fourier_eq', lowProfile, integral_complex_ofReal]
  rw [seed, he, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact pow_pos hpos _

theorem integrable_seed_moment (p : ℕ) : Integrable (fun x => seed x * (1+‖x‖)^p) := by
  have hi := integrable_weighted_schwartz (𝓕 seedSpectrum) 1 p
  simp_rw [← seed_as_fourier, Complex.norm_real, Real.norm_of_nonneg (seed_nonneg _), one_mul] at hi
  exact hi

theorem integrable_seed : Integrable seed := by simpa using integrable_seed_moment 0

theorem seedSpectrum_zero {z : Vec} (hz : 4 ≤ ‖z‖) : seedSpectrum z = 0 := by
  rw [seedSpectrum, SchwartzMap.convolution_apply]
  change (∫ u, lowProfile u * lowProfile (z-u)) = 0
  have he (u : Vec) : lowProfile u * lowProfile (z-u) = 0 := by
    rcases le_total 2 ‖u‖ with hu | hu
    · simp [lowProfile, (cutoff_eq_zero_iff u).mpr hu]
    · have hb : 2 ≤ ‖z-u‖ := by linarith [norm_sub_norm_le z u]
      simp [lowProfile, (cutoff_eq_zero_iff _).mpr hb]
  simp_rw [he, integral_zero]

theorem seed_band {ξ : Vec} (h : 4 ≤ ‖ξ‖) : 𝓕 (fun y => (seed y : ℂ)) ξ = 0 := by
  rw [seed_as_fourier]
  have he := Real.fourierInv_eq_fourier_neg ((𝓕 seedSpectrum : 𝓢(Vec, ℂ))) (-ξ)
  rw [neg_neg, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at he
  rw [← he]
  exact seedSpectrum_zero (by rwa [norm_neg])

end CriticalNS.Scheme
