module

public import CriticalNS.Vortex.PrimaryBudget
public import CriticalNS.Vortex.PrimarySource
public import CriticalNS.Vortex.ResidualDyadic

public import CriticalNS.Vortex.ImpulseBudget
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 主脉冲的振幅、时间导数和两种代价。窗口只需覆盖振幅的支撑。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse

variable {D γ τ ℓ s a b : ℝ}

theorem wave_smooth (ℓ τ s : ℝ) : ContDiff ℝ ∞ (waveAmplitude ℓ τ s) := by
  unfold waveAmplitude primaryAmp
  refine contDiff_const.mul (primaryWindow_smooth.comp ?_)
  exact (contDiff_id.sub contDiff_const).div_const _

theorem wave_ac (ℓ τ s a b : ℝ) :
    AbsolutelyContinuousOnInterval (waveAmplitude ℓ τ s) a b :=
  ((wave_smooth ℓ τ s).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval

theorem wave_zero (hτ : 0 < τ) (ℓ : ℝ) {t : ℝ} (ht : τ/4 ≤ |t-s|) :
    waveAmplitude ℓ τ s t = 0 := by
  have hz : 1/4 ≤ |(t-s)/τ| := by
    rw [abs_div, abs_of_pos hτ, le_div_iff₀ hτ]
    linarith
  simp [waveAmplitude,primaryAmp,primaryWindow_zero hz]

theorem wave_deriv (ℓ τ s t : ℝ) :
    deriv (waveAmplitude ℓ τ s) t =
      ℓ / τ^2 * deriv primaryWindow ((t-s)/τ) := by
  have hd : HasDerivAt (fun x => (x-s)/τ) (1/τ) t :=
    ((hasDerivAt_id' t).sub_const s).div_const τ
  have hp := ((primaryWindow_smooth.differentiable (by simp)) ((t-s)/τ)).hasDerivAt
  have he := ((hp.comp t hd).const_mul (ℓ / τ)).deriv
  exact he.trans (by ring)

theorem wave_outside (hτ : 0 < τ) (ℓ : ℝ) (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    ∀ t ∉ Ioc a b, waveAmplitude ℓ τ s t = 0 := by
  intro t ht
  apply wave_zero hτ
  by_contra! hn
  exact ht ⟨by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩

def primaryVariation := ∫ t, |deriv primaryWindow t|

theorem primaryVariation_int : Integrable (fun t => |deriv primaryWindow t|) :=
  ((primaryWindow_smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport
    primaryWindow_compact.deriv).abs

theorem primaryVariation_nonneg : 0 ≤ primaryVariation := integral_nonneg fun _ => abs_nonneg _


theorem wave_deriv_total (hτ : 0 < τ) (hl : 0 < ℓ) (s : ℝ) :
    (∫ t, |deriv (waveAmplitude ℓ τ s) t|) = ℓ/τ * primaryVariation := by
  simp_rw [wave_deriv,abs_mul,abs_of_pos (by positivity : 0 < ℓ/τ^2)]
  rw [integral_const_mul,time_rescale hτ _ (fun x => |deriv primaryWindow x|)]
  unfold primaryVariation
  field_simp

theorem wave_force_cost (hτ : 0 < τ) (hl : 0 < ℓ) (hg : 0 < γ) (s : ℝ) :
    2*π*primaryRadius γ τ ℓ ^ 3 * (∫ t, |deriv (waveAmplitude ℓ τ s) t|) =
      2*π*γ*τ*primaryVariation := by
  rw [wave_deriv_total hτ hl, primary_cube hg hτ hl]
  field_simp

theorem wave_stress_cost (hτ : 0 < τ) (hl : 0 < ℓ) (hg : 0 < γ)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    2*π*primaryRadius γ τ ℓ ^ 3 * (∫ t in Ioc a b, waveAmplitude ℓ τ s t ^ 2) =
      2*π*γ*ℓ*τ*c₂ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    simp [wave_outside hτ ℓ ha hb t ht]), primary_cube hg hτ hl]
  simp_rw [waveAmplitude,primaryAmp,mul_pow]
  rw [integral_const_mul,time_rescale hτ _ (fun x => primaryWindow x ^ 2)]
  unfold c₂ primarySq
  field_simp

theorem wave_deriv_outside (hτ : 0 < τ) (ℓ : ℝ) (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    ∀ t ∉ Ioc a b, deriv (waveAmplitude ℓ τ s) t = 0 := by
  intro t ht
  have hz : (t-s)/τ ∉ tsupport primaryWindow := by
    intro hc
    obtain ⟨hl,hu⟩ := primaryWindow_support hc
    exact ht ⟨by linarith [(le_div_iff₀ hτ).mp hl],by linarith [(div_le_iff₀ hτ).mp hu]⟩
  rw [wave_deriv,deriv_of_notMem_tsupport hz,mul_zero]

theorem wave_force_window (hτ : 0 < τ) (hl : 0 < ℓ) (hg : 0 < γ)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    2*π*primaryRadius γ τ ℓ ^ 3 * (∫ t in Ioc a b, |deriv (waveAmplitude ℓ τ s) t|) =
      2*π*γ*τ*primaryVariation := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    simp [wave_deriv_outside hτ ℓ ha hb t ht]), wave_force_cost hτ hl hg]

end CriticalNS.Scheme
