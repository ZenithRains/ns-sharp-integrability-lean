module

public import Hexagon.SmoothEnergyBalance
public import Hexagon.DampedIntervalProfile
import Mathlib.Tactic.Positivity

/-!
# 正时间光滑与强零迹

从任意开区间左端的单侧强 L² 零迹排除内点的非零速度。零迹只指从内部
趋近时的极限，开区间以外的函数值不参与结论。
-/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter Hexagon.Fourier
open scoped Topology ENNReal Interval

variable {I : Set ℝ} {u : Velocity} {E : ℝ → ℝ} {a s t T : ℝ}

namespace SmoothEnergy

theorem energy_trace (hI : I ∈ 𝓝[>] a) (h : ∀ r ∈ I, MemLp (u r) 2 dx)
    (h₀ : Tendsto (fun r => eLpNorm (u r) 2 dx) (𝓝[>] a) (𝓝 0)) :
    Tendsto (energy u) (𝓝[>] a) (𝓝 0) := by
  have ht : Tendsto (fun r => (eLpNorm (u r) 2 dx).toReal^2) (𝓝[>] a) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₀).pow 2
  apply ht.congr'
  filter_upwards [hI] with r hr
  exact (ltwo_sq (h r hr)).symm

theorem rest_of_energy_antitone (hI : I ∈ 𝓝[>] a) (h : ∀ r ∈ I, MemLp (u r) 2 dx)
    (he : AntitoneOn (energy u) I)
    (h₀ : Tendsto (fun r => eLpNorm (u r) 2 dx) (𝓝[>] a) (𝓝 0))
    (ht : t ∈ I) (hat : a < t) : AtRest (u t) := by
  apply (energy_eq_zero_iff (h t ht)).mp
  refine le_antisymm (ge_of_tendsto (energy_trace hI h h₀) ?_) (energy_nonneg u _)
  filter_upwards [hI,Ioo_mem_nhdsGT hat] with r hr hr'
  exact he hr ht hr'.2.le

theorem SmoothOn.zero_of_trace (hs : SmoothOn I u) (ho : IsOpen I)
    (hc : I.OrdConnected) (h : SolvesOn I u) (hI : I ∈ 𝓝[>] a)
    (h₀ : Tendsto (fun r => eLpNorm (u r) 2 dx) (𝓝[>] a) (𝓝 0))
    (ht : t ∈ I) (hat : a < t) : u t = 0 := by
  have hm (r) (hr : r ∈ I) : MemLp (u r) 2 dx :=
    (hs.slice ho hr).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have he := rest_of_energy_antitone hI hm (hs.energy_antitone ho h hc) h₀ ht hat
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  exact Measure.eq_of_ae_eq he (hs.slice ho ht).continuous continuous_const

end SmoothEnergy

open SmoothEnergy

theorem SolvesOn.smooth_positive_energy (h : SolvesOn (Ioi 0) u)
    (hs : SmoothOn (Ioi 0) u) (hs₀ : 0 < s) (hst : s < t) :
    energy u t + 2 * (∫ r in s..t, (eLpNorm (spatialGradient 1 (u r)) 2 dx).toReal^2) =
      energy u s :=
  hs.energy_identity isOpen_Ioi h (ordConnected_Ioi.uIcc_subset hs₀ (hs₀.trans hst))

theorem SolvesOn.smooth_positive_zero (h : SolvesOn (Ioi 0) u) (hs : SmoothOn (Ioi 0) u)
    (h₀ : Tendsto (fun r => eLpNorm (u r) 2 dx) (𝓝[>] 0) (𝓝 0)) :
    ∀ t : ℝ, 0 < t → u t = 0 :=
  fun _ ht => hs.zero_of_trace isOpen_Ioi ordConnected_Ioi h self_mem_nhdsWithin h₀ ht ht

theorem SolvesOn.smooth_interval_zero (h : SolvesOn (Ioo a T) u) (hs : SmoothOn (Ioo a T) u)
    (h₀ : Tendsto (fun r => eLpNorm (u r) 2 dx) (𝓝[>] a) (𝓝 0)) :
    ∀ t ∈ Ioo a T, u t = 0 :=
  fun _ ht => hs.zero_of_trace isOpen_Ioo ordConnected_Ioo h
    (Ioo_mem_nhdsGT (ht.1.trans ht.2)) h₀ ht ht.1

theorem ContinuousLp.strong_zero_trace (h : ContinuousLp 2 u) (hz : AtRest (u a)) :
    Tendsto (fun r => eLpNorm (u r) 2 dx) (𝓝[>] a) (𝓝 0) := by
  have hh := (h.2 a).mono_left (nhdsWithin_le_nhds (s := Ioi a))
  rw [ENNReal.ofReal_ofNat] at hh
  apply hh.congr'
  refine Eventually.of_forall (fun r => eLpNorm_congr_ae ?_)
  filter_upwards [hz] with x hx
  simp [hx]

theorem Profile.not_smooth_after_rest (h : Profile E u) (h₀ : E a = 0)
    (ht : t ∈ Ioo a T) (hp : 0 < E t) : ¬ SmoothOn (Ioo a T) u := by
  intro hs
  have hc := h.2.2.2.2.1 2 (by norm_num) (by norm_num)
  have hz := (h.1.restrict _).smooth_interval_zero hs
    (hc.strong_zero_trace ((h.rest_iff a).mpr h₀)) t ht
  exact hp.ne' ((h.rest_iff t).mp (by rw [hz]; exact EventuallyEq.rfl))

theorem weakThree_of_memLp_three {v : Slice} (h : MemLp v 3 dx) : WeakThree v := by
  have hi : Integrable (fun x => ‖v x‖^3) dx :=
    MemLp.integrable_norm_pow (p := 3) (by simpa using h) (by decide)
  refine ⟨h.aestronglyMeasurable,∫ x, ‖v x‖^3 ∂dx,fun r hr => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
    (by positivity : 0 ≤ r^3))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all dx fun x => by dsimp; positivity) hi (r^3))
  exact fun _ hx => pow_le_pow_left₀ hr.le (le_of_lt hx) _

theorem Profile.not_memLp_at_positive (h : Profile E u) (ht : 0 < E t)
    {p : ℝ≥0∞} (hp : 3 ≤ p) : ¬ MemLp (u t) p dx :=
  fun hm => h.2.2.2.2.2.2 t ht (weakThree_of_memLp_three (hm.mono_exponent hp))

/-- 在任意正能量时刻，更换零测集上的值也无法得到连续空间代表。 -/
theorem Profile.no_continuous_version (h : Profile E u) (ht : 0 < E t)
    {v : Slice} (hv : Continuous v) : ¬ u t =ᵐ[dx] v :=
  fun he => h.not_memLp_at_positive ht le_rfl (MemLp.ae_eq he.symm
    (hv.memLp_of_hasCompactSupport (.of_compactSpace _)))

end Hexagon
