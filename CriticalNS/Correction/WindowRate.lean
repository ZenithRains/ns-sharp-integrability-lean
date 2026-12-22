module

public import CriticalNS.Transport.PrimaryEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 窗口乘积的全局差分代价。仅需在窗口可能非零的集合中控制填充振幅，
保留窗函数和能量缺口两部分的贡献。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

theorem window_lip {ψ u : ℝ → ℝ} {H K M τ c j : ℝ} {S : Set ℝ}
    (ht : 0 < τ) (hk : 0 ≤ K) (hh : 0 ≤ H) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hw : ∀ s, |ψ s| ≤ 1) (hd : ∀ s t, |ψ s - ψ t| ≤ K * |s-t|)
    (hz : ∀ s ∉ S, ψ (s/τ-j) = 0)
    (hu : ∀ t ∈ S, |u t| ≤ M) (hdu : ∀ s ∈ S, ∀ t ∈ S, |u s-u t| ≤ H/τ * |s-t|)
    (s t : ℝ) :
    |c/τ * ψ (s/τ-j) * u s - c/τ * ψ (t/τ-j) * u t| ≤
       c*(K*M+H)/τ^2 * |s-t| := by
  have hψ : ∀ a b : ℝ, |ψ (a / τ - j) - ψ (b / τ - j)| ≤ K / τ * |a - b| := by
    intro a b
    calc |ψ (a / τ - j) - ψ (b / τ - j)|
        ≤ K * |(a / τ - j) - (b / τ - j)| := hd _ _
      _ = K * (|a - b| / τ) := by
          have hEq : (a / τ - j) - (b / τ - j) = (a - b) / τ := by ring
          rw [hEq, abs_div, abs_of_pos ht]
      _ = K / τ * |a - b| := by ring
  suffices hmain : ∀ a b : ℝ,
      |ψ (a / τ - j) * u a - ψ (b / τ - j) * u b| ≤ (K * M + H) / τ * |a - b| by
    calc |c / τ * ψ (s / τ - j) * u s - c / τ * ψ (t / τ - j) * u t|
        = |c / τ * (ψ (s / τ - j) * u s - ψ (t / τ - j) * u t)| := by congr 1; ring
      _ = c / τ * |ψ (s / τ - j) * u s - ψ (t / τ - j) * u t| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ c / τ * ((K * M + H) / τ * |s - t|) :=
          mul_le_mul_of_nonneg_left (hmain s t) (by positivity)
      _ = c * (K * M + H) / τ ^ 2 * |s - t| := by ring
  have hmix : ∀ a b : ℝ, a ∈ S → b ∉ S →
      |ψ (a / τ - j) * u a - ψ (b / τ - j) * u b| ≤ (K * M + H) / τ * |a - b| := by
    intro a b ha hb
    have hzb : ψ (b / τ - j) = 0 := hz b hb
    calc |ψ (a / τ - j) * u a - ψ (b / τ - j) * u b|
        = |(ψ (a / τ - j) - ψ (b / τ - j)) * u a| := by rw [hzb]; simp
      _ = |ψ (a / τ - j) - ψ (b / τ - j)| * |u a| := abs_mul _ _
      _ ≤ (K / τ * |a - b|) * M :=
          mul_le_mul (hψ a b) (hu a ha) (abs_nonneg _) (by positivity)
      _ ≤ (K * M + H) / τ * |a - b| := by
          have : (K / τ * |a - b|) * M = (K * M) / τ * |a - b| := by ring
          rw [this]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact div_le_div_of_nonneg_right (by linarith) ht.le
  intro a b
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · calc |ψ (a / τ - j) * u a - ψ (b / τ - j) * u b|
          = |(ψ (a / τ - j) - ψ (b / τ - j)) * u a + ψ (b / τ - j) * (u a - u b)| := by congr 1; ring
        _ ≤ |(ψ (a / τ - j) - ψ (b / τ - j)) * u a| + |ψ (b / τ - j) * (u a - u b)| :=
            abs_add_le _ _
        _ = |ψ (a / τ - j) - ψ (b / τ - j)| * |u a| + |ψ (b / τ - j)| * |u a - u b| := by
            rw [abs_mul, abs_mul]
        _ ≤ (K / τ * |a - b|) * M + 1 * (H / τ * |a - b|) :=
            add_le_add
              (mul_le_mul (hψ a b) (hu a ha) (abs_nonneg _) (by positivity))
              (mul_le_mul (hw _) (hdu a ha b hb) (abs_nonneg _) zero_le_one)
        _ = (K * M + H) / τ * |a - b| := by ring
    · exact hmix a b ha hb
  · by_cases hb : b ∈ S
    · rw [abs_sub_comm, abs_sub_comm a b]
      exact hmix b a hb ha
    · rw [hz a ha, hz b hb]
      simp only [zero_mul, sub_self, abs_zero]
      positivity

open MeasureTheory
open scoped NNReal
theorem scaled_window_integrals {A : ℝ → ℝ} {r a b τ H : ℝ} {K : ℝ≥0}
    (ht : 0 < τ) (hab : a ≤ b) (hwidth : b-a ≤ 4*τ/3) (hr : r^3 = τ^2)
    (hA : LipschitzWith K A) (hb : ∀ t ∈ Ioc a b, |A t| ≤ H/τ) :
    r^3 * (∫ t in Ioc a b, |deriv A t|) ≤ (4/3) * τ^3 * K ∧
    r^3 * (∫ t in Ioc a b, (A t)^2) ≤ (4/3) * τ * H^2 := by
  have : Fact (volume (Ioc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hvol : (volume.restrict (Ioc a b)).real univ = b - a := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab)]
  have hconst : ∀ c : ℝ, (∫ _ in Ioc a b, c) = (b - a) * c := by
    intro c
    rw [integral_const, hvol, smul_eq_mul]
  constructor
  · have h1 : (∫ t in Ioc a b, |deriv A t|) ≤ ∫ _ in Ioc a b, (K : ℝ) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun _ => ?_)
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA
    rw [hconst] at h1
    have h2 : (b - a) * (K : ℝ) ≤ (4 * τ / 3) * (K : ℝ) :=
      mul_le_mul_of_nonneg_right hwidth K.coe_nonneg
    have h3 : r^3 * (∫ t in Ioc a b, |deriv A t|) ≤ τ^2 * ((4 * τ / 3) * (K : ℝ)) := by
      rw [hr]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg τ)
    linarith
  · have h1 : (∫ t in Ioc a b, (A t)^2) ≤ ∫ _ in Ioc a b, (H / τ)^2 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_const _) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht_mem => ?_)
      have hAt := hb t ht_mem
      nlinarith [abs_nonneg (A t), sq_abs (A t)]
    rw [hconst] at h1
    have h2 : (b - a) * (H / τ)^2 ≤ (4 * τ / 3) * (H / τ)^2 :=
      mul_le_mul_of_nonneg_right hwidth (sq_nonneg _)
    have h3 : r^3 * (∫ t in Ioc a b, (A t)^2) ≤ τ^2 * ((4 * τ / 3) * (H / τ)^2) := by
      rw [hr]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg τ)
    have h4 : τ^2 * ((4 * τ / 3) * (H / τ)^2) = (4 / 3) * τ * H^2 := by
      have hτ : τ ≠ 0 := ht.ne'
      field_simp
    linarith


end CriticalNS.Pulse
