module

public import CriticalNS.Correction.RawEquation
public import CriticalNS.Correction.DampedLipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 分开能量的定性绝对连续性和实际差商界。对空间积分求导只要求给定时刻几乎处处的点态时间导数及局部一致差商界。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open scoped RealInnerProductSpace NNReal

theorem energy_slope {X V : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : ℝ → X → V} {w : X → V} {t : ℝ} {L : ℝ≥0} {C : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (hC : 0 ≤ C) (hm : ∀ r ∈ s, AEStronglyMeasurable (u r) μ)
    (hw : AEStronglyMeasurable w μ) (hb : ∀ r ∈ s, ∀ x, ‖u r x‖ ≤ C)
    (hl : ∀ x, LipschitzOnWith L (fun r => u r x) s)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun r => u r x) (w x) t) :
    HasDerivAt (fun r => ∫ x, ‖u r x‖ ^ 2 ∂μ)
      (2 * ∫ x, ⟪u t x, w x⟫ ∂μ) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x => ‖u r x‖ ^ 2) μ := by
    filter_upwards [hs] with r hr
    exact ((hm r hr).norm.pow 2)
  have hF_int : Integrable (fun x => ‖u t x‖ ^ 2) μ := by
    refine Integrable.of_bound ((hm t ht).norm.pow 2) (C ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht x) 2
  have hF'_meas : AEStronglyMeasurable (fun x => 2 * ⟪u t x, w x⟫) μ := by
    exact aestronglyMeasurable_const.mul ((hm t ht).inner hw)
  have h_lip : ∀ᵐ x ∂μ,
      LipschitzOnWith (Real.nnabs (2 * C * (L : ℝ))) (fun r => ‖u r x‖ ^ 2) s := by
    refine Eventually.of_forall fun x => lipschitzOnWith_iff_norm_sub_le.2 fun r₁ hr₁ r₂ hr₂ => ?_
    have h1 : ‖u r₁ x - u r₂ x‖ ≤ (L : ℝ) * ‖r₁ - r₂‖ :=
      lipschitzOnWith_iff_norm_sub_le.1 (hl x) hr₁ hr₂
    have h2 : |‖u r₁ x‖ - ‖u r₂ x‖| ≤ ‖u r₁ x - u r₂ x‖ := abs_norm_sub_norm_le _ _
    have h3 : |‖u r₁ x‖ + ‖u r₂ x‖| ≤ 2 * C := by
      rw [abs_of_nonneg (by positivity)]
      linarith [hb r₁ hr₁ x, hb r₂ hr₂ x]
    rw [Real.norm_eq_abs,sq_sub_sq,abs_mul,Real.coe_nnabs,abs_of_nonneg (by positivity :
      0 ≤ 2*C*(L : ℝ)),mul_assoc (2*C)]
    exact mul_le_mul h3 (h2.trans h1) (abs_nonneg _) (by positivity)
  have h_bound_int : Integrable (fun _ : X => 2 * C * (L : ℝ)) μ := integrable_const _
  have h_diff : ∀ᵐ x ∂μ, HasDerivAt (fun r => ‖u r x‖ ^ 2) (2 * ⟪u t x, w x⟫) t := by
    filter_upwards [hd] with x hx
    exact hx.norm_sq
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_lip hs hF_meas hF_int hF'_meas
    h_lip h_bound_int h_diff).2
  rwa [integral_const_mul] at h_main

theorem abs_sub_le_of_ae_rate {f : ℝ → ℝ} {C : ℝ}
    (hc : ∀ s t, AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ t, |deriv f t| ≤ C) (s t : ℝ) : |f s - f t| ≤ C * |s-t| := by
  rw [← (hc t s).integral_deriv_eq_sub,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  exact hd.mono fun x h _ => (Real.norm_eq_abs _).trans_le h

variable {u H : Velocity} {D M : ℝ}

theorem energy_variation {u v : Slice} {μ : Measure Torus} [IsFiniteMeasure μ]
    (hu : Continuous u) (hv : Continuous v)
    {L : ℝ} (hd : ∀ x, ‖u x - v x‖ ≤ L) :
    |(∫ x, ‖u x‖^2 ∂μ) - (∫ x, ‖v x‖^2 ∂μ)| ≤
      L * ((∫ x, ‖u x‖ ∂μ) + (∫ x, ‖v x‖ ∂μ)) := by
  have hL : Integrable (fun x => ‖u x‖) μ :=
    hu.norm.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hR : Integrable (fun x => ‖v x‖) μ :=
    hv.norm.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hi : Integrable (fun x => ‖u x‖^2) μ :=
    (hu.norm.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hj : Integrable (fun x => ‖v x‖^2) μ :=
    (hv.norm.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  rw [← integral_sub hi hj,← Real.norm_eq_abs,← integral_add hL hR,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hL.add hR).const_mul L) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ ‖u x‖ + ‖v x‖),mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le (u x) (v x)).trans (hd x)) (by positivity)


theorem kinetic_ac {μ : Measure Torus} [IsFiniteMeasure μ] (hM : 0 ≤ M)
    (hu : ∀ t, SmoothSlice (u t)) (hb : ∀ t x, ‖u t x‖ ≤ M)
    (hl : ∀ s t, TimeLipschitzOn u s t) (s t : ℝ) :
    AbsolutelyContinuousOnInterval (fun r => ∫ x, ‖u r x‖^2 ∂μ) s t := by
  obtain ⟨L,hL⟩ := hl (min s t) (max s t) 0
  have h1 (r : ℝ) : (∫ x, ‖u r x‖ ∂μ) ≤ μ.real univ * M := by
    rw [← smul_eq_mul,← integral_const]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const _) (ae_of_all _ (hb r))
  have hp : 0 ≤ (L:ℝ) * (2 * μ.real univ * M) := by positivity
  refine LipschitzOnWith.absolutelyContinuousOnInterval
    (K := ⟨_,hp⟩) (lipschitzOnWith_iff_norm_sub_le.mpr ?_)
  intro r hr q hq
  rw [Real.norm_eq_abs]
  have hd (x : Torus) : ‖u r x - u q x‖ ≤ (L:ℝ) * ‖r-q‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp (hL [] le_rfl x) hr hq
  refine (energy_variation (hu r).continuous (hu q).continuous hd).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (h1 r) (h1 q)) (by positivity)).trans_eq ?_
  change _ = (L:ℝ) * (2 * μ.real univ * M) * ‖r-q‖
  ring

theorem kinetic_derivative {μ : Measure Torus} [IsFiniteMeasure μ] (hM : 0 ≤ M)
    (hu : ∀ t, SmoothSlice (u t)) (hb : ∀ t x, ‖u t x‖ ≤ M)
    (hl : ∀ s t, TimeLipschitzOn u s t)
    {t : ℝ} {X : Slice} (hX : SmoothSlice X)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun s => u s x) (X x) t) :
    HasDerivAt (fun r => ∫ x, ‖u r x‖^2 ∂μ)
      (2 * ∫ x, ⟪u t x,X x⟫ ∂μ) t := by
  obtain ⟨L,hL⟩ := hl (t-1) (t+1) 0
  exact energy_slope (s := Icc (t-1) (t+1)) (L := L)
    (Icc_mem_nhds (by linarith) (by linarith)) hM
    (fun r _ => (hu r).continuous.aestronglyMeasurable)
    hX.continuous.aestronglyMeasurable (fun r _ => hb r) (hL [] le_rfl) hd


end CriticalNS.Scheme
