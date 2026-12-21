module

public import Hexagon.PositiveLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 引理 2.5 中任意时间窗的正分解

短路径只用原函数在 [0,1] 中取值。时间窗连续即可，归一化常数为其实际
平方积分，位移和质量常数独立于所选时间窗。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped Pulse
open scoped Real ContDiff

variable {φ : ℝ → ℝ} {D d Q ℓ : ℝ} {H : TensorField}

def windowPrimitive (φ : ℝ → ℝ) (s : ℝ) := ∫ t in Iic s, φ t

def windowShift (φ : ℝ → ℝ) (D ℓ : ℝ) (e : Dir) (s : ℝ) : Torus :=
  scaledWrap D⁻¹ ((ℓ * windowPrimitive φ s) • direction e)

def windowMean (φ : ℝ → ℝ) (D ℓ : ℝ) (e : Dir) (f : Torus → ℝ) (x : Torus) :=
  (∫ s, φ s ^ 2)⁻¹ * ∫ s, φ s ^ 2 * f (x - windowShift φ D ℓ e s)

theorem window_primitive_deriv (hc : Continuous φ) (hi : Integrable φ) (s : ℝ) :
    HasDerivAt (windowPrimitive φ) (φ s) s := by
  have he : windowPrimitive φ = fun t => (∫ x in (0:ℝ)..t, φ x) + windowPrimitive φ 0 := by
    funext t
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (hi.integrableOn (s := Iic 0)) (hi.integrableOn (s := Iic t)))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem window_primitive_range (hi : Integrable φ)
    (hs : tsupport φ ⊆ Icc (-(1/4:ℝ)) (1/4)) (hb : ∀ s, φ s ∈ Icc (0:ℝ) 1) (s : ℝ) :
    windowPrimitive φ s ∈ Icc (0:ℝ) (1/2) := by
  have hp (r) := (hb r).1
  refine ⟨integral_nonneg hp, (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ hp) hi).trans ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := φ) (s := Icc (-(1/4:ℝ)) (1/4))
    (fun r hr => image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)))]
  refine (setIntegral_mono_on hi.integrableOn (integrableOn_const
    (measure_Icc_lt_top (μ := volume) (a := -(1/4:ℝ)) (b := 1/4)).ne)
    measurableSet_Icc (fun r _ => (hb r).2)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul]
  ring

theorem window_shift_bound (hi : Integrable φ)
    (hs : tsupport φ ⊆ Icc (-(1/4:ℝ)) (1/4)) (hb : ∀ s, φ s ∈ Icc (0:ℝ) 1)
    (hD : 0 < D) (hℓ : 0 ≤ ℓ) (e : Dir) (s : ℝ) :
    flatDist (windowShift φ D ℓ e s) 0 ≤ ℓ/(2*D) := by
  have hp := window_primitive_range hi hs hb s
  have h := flatDist_scaledWrap_le (inv_pos.mpr hD)
    ((ℓ * windowPrimitive φ s) • direction e) 0
  rw [show scaledWrap D⁻¹ 0 = 0 by simp [scaledWrap,wrap_zero],dist_zero_right,
    norm_smul,direction_norm,mul_one,Real.norm_of_nonneg (mul_nonneg hℓ hp.1)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.2 hℓ)
    (inv_pos.mpr hD).le).trans_eq (by ring))

/-- 所有合格的窗共用同一个位移常数。实际半波长余量允许 ℓ 增至两倍。 -/
theorem lemma_2_5_window (hc : Continuous φ) (hn : φ ≠ 0)
    (hs : tsupport φ ⊆ Icc (-(1/4:ℝ)) (1/4)) (hb : ∀ s, φ s ∈ Icc (0:ℝ) 1)
    (hQ : 0 < Q) (hd : 0 < d) (hD : 0 < D)
    (hH : ∀ i j, H i j ∈ band (freqBall (d/D) Q))
    (hsym : ∀ x i j, H i j x = H j i x) (hℓ : 0 ≤ ℓ) (hshort : ℓ ≤ 2 * travel Q * d) :
    let h := d/D
    let ρ := pressurePart h Q H
    0 < travel Q ∧ ρ ∈ band (freqBall h (majorantRadius Q)) ∧
    ∃ m : Dir → Torus → ℝ,
      (∀ e, m e ∈ band (freqBall h (majorantRadius Q))) ∧
      (∀ e x, 0 ≤ m e x ∧ m e x ≤ 6 * lowCost (2*π/Q) * positiveAverage h H x) ∧
      (∀ x i j, ∑ e, windowMean φ D ℓ e (m e) x * dyad e i j =
        H i j x + ρ x * Hill.axis i j) ∧
      (∑ e, ∫ x, |m e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) H ∧
      (∑ e, ∫ x, m e x ∂dx) = ∫ x, 3 * ρ x + ∑ i, H i i x ∂dx := by
  have hh := div_pos hd hD
  have hφ : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hφ
  have hpr : Continuous (windowPrimitive φ) :=
    continuous_iff_continuousAt.mpr fun s => (window_primitive_deriv hc hi s).continuousAt
  have hshift (e) : Measurable (windowShift φ D ℓ e) :=
    (wrap_continuous.comp (((continuous_const.mul hpr).smul
      (continuous_const (y := direction e))).const_smul D⁻¹)).measurable
  let g := fun s => φ s ^ 2
  have hgc : Continuous g := hc.pow 2
  have hg : Integrable g :=
    hgc.integrable_of_hasCompactSupport
      (hφ.comp_left (g := fun x : ℝ => x^2) (by norm_num))
  have hg₀ (s) : 0 ≤ g s := sq_nonneg _
  have hg' : 0 < ∫ s, g s := by
    obtain ⟨s,hs'⟩ := Function.ne_iff.mp hn
    exact hgc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hφ.comp_left (g := fun x : ℝ => x^2) (by norm_num)) hg₀ (x := s) (pow_ne_zero 2 hs')
  let μ := fun e => densityLaw volume g (windowShift φ D ℓ e)
  let _ : ∀ e, IsProbabilityMeasure (μ e) := fun e => densityLaw_probability (hshift e) hg hg₀ hg'
  have hμ (e) : ∀ᵐ y ∂μ e, flatDist y 0 ≤ travel Q * (d/D) := by
    refine ae_densityLaw _ _ (hshift e)
      (isClosed_le (continuous_flatDist 0) continuous_const).measurableSet fun s => ?_
    exact (window_shift_bound hi hs hb hD hℓ e s).trans
      ((div_le_div_of_nonneg_right hshort (by positivity : 0 ≤ 2*D)).trans_eq (by ring))
  obtain ⟨m,hm,he,hb',hrep⟩ := exists_starts hh hQ hH hsym hμ
  have hp (e x) : 0 ≤ m e x :=
    (div_nonneg (majorant_nonneg hh hQ hH x) (by norm_num : (0:ℝ) ≤ 2)).trans (hb' e x).1
  refine ⟨travel_pos Q,pressure_mem hh Q H,m,hm,fun e x => ⟨hp e x,?_⟩,?_,
    mass_physical hD (starts_mass_bound hh hQ hH hsym hm hp he),?_⟩
  · exact (hb' e x).2.trans_eq (by unfold majorant; ring)
  · intro x i j
    have hpath (e) : pathMean (μ e) (m e) x = windowMean φ D ℓ e (m e) x :=
      integral_densityLaw (hshift e) hgc.measurable hg₀ hg'
        (f := fun y => m e (x-y)) ((hm e).1.continuous.comp
          (continuous_const.sub continuous_id)).stronglyMeasurable
    have hr := hrep x i j
    simp_rw [hpath] at hr
    exact hr
  apply (starts_mass hm hsym he).trans
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold pressurePart
  ring

theorem travelLength_short (Q : ℝ) (hd : 0 < d) :
    travelLength Q d ≤ 2 * travel Q * d :=
  (travelLength_le Q d).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (travel_pos Q).le (by norm_num : (1:ℝ) ≤ 2)) hd.le)

theorem primary_windowMean (D ℓ : ℝ) (e : Dir) (f : Torus → ℝ) :
    windowMean primaryWindow D ℓ e f = averagePath D ℓ e f := rfl

end Hexagon.Positive
