module

public import CriticalNS.Correction.LerayPrice
public import CriticalNS.Correction.DampedPoint
import CriticalNS.Vortex.ResidualCutoff
import Mathlib.Tactic.Positivity

/-! 把有限频带的代价传至 Leray 投影本身。两端共用逐带最小值，
点态端通过光滑投影的低通一致逼近得到，不要求端点投影有界。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Filter Set
open scoped Real FourierTransform Topology

variable {D r U W : ℝ} {v : Slice}

theorem priorBand_point_limit (hD : 0 < D) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) (x : Torus) :
    Tendsto (fun n => (∑ i ∈ Finset.range (n+1), priorBand D i v) x) atTop (𝓝 (v x)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_spatialGradient D hv).continuousOn
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_univ _))
  have hl := gradient_lipschitz hD hv (fun y => hC y (mem_univ _))
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have he := (((ht.const_mul (2*π)).mul_const
    (∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖)).mul_const (D*C))
  rw [mul_zero,zero_mul,zero_mul] at he
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) he)
  have hr : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [band_prefix hD,vector_lowPass_of_mean_zero hr hv.integrable hz]
  exact norm_low_sub_le hr hv.integrable (mul_nonneg hD.le hp) hl x

theorem priorBand_mass_bound (hD : 0 < D) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) {c : ℕ → ℝ} (hc : Summable c)
    (hb : ∀ i, physicalL1 D (priorBand D i v) ≤ c i) : physicalL1 D v ≤ ∑' i, c i := by
  have ht := physicalPartial_limit hD hv hz []
  simp only [physicalPartial_nil] at ht
  have hh := ht.add_const (∑' i, c i)
  rw [zero_add] at hh
  apply ge_of_tendsto hh
  filter_upwards with n
  have hs := (smoothSlice_sum (Finset.range (n+1)) (fun i _ => smooth_oldBand hD i v)).integrable
  have he := Damped.physicalL1_sub_le hD hv.integrable (integrable_zero Torus Vec dx) hs
  rw [sub_zero,sub_zero] at he
  refine he.trans (add_le_add le_rfl ?_)
  exact (Damped.physicalL1_sum_le hD (fun i _ => (smooth_oldBand hD i v).integrable)).trans
    ((Finset.sum_le_sum fun i _ => hb i).trans
      (hc.sum_le_tsum _ fun i _ => (physicalL1_nonneg hD _).trans (hb i)))

theorem priorBand_point_bound (hD : 0 < D) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) {c : ℕ → ℝ} (hc : Summable c)
    (x : Torus) (hb : ∀ i, ‖priorBand D i v x‖ ≤ c i) : ‖v x‖ ≤ ∑' i, c i := by
  apply le_of_tendsto (priorBand_point_limit hD hv hz x).norm
  filter_upwards with n
  rw [Finset.sum_apply]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hb i).trans
    (hc.sum_le_tsum _ fun i _ => (norm_nonneg _).trans (hb i)))

theorem leray_mass (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (leray v) ≤
      lerayPrice D (physicalL1 D v) (physicalL1 D (physicalCurl D v)) := by
  refine priorBand_mass_bound hD (smooth_leray hv) (integral_leray hv)
    (summable_lerayEntry hD (physicalL1_nonneg hD _) (physicalL1_nonneg hD _)) (fun i => ?_)
  unfold lerayEntry
  split
  · next h => simp [priorBand_zero_low hD _ h,physicalL1]
  exact priorBand_leray_mass hD hv i

theorem leray_mass_of_bounds (hD : 0 < D) (hv : SmoothSlice v)
    (hu : physicalL1 D v ≤ U) (hw : physicalL1 D (physicalCurl D v) ≤ W) :
    physicalL1 D (leray v) ≤ lerayPrice D U W :=
  (leray_mass hD hv).trans (lerayPrice_mono hD (physicalL1_nonneg hD _)
    (physicalL1_nonneg hD _) hu hw)

theorem leray_point (hD : 0 < D) (hv : SmoothSlice v)
    (hu : ∀ x, ‖v x‖ ≤ U) (hw : ∀ x, ‖physicalCurl D v x‖ ≤ W) (x : Torus) :
    ‖leray v x‖ ≤ lerayPrice D U W := by
  refine priorBand_point_bound hD (smooth_leray hv) (integral_leray hv)
    (summable_lerayEntry hD ((norm_nonneg _).trans (hu 0))
      ((norm_nonneg _).trans (hw 0))) x (fun i => ?_)
  unfold lerayEntry
  split
  · next h => simp [priorBand_zero_low hD _ h]
  exact priorBand_leray_point hD hv hu hw i x

theorem leray_mass_log (hr : 0 < r) (hrD : r ≤ D) (hv : SmoothSlice v)
    (hu : physicalL1 D v ≤ U) (hw : physicalL1 D (physicalCurl D v) ≤ W) :
    physicalL1 D (leray v) ≤ lerayLog D r U W := by
  have hd := hr.trans_le hrD
  exact (leray_mass_of_bounds hd hv hu hw).trans (lerayPrice_le_log hr hrD
    ((physicalL1_nonneg hd _).trans hu) ((physicalL1_nonneg hd _).trans hw))

theorem leray_point_log (hr : 0 < r) (hrD : r ≤ D) (hv : SmoothSlice v)
    (hu : ∀ x, ‖v x‖ ≤ U) (hw : ∀ x, ‖physicalCurl D v x‖ ≤ W) (x : Torus) :
    ‖leray v x‖ ≤ lerayLog D r U W :=
  (leray_point (hr.trans_le hrD) hv hu hw x).trans (lerayPrice_le_log hr hrD
    ((norm_nonneg _).trans (hu 0)) ((norm_nonneg _).trans (hw 0)))

theorem physicalPartial_leray (D : ℝ) (hv : SmoothSlice v) (l : List Axis) :
    physicalPartial D l (leray v) = leray (physicalPartial D l v) := by
  rw [physicalPartial,physicalPartial,partialsSlice_leray hv,leray_smul (smooth_partialsSlice hv _)]

theorem leray_partial_mass (hD : 0 < D) (hv : SmoothSlice v) (l : List Axis)
    (hu : physicalL1 D (physicalPartial D l v) ≤ U)
    (hw : physicalL1 D (physicalPartial D l (physicalCurl D v)) ≤ W) :
    physicalL1 D (physicalPartial D l (leray v)) ≤ lerayPrice D U W := by
  rw [physicalPartial_leray D hv]
  rw [physicalPartial_curl hv] at hw
  exact leray_mass_of_bounds hD ((smooth_partialsSlice hv l).smul _) hu hw

theorem leray_partial_point (hD : 0 < D) (hv : SmoothSlice v) (l : List Axis)
    (hu : ∀ x, ‖physicalPartial D l v x‖ ≤ U)
    (hw : ∀ x, ‖physicalPartial D l (physicalCurl D v) x‖ ≤ W) (x : Torus) :
    ‖physicalPartial D l (leray v) x‖ ≤ lerayPrice D U W := by
  rw [physicalPartial_leray D hv]
  rw [physicalPartial_curl hv] at hw
  exact leray_point hD ((smooth_partialsSlice hv l).smul _) hu hw x
end CriticalNS.Fourier
