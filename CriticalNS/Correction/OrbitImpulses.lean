module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import CriticalNS.Correction.DampedWeights
public import CriticalNS.Correction.FourDRounding
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Correction.ProjectedGreen
public import CriticalNS.Transport.PulseInteraction
public import CriticalNS.Vortex.PrimaryWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotated Impulse Measures, Option Supports, Window Rates, and Selection Depths

Monograph chapter `CriticalNS.Correction.OrbitImpulses` consolidating 11 topological layer sections.
-/

public section
noncomputable section

section Shard_RotatedMeasures

/-!
Action of rotations on arbitrary integrable force and tensor densities: push forward the base measure and density together first,
then group-average against an invariant base measure. Point forces may directly use Dirac measures without absolute continuity.
-/

namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart
open scoped Real ENNReal RealInnerProductSpace

variable {μ : Measure Torus} {F : TensorField} {u : Slice} {D : ℝ}

private theorem integral_map_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Torus) (g : Gamma) (f : Torus → E) :
    (∫ y, f y ∂μ.map (act g)) = ∫ x, f (act g x) ∂μ := integral_map_equiv (torusEquiv g) f

theorem measurePreserving_box_act (D : ℝ) (g : Gamma) :
    MeasurePreserving (act g) (boxVolume D⁻¹) (boxVolume D⁻¹) := by
  refine ⟨(continuous_act g).measurable, ?_⟩
  rw [boxVolume, Measure.map_smul, (measurePreserving_act g).map_eq]
  exact (continuous_act g).measurable.aemeasurable

theorem integrable_push_map (hu : Integrable u μ) (g : Gamma) :
    Integrable (push g u) (μ.map (act g)) := by
  apply (integrable_map_equiv (μ := μ) (torusEquiv g) (push g u)).mpr
  change Integrable (fun x => rotate g (u (act g⁻¹ (act g x)))) μ
  simp only [act_inv_act]
  exact (rotate g).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hu

theorem integrable_pushTensor_map (hF : Integrable (tensorValue F) μ) (g : Gamma) :
    Integrable (tensorValue (pushTensor g F)) (μ.map (act g)) := by
  apply (integrable_map_equiv (μ := μ) (torusEquiv g) (tensorValue (pushTensor g F))).mpr
  change Integrable (fun x => rotateStress g (tensorValue F (act g⁻¹ (act g x)))) μ
  simp only [act_inv_act]
  exact (rotateStress g).toContinuousLinearMap.integrable_comp hF

private theorem mass_push_map (μ : Measure Torus) (g : Gamma) (u : Slice) :
    (∫ y, ‖push g u y‖ ∂μ.map (act g)) = ∫ x, ‖u x‖ ∂μ := by
  rw [integral_map_act]
  simp only [push, act_inv_act, LinearIsometryEquiv.norm_map]

private theorem tensorMass_push_map (μ : Measure Torus) (g : Gamma) (F : TensorField) :
    tensorMass (μ.map (act g)) (pushTensor g F) = tensorMass μ F := by
  rw [tensorMass, tensorMass, integral_map_act]
  simp only [tensorValue_push, act_inv_act, LinearIsometry.norm_map]

theorem forceAction_apply (hu : Integrable u μ) (φ : SpatialTest) :
    forceAction μ u hu φ = ∫ x, ⟪φ.val x, u x⟫ ∂μ := rfl

private theorem pushResidual_forceAction (hu : Integrable u μ) (g : Gamma) :
    pushResidual g (forceAction μ u hu) =
      forceAction (μ.map (act g)) (push g u) (integrable_push_map hu g) := by
  ext φ
  rw [pushResidual_apply, forceAction_apply, forceAction_apply, integral_map_act]
  simp only [pushTest_apply, push, act_inv_act, inv_inv, inner_rotate_inv]

theorem integrable_test_tensor (D : ℝ) (hF : Integrable (tensorValue F) μ) (φ : SpatialTest) :
    Integrable (fun x => ⟪stressTest D φ x, tensorValue F x⟫) μ := by
  refine (hF.norm.const_mul ‖stressTest D φ‖).mono'
    ((stressTest D φ).continuous.aestronglyMeasurable.inner hF.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((stressTest D φ).norm_coe_le_norm x) (norm_nonneg _))

@[expose] def tensorAction (D : ℝ) (μ : Measure Torus) (F : TensorField)
    (hF : Integrable (tensorValue F) μ) : Residual where
  toFun φ := ∫ x, ⟪stressTest D φ x, tensorValue F x⟫ ∂μ
  map_add' φ ψ := by
    simp only [map_add, ContinuousMap.add_apply, inner_add_left]
    exact integral_add (integrable_test_tensor D hF φ) (integrable_test_tensor D hF ψ)
  map_smul' a φ := by
    simp only [map_smul, ContinuousMap.smul_apply, real_inner_smul_left, integral_const_mul,
      RingHom.id_apply, smul_eq_mul]

private theorem tensorAction_apply (D : ℝ) (hF : Integrable (tensorValue F) μ) (φ : SpatialTest) :
    tensorAction D μ F hF φ = ∫ x, ⟪-spatialGradient D φ.val x, tensorValue F x⟫ ∂μ := rfl

private theorem stressNorm_tensorAction (D : ℝ) (hF : Integrable (tensorValue F) μ) :
    stressNorm D (tensorAction D μ F hF) ≤ ENNReal.ofReal (tensorMass μ F) :=
  stressNorm_le_mass hF fun _ => rfl

private theorem tensorAction_eq_stressResidual (hD : 0 < D) (hF : SmoothTensor F) :
    tensorAction D (boxVolume D⁻¹) F
      ((continuous_tensorValue hF).integrable_of_hasCompactSupport (.of_compactSpace _)) =
      stressResidual D hF := by
  ext φ
  exact stressResidual_stress hD hF φ

private theorem pushResidual_tensorAction (D : ℝ) (hF : Integrable (tensorValue F) μ) (g : Gamma) :
    pushResidual g (tensorAction D μ F hF) =
      tensorAction D (μ.map (act g)) (pushTensor g F) (integrable_pushTensor_map hF g) := by
  ext φ
  rw [pushResidual_apply, tensorAction_apply, tensorAction_apply, integral_map_act]
  simp only [pushTest_apply, spatialGradient_push (test_smooth φ), tensorValue_push, inv_inv,
    act_inv_act, inner_neg_left, inner_rotateStress_inv]

private theorem pushResidual_dirac (x : Torus) (a : Vec) (g : Gamma) :
    pushResidual g (forceAction (Measure.dirac x) (fun _ => a) (integrable_const _)) =
      forceAction (Measure.dirac (act g x)) (fun _ => rotate g a) (integrable_const _) := by
  ext φ
  simp only [pushResidual_apply, forceAction_apply, integral_dirac, pushTest_apply, push,
    inv_inv, inner_rotate_inv]

end CriticalNS.Fourier

end Shard_RotatedMeasures

section Shard_WindowRate

/-! Global difference cost of window products: control the fill amplitude only on the set where the window can be nonzero,
retaining the contributions from both the window function and the energy gap. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

private theorem window_lip {ψ u : ℝ → ℝ} {H K M τ c j : ℝ} {S : Set ℝ}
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

end Shard_WindowRate

section Shard_LocalFill

/-! The cell primary type determines the compensatory orbit of that cell. Primary weights of neighboring cells need not persist outside the window,
and inside the window disjointness recovers the actual energy of the whole impulse family; arguments of e and d are in cell-width units. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Energy
open scoped NNReal
variable {e d : ℝ → ℝ} {η W K Lₑ L₀ C τ : ℝ} {L T : ℝ≥0} {M : ℕ} {j : ℤ}

@[expose] def localFill (η : ℝ) (e d : ℝ → ℝ) (j : ℤ) (W s : ℝ) :=
  fill η (e s) (d s) (W * primaryWindow (s-j)^2)

@[expose] def localAmp (M : ℕ) (C τ η : ℝ) (e d : ℝ → ℝ) (j : ℤ) (W t : ℝ) :=
  compAmp M C τ (localFill η e d j W (t/τ)) window (t/τ) j

@[expose] def fillCost (K Lₑ L₀ η W L : ℝ) :=
  9 * ((3*K+1)*Lₑ/(2*√η) + L₀) + W*L

private theorem localFill_le (hη : 0 < η) (hw : 0 ≤ W) (e : ℝ → ℝ) (j : ℤ) {s : ℝ}
    (hd : d s ≤ 10) : |localFill η e d j W s| ≤ √10 := by
  rw [localFill,abs_of_nonneg (by unfold fill; positivity)]
  exact (fill_le (mul_nonneg hw (sq_nonneg _)) η _ _).trans (target_le hη hd _)

theorem localFill_lip (hη : 0 < η) (hs : η ≤ 1/16)
    (hk : 0 ≤ K) (hK : ∀ s t, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hL : LipschitzWith L (fun s => primaryWindow s ^ 2))
    (hw : W ∈ Icc (0:ℝ) (1/16))
    (hg : ∀ s, min (e s) 1 ≤ d s ∧ d s ≤ 10 ∧ (e s ≤ 1 → d s = e s))
    (he : ∀ s t, |e s - e t| ≤ Lₑ * |s-t|) (he' : Lₑ ≤ 1/4)
    (hd : ∀ s t, |d s - d t| ≤ L₀ * |s-t|)
    (hj : W ≠ 0 → ∃ u : ℝ, |u-j| ≤ 1/2 ∧ 2 < e u) (s t : ℝ) :
    |localFill η e d j W s - localFill η e d j W t| ≤ fillCost K Lₑ L₀ η W L * |s-t| := by
  have hp (u : ℝ) : 0 ≤ W * primaryWindow (u-j)^2 ∧ W * primaryWindow (u-j)^2 ≤ 1/16 ∧
      (W * primaryWindow (u-j)^2 = 0 ∨ 1 ≤ e u) := by
    have h := primary_conditions (J := {j}) (w := fun _ => W) (fun _ _ => hw)
      (fun s t => (he s t).trans (mul_le_mul_of_nonneg_right he' (abs_nonneg _)))
      (fun i hi => by simpa only [Finset.mem_singleton.mp hi] using hj) u
    simpa [primary] using h
  suffices hp' : ∀ u v : ℝ, |W*primaryWindow (u-j)^2 - W*primaryWindow (v-j)^2| ≤
      W*L * |u-v| from
    fill_rate (I := univ) hη hs hk hK (fun u _ => hg u) (fun u _ => hp u)
      (fun u _ v _ => he u v) (fun u _ v _ => hd u v) (fun u _ v _ => hp' u v)
      s trivial t trivial
  intro u v
  have h := hL.dist_le_mul (u-j) (v-j)
  rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right] at h
  rw [← mul_sub,abs_mul,abs_of_nonneg hw.1,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hw.1

theorem localAmp_eq_global {J : Finset ℤ} (hj : j ∈ J) (w : ℤ → ℝ)
    (M : ℕ) (C τ η : ℝ) (e d : ℝ → ℝ) (s : ℝ) :
    localAmp M C τ η e d j (w j) s =
      compAmp M C τ (fillValue η e d J w (s/τ)) window (s/τ) j := by
  rcases le_total |s/τ-j| (2/3) with h|h
  · rw [localAmp,localFill,fillValue,primary_local hj h]
  · simp only [localAmp,compAmp,window_off h,mul_zero,zero_mul]


@[expose] def ampCost (M : ℕ) (C T H : ℝ) := coefficient M C * (T*√10 + H)

theorem localAmp_bound (hm : 0 < M) (hC : 0 < C) (ht : 0 < τ) (hη : 0 < η)
    (hw : 0 ≤ W) (e : ℝ → ℝ) (j : ℤ) (hd : ∀ s, d s ≤ 10) (t : ℝ) :
    0 ≤ localAmp M C τ η e d j W t ∧
    |localAmp M C τ η e d j W t| ≤ coefficient M C * √10 / τ := by
  have h := compAmp_nonneg hm hC ht
    (show 0 ≤ localFill η e d j W (t/τ) from Real.sqrt_nonneg _) window_nonneg (t/τ) j
  refine ⟨h,?_⟩
  rw [localAmp,abs_of_nonneg h,compAmp]
  have hp := coefficient_pos hm hC
  have hu := (le_abs_self _).trans (localFill_le hη hw e j (hd (t/τ)))
  convert mul_le_mul (mul_le_of_le_one_right (div_pos hp ht).le (window_le_one (t/τ-j)))
    hu (Real.sqrt_nonneg _) (div_pos hp ht).le using 1
  ring

private theorem localAmp_off {t : ℝ} (h : 2/3 ≤ |t/τ-j|) :
    localAmp M C τ η e d j W t = 0 := by
  simp [localAmp,compAmp,window_off h]

private theorem localAmp_off_energy {t : ℝ} (hw : 0 ≤ W) (hη : 0 < η) (h : e (t/τ) ≤ 6*η) :
    localAmp M C τ η e d j W t = 0 := by
  simp [localAmp,compAmp,localFill,fill_zero (mul_nonneg hw (sq_nonneg _)) hη h]

theorem localAmp_ends (ht : 0 < τ) (j : ℤ) :
    localAmp M C τ η e d j W (τ*j - 2*τ/3) = 0 ∧
    localAmp M C τ η e d j W (τ*j + 2*τ/3) = 0 := by
  constructor
  · apply localAmp_off
    rw [sub_div,mul_div_cancel_left₀ _ ht.ne',div_right_comm,mul_div_cancel_right₀ _ ht.ne']
    exact le_trans (by linarith) (neg_le_abs _)
  · apply localAmp_off
    rw [add_div,mul_div_cancel_left₀ _ ht.ne',div_right_comm,mul_div_cancel_right₀ _ ht.ne']
    exact le_trans (by linarith) (le_abs_self _)

theorem localAmp_lip {H : ℝ} (hm : 0 < M) (hC : 0 < C) (ht : 0 < τ) (hη : 0 < η)
    (hw : 0 ≤ W) (hT : LipschitzWith T window) (hd : ∀ s, d s ≤ 10)
    (hh : 0 ≤ H) (hfill : ∀ s t, |localFill η e d j W s - localFill η e d j W t| ≤ H * |s-t|) :
    LipschitzWith (ampCost M C T H / τ^2).toNNReal (localAmp M C τ η e d j W) := by
  have hp := coefficient_pos hm hC
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by unfold ampCost; positivity)]
  refine window_lip (ψ := window) (u := fun t => localFill η e d j W (t/τ))
    (S := univ) (j := j) ht T.coe_nonneg hh (Real.sqrt_nonneg 10) hp.le
    (fun u => by rw [abs_of_nonneg (window_nonneg u)];exact window_le_one u)
    (fun u v => by simpa only [Real.dist_eq] using hT.dist_le_mul u v)
    (fun _ hu => (hu trivial).elim) (fun t _ => localFill_le hη hw e j (hd (t/τ))) ?_ s t
  intro u _ v _
  refine (hfill (u/τ) (v/τ)).trans_eq ?_
  rw [← sub_div,abs_div,abs_of_pos ht]
  ring


end CriticalNS.Pulse

end Shard_LocalFill

section Shard_OrbitImpulse

/-! Rotations act simultaneously on the initial position, orientation, and entire ideal orbit; the two dual costs add separately. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Directions
open scoped ENNReal RealInnerProductSpace

private theorem windowImpulse_push {a b : ℝ} {A : ℝ → ℝ} {ξ : Vec} {X : ℝ → Vec}
    (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (D r : ℝ) (y : Torus) (g : Gamma) :
    pushResidual g (windowImpulse hab hX hA D r y) =
      windowImpulse hab (hX.rotated g) hA D r (act g y) := by
  ext φ
  rw [pushResidual_apply]
  simp only [windowImpulse, LinearMap.coe_mk, AddHom.coe_mk, probe, pushTest_apply,
    push, inv_inv, scaledWrap_rotate, ← act_add]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← rotate_inner g ξ,rotate_inv,LinearIsometryEquiv.apply_symm_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : SpatialTest →ₗ[ℝ] E} {F G : Residual} {x y : ℝ}

theorem dual_add (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : dualSize J F ≤ ENNReal.ofReal x) (hg : dualSize J G ≤ ENNReal.ofReal y) :
    dualSize J (F+G) ≤ ENNReal.ofReal (x+y) := by
  refine (dualSize_le_iff (add_nonneg hx hy)).mpr fun φ hφ => ?_
  rw [LinearMap.add_apply]
  exact (abs_add_le _ _).trans (add_le_add
    ((dualSize_le_iff hx).mp hf φ hφ) ((dualSize_le_iff hy).mp hg φ hφ))

theorem dual_sub (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : dualSize J F ≤ ENNReal.ofReal x) (hg : dualSize J G ≤ ENNReal.ofReal y) :
    dualSize J (F-G) ≤ ENNReal.ofReal (x+y) := by
  refine (dualSize_le_iff (add_nonneg hx hy)).mpr fun φ hφ => ?_
  rw [LinearMap.sub_apply]
  exact (abs_sub _ _).trans (add_le_add
    ((dualSize_le_iff hx).mp hf φ hφ) ((dualSize_le_iff hy).mp hg φ hφ))

private theorem dual_orbit (hx : 0 ≤ x) (hf : dualSize J F ≤ ENNReal.ofReal x)
    (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1) :
    dualSize J (residualOrbit F) ≤ ENNReal.ofReal (24*x) := by
  refine (dualSize_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [residualOrbit_apply, LinearMap.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun g _ => (dualSize_le_iff hx).mp hf _ (hJ g⁻¹ φ hφ))).trans_eq ?_)
  simp

variable {ι : Type*} {A : Unit ⊕ ι → ℝ → ℝ} {D γ Q R τ a b : ℝ} {d : ι → ℝ}

@[expose] def forcePrice (γ τ R a b : ℝ) (f : ℝ → ℝ) :=
  24 * (2*π*γ*τ*primaryVariation + 2*π*R^3 * ∫ t in Ioc a b, |deriv f t|)

@[expose] def stressPrice (γ Q τ R a b : ℝ) (f : ℝ → ℝ) :=
  24 * (2*π*γ*travel Q*τ*c₂ + 2*π*R^3 * ∫ t in Ioc a b, f t ^ 2)

theorem option_bounds (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)
    (hD : 0 < D) (hg : 0 < γ) (Q : ℝ) (ht : 0 < τ) (hR : 0 ≤ R)
    (hd : ∀ b, 0 < d b) (o : OptionSpace ι) :
    forceNorm (orbitOption hab hA hac D γ Q τ R d o) ≤
      ENNReal.ofReal (forcePrice γ τ R a b (A (kind o.1))) ∧
    stressNorm D (orbitOption hab hA hac D γ Q τ R d o) ≤
      ENNReal.ofReal (stressPrice γ Q τ R a b (A (kind o.1))) := by
  have ht' := travel_pos Q
  have hp := primaryVariation_nonneg
  have hc := c₂_pos
  have hx := idealPath_motion (a := a) (b := b) (hA (kind o.1)).continuousOn 0 o.2.val
  obtain ⟨hf,hs⟩ := primary_bounds hD hg ht Q hd o.1
  have hf' := windowImpulse_force_le hab hx (hac _) hR (vector_norm o.2) D 0
  have hs' := windowImpulse_stress_le hab hx (hac _) (ha _) (hb _) hD hR (vector_norm o.2) 0
  have hV : 0 ≤ ∫ t in Ioc a b, |deriv (A (kind o.1)) t| := integral_nonneg fun _ => abs_nonneg _
  have hM : 0 ≤ ∫ t in Ioc a b, A (kind o.1) t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  exact ⟨dual_orbit (by positivity) (dual_add (by positivity) (by positivity) hf hf')
    forceTest_push_le, dual_orbit (by positivity) (dual_add (by positivity) (by positivity)
      hs hs') (stressTest_push_le D)⟩


end CriticalNS.Scheme

end Shard_OrbitImpulse

section Shard_DampedBox

/-!
# Four-Axis Corner Rows and Column Masses

In space, take coordinate-weighted dyadic differences along axes 3, 2, and 1 in turn;
in heat age, take the difference of the two endpoints directly. Each row is a finite linear combination, avoiding commuting expectation and integration.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set MeasureTheory

variable {n m : ℕ} {f : Torus → ℝ} {A B C D r : ℝ} {F : ℝ → Torus → ℝ}

@[expose] def spatialDiff (n : ℕ) (z y x : Index) (f : Torus → ℝ) :=
  axisDiff 0 n x (axisDiff 1 n y (axisDiff 2 n z f))

private theorem axisSet_three (x : Torus) (u v w : ℝ) :
    axisSet 2 (axisSet 1 (axisSet 0 x u) v) w = project ![u,v,w] := by
  funext i; fin_cases i <;> simp [axisSet, project]

private theorem spatialDiff_const (n : ℕ) (z y x : Index) (f : Torus → ℝ) (a : Torus) :
    spatialDiff n z y x f a = spatialDiff n z y x f 0 := by
  simp only [spatialDiff, axisDiff, rampDiff, difference, axisSet_three]

private theorem spatialDiff_mass (n : ℕ) (z y x : Index) (f : Torus → ℝ) :
    |spatialDiff n z y x f 0| = mass (spatialDiff n z y x f) := by
  have he : spatialDiff n z y x f = fun _ => spatialDiff n z y x f 0 :=
    funext (spatialDiff_const n z y x f)
  rw [mass, he]
  simp

private theorem mass_two (hf : SmoothScalar f) (n : ℕ) (ha : mass f ≤ A)
    (hb : ∀ i, mass (partialX i f) ≤ B) (hc : ∀ i j, mass (partialX j (partialX i f)) ≤ C) :
    (∑ z ∈ indices n, ∑ y ∈ indices n,
      mass (axisDiff 1 n y (axisDiff 2 n z f))) ≤
      ((n+1 : ℝ)*2)^2 * (A + 4*B + 4*C) := by
  let M := ((n+1 : ℝ)*2)
  have hm : 0 ≤ M := by unfold M; positivity
  refine (Finset.sum_le_sum fun z _ => sum_axisDiff_mass (smooth_axisDiff hf 2 n z) 1 n).trans ?_
  simp_rw [partialX_axisDiff hf (by decide : (1 : Axis) ≠ 2)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h₁ := (sum_axisDiff_mass hf 2 n).trans <|
    mul_le_mul_of_nonneg_left (add_le_add ha (mul_le_mul_of_nonneg_left (hb 2) zero_le_two)) hm
  have h₂ := (sum_axisDiff_mass (hf.partialX 1) 2 n).trans <|
    mul_le_mul_of_nonneg_left (add_le_add (hb 1) (mul_le_mul_of_nonneg_left (hc 1 2) zero_le_two)) hm
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ zero_le_two)) hm).trans_eq ?_
  unfold M; ring

private theorem mass_three (hf : SmoothScalar f) (n : ℕ) (ha : mass f ≤ A)
    (hb : ∀ i, mass (partialX i f) ≤ B) (hc : ∀ i j, mass (partialX j (partialX i f)) ≤ C)
    (hd : ∀ i j k, mass (partialX k (partialX j (partialX i f))) ≤ D) :
    (∑ z ∈ indices n, ∑ y ∈ indices n, ∑ x ∈ indices n, |spatialDiff n z y x f 0|) ≤
      ((n+1 : ℝ)*2)^3 * (A + 6*B + 12*C + 8*D) := by
  let M := ((n+1 : ℝ)*2)
  have hm : 0 ≤ M := by unfold M; positivity
  simp_rw [spatialDiff_mass, spatialDiff]
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ =>
    sum_axisDiff_mass (smooth_axisDiff (smooth_axisDiff hf 2 n z) 1 n y) 0 n).trans ?_
  simp_rw [partialX_axisDiff (smooth_axisDiff hf 2 n _) (by decide : (0 : Axis) ≠ 1),
    partialX_axisDiff hf (by decide : (0 : Axis) ≠ 2), ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mass_two hf n ha hb hc)
    (mul_le_mul_of_nonneg_left (mass_two (hf.partialX 0) n (hb 0) (hc 0) (hd 0))
      zero_le_two)) hm).trans_eq ?_
  unfold M; ring

abbrev BoxIndex := Index × Index × Index × Index

@[expose] def boxIndices (n m : ℕ) : Finset BoxIndex :=
  indices m ×ˢ indices n ×ˢ indices n ×ˢ indices n

@[expose] def spatialRow (n : ℕ) (z y x : Index) : (Torus → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (0 : Torus)) ∘ₗ axisDiffLinear 0 n x ∘ₗ
    axisDiffLinear 1 n y ∘ₗ axisDiffLinear 2 n z

@[expose] def boxRow (n m : ℕ) (b : BoxIndex) : (ℝ → Torus → ℝ) →ₗ[ℝ] ℝ :=
  spatialRow n b.2.1 b.2.2.1 b.2.2.2 ∘ₗ
    (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => Torus → ℝ) (hi 1 m b.1) - LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => Torus → ℝ) (lo 1 m b.1))

private theorem boxRow_apply (n m : ℕ) (w z y x : Index) (F : ℝ → Torus → ℝ) :
    boxRow n m (w,z,y,x) F = spatialDiff n z y x (F (hi 1 m w) - F (lo 1 m w)) 0 := rfl

private theorem ColumnControl.space_mass (h : ColumnControl r C F) (hr : 0 < r)
    (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (∑ z ∈ indices n, ∑ y ∈ indices n, ∑ x ∈ indices n,
      |spatialDiff n z y x (F v - F u) 0|) ≤
      ((n+1 : ℝ)*2)^3 * ((v-u) * C * (r+2)^3) := by
  have hsm : SmoothScalar (F v - F u) :=
    ContDiff.sub (h.smooth v ⟨hu.trans huv,hv⟩) (h.smooth u ⟨hu,huv.trans hv⟩)
  let X (i : ℕ) := (v-u) * C * r^3 / r^i
  refine (mass_three (A := X 0) (B := X 1) (C := X 2) (D := X 3) hsm n
    (h.mixed u v hu huv hv [] (by simp))
    (fun i => h.mixed u v hu huv hv [i] (by simp))
    (fun i j => h.mixed u v hu huv hv [j,i] (by simp))
    (fun i j k => h.mixed u v hu huv hv [k,j,i] (by simp))).trans_eq ?_
  unfold X
  field_simp
  ring

/-! Three spatial level counts and one heat-age level count. The factor 8 comes from covering two periods in each direction,
and expanding (r + 2)^3 retains all lower-order physical integrals. -/
@[expose] def boxCost (n m : ℕ) (r : ℝ) : ℝ :=
  ((n+1 : ℝ)*2)^3 * (r+2)^3 * (m+1 : ℝ)

private theorem boxCost_nonneg (n m : ℕ) (hr : 0 ≤ r) : 0 ≤ boxCost n m r := by
  unfold boxCost; positivity

private theorem ColumnControl.box_mass (h : ColumnControl r C F) (hr : 0 < r) (hC : 0 ≤ C)
    (n m : ℕ) :
    (∑ b ∈ boxIndices n m, |boxRow n m b F|) ≤ boxCost n m r * C := by
  simp only [boxIndices, Finset.sum_product, boxRow_apply]
  refine (Finset.sum_le_sum (fun w hw => h.space_mass hr n
    (lo_nonneg zero_le_one m w) (lo_le_hi zero_le_one m w) (hi_le zero_le_one hw))).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_length_le zero_le_one m) hC)
      (by positivity)) (by positivity)).trans_eq ?_
  unfold boxCost; ring

end CriticalNS.Damped

end Shard_DampedBox

section Shard_DampedDecode

/-!
# Reconstructing True Dyadic Blocks from Normalized Columns

The heat age w may be any nonnegative real number. Spatial components are summed with signs inside each block first,
then converted back to the physical weighted L∞ norm, with each order using its own d/L weight.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set
open scoped ENNReal

variable {L d r₀ ν τ p a b u C : ℝ} {o : ℤ} {h : ℕ} {v : Velocity}
  {I : Finset ℤ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice}

private theorem card_words (k : ℕ) : (words k).card = ∑ n ∈ Finset.range (k+1), 3^n := by
  unfold words
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro l hi hj
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hi
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hj
    have he := congrArg List.length (hf.trans hg.symm)
    exact hij (by simpa only [List.length_ofFn] using he)

@[simp] theorem card_words_three : (words 3).card = 40 := by
  norm_num [card_words, Finset.sum_range_succ]

private theorem column_decode_scalar (hd : 0 < d) (hτ : 0 < τ) (P X v : ℝ)
    (h : |columnScale d τ * Real.exp v * X| ≤ P) :
    |X| ≤ P * τ * (d^2)⁻¹ * sigma d * Real.exp (-v) := by
  have hs := sigma_pos hd
  have hc := mul_pos (columnScale_pos hd hτ) (Real.exp_pos v)
  rw [abs_mul, abs_of_pos hc] at h
  rw [← mul_le_mul_iff_right₀ hc]
  refine h.trans_eq ?_
  rw [columnScale, Real.exp_neg]
  field_simp

theorem lastTime_mem {z : Index} (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hsub : block o z ⊆ I) : lastTime o z s ∈ Icc a b := by
  obtain ⟨j,hj⟩ := block_nonempty o z
  exact hs _ (hsub (block_last o z j hj).1)

private theorem le_lastTime {z : Index} (hm : MonotoneOn s (↑I : Set ℤ)) (hsub : block o z ⊆ I)
    {j : ℤ} (hj : j ∈ block o z) : s j ≤ lastTime o z s :=
  hm (hsub hj) (hsub (block_last o z j hj).1) (block_last o z j hj).2

/-! Signed componentwise bounds for every compressed heat age suffice to recover the single-time block selection interface. -/
private theorem selectedBlocks_of_samples
    (hL : 0 < L) (hd : 0 < d) (hr : 0 < r₀) (hν : 0 < ν)
    (hτ : 0 < τ) (hp : 0 < p) (hC : 0 ≤ C)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, ∀ t, SmoothSlice (Y j t))
    (hb : ∀ z ∈ indices h, block o z ⊆ I → ∀ l ∈ words 3, ∀ i : Axis,
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |∑ j ∈ block o z,
        scaledEntry (d/L) l i (ageColumn L d r₀ ν τ p v a b (s j) (lastTime o z s) (Y j) t) x| ≤ C) :
    SelectedBlocks o h I L d r₀ 3 v a b s Y
      ((40 * √3 * C) * τ * (d^2)⁻¹ * sigma d) (p / bandTime d ν) := by
  intro z hz hsub w hw
  let u := lastTime o z s
  let r := p / bandTime d ν * w
  let J := block o z
  let V (j : ℤ) := transportedAtom L r₀ v a b s Y u (u+w) j
  let U := ∑ j ∈ J, V j
  have ht := lastTime_mem hs hsub
  have hV (j : ℤ) (hj : j ∈ J) : SmoothSlice (V j) :=
    smooth_dyadic_solution hL hr hv ht (hs j (hsub hj)) (hY j (hsub hj) _)
  have hU : SmoothSlice U := smoothSlice_sum _ hV
  have hr' : 0 ≤ r := mul_nonneg (div_pos hp (bandTime_pos hd hν)).le hw
  have he : Real.exp (-r) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr')⟩
  have hs' := sigma_pos hd
  have hc (l : List Axis) (hl : l ∈ words 3) (i : Axis) (x : Torus) :
      |scaledEntry (d/L) l i U x| ≤ C * τ * (d^2)⁻¹ * sigma d * Real.exp (-r) := by
    have h := hb z hz hsub l hl i _ he x
    apply column_decode_scalar hd hτ
    rw [show U = ∑ j ∈ J, V j from rfl, scaledEntry_sum hV, Finset.sum_apply, Finset.mul_sum]
    refine (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))).trans h
    intro j hj
    change columnScale d τ * Real.exp r * scaledEntry (d/L) l i (V j) x =
      scaledEntry (d/L) l i (ageColumn L d r₀ ν τ p v a b (s j) u (Y j)
        (Real.exp (-(p / bandTime d ν * w)))) x
    rw [ageColumn_decode hd hν hp]
    exact congrFun (scaledEntry_smul (hV j hj) (d/L) l i
      (columnScale d τ * Real.exp r)).symm x
  refine (sliceNorm_top_of_entries hL hd.le hU (by positivity) hc).trans_eq ?_
  rw [card_words_three, Nat.cast_ofNat]
  change ENNReal.ofReal _ = ENNReal.ofReal ((40 * √3 * C) * τ * (d^2)⁻¹ * sigma d * Real.exp (-r))
  congr 1
  ring

end CriticalNS.Damped

end Shard_DampedDecode

section Shard_DampedSampling

/-!
# Reconstructing Signed Sums at Arbitrary Spatial Points and Heat Ages from Four-Axis Rows

Each spatial coordinate takes a representative in (1, 2], so its ceiling remains at least 1.
The compressed time coordinate is floored, vanishing on the zero face; the atom count enters only in the lattice-approximation error.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set MeasureTheory

variable {n m : ℕ} {f : Torus → ℝ} {A B C r z : ℝ} {F : ℝ → Torus → ℝ}

@[expose] def InteriorNode (n : ℕ) (i : ℤ) : Prop :=
  i ∈ Finset.Icc 0 (2^n : ℤ) ∧ 1 ≤ point 2 n i

@[expose] def samplePoint (n : ℕ) (i j k : ℤ) := project ![point 2 n i, point 2 n j, point 2 n k]

private theorem reconstruct_space (hB : 0 ≤ B)
    (h : ∀ z ∈ indices n, ∀ y ∈ indices n, ∀ x ∈ indices n,
      |spatialDiff n z y x f 0| ≤ B)
    {i j k : ℤ} (hi : InteriorNode n i) (hj : InteriorNode n j) (hk : InteriorNode n k) :
    |f (samplePoint n i j k)| ≤ (n+1 : ℝ)^3 * B := by
  let a := axisSet 0 0 (point 2 n i)
  let b := axisSet 1 a (point 2 n j)
  have h₁ (z : Index) (hz : z ∈ indices n) (y : Index) (hy : y ∈ indices n) :
      |axisDiff 1 n y (axisDiff 2 n z f) a| ≤ (n+1 : ℝ)*B :=
    reconstruct_ramp (f := fun t => axisDiff 1 n y (axisDiff 2 n z f) (axisSet 0 0 t))
      hB (h z hz y hy) hi.1 hi.2
  have h₂ (z : Index) (hz : z ∈ indices n) :
      |axisDiff 2 n z f b| ≤ (n+1 : ℝ) * ((n+1 : ℝ)*B) :=
    reconstruct_ramp (f := fun t => axisDiff 2 n z f (axisSet 1 a t))
      (by positivity) (h₁ z hz) hj.1 hj.2
  have h₃ := reconstruct_ramp (f := fun t => f (axisSet 2 b t)) (by positivity) h₂ hk.1 hk.2
  unfold b a at h₃
  rw [axisSet_three] at h₃
  exact h₃.trans_eq (by ring)

@[expose] def reconstructionCost (n m : ℕ) : ℝ := (m+1 : ℝ)*(n+1 : ℝ)^3

private theorem reconstruct_box (hB : 0 ≤ B) (hzero : F 0 = 0)
    (h : ∀ b ∈ boxIndices n m, |boxRow n m b F| ≤ B)
    {l i j k : ℤ} (hl : l ∈ Finset.Icc 0 (2^m : ℤ))
    (hi : InteriorNode n i) (hj : InteriorNode n j) (hk : InteriorNode n k) :
    |F (point 1 m l) (samplePoint n i j k)| ≤ reconstructionCost n m * B := by
  rw [reconstructionCost, mul_assoc]
  refine reconstruct (f := fun z => F z (samplePoint n i j k))
    (by simp [hzero]) (by positivity) (fun w hw => ?_) hl
  refine reconstruct_space (f := F (DyadicIntervals.hi 1 m w) - F (lo 1 m w))
    hB (fun z hz y hy x hx => ?_) hi hj hk
  exact h (w,z,y,x) (by simp [boxIndices, hw, hz, hy, hx])

private theorem axis_estimate (hf : SmoothScalar f) (i : Axis) (a : Torus)
    (hb : ∀ x, |partialX i f x| ≤ A) {u v : ℝ} (huv : u ≤ v) :
    |f (axisSet i a v) - f (axisSet i a u)| ≤ (v-u)*A := by
  have hc := (hf.partialX i).continuous.comp
    (continuous_const.update i (AddCircle.continuous_mk' (1 : ℝ)) :
      Continuous (fun t : ℝ => axisSet i a t))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (fun t _ => hasDerivAt_axisSet hf i a t) (hc.intervalIntegrable _ _)
  rw [← he]
  refine (intervalIntegral.abs_integral_le_integral_abs huv).trans
    ((intervalIntegral.integral_mono_on huv (hc.abs.intervalIntegrable _ _)
      (intervalIntegrable_const (c := A)) (fun _ _ => hb _)).trans_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]

private theorem approximate_axis (hf : SmoothScalar f) (hA : 0 ≤ A) (i : Axis) (a : Torus)
    (hb : ∀ x, |partialX i f x| ≤ A)
    (h : ∀ j, InteriorNode n j → |f (axisSet i a (point 2 n j))| ≤ B) :
    |f a| ≤ B + 2 / 2^n * A := by
  let x := (AddCircle.equivIoc (1:ℝ) 1 (a i)).val
  have hx : x ∈ Ioc (1 : ℝ) 2 := by
    rw [← one_add_one_eq_two]
    exact (AddCircle.equivIoc (1:ℝ) 1 (a i)).property
  have he : axisSet i a x = a := Function.update_eq_self_iff.mpr AddCircle.coe_equivIoc
  obtain ⟨j,hj,hle,hb'⟩ := point_above zero_lt_two ⟨zero_le_one.trans hx.1.le,hx.2⟩ n
  have hh := axis_estimate hf i a hb hle
  rw [he, abs_sub_comm] at hh
  exact sub_le_iff_le_add'.mp
    ((abs_sub_abs_le_abs_sub _ _).trans (hh.trans (mul_le_mul_of_nonneg_right hb' hA))) |>.trans
      (add_le_add (h _ ⟨hj,hx.1.le.trans hle⟩) le_rfl)


private theorem approximate_space (hf : SmoothScalar f) (hA : 0 ≤ A)
    (hb : ∀ i x, |partialX i f x| ≤ A)
    (h : ∀ i j k, InteriorNode n i → InteriorNode n j → InteriorNode n k →
      |f (samplePoint n i j k)| ≤ B) (a : Torus) :
    |f a| ≤ B + 3 * (2 / 2^n * A) := by
  let E := 2 / (2:ℝ)^n * A
  rw [show B + 3 * (2 / 2^n * A) = B + E + E + E by unfold E; ring]
  refine approximate_axis (n := n) hf hA 0 a (hb 0) fun i hi => ?_
  refine approximate_axis (n := n) hf hA 1 _ (hb 1) fun j hj => ?_
  refine approximate_axis (n := n) hf hA 2 _ (hb 2) fun k hk => ?_
  rw [axisSet_three]
  exact h i j k hi hj hk

@[expose] def samplingError (n m : ℕ) (r : ℝ) : ℝ := 3 * (2 / 2^n / r) + 1 / 2^m

private theorem samplingError_nonneg (n m : ℕ) (hr : 0 < r) : 0 ≤ samplingError n m r := by
  unfold samplingError; positivity

private theorem sampling_bound (hr : 0 < r) (hB : 0 ≤ B) (hC : 0 ≤ C) (hzero : F 0 = 0)
    (hsm : ∀ t ∈ Icc (0:ℝ) 1, SmoothScalar (F t))
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ∀ i a, |partialX i (F t) a| ≤ C / r)
    (ht : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → ∀ a, |F y a - F x a| ≤ (y-x) * C)
    (h : ∀ b ∈ boxIndices n m, |boxRow n m b F| ≤ B)
    (hz : z ∈ Icc (0:ℝ) 1) (a : Torus) :
    |F z a| ≤ reconstructionCost n m * B + samplingError n m r * C := by
  obtain ⟨l,hl,hle,hclose⟩ := point_below zero_lt_one hz m
  have h₀ := (point_zero 1 m).symm.trans_le
    (point_mono zero_le_one m (Finset.mem_Icc.mp hl).1)
  have hu := Set.mem_Icc.mpr ⟨h₀, hle.trans hz.2⟩
  have hx := approximate_space (n := n) (hsm _ hu) (div_nonneg hC hr.le) (hsp _ hu)
    (fun _ _ _ hi hj hk => reconstruct_box hB hzero h hl hi hj hk) a
  have hh := (ht _ _ h₀ hle hz.2 a).trans (mul_le_mul_of_nonneg_right hclose hC)
  refine ((sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hh)).trans
    (add_le_add hx le_rfl)).trans_eq ?_
  unfold samplingError; ring

private theorem sampling_sum_bound {ι : Type*} {J : Finset ι} {G : ι → ℝ → Torus → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hC : 0 ≤ C) (hG : ∀ j ∈ J, ColumnControl r C (G j))
    (h : ∀ b ∈ boxIndices n m, |∑ j ∈ J, boxRow n m b (G j)| ≤ B)
    (hz : z ∈ Icc (0:ℝ) 1) (a : Torus) :
    |∑ j ∈ J, G j z a| ≤
      reconstructionCost n m * B + samplingError n m r * (J.card * C) := by
  let U := ∑ j ∈ J, G j
  have hu (z : ℝ) : U z = fun a => ∑ j ∈ J, G j z a := by
    funext a; simp only [U, Finset.sum_apply]
  have hb (b : BoxIndex) (hmem : b ∈ boxIndices n m) : |boxRow n m b U| ≤ B := by
    rw [show U = ∑ j ∈ J, G j from rfl, map_sum]
    exact h b hmem
  rw [← show U z a = ∑ j ∈ J, G j z a by rw [hu]]
  refine sampling_bound hr hB (by positivity) ?_ ?_ ?_ ?_ hb hz a
  · funext x
    rw [hu]
    exact Finset.sum_eq_zero fun j hj => by rw [(hG j hj).zero]; rfl
  · intro t ht
    rw [hu]
    exact ContDiff.sum (fun i hi => (hG i hi).smooth t ht)
  · intro t ht i x
    rw [hu, partialX_sum J (g := fun j => G j t) (fun j hj => (hG j hj).smooth t ht) i]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (C / r)
      fun j hj => (hG j hj).spatial _ ht i x).trans_eq ?_)
    rw [nsmul_eq_mul, mul_div_assoc]
  · intro x y hx hxy hy a
    rw [hu, hu, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((y-x)*C)
      fun j hj => (hG j hj).time x y hx hxy hy a).trans_eq ?_)
    rw [nsmul_eq_mul, mul_left_comm]

end CriticalNS.Damped

end Shard_DampedSampling

section Shard_DampedRounding

/-!
# Simultaneous Rounding Across All Blocks, Bands, Spatial Components, and Heat Ages

Here E is a finite observable set, taken as the product of bands, ordered partial derivatives, and vector components.
The number of rows does not enter the error constant; column mass counts only dyadic blocks containing the current cell.
-/

namespace CriticalNS.Damped

open CriticalNS.DyadicIntervals Set

variable {I : Finset ℤ} {X : ↥I → Type}
  {E : Type} [Fintype E] {r : E → ℝ} {p : ∀ j, X j → ℝ}
  {F : ∀ j, X j → Index → E → ℝ → Torus → ℝ}
  {o : ℤ} {h n m : ℕ} {C : ℝ}

@[expose] def blockCells (I : Finset ℤ) (o : ℤ) (z : Index) : Finset ↥I :=
  Finset.univ.filter fun j => (j : ℤ) ∈ block o z

@[simp] theorem mem_blockCells {j : ↥I} {z : Index} :
    j ∈ blockCells I o z ↔ (j : ℤ) ∈ block o z := by simp [blockCells]

private theorem blockCells_sum {M : Type*} [AddCommMonoid M] {z : Index} (hz : block o z ⊆ I)
    (f : ℤ → M) : (∑ j ∈ blockCells I o z, f (j : ℤ)) = ∑ j ∈ block o z, f j := by
  have he : I.filter (fun j => j ∈ block o z) = block o z := by
    ext j
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => hz h)
  rw [blockCells, Finset.sum_filter, Finset.sum_coe_sort I
    (fun j => if j ∈ block o z then f j else 0), ← Finset.sum_filter, he]

private theorem blockCells_card (I : Finset ℤ) (o : ℤ) (z : Index) :
    (blockCells I o z).card ≤ I.card := by
  simpa using Finset.card_le_univ (blockCells I o z)

/-! Matrix entry already restricted to the true interval. -/
@[expose] def columnRow (o : ℤ) (n m : ℕ) (F : ∀ j, X j → Index → E → ℝ → Torus → ℝ)
    (j : ↥I) (l : X j) (z : Index) (e : E) (b : BoxIndex) : ℝ :=
  if block o z ⊆ I ∧ (j : ℤ) ∈ block o z then boxRow n m b (F j l z e) else 0

@[expose] def columnBudget (h n m : ℕ) (r : E → ℝ) (C : ℝ) : ℝ :=
  (h+1 : ℝ) * ∑ e, boxCost n m (r e) * C

private theorem columnBudget_nonneg (hr : ∀ e, 0 < r e) (hC : 0 ≤ C) (h n m : ℕ) :
    0 ≤ columnBudget h n m r C :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ =>
    mul_nonneg (boxCost_nonneg n m (hr e).le) hC)

private theorem columnRow_mass (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (hF : ∀ (j : ↥I) (l : X j), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, ColumnControl (r e) C (F j l z e)) (n m : ℕ) (j : ↥I) (l : X j) :
    (∑ z ∈ indices h, ∑ e, ∑ b ∈ boxIndices n m, |columnRow o n m F j l z e b|) ≤
      columnBudget h n m r C := by
  have hB : 0 ≤ ∑ e, boxCost n m (r e) * C :=
    Finset.sum_nonneg fun e _ => mul_nonneg (boxCost_nonneg _ _ (hr e).le) hC
  refine sum_containing_le o j.val hB ?_ ?_
  · intro z hz hj
    by_cases hs : block o z ⊆ I
    · simp only [columnRow, ite_eq_left (And.intro hs hj)]
      exact Finset.sum_le_sum fun e _ => (hF j l z hz hs hj e).box_mass (hr e) hC n m
    · simpa [columnRow, hs] using hB
  · intro z _ hj
    simp [columnRow, hj]

abbrev SelectionRows (E : Type) (h n m : ℕ) :=
  ↥(indices h) × E × ↥(boxIndices n m)

@[expose] def selectionMatrix (o : ℤ) (h n m : ℕ)
    (F : ∀ j, X j → Index → E → ℝ → Torus → ℝ)
    (j : ↥I) (l : X j) (q : SelectionRows E h n m) : ℝ :=
  columnRow o n m F j l q.1 q.2.1 q.2.2

private theorem selectionMatrix_mass (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (hF : ∀ (j : ↥I) (l : X j), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, ColumnControl (r e) C (F j l z e)) (n m : ℕ) (j : ↥I) (l : X j) :
    (∑ q, |selectionMatrix o h n m F j l q|) ≤ columnBudget h n m r C := by
  change (∑ q : ↥(indices h) × E × ↥(boxIndices n m),
    |columnRow o n m F j l q.1 q.2.1 q.2.2|) ≤ _
  simp only [Fintype.sum_prod_type]
  refine (le_of_eq ?_).trans (columnRow_mass hr hC hF n m j l)
  rw [← Finset.sum_coe_sort (indices h)]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun e _ => ?_
  exact Finset.sum_coe_sort _ (fun b => |columnRow o n m F j l z e b|)

variable [∀ j, Fintype (X j)]

omit [Fintype E] in
private theorem selectionMatrix_center
    (h0 : ∀ (j : ↥I), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, (∑ l, p j l • F j l z e) = 0)
    (n m : ℕ) (j : ↥I) (q : SelectionRows E h n m) :
    ∑ l, p j l * selectionMatrix o h n m F j l q = 0 := by
  obtain ⟨⟨z,hz⟩, e, ⟨b,_⟩⟩ := q
  by_cases hs : block o z ⊆ I ∧ (j : ℤ) ∈ block o z
  · have he := congrArg (boxRow n m b) (h0 j z hz hs.1 hs.2 e)
    simpa only [selectionMatrix, columnRow, ite_eq_left hs, map_sum, map_smul,
      smul_eq_mul, map_zero] using he
  · simp [selectionMatrix, columnRow, hs]

/-- A single grouped rounding simultaneously selects all true cells; the empty set is also allowed. -/
private theorem simultaneous_box_selection
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (hF : ∀ (j : ↥I) (l : X j), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, ColumnControl (r e) C (F j l z e))
    (h0 : ∀ (j : ↥I), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, (∑ l, p j l • F j l z e) = 0)
    (n m : ℕ) :
    ∃ k : ∀ j, X j, ∀ z ∈ indices h, block o z ⊆ I → ∀ e, ∀ b ∈ boxIndices n m,
      |∑ j ∈ blockCells I o z, boxRow n m b (F j (k j) z e)| ≤
        2 * columnBudget h n m r C := by
  obtain ⟨k,hk⟩ := Rounding.grouped_rounding (selectionMatrix o h n m F) p hp hs
    (columnBudget_nonneg hr hC h n m) (selectionMatrix_mass hr hC hF n m)
  refine ⟨k, ?_⟩
  intro z hz hsub e b hb
  have he := hk (⟨z,hz⟩,e,⟨b,hb⟩)
  simp_rw [selectionMatrix_center h0, sub_zero] at he
  rw [blockCells, Finset.sum_filter]
  simpa only [selectionMatrix, columnRow, hsub, true_and] using he

@[expose] def sampleCost (h n m N : ℕ) (r : E → ℝ) (C : ℝ) (e : E) : ℝ :=
  reconstructionCost n m * (2 * columnBudget h n m r C) +
    samplingError n m (r e) * (N * C)

private theorem sampleCost_nonneg (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (h n m N : ℕ) (e : E) : 0 ≤ sampleCost h n m N r C e := by
  have h₁ := columnBudget_nonneg hr hC h n m
  have h₂ := samplingError_nonneg n m (hr e)
  unfold sampleCost reconstructionCost
  positivity

/-- A single selection simultaneously controls all normalized spatial points and compressed heat ages;
only the lattice-approximation error multiplies by the true cell count, while the rounding term multiplies only by the level count. -/
private theorem simultaneous_samples
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (hF : ∀ (j : ↥I) (l : X j), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, ColumnControl (r e) C (F j l z e))
    (h0 : ∀ (j : ↥I), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, (∑ l, p j l • F j l z e) = 0)
    (n m : ℕ) :
    ∃ k : ∀ j, X j, ∀ z ∈ indices h, block o z ⊆ I → ∀ e, ∀ t ∈ Icc (0:ℝ) 1,
      ∀ x, |∑ j ∈ blockCells I o z, F j (k j) z e t x| ≤ sampleCost h n m I.card r C e := by
  obtain ⟨k,hk⟩ := simultaneous_box_selection hp hs hr hC hF h0 n m
  refine ⟨k, ?_⟩
  intro z hz hsub e t ht x
  have hb := sampling_sum_bound (G := fun j => F j (k j) z e)
    (J := blockCells I o z) (hr e) (mul_nonneg zero_le_two (columnBudget_nonneg hr hC h n m))
    hC (fun j hj => hF _ _ z hz hsub (mem_blockCells.mp hj) e) (hk z hz hsub e) ht x
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast blockCells_card I o z) hC)
    (samplingError_nonneg n m (hr e))))

end CriticalNS.Damped

end Shard_DampedRounding

section Shard_DampedSelection

/-!
# A Single Selection Controls All Dyadic Blocks, Bands, Transport Endpoints, and Heat Ages

Here W is a finite band type. Each true cell j has its own finite option set X j,
while the selection cannot depend on band, position, partial derivative, transport endpoint, or heat age.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set

variable {I : Finset ℤ} {X : ↥I → Type} {W : Type}
  {P : ∀ j, X j → ℝ} {Y : ∀ j, X j → W → ℝ → Slice}
  {L ν τ p c a b A : ℝ} {d r₀ : W → ℝ} {v : Velocity} {s : ℤ → ℝ}
  {o : ℤ} {h : ℕ}

abbrev Feature (W : Type) := W × ↥(words 3) × Axis

@[expose] def width (L : ℝ) (d : W → ℝ) (e : Feature W) := d e.1 / L

@[expose] def featureColumn (o : ℤ) (L : ℝ) (d r₀ : W → ℝ) (ν τ p : ℝ) (v : Velocity)
    (a b : ℝ) (s : ℤ → ℝ) (Y : ∀ j, X j → W → ℝ → Slice)
    (j : ↥I) (l : X j) (z : Index) (e : Feature W) (t : ℝ) : Torus → ℝ :=
  scaledEntry (width L d e) e.2.1 e.2.2
    (ageColumn L (d e.1) (r₀ e.1) ν τ p v a b (s j) (lastTime o z s) (Y j l e.1) t)

@[expose] def selectedInput (Y : ∀ j, X j → W → ℝ → Slice) (k : ∀ j, X j) (w : W)
    (j : ℤ) : ℝ → Slice := if hj : j ∈ I then Y ⟨j,hj⟩ (k ⟨j,hj⟩) w else 0

@[simp] theorem selectedInput_apply (Y : ∀ j, X j → W → ℝ → Slice)
    (k : ∀ j, X j) (w : W) (j : ↥I) :
    selectedInput Y k w j = Y j (k j) w := by
  simp [selectedInput, j.property]

theorem selectedInput_heat (hY : ∀ (j : ↥I) l w, HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w))
    (k : ∀ j, X j) (w : W) (j : ℤ) (hj : j ∈ I) :
    HeatImpulse L (d w) ν (s j) (A*τ) (selectedInput Y k w j) := by
  rw [selectedInput, dite_eq_left hj]
  exact hY _ _ _

private theorem TransportOn.control_featureColumn (hv : TransportOn v a b)
    (hL : 0 < L) (hd : ∀ w, 0 < d w) (hr : ∀ w, d w ≤ r₀ w)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hm : MonotoneOn s (↑I : Set ℤ))
    (hY : ∀ (j : ↥I) l w, HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w))
    (j : ↥I) (l : X j) (z : Index) (hsub : block o z ⊆ I) (hj : j.val ∈ block o z)
    (e : Feature W) :
    ColumnControl (width L d e) (columnConstant 6 p A hc')
      (featureColumn o L d r₀ ν τ p v a b s Y j l z e) :=
  hv.control_ageColumn hL (hd e.1) (hr e.1) (hs j j.property) (lastTime_mem hs hsub)
    (le_lastTime hm hsub hj) hν hτ hA (hY j l e.1) hp hc hc' _
    (mem_words.mp e.2.1.property) _

variable [∀ j, Fintype (X j)]

private theorem featureColumn_center
    (hL : 0 < L) (hd : ∀ w, 0 < d w) (hr : ∀ w, d w ≤ r₀ w)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ (j : ↥I) l w, HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w))
    (h0 : ∀ j w t, (∑ l, P j l • Y j l w t) = 0)
    (p : ℝ) (j : ↥I) (z : Index) (hsub : block o z ⊆ I) (e : Feature W) :
    (∑ l, P j l • featureColumn o L d r₀ ν τ p v a b s Y j l z e) = 0 := by
  funext t x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have he := ageColumn_center (F := fun l => Y j l e.1)
    (h0 j e.1) L (d e.1) (r₀ e.1) ν τ p v a b (s j) (lastTime o z s) t
  refine scaledEntry_center ?_ he (width L d e) e.2.1 e.2.2 x
  intro l
  exact (smooth_dyadic_solution hL ((hd _).trans_le (hr e.1)) hv (lastTime_mem hs hsub)
    (hs j j.property) (((hY j l e.1).smooth (hd _) hL _).smul _)).smul _

variable [Fintype W]

/-! Bound obtained for a single band from the matrix shared across all trials, excluding the denormalization factor. -/
@[expose] def chosenConstant (h n m N : ℕ) (L : ℝ) (d : W → ℝ) (C : ℝ) (w : W) : ℝ :=
  40 * √3 * (reconstructionCost n m * (2 * columnBudget h n m (width L d) C) +
    samplingError n m (d w / L) * (N * C))

private theorem chosenConstant_nonneg (hL : 0 < L) (hd : ∀ w, 0 < d w) {C : ℝ} (hC : 0 ≤ C)
    (h n m N : ℕ) (w : W) : 0 ≤ chosenConstant h n m N L d C w := by
  let e : Feature W := (w,⟨[],by simp⟩,0)
  have h₀ (z : Feature W) : 0 < width L d z := div_pos (hd _) hL
  exact mul_nonneg (by positivity) (sampleCost_nonneg h₀ hC h n m N e)

/-- A single grouped selection holds simultaneously across all third-order partial derivatives, all compressed heat ages, and all dyadic blocks,
without repeating the selection for each band. -/
theorem TransportOn.select_blocks (hv : TransportOn v a b)
    (hL : 0 < L) (hd : ∀ w, 0 < d w) (hr : ∀ w, d w ≤ r₀ w)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hm : MonotoneOn s (↑I : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hY : ∀ (j : ↥I) l w, HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w))
    (h0 : ∀ j w t, (∑ l, P j l • Y j l w t) = 0)
    (o : ℤ) (h n m : ℕ) :
    ∃ k : ∀ j, X j, ∀ w, SelectedBlocks o h I L (d w) (r₀ w) 3 v a b s
      (selectedInput Y k w)
      (chosenConstant h n m I.card L d (columnConstant 6 p A hc') w *
        τ * ((d w)^2)⁻¹ * sigma (d w))
      (p / bandTime (d w) ν) := by
  let F := featureColumn o L d r₀ ν τ p v a b s Y
  have hC := columnConstant_nonneg 6 hp hA hc'
  have hw (e : Feature W) : 0 < width L d e := div_pos (hd _) hL
  obtain ⟨k,hk⟩ := simultaneous_samples (o := o) (h := h) (F := F) hP hP' hw hC
    (fun j l z _ hsub hj e => hv.control_featureColumn hL hd hr hν hτ hA hp hc hc'
      hs hm hY j l z hsub hj e)
    (fun j z _ hsub _ e => featureColumn_center hL hd hr hv.continuous hs hY h0 p j z hsub e)
    n m
  refine ⟨k, fun w => ?_⟩
  let e₀ : Feature W := (w,⟨[],by simp⟩,0)
  refine selectedBlocks_of_samples hL (hd w) ((hd w).trans_le (hr w)) hν hτ hp
    (sampleCost_nonneg hw hC h n m I.card e₀) hv.continuous hs
    (fun j hj => (selectedInput_heat hY k w j hj).smooth (hd w) hL) ?_
  intro z hz hsub l hl i t ht x
  rw [← blockCells_sum hsub]
  simp_rw [selectedInput_apply]
  exact hk z hz hsub (w,⟨l,hl⟩,i) t ht x

open CriticalNS.Scheme

/-- Joint finitization requires zero mean only on a common finite-dimensional test space. -/
private theorem TransportOn.select_residual_blocks {ℓ : ℝ} {G : ∀ j, X j → Residual}
    (hv : TransportOn v a b) (hL : 0 < L) (hℓ : 0 < ℓ) (hd : ∀ w, ℓ ≤ d w)
    (hr : ∀ w, d w ≤ r₀ w) (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hm : MonotoneOn s (↑I : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, forceNorm (G j l) ≤ ENNReal.ofReal (A*τ))
    (hM : ∀ j l, stressNorm L (G j l) ≤ ENNReal.ofReal (A*τ))
    (h0 : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), (∑ l, P j l • G j l) φ = 0)
    (o : ℤ) (h n m : ℕ) :
    let Y := fun (j : ↥I) l w => residualInput (hℓ.trans_le (hd w)) hL ν (s j) (G j l)
    ∃ k : ∀ j, X j, ∀ w,
      (∀ j ∈ I, HeatImpulse L (d w) ν (s j) (A*τ) (selectedInput Y k w j)) ∧
      SelectedBlocks o h I L (d w) (r₀ w) 3 v a b s (selectedInput Y k w)
        (chosenConstant h n m I.card L d (columnConstant 6 p A hc') w *
          τ * ((d w)^2)⁻¹ * sigma (d w))
        (p / bandTime (d w) ν) := by
  intro Y
  have hY (j : ↥I) (l : X j) (w : W) : HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w) :=
    heatImpulse_of_residual _ hL _ _ (mul_nonneg hA hτ.le) (hf j l) (hM j l)
  obtain ⟨k,hk⟩ := hv.select_blocks hL (fun w => hℓ.trans_le (hd w)) hr hν hτ hA
    hp hc hc' hs hm hP hP' hY
    (fun j w => weighted_heat_center _ hL hℓ (hd w) (h0 j)
      (fun l => ((hf j l).trans_lt ENNReal.ofReal_lt_top).ne) ν (s j))
    o h n m
  exact ⟨k, fun w => ⟨selectedInput_heat hY k w, hk w⟩⟩

end CriticalNS.Damped

end Shard_DampedSelection

section Shard_DampedDepth

/-!
# Common Grid, True Column Constant, and Logarithmic Level Counts

Choose an integer depth H with 2^H ≥ P. The time index uses H levels, space uses 6H + 1 levels,
and compressed heat age uses 4H levels; the former accommodates all true cells, while the latter two ensure the original P⁻⁴ mesh width.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set

variable {W : Type} [Fintype W] {d : W → ℝ} {L ℓ P C B r : ℝ} {h n m N : ℕ}

/-! Only 3·40 true components are counted for each band. -/
private theorem feature_sum (d : W → ℝ) (L : ℝ) (f : ℝ → ℝ) :
    (∑ e : Feature W, f (width L d e)) = 120 * ∑ w, f (d w/L) := by
  simp only [Fintype.sum_prod_type, width, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  norm_num

@[expose] def bandCountWeight (L : ℝ) (d : W → ℝ) : ℝ := ∑ w, (d w / L + 2)^3

theorem columnBudget_eq (h n m : ℕ) (L : ℝ) (d : W → ℝ) (C : ℝ) :
    columnBudget h n m (width L d) C =
      960 * (h+1 : ℝ) * (n+1 : ℝ)^3 * (m+1 : ℝ) * bandCountWeight L d * C := by
  rw [columnBudget, feature_sum d L (fun x => boxCost n m x * C)]
  simp only [boxCost, ← Finset.sum_mul, ← Finset.mul_sum, bandCountWeight]
  ring

theorem chosenConstant_eq (h n m N : ℕ) (L : ℝ) (d : W → ℝ) (C : ℝ) (w : W) :
    chosenConstant h n m N L d C w =
      40 * √3 * C * (1920 * (h+1 : ℝ) * (n+1 : ℝ)^6 * (m+1 : ℝ)^2 *
        bandCountWeight L d + samplingError n m (d w / L) * N) := by
  rw [chosenConstant, reconstructionCost, columnBudget_eq]
  ring

@[expose] def selectionP (N : ℕ) (B L ℓ : ℝ) : ℝ := 10 + N + B + L + ℓ⁻¹

theorem selectionP_bounds (hB : 0 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (N : ℕ) :
    4 ≤ selectionP N B L ℓ ∧ (N : ℝ) ≤ selectionP N B L ℓ ∧
    L/ℓ ≤ selectionP N B L ℓ ^ 2 := by
  have hℓ' := inv_pos.mpr hℓ
  unfold selectionP
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], by linarith,
    ?_⟩
  rw [div_eq_mul_inv, sq]
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) N])
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) hℓ'.le (by positivity)

@[expose] def selectionDepth (P : ℝ) : ℕ := ⌈Real.log P / Real.log 2⌉₊

theorem le_pow_selectionDepth (hP : 0 < P) : P ≤ 2 ^ selectionDepth P := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← Real.log_le_log_iff hP (by positivity), Real.log_pow, ← div_le_iff₀ h₂]
  exact Nat.le_ceil _

theorem selectionDepth_add_one (hP : 4 ≤ P) :
    (selectionDepth P : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log P := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₀ : 2 ≤ Real.log P / Real.log 2 := by
    rw [le_div_iff₀ h₂]
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ P by linarith)
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hh := Nat.ceil_lt_add_one (zero_le_two.trans h₀)
  unfold selectionDepth
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

theorem selection_band_count (hℓ : 0 < ℓ) (hD : L/ℓ ≤ P^2) (hP : 0 < P) :
    (retained L ℓ).card ≤ 2 * selectionDepth P + 1 := by
  refine (Finset.card_le_card (t := Finset.range (2 * selectionDepth P + 1)) ?_).trans_eq
    (Finset.card_range _)
  intro i hi
  have h : (2:ℝ)^i ≤ L / ℓ := (le_div_iff₀ hℓ).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((mem_retained hℓ).mp hi))
  have hh := (h.trans hD).trans
    (pow_le_pow_left₀ hP.le (le_pow_selectionDepth hP) 2)
  rw [← pow_mul, mul_comm (selectionDepth P)] at hh
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh))

private theorem selection_grid_space (hP : 0 < P) (hrP : r⁻¹ ≤ P^2) :
    2 / 2^(6 * selectionDepth P + 1) / r ≤ 1 / P^4 := by
  have hh := pow_le_pow_left₀ hP.le (le_pow_selectionDepth hP) 6
  rw [pow_succ, mul_comm 6, pow_mul, div_eq_mul_inv _ r]
  have hs : (2:ℝ) / ((2^selectionDepth P)^6 * 2) = 1 / ((2^selectionDepth P)^6) := by
    field_simp
  rw [hs, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hrP (pow_pos hP 4).le).trans
    ((le_of_eq (by ring : P^2 * P^4 = P^6)).trans hh)

private theorem selection_grid_time (hP : 0 < P) :
    (1:ℝ) / 2^(4 * selectionDepth P) ≤ 1 / P^4 := by
  rw [mul_comm 4, pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (pow_pos hP 4)
    (pow_le_pow_left₀ hP.le (le_pow_selectionDepth hP) 4)

theorem selection_samplingError (hP : 0 < P) (hrP : r⁻¹ ≤ P^2) :
    samplingError (6 * selectionDepth P + 1) (4 * selectionDepth P) r ≤ 4 / P^4 := by
  unfold samplingError
  refine (add_le_add (mul_le_mul_of_nonneg_left (selection_grid_space hP hrP)
    (by norm_num : (0:ℝ) ≤ 3)) (selection_grid_time hP)).trans_eq ?_
  ring

theorem bandCountWeight_nonneg (hL : 0 < L) (hd : ∀ w, 0 < d w) :
    0 ≤ bandCountWeight L d :=
  Finset.sum_nonneg fun w _ => pow_nonneg
    (add_nonneg (div_pos (hd w) hL).le zero_le_two) _

/-- The constant term of the dyadic wavelength weight counts 8 times the number of bands, and higher-order terms add only 232/7. -/
private theorem bandCountWeight_dyadic (hL : 0 < L) (J : Finset ℕ) :
    bandCountWeight L (fun i : ↥J => wavelength L i) ≤ 8 * (J.card : ℝ) + 232/7 := by
  let R (i : ℕ) := wavelength L i / L
  have hR (i : ℕ) : 0 < R i := div_pos (wavelength_pos hL _) hL
  have hR' (i : ℕ) : R i ≤ 1 := (div_le_one hL).mpr (wavelength_le hL.le i)
  have hs (k : ℕ) (hk : 0 < k) :
      ∑ i ∈ J, (R i)^k ≤ (2:ℝ)^k / (2^k-1) := by
    have h := sum_geometric_falling (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hk.ne')
      (fun i => (pow_pos (hR i) k).le)
      (fun i => by rw [← mul_pow, show 2 * R (i+1) = R i by unfold R; rw [wavelength_succ]; ring])
      zero_le_one (J := J) (fun i _ => pow_le_one₀ (hR i).le (hR' i))
    rwa [mul_one] at h
  rw [bandCountWeight, Finset.sum_coe_sort J (fun i => (wavelength L i / L + 2)^3)]
  have he (i : ℕ) : (wavelength L i / L + 2)^3 = 8 + 12 * (R i)^1 + 6 * (R i)^2 + (R i)^3 := by
    unfold R; ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith [hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]

theorem selection_band_weight (hL : 0 < L) (hℓ : 0 < ℓ) (hD : L/ℓ ≤ P^2) (hP : 4 ≤ P) :
    bandCountWeight L (fun i : ↥(retained L ℓ) => wavelength L i) ≤
      25 * ((selectionDepth P : ℝ)+1) := by
  have hP' : 0 < P := by linarith
  have hh : (2:ℕ) ≤ selectionDepth P :=
    (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      ((by norm_num : (2:ℝ)^2 ≤ 4).trans (hP.trans (le_pow_selectionDepth hP')))
  have hh' : (2:ℝ) ≤ (selectionDepth P : ℝ) := by exact_mod_cast hh
  have hcnt : ((retained L ℓ).card : ℝ) ≤ 2 * (selectionDepth P : ℝ) + 1 := by
    exact_mod_cast selection_band_count hℓ hD hP'
  exact (bandCountWeight_dyadic hL (retained L ℓ)).trans (by linarith)

theorem selection_grid_error_budget (hP : 4 ≤ P) (hN : (N : ℝ) ≤ P) :
    4 / P^4 * N ≤ 1 := by
  have hP' : 0 < P := by linarith
  refine (mul_le_mul_of_nonneg_left hN (by positivity : (0:ℝ) ≤ 4 / P^4)).trans ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  have h : (4:ℝ) ≤ P^3 := hP.trans (le_self_pow₀ (by linarith) (by decide))
  exact (mul_le_mul_of_nonneg_right h hP'.le).trans_eq (by ring)

end CriticalNS.Damped

end Shard_DampedDepth

section Shard_OptionSupport

/-! After finitization, the initial position of every nonempty primary orbit remains in the closed support; the empty primary option uses the origin as its position marker. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Directions ChoiceSpace
open scoped ENNReal

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]

@[expose] def anchor : Primary ι → Torus := value 0 (fun _ y => y)

private theorem anchor_continuous : Continuous (anchor (ι := ι)) :=
  value_continuous 0 fun _ => continuous_id

variable [Fintype ι] [MeasurableSpace ι] [BorelSpace ι]
    {w : ι → Dir → Torus → ℝ} {s : Set Torus}

private theorem anchor_mem (D γ Q : ℝ) (d : ι → ℝ) (hs : IsClosed s) (hs0 : 0 ∈ s)
    (hw : ∀ b e, Continuous (w b e)) (hz : ∀ b e y, y ∉ s → w b e y = 0) :
    ∀ᵐ o ∂primaryLaw D γ Q d w, anchor o ∈ s := by
  have hm : MeasurableSet {o : Primary ι | anchor o ∈ s} :=
    anchor_continuous.measurable hs.measurableSet
  rw [primaryLaw,ChoiceSpace.law,completeLaw,ae_add_measure_iff]
  refine ⟨?_, Measure.ae_smul_measure ((ae_dirac_iff (a := (blank : Primary ι)) hm).mpr hs0) _⟩
  rw [occupied,ae_finsetSum_measure_iff]
  rintro ⟨b,e⟩ _
  rw [ae_map_iff (measurable_place _).aemeasurable hm]
  unfold starts startWeight weightedLaw
  rw [ae_withDensity_iff ((hw b e).div_const _).measurable.ennreal_ofReal]
  refine ae_of_all _ fun y hy => ?_
  change y ∈ s
  by_contra hn
  exact hy (by simp [hz b e y hn])

theorem option_support (D γ Q : ℝ) (d : ι → ℝ) (hs : IsClosed s) (hs0 : 0 ∈ s)
    (hw : ∀ b e, Continuous (w b e)) (hz : ∀ b e y, y ∉ s → w b e y = 0)
    {o : OptionSpace ι} (ho : o ∈ (optionLaw (primaryLaw D γ Q d w)).support) :
    anchor o.1 ∈ s := by
  let μ := primaryLaw D γ Q d w
  have hm : MeasurableSet {o : Primary ι | anchor o ∈ s} :=
    anchor_continuous.measurable hs.measurableSet
  have h : ∀ᵐ p ∂(optionLaw μ).map Prod.fst, anchor p ∈ s := by
    rw [optionLaw,Measure.map_fst_prod,measure_univ,one_smul,orbitLaw,completeLaw,ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (anchor_mem D γ Q d hs hs0 hw hz) _,
      Measure.ae_smul_measure ((ae_dirac_iff (a := (blank : Primary ι)) hm).mpr hs0) _⟩
  exact Measure.support_subset_of_isClosed (hs.preimage (anchor_continuous.comp continuous_fst))
    ((ae_map_iff measurable_fst.aemeasurable hm).mp h) ho


end CriticalNS.Scheme

end Shard_OptionSupport
