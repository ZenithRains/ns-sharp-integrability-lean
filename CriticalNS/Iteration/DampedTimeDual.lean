module

public import CriticalNS.Iteration.DampedMovingBand
public import CriticalNS.Iteration.DampedDiffusion
public import CriticalNS.Iteration.DampedMotionMass
public import CriticalNS.Iteration.PulseAssembly
public import CriticalNS.Correction.UnitDualBounds
import Mathlib.Tactic.Positivity

/-!
# 在局域误差上使用压力投影测试

投影前支撑给出半径乘质量的应力界。只要求被测试的整体场等变。
即使单个方向的交换子不等变，也可对同一个平均测试作空间分部积分。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Pulse Rotations MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {a b σ D : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}
  {V H : Velocity} {u : Slice}

namespace Damped

theorem equivariant_of_derivative {t : ℝ}
    (he : ∀ᶠ s in 𝓝 t, Equivariant (V s))
    (hd : ∀ x, HasDerivAt (fun s => V s x) (u x) t) :
    Equivariant u := by
  intro g x
  have hg := (rotate g).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hd x)
  exact (hd (act g x)).unique (hg.congr_of_eventuallyEq (he.mono fun _ h => h g x))

theorem TimeTrace.slope_equivariant (h : TimeTrace V H a b)
    (he : ∀ t ∈ Icc a b, Equivariant (V t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), Equivariant (H t) := by
  filter_upwards [h.derivative,MovingCut.interior_ae a b] with t hd ht
  exact equivariant_of_derivative
    ((show ∀ᶠ s in 𝓝 t, s ∈ Icc a b from Icc_mem_nhds ht.1 ht.2).mono he) hd

theorem equivariant_physicalLaplace (hu : SmoothSlice u) (he : Equivariant u) (D : ℝ) :
    Equivariant (physicalLaplace D u) := by
  refine (equivariant_iff_push _).mpr fun g => ?_
  rw [← physicalLaplace_push hu,(equivariant_iff_push _).mp he]

end Damped

namespace Fourier

theorem MovingCut.motion_equivariant (m : MovingCut a b σ R R' χ ψ)
    (he : ∀ t ∈ Icc a b, ∀ g : Gamma, ∀ x, χ t (act g x) = χ t x) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u, SmoothSlice u → Equivariant u →
      Equivariant (unitLocalMotion (m.pos t) (χ t) (ψ t) (R' t / R t) u) := by
  obtain ⟨_,hR⟩ := m.lip
  filter_upwards [m.derivative,MovingCut.interior_ae a b] with t ht hi
  intro u hu heq
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hc : TimeControl (Icc a b) (fun _ => u) :=
    TimeControl.const fun x => hM x (mem_univ _)
  have hz : SmoothSlice 0 := fun _ => contDiff_const
  refine equivariant_of_derivative (t := t) (V := fun s => unitLocal (m.pos s) (χ s) u) ?_ ?_
  · filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hs
    exact unitLocal_equivariant _ (m.smooth s hs) (he s hs) heq
  intro x
  have h := unitLocal_time_deriv hi m.pos hR m.radius m.small hc
    (fun _ _ => hu) (fun j => m.control [j]) m.smooth m.support hz ht.2.1 ht.1
    (fun y => hasDerivAt_const _ (u y)) ht.2.2.1 ht.2.2.2 x
  rwa [unitLocal_zero,Pi.zero_apply,zero_add] at h

theorem diffusionInput_equivariant {r : ℝ} {φ : Torus → ℝ}
    (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hφ : SmoothScalar φ) (hc : ∀ x, b < flatDist x 0 → φ x = 0)
    (ha : ∀ g : Gamma, ∀ x, φ (act g x) = φ x)
    (hu : SmoothSlice u) (he : Equivariant u) :
    Equivariant (diffusionInput D hr φ u) := by
  have h₁ := equivariant_physicalLaplace (unitLocal_smooth hr h₀ hb hφ hc hu)
    (unitLocal_equivariant hr hφ ha he) D
  have h₂ := unitLocal_equivariant hr hφ ha (equivariant_physicalLaplace hu he D)
  intro g x
  rw [diffusionInput,Pi.sub_apply,Pi.sub_apply,h₁,h₂,map_sub]

theorem sliceResidual_equivariant (hD : 0 < D) (hu : SmoothSlice u) (he : Equivariant u) :
    EquivariantResidual (sliceResidual D hu) := by
  intro g
  rw [sliceResidual,pushResidual_force_box hD hu]
  ext φ
  rw [forceAction_apply,forceAction_apply,(equivariant_iff_push _).mp he]

theorem forceNorm_sliceResidual (hD : 0 < D) (hu : SmoothSlice u) :
    forceNorm (sliceResidual D hu) ≤ ENNReal.ofReal (physicalL1 D u) := by
  rw [physicalL1_boxVolume hD]
  exact forceNorm_le_mass (smooth_integrable_finite hu) fun _ => rfl

theorem boxPair_average_local (hD : 0 < D) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0)
    {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1) :
    |boxPair D (averageTest φ) u| ≤ D*b * physicalL1 D u := by
  rw [boxPair,physicalL1_boxVolume hD,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((smooth_integrable_finite hu).norm.const_mul _) (.of_forall fun x => ?_))
  by_cases hx : b < flatDist x 0
  · simp [hs x hx]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((averageTest_bound hD hφ x).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt hx) hD.le)) (norm_nonneg _))

theorem stressNorm_sliceResidual (hD : 0 < D) (hu : SmoothSlice u) (he : Equivariant u)
    (hb : 0 ≤ b) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    stressNorm D (sliceResidual D hu) ≤ ENNReal.ofReal (D*b * physicalL1 D u) := by
  have hm := physicalL1_nonneg hD u
  refine (stressNorm_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [← (sliceResidual_equivariant hD hu he).average_test]
  exact boxPair_average_local hD hu hs ((stressTest_norm_le_iff D φ).mpr hφ)

theorem boxPair_partialSlice (hD : 0 < D) (hu : SmoothSlice u)
    (φ : SpatialTest) (j : Axis) :
    boxPair D φ (partialSlice j u) =
      -∫ x, ⟪partialSlice j φ.val x, u x⟫ ∂boxVolume D⁻¹ := by
  have hi {v w : Slice} (hv : SmoothSlice v) (hw : SmoothSlice w) (i : Axis) :
      Integrable (fun x => v x i * w x i) dx :=
    ((hv i).continuous.mul (hw i).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp := test_smooth φ
  rw [boxPair,integral_boxVolume (inv_pos.mpr hD),integral_boxVolume (inv_pos.mpr hD),
    ← mul_neg]
  simp_rw [Hill.inner_sum]
  rw [integral_finsetSum _ (fun i _ => hi hp (smooth_partialSlice hu j) i),
    integral_finsetSum _ (fun i _ => hi (smooth_partialSlice hp j) hu i),← Finset.sum_neg_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  simpa only [partialSlice_apply,neg_neg] using (congrArg Neg.neg (integral_partialX_mul (hp i) (hu i) j)).symm

theorem boxPair_partial_average (hD : 0 < D) (hu : SmoothSlice u)
    {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1) (j : Axis) :
    |boxPair D (averageTest φ) (partialSlice j u)| ≤ D * physicalL1 D u := by
  have hp := (stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)
  have h (x : Torus) : ‖partialSlice j (averageTest φ).val x‖ ≤ D := by
    have hg := (norm_diff_le_gradient D _ x j).trans (hp x)
    rwa [physicalDiff,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le,
      inv_mul_le_iff₀ hD,mul_one] at hg
  rw [boxPair_partialSlice hD hu,abs_neg,physicalL1_boxVolume hD,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((smooth_integrable_finite hu).norm.const_mul _) (.of_forall fun x =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))))

end Fourier
end CriticalNS
