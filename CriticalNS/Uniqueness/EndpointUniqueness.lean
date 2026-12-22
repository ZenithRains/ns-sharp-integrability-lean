module

public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Uniqueness.NegativeEvolution
public import CriticalNS.Uniqueness.WeakProduct
public import CriticalNS.Uniqueness.WeakRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Negative-Sobolev Energy Balance and Right-Continuity Endpoint Uniqueness

Monograph chapter `CriticalNS.Uniqueness.EndpointUniqueness` consolidating 2 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Real ENNReal Topology RealInnerProductSpace

open scoped CriticalNS

namespace CriticalNS

/-!
## Negative Balance

Exact `Ḣ⁻¹` negative-Sobolev energy identity on arbitrary subintervals `[s, t] ⊆ [0, T]`,
obtained by passing to the frequency-cube limit `n → ∞` from the truncated energy balance.
Uniform `L²` projection convergence over compact time images together with the `H¹ ↪ L⁶`
torus Sobolev embedding transfers time continuity and interval integrals of the trilinear
convective flux pairing.
-/

theorem continuousOn_of_tendstoUniformlyOn_seq {K : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) K) (hu : TendstoUniformlyOn F f atTop K) :
    ContinuousOn f K :=
  hu.continuousOn (Frequently.of_forall hF)

theorem tendsto_intervalIntegral_of_tendstoUniformlyOn {s t : ℝ} (hst : s ≤ t)
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) (Icc s t))
    (hu : TendstoUniformlyOn F f atTop (Icc s t)) :
    Tendsto (fun n => ∫ r in s..t, F n r) atTop (𝓝 (∫ r in s..t, f r)) := by
  have hint {g : ℝ → ℝ} (hg : ContinuousOn g (Icc s t)) : IntervalIntegrable g volume s t :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst])
  have hf_int := hint (continuousOn_of_tendstoUniformlyOn_seq hF hu)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hden : 0 < t - s + 1 := by linarith
  let δ : ℝ := ε / (t - s + 1)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) δ (div_pos hε hden)] with n hn
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint (hF n)) hf_int, ← Real.norm_eq_abs]
  calc
    ‖∫ r in s..t, (F n r - f r)‖ ≤ δ * |t - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
        rw [uIoc_of_le hst] at hr
        have hnr := hn r ⟨hr.1.le, hr.2⟩
        rw [Real.dist_eq, abs_sub_comm] at hnr
        exact (Real.norm_eq_abs _).trans_le hnr.le
    _ = δ * (t - s) := by rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    _ < δ * (t - s + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden)
    _ = ε := div_mul_cancel₀ ε hden.ne'

theorem holder_six_fifths_six : Real.HolderConjugate (6 / 5) 6 := by
  rw [Real.holderConjugate_iff]; exact ⟨by norm_num, by norm_num⟩

private theorem flux_memLp_six_fifths (j : Axis) {v : Slice}
    (hv12 : MemLp v (ENNReal.ofReal (12 / 5)) dx) :
    MemLp (Regularity.flux v j) (ENNReal.ofReal (6 / 5)) dx :=
  Regularity.flux_mem (by norm_num : (0 : ℝ) < 6 / 5)
    (by simpa only [show (2 : ℝ) * (6 / 5) = 12 / 5 by norm_num] using hv12) j

private theorem integrable_flux_of_memLp_two {w : Slice} (j : Axis) (hw2 : MemLp w 2 dx) :
    Integrable (Regularity.flux w j) dx :=
  (Regularity.flux_mem zero_lt_one (by simpa using hw2) j).integrable (by simp)

private theorem strongOn_tendsto_toReal {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) {r : ℝ} (hr : r ∈ J) :
    Tendsto (fun τ => ‖u τ - u r‖_{L[2]}) (𝓝[J] r) (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2.2 r hr)

theorem integrable_flux_invLapGrad (j : Axis) {v : Slice}
    (hv2 : MemLp v 2 dx) (hv12 : MemLp v (ENNReal.ofReal (12 / 5)) dx) :
    Integrable (fun x => ⟪Regularity.flux v j x, invLapGrad j v x⟫) dx := by
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal (6 / 5)) (ENNReal.ofReal 6) :=
    ENNReal.holderConjugate_iff.mpr holder_six_fifths_six.inv_add_inv_ennreal
  have hflux := flux_memLp_six_fifths j hv12
  have hgrad : MemLp (invLapGrad j v) (ENNReal.ofReal 6) dx := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_six_invLapGrad j hv2
  exact (hflux.norm.integrable_mul hgrad.norm).mono'
    (hflux.aestronglyMeasurable.inner hgrad.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

theorem flux_invLapCube_sub_le (n : ℕ) (j : Axis) {v : Slice}
    (hv2 : MemLp v 2 dx) (hv12 : MemLp v (ENNReal.ofReal (12 / 5)) dx) :
    |(∫𝕋 x, ⟪Regularity.flux v j x, Fourier.partialSlice j (invLapCube n v) x⟫) -
        (∫𝕋 x, ⟪Regularity.flux v j x, invLapGrad j v x⟫)| ≤
      7 * ‖v‖_{L[ENNReal.ofReal (12 / 5)]} ^ 2 * ‖Regularity.project n v - v‖_{L[2]} := by
  have hflux := flux_memLp_six_fifths j hv12
  have hflux_le : ‖Regularity.flux v j‖_{L[ENNReal.ofReal (6 / 5)]} ≤
      ‖v‖_{L[ENNReal.ofReal (12 / 5)]} ^ 2 := by
    simpa only [show (2 : ℝ) * (6 / 5) = 12 / 5 by norm_num] using
      Regularity.flux_norm (by norm_num : (0 : ℝ) < 6 / 5)
        (by simpa only [show (2 : ℝ) * (6 / 5) = 12 / 5 by norm_num] using hv12) j
  have hgn_smooth := Fourier.smooth_partialSlice (smooth_invLapCube n v) j
  have hg : MemLp (invLapGrad j v) (ENNReal.ofReal 6) dx := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_six_invLapGrad j hv2
  have hint_n := Regularity.integrable_pair
    (hflux.integrable (by simpa using ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 6 / 5)))
    hgn_smooth
  rw [← integral_sub hint_n (integrable_flux_invLapGrad j hv2 hv12),
    integral_congr_ae (ae_of_all _ fun _ => (inner_sub_right _ _ _).symm)]
  have h6' : ‖Fourier.partialSlice j (invLapCube n v) - invLapGrad j v‖_{L[ENNReal.ofReal 6]} ≤
      7 * ‖Regularity.project n v - v‖_{L[2]} := by
    simpa only [ENNReal.ofReal_ofNat] using invLapGrad_L6_sub_le n j hv2
  calc
    |∫𝕋 x, ⟪Regularity.flux v j x,
        (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v) x⟫|
      ≤ ‖Regularity.flux v j‖_{L[ENNReal.ofReal (6 / 5)]} *
          ‖Fourier.partialSlice j (invLapCube n v) - invLapGrad j v‖_{L[ENNReal.ofReal 6]} :=
        Regularity.integral_inner_le holder_six_fifths_six hflux ((hgn_smooth.memLp _).sub hg)
    _ ≤ ‖v‖_{L[ENNReal.ofReal (12 / 5)]} ^ 2 * (7 * ‖Regularity.project n v - v‖_{L[2]}) := by gcongr
    _ = 7 * ‖v‖_{L[ENNReal.ofReal (12 / 5)]} ^ 2 * ‖Regularity.project n v - v‖_{L[2]} := by ring

theorem continuousOn_project_norm_sq {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) (n : ℕ) :
    ContinuousOn (fun r => ‖Regularity.project n (u r)‖_{L[2]} ^ 2) J := by
  refine ContinuousOn.pow (fun r hr => Metric.tendsto_nhds.mpr fun ε hε => ?_) 2
  filter_upwards [self_mem_nhdsWithin, (strongOn_tendsto_toReal h2 hr).eventually (gt_mem_nhds hε)]
    with τ hτ hdist
  rw [Real.dist_eq]
  exact ((abs_eLpNorm_toReal_sub_le ((Regularity.smooth_project n (u τ)).memLp 2)
    ((Regularity.smooth_project n (u r)).memLp 2) (by norm_num)).trans
    (project_sub_le n (h2.1 τ hτ) (h2.1 r hr))).trans_lt hdist

/-- Uniform pointwise `L^∞` bound for a finite Fourier multiplier in terms of the input `L²` norm. -/
private theorem norm_vectorMultiplier_le_L2 {m : (Axis → ℤ) → ℂ} (hm : Fourier.FiniteSymbol m)
    {w : Slice} (hw2 : MemLp w 2 dx) (x : Torus) :
    ‖Fourier.vectorMultiplier m w x‖ ≤ (∑' k, ‖m k‖) * ‖w‖_{L[2]} := by
  have hw_int : Integrable w dx := hw2.integrable (by norm_num)
  have hK0 : 0 ≤ ∑' k, ‖m k‖ := tsum_nonneg fun _ => norm_nonneg _
  have hker : Continuous (fun y => Fourier.kernel m (x - y)) :=
    hm.smooth_kernel.continuous.comp (continuous_const.sub continuous_id)
  have hint1 : Integrable (fun y => Fourier.kernel m (x - y) • w y) dx :=
    hw_int.smul_of_top_right (hker.memLp_of_hasCompactSupport (.of_compactSpace _))
  calc
    ‖Fourier.vectorMultiplier m w x‖
      = ‖∫𝕋 y, Fourier.kernel m (x - y) • w y‖ := by rw [hm.vector_eq_integral hw_int x]
    _ ≤ ∫𝕋 y, ‖Fourier.kernel m (x - y) • w y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫𝕋 y, (∑' k, ‖m k‖) * ‖w y‖ := integral_mono hint1.norm (hw_int.norm.const_mul _) fun y => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hm.abs_kernel_le (x - y)) (norm_nonneg _)
    _ = (∑' k, ‖m k‖) * ‖w‖_{L[1]} := by
        rw [integral_const_mul, eLpNorm_one_toReal_eq_integral hw_int]
    _ ≤ (∑' k, ‖m k‖) * ‖w‖_{L[2]} :=
        mul_le_mul_of_nonneg_left (eLpNorm_toReal_mono_exponent (by norm_num) hw2) hK0

/-- Pointwise bilinear difference estimate for the quadratic convective flux `v_j v - w_j w`. -/
private theorem norm_flux_sub_pointwise (v w : Slice) (j : Axis) (x : Torus) :
    ‖Regularity.flux v j x - Regularity.flux w j x‖ ≤ (‖v x‖ + ‖w x‖) * ‖(v - w) x‖ := by
  have hdecomp : Regularity.flux v j x - Regularity.flux w j x =
      (v x j - w x j) • v x + w x j • (v x - w x) := by
    ext i; dsimp [Regularity.flux]; ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hj1 : |v x j - w x j| ≤ ‖(v - w) x‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, PiLp.sub_apply] using PiLp.norm_apply_le ((v - w) x) j
  have hj2 : |w x j| ≤ ‖w x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w x) j
  nlinarith [norm_nonneg (v x), norm_nonneg (w x), norm_nonneg ((v - w) x),
    show ‖v x - w x‖ = ‖(v - w) x‖ from rfl]

/-- `L¹` Lipschitz control for the quadratic convective flux on an `L²` ball of radius `M`. -/
private theorem integral_norm_flux_sub_le {v w : Slice} {M : ℝ} (j : Axis)
    (hv2 : MemLp v 2 dx) (hw2 : MemLp w 2 dx)
    (hvM : ‖v‖_{L[2]} ≤ M) (hwM : ‖w‖_{L[2]} ≤ M) :
    (∫𝕋 x, ‖Regularity.flux v j x - Regularity.flux w j x‖) ≤ 2 * M * ‖v - w‖_{L[2]} := by
  have hsum_mem : MemLp (fun x => ‖v x‖ + ‖w x‖) 2 dx := hv2.norm.add hw2.norm
  have hsum_le : ‖fun x => ‖v x‖ + ‖w x‖‖_{L[2]} ≤ 2 * M := by
    have hadd := eLpNorm_toReal_add_le hv2.norm hw2.norm (by norm_num)
    rw [eLpNorm_norm _ hv2.aestronglyMeasurable, eLpNorm_norm _ hw2.aestronglyMeasurable] at hadd
    change ‖fun x => ‖v x‖ + ‖w x‖‖_{L[2]} ≤ _ at hadd
    linarith
  calc
    (∫𝕋 x, ‖Regularity.flux v j x - Regularity.flux w j x‖)
      ≤ ∫𝕋 x, ‖‖v x‖ + ‖w x‖‖ * ‖(v - w) x‖ :=
        integral_mono ((integrable_flux_of_memLp_two j hv2).sub
          (integrable_flux_of_memLp_two j hw2)).norm
          (hsum_mem.norm.integrable_mul (hv2.sub hw2).norm) fun x => by
            rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact norm_flux_sub_pointwise v w j x
    _ ≤ ‖fun x => ‖v x‖ + ‖w x‖‖_{L[2]} * ‖v - w‖_{L[2]} :=
        integral_norm_mul_le_eLpNorm_two hsum_mem (hv2.sub hw2)
    _ ≤ 2 * M * ‖v - w‖_{L[2]} := by gcongr

/-- `L¹` norm bound for the convective flux `w_j w` in terms of `‖w‖_{L²}²`. -/
private theorem integral_norm_flux_le_sq {w : Slice} (j : Axis) (hw2 : MemLp w 2 dx) :
    (∫𝕋 x, ‖Regularity.flux w j x‖) ≤ ‖w‖_{L[2]} ^ 2 := by
  rw [← eLpNorm_one_toReal_eq_integral (integrable_flux_of_memLp_two j hw2)]
  simpa using Regularity.flux_norm zero_lt_one (by simpa using hw2) j

/-- Pairing bound against a finite Fourier multiplier `T_m v` via `L¹`–`L^∞` Hölder. -/
private theorem abs_integral_inner_vectorMultiplier_le {m : (Axis → ℤ) → ℂ}
    (hm : Fourier.FiniteSymbol m) {F v : Slice} (hF : Integrable F dx) (hv2 : MemLp v 2 dx) :
    |∫𝕋 x, ⟪F x, Fourier.vectorMultiplier m v x⟫| ≤
      (∫𝕋 x, ‖F x‖) * ((∑' k, ‖m k‖) * ‖v‖_{L[2]}) := by
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_mul_const]
  exact integral_mono (Regularity.integrable_pair hF (hm.smooth_vector v)).abs
    (hF.norm.mul_const _) fun x =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_vectorMultiplier_le_L2 hm hv2 x) (norm_nonneg _))

/-- Local Lipschitz bound in `L²` for the finite-multiplier convective pairing `⟨flux(v, j), T_m v⟩`. -/
private theorem flux_multiplier_pair_sub_le {m : (Axis → ℤ) → ℂ} (hm : Fourier.FiniteSymbol m)
    {v w : Slice} {M : ℝ} (hM : 0 ≤ M) (j : Axis)
    (hv2 : MemLp v 2 dx) (hw2 : MemLp w 2 dx)
    (hvM : ‖v‖_{L[2]} ≤ M) (hwM : ‖w‖_{L[2]} ≤ M) :
    |(∫𝕋 x, ⟪Regularity.flux v j x, Fourier.vectorMultiplier m v x⟫) -
        (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m w x⟫)| ≤
      3 * M ^ 2 * (∑' k, ‖m k‖) * ‖v - w‖_{L[2]} := by
  let K : ℝ := ∑' k, ‖m k‖
  have hK0 : 0 ≤ K := tsum_nonneg fun _ => norm_nonneg _
  have hfv := integrable_flux_of_memLp_two j hv2
  have hfw := integrable_flux_of_memLp_two j hw2
  have hsplit : (∫𝕋 x, ⟪Regularity.flux v j x, Fourier.vectorMultiplier m v x⟫) -
      (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m w x⟫) =
      (∫𝕋 x, ⟪Regularity.flux v j x - Regularity.flux w j x, Fourier.vectorMultiplier m v x⟫) +
      (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m (v - w) x⟫) := by
    rw [← integral_sub (Regularity.integrable_pair hfv (hm.smooth_vector v))
          (Regularity.integrable_pair hfw (hm.smooth_vector w)),
      ← integral_add (show Integrable (fun x => ⟪Regularity.flux v j x - Regularity.flux w j x,
            Fourier.vectorMultiplier m v x⟫) dx from Regularity.integrable_pair (hfv.sub hfw) (hm.smooth_vector v))
          (Regularity.integrable_pair hfw (hm.smooth_vector (v - w)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hm.vector_sub_integrable (hv2.integrable (by norm_num)) (hw2.integrable (by norm_num)),
      inner_sub_left, Pi.sub_apply, inner_sub_right]; ring
  have ht1 : |∫𝕋 x, ⟪Regularity.flux v j x - Regularity.flux w j x,
      Fourier.vectorMultiplier m v x⟫| ≤ 2 * M ^ 2 * K * ‖v - w‖_{L[2]} :=
    calc
      _ ≤ (∫𝕋 x, ‖Regularity.flux v j x - Regularity.flux w j x‖) * (K * ‖v‖_{L[2]}) :=
          abs_integral_inner_vectorMultiplier_le hm (hfv.sub hfw) hv2
      _ ≤ (2 * M * ‖v - w‖_{L[2]}) * (K * M) := by
          gcongr; exact integral_norm_flux_sub_le j hv2 hw2 hvM hwM
      _ = 2 * M ^ 2 * K * ‖v - w‖_{L[2]} := by ring
  have ht2 : |∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m (v - w) x⟫| ≤
      M ^ 2 * K * ‖v - w‖_{L[2]} :=
    calc
      _ ≤ (∫𝕋 x, ‖Regularity.flux w j x‖) * (K * ‖v - w‖_{L[2]}) :=
          abs_integral_inner_vectorMultiplier_le hm hfw (hv2.sub hw2)
      _ ≤ ‖w‖_{L[2]} ^ 2 * (K * ‖v - w‖_{L[2]}) := by gcongr; exact integral_norm_flux_le_sq j hw2
      _ ≤ M ^ 2 * (K * ‖v - w‖_{L[2]}) := by gcongr
      _ = M ^ 2 * K * ‖v - w‖_{L[2]} := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

theorem continuousOn_flux_invLapCube_sum {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) (n : ℕ) :
    ContinuousOn (fun r => ∑ j : Axis, ∫𝕋 x,
      ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫)
      (Icc 0 T) := by
  have h2 := strongOn_two_Icc hw
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_bound_L2_Icc hw
  refine continuousOn_finsetSum Finset.univ fun j _ r hr => Metric.tendsto_nhds.mpr fun ε hε => ?_
  let m := Fourier.derivSymbol j (invLapSymbol n)
  have hm : Fourier.FiniteSymbol m := (invLap_finite n).deriv j
  have hK0 : 0 ≤ ∑' k, ‖m k‖ := tsum_nonneg fun _ => norm_nonneg _
  let C_lip : ℝ := 3 * M₂ ^ 2 * (∑' k, ‖m k‖) + 1
  have hC_pos : 0 < C_lip := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (strongOn_tendsto_toReal h2 hr).eventually (gt_mem_nhds (div_pos hε hC_pos))] with τ hτ hdist
  have h_eq (w : Slice) : Fourier.partialSlice j (invLapCube n w) = Fourier.vectorMultiplier m w :=
    (invLap_finite n).partialSlice_vector w j
  rw [Real.dist_eq]
  simp_rw [h_eq]
  calc
    |(∫𝕋 x, ⟪Regularity.flux (u τ) j x, Fourier.vectorMultiplier m (u τ) x⟫) -
        (∫𝕋 x, ⟪Regularity.flux (u r) j x, Fourier.vectorMultiplier m (u r) x⟫)|
      ≤ 3 * M₂ ^ 2 * (∑' k, ‖m k‖) * ‖u τ - u r‖_{L[2]} :=
        flux_multiplier_pair_sub_le hm hM₂0 j (h2.1 τ hτ) (h2.1 r hr) (hM₂ τ hτ) (hM₂ r hr)
    _ ≤ C_lip * ‖u τ - u r‖_{L[2]} := by gcongr; dsimp only [C_lip]; linarith
    _ < ε := (lt_div_iff₀' hC_pos).mp hdist

/-- Uniform `L²` tail bound for frequency-cube projections over `[0, T]`. -/
private theorem eventually_project_sub_lt {T : ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx (Icc 0 T) u 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc 0 T, ‖Regularity.project n (u r) - u r‖_{L[2]} < ε := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_project_L2 isCompact_Icc h2)) ε hε] with n hn r hr
  simpa only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg eLpNorm_toReal_nonneg] using hn r hr

theorem tendstoUniformlyOn_flux_invLapGrad {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    TendstoUniformlyOn
      (fun n r => ∑ j : Axis, ∫𝕋 x,
        ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫)
      (fun r => ∑ j : Axis, ∫𝕋 x,
        ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫)
      atTop (Icc 0 T) := by
  have h2 := strongOn_two_Icc hw
  have h12 := strongOn_twelve_fifths_Icc hw
  obtain ⟨M₁₂, hM₁₂0, hM₁₂⟩ := exists_bound_L12_5_Icc hw
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let C_b : ℝ := 21 * M₁₂ ^ 2 + 1
  have hC_pos : 0 < C_b := by positivity
  filter_upwards [eventually_project_sub_lt h2 (div_pos hε hC_pos)] with n hn r hr
  rw [Real.dist_eq, abs_sub_comm, ← Finset.sum_sub_distrib]
  calc
    |∑ j : Axis, ((∫𝕋 x, ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫) -
        (∫𝕋 x, ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫))|
      ≤ ∑ j : Axis, |(∫𝕋 x, ⟪Regularity.flux (u r) j x,
          Fourier.partialSlice j (invLapCube n (u r)) x⟫) -
          (∫𝕋 x, ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Axis, 7 * M₁₂ ^ 2 * ‖Regularity.project n (u r) - u r‖_{L[2]} :=
        Finset.sum_le_sum fun j _ =>
          (flux_invLapCube_sub_le n j (h2.1 r hr) (h12.1 r hr)).trans (by gcongr; exact hM₁₂ r hr)
    _ = 21 * M₁₂ ^ 2 * ‖Regularity.project n (u r) - u r‖_{L[2]} := by
        simp only [Fin.sum_univ_three]; ring
    _ ≤ C_b * ‖Regularity.project n (u r) - u r‖_{L[2]} := by gcongr; dsimp only [C_b]; linarith
    _ < ε := (lt_div_iff₀' hC_pos).mp (hn r hr)

theorem continuousOn_flux_invLapGrad {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ContinuousOn (fun r => ∑ j : Axis, ∫𝕋 x,
      ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫) (Icc 0 T) :=
  continuousOn_of_tendstoUniformlyOn_seq (continuousOn_flux_invLapCube_sum hw)
    (tendstoUniformlyOn_flux_invLapGrad hw)

/-- Uniform convergence of the truncated kinetic energy `‖P_{≤ n} u(r)‖_{L²}² → ‖u(r)‖_{L²}²` on `[s, t]`. -/
private theorem tendstoUniformlyOn_project_norm_sq {T s t : ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx (Icc 0 T) u 2) (hsub : Icc s t ⊆ Icc 0 T) :
    TendstoUniformlyOn
      (fun n r => ‖Regularity.project n (u r)‖_{L[2]} ^ 2)
      (fun r => ‖u r‖_{L[2]} ^ 2) atTop (Icc s t) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_project_sub_lt h2 (Real.sqrt_pos.mpr hε)] with n hn r hr
  have hsq_eq := project_sub_self_sq n (h2.1 r (hsub hr))
  rw [show Regularity.squareMass n (u r) = ‖Regularity.project n (u r)‖_{L[2]} ^ 2 by
    rw [Regularity.project_L2, Real.sq_sqrt (Regularity.squareMass_nonneg n (u r))]] at hsq_eq
  rw [Real.dist_eq, ← hsq_eq, abs_of_nonneg (sq_nonneg _)]
  exact (pow_lt_pow_left₀ (hn r (hsub hr)) eLpNorm_toReal_nonneg two_ne_zero).trans_eq (Real.sq_sqrt hε.le)

/-! Exact `Ḣ⁻¹` negative-Sobolev energy balance on any closed subinterval `0 ≤ s ≤ t ≤ T`. -/
theorem negative_energy_balance {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * negativeNormSq (u t) + (∫ r in s..t, ‖u r‖_{L[2]} ^ 2) =
    (1 / 2 : ℝ) * negativeNormSq (u s) +
      ∫ r in s..t, ∑ j : Axis, ∫𝕋 x,
        ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫ := by
  have h2 := strongOn_two_Icc hw
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs0 htT
  have hEt := (tendsto_negativeCubeSq (h2.1 t ⟨hs0.trans hst, htT⟩)).const_mul (1 / 2 : ℝ)
  have hEs := (tendsto_negativeCubeSq (h2.1 s ⟨hs0, hst.trans htT⟩)).const_mul (1 / 2 : ℝ)
  have hD₁ := tendsto_intervalIntegral_of_tendstoUniformlyOn hst
    (fun n => (continuousOn_project_norm_sq h2 n).mono hsub)
    (tendstoUniformlyOn_project_norm_sq h2 hsub)
  have hD₂ := tendsto_intervalIntegral_of_tendstoUniformlyOn hst
    (fun n => (continuousOn_flux_invLapCube_sum hw n).mono hsub)
    ((tendstoUniformlyOn_flux_invLapGrad hw).mono hsub)
  exact tendsto_nhds_unique (hEt.add hD₁) ((hEs.add hD₂).congr'
    (.of_forall fun n => (truncated_negative_energy_identity hT hu hw h0 n hs0 hst htT).symm))

/-!
## Endpoint Uniqueness

Published Proposition 1.3 (`CriticalNS.proposition13`) and critical-endpoint `L³`, `W^{1,3/2}`
zero-data uniqueness corollaries. Combining the negative-order energy identity (4.28) with the
weak-`L³ × H¹` product estimate (4.29) absorbs the dissipation on a right neighborhood of any
resting time; a continuity argument over the supremum of resting times extends vanishing to
`[0, T]` and yields forward uniqueness from any resting time.
-/

/-- Absorption constant for the trilinear convective term in the negative-order energy balance. -/
def absorbConst : ℝ :=
  Distribution.productConst * Real.sqrt (1 + ((2 * π) ^ 2)⁻¹)

theorem absorbConst_pos : 0 < absorbConst :=
  mul_pos Distribution.productConst_pos (Real.sqrt_pos.mpr (by positivity))

/-- Trilinear convective pairing controlled by the weak-`L³` quasinorm times the squared `L²` norm of `v`. -/
theorem nonlinear_negative_le {v : Slice} {C : ℝ}
    (hv : MemLp v 2 dx) (hc : WeakThreeBound v C) :
    |∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux v j x, invLapGrad j v x⟫| ≤
      absorbConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} ^ 2 := by
  have hC : 0 ≤ C := Distribution.cube_nonneg (Distribution.torus_cubic.mpr hc)
  have hH1 : Real.sqrt ((∑ j : Axis, ‖invLapGrad j v‖_{L[2]} ^ 2) +
      ∑ l : Axis, ∑ j : Axis, ‖invLapHess l j v‖_{L[2]} ^ 2) ≤
      Real.sqrt (1 + ((2 * π) ^ 2)⁻¹) * ‖v‖_{L[2]} := by
    simpa only [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + ((2 * π) ^ 2)⁻¹),
      Real.sqrt_sq eLpNorm_toReal_nonneg] using Real.sqrt_le_sqrt (invLapGrad_H1_le hv)
  have := Distribution.productConst_pos
  calc
    |∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux v j x, invLapGrad j v x⟫|
      ≤ Distribution.productConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} *
          Real.sqrt ((∑ j : Axis, ‖invLapGrad j v‖_{L[2]} ^ 2) +
            ∑ l : Axis, ∑ j : Axis, ‖invLapHess l j v‖_{L[2]} ^ 2) :=
        (Distribution.flux_pairing_le hv hc (fun j => memLp_invLapGrad j hv)
          (fun l j => memLp_invLapHess l j hv) (fun l j => weakPartial_invLapGrad l j hv)).2
    _ ≤ Distribution.productConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} *
          (Real.sqrt (1 + ((2 * π) ^ 2)⁻¹) * ‖v‖_{L[2]}) := by gcongr
    _ = absorbConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} ^ 2 := by unfold absorbConst; ring

theorem weakThreeBound_of_sub_atRest {v w : Slice} {C : ℝ} (hC : 0 ≤ C)
    (hw : AtRest w) (hb : WeakThreeBound (v - w) C) :
    WeakThreeBound v C := by
  have hae : v - w =ᵐ[dx] v := hw.mono fun _ hx => by simp [hx]
  have hcube := (Distribution.weakSize_cube_le hC).mpr (Distribution.torus_cubic.mpr hb)
  rw [Distribution.weakSize_congr hae] at hcube
  exact Distribution.torus_cubic.mp ((Distribution.weakSize_cube_le hC).mp hcube)

private theorem eq_zero_on_closure {f : ℝ → ℝ} {A : Set ℝ}
    (hf : ContinuousOn f (closure A)) (h0 : ∀ x ∈ A, f x = 0) :
    ∀ x ∈ closure A, f x = 0 := fun x hx => by
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique ((hf x hx).mono subset_closure)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (h0 y hy).symm))

theorem eq_zero_on_Icc_of_nonpos_integral {s t : ℝ} {g : ℝ → ℝ}
    (hst : s < t) (hg_cont : ContinuousOn g (Icc s t))
    (hg_nonneg : ∀ r ∈ Icc s t, 0 ≤ g r)
    (hint : (∫ r in s..t, g r) ≤ 0) :
    ∀ r ∈ Icc s t, g r = 0 := by
  have hint0 : (∫ r in Ioc s t, g r) = 0 :=
    le_antisymm (by rwa [← intervalIntegral.integral_of_le hst.le])
      (setIntegral_nonneg measurableSet_Ioc fun r hr => hg_nonneg r ⟨hr.1.le, hr.2⟩)
  have hae : g =ᵐ[volume.restrict (Ioc s t)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact hg_nonneg r ⟨hr.1.le, hr.2⟩)
      (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hint0
  have hopen : IsOpen (Ioo s t ∩ g ⁻¹' {0}ᶜ) :=
    (hg_cont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hzero_meas : volume (Ioo s t ∩ g ⁻¹' {0}ᶜ) = 0 := by
    rw [Set.inter_comm, ← Measure.restrict_apply' measurableSet_Ioo]
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae
  have hIoo : ∀ r ∈ Ioo s t, g r = 0 := fun r hr => by_contra fun hne => by
    have : (Ioo s t ∩ g ⁻¹' {0}ᶜ) = ∅ := (hopen.measure_eq_zero_iff (μ := volume)).mp hzero_meas
    exact Set.eq_empty_iff_forall_notMem.mp this r ⟨hr, hne⟩
  simpa only [closure_Ioo hst.ne] using
    eq_zero_on_closure (A := Ioo s t) (by rwa [closure_Ioo hst.ne]) hIoo

theorem atRest_of_eLpNorm_two_toReal_zero {v : Slice} (hv : MemLp v 2 dx)
    (hz : ‖v‖_{L[2]} = 0) : AtRest v :=
  (energy_eq_zero_iff (u := fun _ => v) (t := 0) hv).mp
    (by rw [energy, ← eLpNorm_two_toReal_sq_eq_integral hv, hz, zero_pow two_ne_zero])

/-- Right-continuity in `L^{3,∞}` produces a small-quasinorm right neighborhood of any resting time. -/
private theorem exists_right_weakThreeBound {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) {s : ℝ} (hs : s ∈ Icc 0 T) (hs_lt : s < T)
    (hs_rest : AtRest (u s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Icc 0 T, s < t ∧ ∀ r ∈ Icc s t, WeakThreeBound (u r) ε := by
  obtain ⟨U, hU_open, hsU, hU_bound⟩ := mem_nhdsWithin.mp (hw.tendsto s hs ε hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open s hsU
  let t : ℝ := min T (s + δ / 2)
  have hst : s < t := lt_min hs_lt (by linarith)
  have htT : t ≤ T := min_le_left _ _
  refine ⟨t, ⟨hs.1.trans hst.le, htT⟩, hst, fun r hr => weakThreeBound_of_sub_atRest hε.le hs_rest
    (hU_bound ⟨hball ?_, Icc_subset_Icc hs.1 htT hr⟩)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hr.1], by linarith [hr.2.trans (min_le_right T _)]⟩

private theorem continuousOn_L2_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ContinuousOn (fun r => ‖u r‖_{L[2]}) (Icc 0 T) := by
  simpa only [ENNReal.ofReal_ofNat] using
    continuousOn_eLpNorm_Icc hw (q := 2) (by norm_num) (by norm_num)

/-- Right-extension of the resting property from any `s ∈ [0, T)` to a nondegenerate interval `[s, t]`. -/
theorem right_extension_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {s : ℝ} (hs : s ∈ Icc 0 T) (hs_lt : s < T)
    (hs_rest : AtRest (u s)) :
    ∃ t ∈ Icc 0 T, s < t ∧ ∀ r ∈ Icc s t, AtRest (u r) := by
  have h2 := strongOn_two_Icc hw
  have hpos_a := absorbConst_pos
  have hbase : 0 < 1 / (2 * absorbConst) := by positivity
  let ε : ℝ := (1 / (2 * absorbConst)) ^ (3 : ℝ)
  have heps_mul : absorbConst * ε ^ (1 / 3 : ℝ) = 1 / 2 := by
    dsimp only [ε]
    rw [← Real.rpow_mul hbase.le, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp [hpos_a.ne']
  obtain ⟨t, ht_mem, hst, hweak_on⟩ :=
    exists_right_weakThreeBound hw hs hs_lt hs_rest (Real.rpow_pos_of_pos hbase 3)
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht_mem.2
  have hbal := negative_energy_balance hT hu hw h0 hs.1 hst.le ht_mem.2
  rw [negativeNormSq_of_atRest hs_rest, mul_zero, zero_add] at hbal
  have hg_cont : ContinuousOn (fun r => ‖u r‖_{L[2]} ^ 2) (Icc s t) :=
    ((continuousOn_L2_Icc hw).mono hsub).pow 2
  have hrhs_le : (∫ r in s..t, ∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫) ≤
      (1 / 2 : ℝ) * ∫ r in s..t, ‖u r‖_{L[2]} ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hst.le
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hst.le]; exact (continuousOn_flux_invLapGrad hw).mono hsub))
      ((ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst.le])).const_mul (1 / 2)) fun r hr => ?_
    have hle := nonlinear_negative_le (h2.1 r (hsub hr)) (hweak_on r hr)
    rw [heps_mul] at hle
    exact (le_abs_self _).trans hle
  have hzero := eq_zero_on_Icc_of_nonpos_integral hst hg_cont (fun _ _ => sq_nonneg _)
    (by linarith [hbal, hrhs_le, negativeNormSq_nonneg (u t)])
  exact ⟨t, ht_mem, hst, fun r hr =>
    atRest_of_eLpNorm_two_toReal_zero (h2.1 r (hsub hr)) (sq_eq_zero_iff.mp (hzero r hr))⟩

/-- Left-continuity of the resting property via `L²` norm continuity on `[0, T]`. -/
private theorem atRest_of_left_atRest {T s : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) (hs : s ∈ Icc 0 T) (hpos : 0 < s)
    (hleft : ∀ r, 0 ≤ r → r < s → AtRest (u r)) : AtRest (u s) := by
  have hzero : ∀ r ∈ Ico 0 s, ‖u r‖_{L[2]} = 0 := fun r hr => by
    rw [eLpNorm_congr_ae (hleft r hr.1 hr.2), eLpNorm_toReal_zero]
  have hs0 : ‖u s‖_{L[2]} = 0 :=
    eq_zero_on_closure (A := Ico 0 s)
      (by rw [closure_Ico hpos.ne]; exact (continuousOn_L2_Icc hw).mono (Icc_subset_Icc_right hs.2))
      hzero s (by rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩)
  exact atRest_of_eLpNorm_two_toReal_zero ((strongOn_two_Icc hw).1 s hs) hs0

/-- **Critical Weak-`L³` Endpoint Uniqueness from Rest**:
every weak Navier–Stokes solution on `(0, T) × 𝕋³` strongly continuous on `[0, T]` into
`L^{3,∞}(𝕋³)` with `u(0) = 0` almost everywhere vanishes almost everywhere on `[0, T]`,
without assuming zero spatial mean or an energy inequality. -/
theorem uniqueness_of_continuous_weakL3 {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) : ∀ t ∈ Icc 0 T, AtRest (u t) := by
  let S : Set ℝ := {s ∈ Icc 0 T | ∀ r ∈ Icc 0 s, AtRest (u r)}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT.le⟩, fun r hr => by rw [le_antisymm hr.2 hr.1]; exact h0⟩
  have hbdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
  let sStar : ℝ := sSup S
  have hs0 : 0 ≤ sStar := le_csSup hbdd h0S
  have hsT : sStar ≤ T := csSup_le ⟨0, h0S⟩ fun s hs => hs.1.2
  have hlt_rest : ∀ r, 0 ≤ r → r < sStar → AtRest (u r) := fun r hr0 hr_lt => by
    obtain ⟨s, hsS, hrs⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hr_lt
    exact hsS.2 r ⟨hr0, hrs.le⟩
  have hsStar_rest : AtRest (u sStar) :=
    hs0.eq_or_lt.elim (fun heq => by rwa [← heq]) (fun hpos => atRest_of_left_atRest hw ⟨hs0, hsT⟩ hpos hlt_rest)
  have hsStar_S : sStar ∈ S := ⟨⟨hs0, hsT⟩, fun r hr =>
    hr.2.eq_or_lt.elim (fun h => h ▸ hsStar_rest) (hlt_rest r hr.1)⟩
  have hs_eq_T : sStar = T := by_contra fun hne => by
    obtain ⟨t₁, ht₁_mem, hst₁, ht₁_rest⟩ :=
      right_extension_atRest hT hu hw h0 ⟨hs0, hsT⟩ (lt_of_le_of_ne hsT hne) hsStar_rest
    have ht₁_S : t₁ ∈ S := ⟨ht₁_mem, fun r hr =>
      (le_or_gt r sStar).elim (fun hrs => hsStar_S.2 r ⟨hr.1, hrs⟩) (fun hrs => ht₁_rest r ⟨hrs.le, hr.2⟩)⟩
    linarith [le_csSup hbdd ht₁_S]
  rw [hs_eq_T] at hsStar_S
  exact hsStar_S.2

/-- Critical `L³` endpoint uniqueness from rest on `[0, T]`. -/
theorem unique_of_strongOn_three {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hs : Distribution.StrongOn dx (Icc 0 T) u 3)
    (h0 : AtRest (u 0)) : ∀ t ∈ Icc 0 T, AtRest (u t) :=
  uniqueness_of_continuous_weakL3 hT hu (Sobolev.strongOn_weakThree hs) h0

/-- Critical `W^{1,3/2}` endpoint uniqueness from rest on `[0, T]`. -/
theorem unique_of_strongOn_W1_three_halves {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hs : Distribution.StrongOn dx (Icc 0 T) u (3 / 2))
    (hg : ∀ j, ∃ g : Velocity, Distribution.StrongOn dx (Icc 0 T) g (3 / 2) ∧
      ∀ t ∈ Icc 0 T, WeakPartial j (u t) (g t))
    (h0 : AtRest (u 0)) : ∀ t ∈ Icc 0 T, AtRest (u t) :=
  uniqueness_of_continuous_weakL3 hT hu (Sobolev.endpoint hs hg) h0

/-- Global `C(ℝ; L³(𝕋³))` uniqueness from rest on `[0, T]`. -/
theorem unique_of_continuousLp_three {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hc : ContinuousLp 3 u)
    (h0 : AtRest (u 0)) : ∀ t ∈ Icc 0 T, AtRest (u t) :=
  uniqueness_of_continuous_weakL3 hT hu (Sobolev.continuous_weakThree hc (Icc 0 T)) h0

/-- Global `C(ℝ; W^{1,3/2}(𝕋³))` critical endpoint uniqueness from rest on `[0, T]`. -/
theorem unique_of_continuousW1p_three_halves {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hc : ContinuousW1p (3 / 2) u)
    (h0 : AtRest (u 0)) : ∀ t ∈ Icc 0 T, AtRest (u t) :=
  unique_of_continuousLp_three hT hu (Sobolev.continuous_three hc) h0

end CriticalNS
