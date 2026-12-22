module

public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Uniqueness.NegativeEvolution
public import CriticalNS.Uniqueness.WeakProduct
public import CriticalNS.Uniqueness.WeakRegularity
import Mathlib.Tactic.FieldSimp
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

section Shard_NegativeBalance

/-!
Exact `Ḣ⁻¹` negative-Sobolev energy identity on arbitrary subintervals `[s, t] ⊆ [0, T]`,
obtained by passing to the frequency-cube limit `n → ∞` from the truncated energy balance.
Uniform `L²` projection convergence over compact time images together with the `H¹ ↪ L⁶`
torus Sobolev embedding transfers time continuity and interval integrals of the trilinear
convective flux pairing.
-/

namespace CriticalNS

open MeasureTheory Filter Set
open scoped Real ENNReal Topology RealInnerProductSpace

theorem continuousOn_of_tendstoUniformlyOn_seq {K : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) K) (hu : TendstoUniformlyOn F f atTop K) :
    ContinuousOn f K :=
  hu.continuousOn (Frequently.of_forall hF)

theorem tendsto_intervalIntegral_of_tendstoUniformlyOn {s t : ℝ} (hst : s ≤ t)
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) (Icc s t))
    (hu : TendstoUniformlyOn F f atTop (Icc s t)) :
    Tendsto (fun n => ∫ r in s..t, F n r) atTop (𝓝 (∫ r in s..t, f r)) := by
  have hf : ContinuousOn f (Icc s t) := continuousOn_of_tendstoUniformlyOn_seq hF hu
  have huIcc : uIcc s t = Icc s t := uIcc_of_le hst
  have hF_int (n : ℕ) : IntervalIntegrable (F n) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact hF n
  have hf_int : IntervalIntegrable f volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hden : 0 < t - s + 1 := by linarith
  let δ : ℝ := ε / (t - s + 1)
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) δ hδ] with n hn
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hF_int n) hf_int]
  have hbound : ‖∫ r in s..t, (F n r - f r)‖ ≤ δ * |t - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [uIoc_of_le hst] at hr
    have hr_icc : r ∈ Icc s t := ⟨hr.1.le, hr.2⟩
    have hnr := hn r hr_icc
    rw [Real.dist_eq, abs_sub_comm] at hnr
    rw [Real.norm_eq_abs]
    exact hnr.le
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hbound
  have hlt : δ * (t - s) < ε := by
    have h1 : δ * (t - s) < δ * (t - s + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hδ
    have h2 : δ * (t - s + 1) = ε := div_mul_cancel₀ ε hden.ne'
    linarith
  exact hbound.trans_lt hlt

theorem holder_six_fifths_six : Real.HolderConjugate (6 / 5) 6 := by
  rw [Real.holderConjugate_iff]
  exact ⟨by norm_num, by norm_num⟩

theorem integrable_flux_invLapGrad (j : Axis) {v : Slice}
    (hv2 : MemLp v 2 dx) (hv12 : MemLp v (ENNReal.ofReal (12 / 5)) dx) :
    Integrable (fun x => ⟪Regularity.flux v j x, invLapGrad j v x⟫) dx := by
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal (6 / 5)) (ENNReal.ofReal 6) :=
    ENNReal.holderConjugate_iff.mpr holder_six_fifths_six.inv_add_inv_ennreal
  have hv2p : MemLp v (ENNReal.ofReal (2 * (6 / 5))) dx := by
    simpa only [show (2 : ℝ) * (6 / 5) = 12 / 5 by norm_num] using hv12
  have hflux := Regularity.flux_mem (by norm_num : (0 : ℝ) < 6 / 5) hv2p j
  have hgrad : MemLp (invLapGrad j v) (ENNReal.ofReal 6) dx := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_six_invLapGrad j hv2
  exact (hflux.norm.integrable_mul hgrad.norm).mono'
    (hflux.aestronglyMeasurable.inner hgrad.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

theorem flux_invLapCube_sub_le (n : ℕ) (j : Axis) {v : Slice}
    (hv2 : MemLp v 2 dx) (hv12 : MemLp v (ENNReal.ofReal (12 / 5)) dx) :
    |(∫ x, ⟪Regularity.flux v j x, Fourier.partialSlice j (invLapCube n v) x⟫ ∂dx) -
        (∫ x, ⟪Regularity.flux v j x, invLapGrad j v x⟫ ∂dx)| ≤
      7 * (eLpNorm v (ENNReal.ofReal (12 / 5)) dx).toReal ^ 2 *
        (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
  have hv2p : MemLp v (ENNReal.ofReal (2 * (6 / 5))) dx := by
    simpa only [show (2 : ℝ) * (6 / 5) = 12 / 5 by norm_num] using hv12
  have hflux := Regularity.flux_mem (by norm_num : (0 : ℝ) < 6 / 5) hv2p j
  have hflux_le := Regularity.flux_norm (by norm_num : (0 : ℝ) < 6 / 5) hv2p j
  simp only [show (2 : ℝ) * (6 / 5) = 12 / 5 by norm_num] at hflux_le
  have hgn_smooth := Fourier.smooth_partialSlice (smooth_invLapCube n v) j
  have hgn : MemLp (Fourier.partialSlice j (invLapCube n v)) (ENNReal.ofReal 6) dx :=
    hgn_smooth.memLp _
  have hg : MemLp (invLapGrad j v) (ENNReal.ofReal 6) dx := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_six_invLapGrad j hv2
  have hint_n : Integrable (fun x =>
      ⟪Regularity.flux v j x, Fourier.partialSlice j (invLapCube n v) x⟫) dx := by
    have hf1 : Integrable (Regularity.flux v j) dx :=
      hflux.integrable (by simpa using ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 6 / 5))
    exact Regularity.integrable_pair hf1 hgn_smooth
  have hint_g := integrable_flux_invLapGrad j hv2 hv12
  have hsub_eq : (∫ x, ⟪Regularity.flux v j x, Fourier.partialSlice j (invLapCube n v) x⟫ ∂dx) -
      (∫ x, ⟪Regularity.flux v j x, invLapGrad j v x⟫ ∂dx) =
      ∫ x, ⟪Regularity.flux v j x,
        (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v) x⟫ ∂dx := by
    rw [← integral_sub hint_n hint_g]
    exact integral_congr_ae (ae_of_all _ fun x => (inner_sub_right _ _ _).symm)
  rw [hsub_eq]
  have hinner := Regularity.integral_inner_le holder_six_fifths_six hflux (hgn.sub hg)
  have h6 := invLapGrad_L6_sub_le n j hv2
  have h6' : (eLpNorm (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v)
      (ENNReal.ofReal 6) dx).toReal ≤
      7 * (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by
    simpa only [ENNReal.ofReal_ofNat] using h6
  calc
    |∫ x, ⟪Regularity.flux v j x,
        (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v) x⟫ ∂dx|
      ≤ (eLpNorm (Regularity.flux v j) (ENNReal.ofReal (6 / 5)) dx).toReal *
          (eLpNorm (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v)
            (ENNReal.ofReal 6) dx).toReal := hinner
    _ ≤ (eLpNorm v (ENNReal.ofReal (12 / 5)) dx).toReal ^ 2 *
          (7 * (eLpNorm (Regularity.project n v - v) 2 dx).toReal) :=
        mul_le_mul hflux_le h6' ENNReal.toReal_nonneg (sq_nonneg _)
    _ = 7 * (eLpNorm v (ENNReal.ofReal (12 / 5)) dx).toReal ^ 2 *
          (eLpNorm (Regularity.project n v - v) 2 dx).toReal := by ring

theorem continuousOn_project_norm_sq {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) (n : ℕ) :
    ContinuousOn (fun r => (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2) J := by
  refine ContinuousOn.pow ?_ 2
  intro r hr
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun τ => (eLpNorm (u τ - u r) 2 dx).toReal) (𝓝[J] r) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2.2 r hr)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with τ hτ hdist
  have hpτ : MemLp (Regularity.project n (u τ)) 2 dx :=
    (Regularity.smooth_project n (u τ)).memLp 2
  have hpr : MemLp (Regularity.project n (u r)) 2 dx :=
    (Regularity.smooth_project n (u r)).memLp 2
  let fτ := hpτ.toLp (Regularity.project n (u τ))
  let fr := hpr.toLp (Regularity.project n (u r))
  have htri : |‖fτ‖ - ‖fr‖| ≤ ‖fτ - fr‖ := abs_norm_sub_norm_le fτ fr
  rw [Lp.norm_toLp, Lp.norm_toLp, ← MemLp.toLp_sub, Lp.norm_toLp] at htri
  rw [Real.dist_eq]
  exact (htri.trans (project_sub_le n (h2.1 τ hτ) (h2.1 r hr))).trans_lt hdist

theorem continuousOn_flux_invLapCube_sum {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) (n : ℕ) :
    ContinuousOn (fun r => ∑ j : Axis, ∫ x,
      ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫ ∂dx)
      (Icc 0 T) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h1 := strongOn_one_Icc hw
  have h2 := strongOn_two_Icc hw
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_bound_L2_Icc hw
  refine continuousOn_finsetSum Finset.univ fun j _ => ?_
  let m := Fourier.derivSymbol j (invLapSymbol n)
  have hm : Fourier.FiniteSymbol m := (invLap_finite n).deriv j
  let K : ℝ := ∑' k, ‖m k‖
  have hK0 : 0 ≤ K := tsum_nonneg fun _ => norm_nonneg _
  have hpt (v : Slice) (hv : Integrable v dx) (x : Torus) :
      ‖Fourier.vectorMultiplier m v x‖ ≤ K * ∫ y, ‖v y‖ ∂dx := by
    rw [hm.vector_eq_integral hv x]
    have hker : Continuous (fun y => Fourier.kernel m (x - y)) :=
      hm.smooth_kernel.continuous.comp (continuous_const.sub continuous_id)
    have hint1 : Integrable (fun y => Fourier.kernel m (x - y) • v y) dx :=
      hv.smul_of_top_right (hker.memLp_of_hasCompactSupport (.of_compactSpace _))
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono hint1.norm (hv.norm.const_mul K) fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm.abs_kernel_le (x - y)) (norm_nonneg _)
  intro r hr
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let C_lip : ℝ := (3 * M₂ ^ 2 + 1) * (K + 1)
  have hC_pos : 0 < C_lip := by positivity
  have hlim2 : Tendsto (fun τ => (eLpNorm (u τ - u r) 2 dx).toReal) (𝓝[Icc 0 T] r) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2.2 r hr)
  filter_upwards [self_mem_nhdsWithin,
    hlim2.eventually (gt_mem_nhds (div_pos hε hC_pos))] with τ hτ hdist
  have huτ1 := (h1.1 τ hτ).integrable le_rfl
  have hur1 := (h1.1 r hr).integrable le_rfl
  have huτ2 := h2.1 τ hτ
  have hur2 := h2.1 r hr
  have h_eq (w : Slice) : Fourier.partialSlice j (invLapCube n w) =
      Fourier.vectorMultiplier m w :=
    (invLap_finite n).partialSlice_vector w j
  simp_rw [h_eq]
  have hflux_τ : Integrable (Regularity.flux (u τ) j) dx := by
    have h21 : MemLp (u τ) (ENNReal.ofReal (2 * 1)) dx := by
      simpa only [mul_one, ENNReal.ofReal_ofNat] using huτ2
    exact (Regularity.flux_mem zero_lt_one h21 j).integrable (by simp)
  have hflux_r : Integrable (Regularity.flux (u r) j) dx := by
    have h21 : MemLp (u r) (ENNReal.ofReal (2 * 1)) dx := by
      simpa only [mul_one, ENNReal.ofReal_ofNat] using hur2
    exact (Regularity.flux_mem zero_lt_one h21 j).integrable (by simp)
  have hi1 := Regularity.integrable_pair hflux_τ (hm.smooth_vector (u τ))
  have hi2 := Regularity.integrable_pair hflux_r (hm.smooth_vector (u r))
  have hi_mid := Regularity.integrable_pair hflux_r (hm.smooth_vector (u τ))
  rw [Real.dist_eq]
  have hsplit : (∫ x, ⟪Regularity.flux (u τ) j x, Fourier.vectorMultiplier m (u τ) x⟫ ∂dx) -
      (∫ x, ⟪Regularity.flux (u r) j x, Fourier.vectorMultiplier m (u r) x⟫ ∂dx) =
      (∫ x, ⟪Regularity.flux (u τ) j x - Regularity.flux (u r) j x,
        Fourier.vectorMultiplier m (u τ) x⟫ ∂dx) +
      (∫ x, ⟪Regularity.flux (u r) j x,
        Fourier.vectorMultiplier m (u τ - u r) x⟫ ∂dx) := by
    have hsub1 : (∫ x, ⟪Regularity.flux (u τ) j x - Regularity.flux (u r) j x,
        Fourier.vectorMultiplier m (u τ) x⟫ ∂dx) =
        (∫ x, ⟪Regularity.flux (u τ) j x, Fourier.vectorMultiplier m (u τ) x⟫ ∂dx) -
        (∫ x, ⟪Regularity.flux (u r) j x, Fourier.vectorMultiplier m (u τ) x⟫ ∂dx) := by
      rw [← integral_sub hi1 hi_mid]
      exact integral_congr_ae (ae_of_all _ fun x => inner_sub_left _ _ _)
    have hsub2 : (∫ x, ⟪Regularity.flux (u r) j x,
        Fourier.vectorMultiplier m (u τ - u r) x⟫ ∂dx) =
        (∫ x, ⟪Regularity.flux (u r) j x, Fourier.vectorMultiplier m (u τ) x⟫ ∂dx) -
        (∫ x, ⟪Regularity.flux (u r) j x, Fourier.vectorMultiplier m (u r) x⟫ ∂dx) := by
      rw [hm.vector_sub_integrable huτ1 hur1, ← integral_sub hi_mid hi2]
      exact integral_congr_ae (ae_of_all _ fun x => inner_sub_right _ _ _)
    rw [hsub1, hsub2]
    ring
  rw [hsplit]
  have hL1_le_L2 (w : Slice) (hw2 : MemLp w 2 dx) :
      (∫ y, ‖w y‖ ∂dx) ≤ (eLpNorm w 2 dx).toReal := by
    have hw1 : MemLp w 1 dx := hw2.mono_exponent (by norm_num)
    have hle := ENNReal.toReal_mono hw2.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := dx) (f := w) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have heq : (eLpNorm w 1 dx).toReal = ∫ y, ‖w y‖ ∂dx := by
      rw [eLpNorm_one_eq_lintegral_eNorm hw1.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hw1.integrable le_rfl),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    linarith
  have hGτ_sup (x : Torus) : ‖Fourier.vectorMultiplier m (u τ) x‖ ≤ K * M₂ :=
    (hpt (u τ) huτ1 x).trans (mul_le_mul_of_nonneg_left
      ((hL1_le_L2 (u τ) huτ2).trans (hM₂ τ hτ)) hK0)
  have hGdiff_sup (x : Torus) :
      ‖Fourier.vectorMultiplier m (u τ - u r) x‖ ≤ K * (eLpNorm (u τ - u r) 2 dx).toReal :=
    (hpt (u τ - u r) (huτ1.sub hur1) x).trans
      (mul_le_mul_of_nonneg_left (hL1_le_L2 _ (huτ2.sub hur2)) hK0)
  have hflux_diff_pt (x : Torus) :
      ‖Regularity.flux (u τ) j x - Regularity.flux (u r) j x‖ ≤
        (‖u τ x‖ + ‖u r x‖) * ‖(u τ - u r) x‖ := by
    change ‖u τ x j • u τ x - u r x j • u r x‖ ≤ _
    have hdecomp : u τ x j • u τ x - u r x j • u r x =
        (u τ x j - u r x j) • u τ x + u r x j • (u τ x - u r x) := by
      ext i
      dsimp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hj1 : |u τ x j - u r x j| ≤ ‖(u τ - u r) x‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, PiLp.sub_apply] using
        PiLp.norm_apply_le ((u τ - u r) x) j
    have hj2 : |u r x j| ≤ ‖u r x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u r x) j
    change |(u τ x).ofLp j - (u r x).ofLp j| * ‖u τ x‖ +
      |(u r x).ofLp j| * ‖u τ x - u r x‖ ≤ (‖u τ x‖ + ‖u r x‖) * ‖(u τ - u r) x‖
    have hsub_x : ‖u τ x - u r x‖ = ‖(u τ - u r) x‖ := rfl
    rw [hsub_x]
    nlinarith [norm_nonneg (u τ x), norm_nonneg (u r x), norm_nonneg ((u τ - u r) x)]
  have hflux_diff_int :
      (∫ x, ‖Regularity.flux (u τ) j x - Regularity.flux (u r) j x‖ ∂dx) ≤
        2 * M₂ * (eLpNorm (u τ - u r) 2 dx).toReal := by
    have hsum_mem : MemLp (fun x => ‖u τ x‖ + ‖u r x‖) 2 dx := huτ2.norm.add hur2.norm
    have hsub_mem : MemLp (u τ - u r) 2 dx := huτ2.sub hur2
    have hmono : (∫ x, ‖Regularity.flux (u τ) j x - Regularity.flux (u r) j x‖ ∂dx) ≤
        ∫ x, ‖‖u τ x‖ + ‖u r x‖‖ * ‖(u τ - u r) x‖ ∂dx :=
      integral_mono (hflux_τ.sub hflux_r).norm (hsum_mem.norm.integrable_mul hsub_mem.norm)
        fun x => by
          rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact hflux_diff_pt x
    have hcs := integral_norm_mul_le_eLpNorm_two hsum_mem hsub_mem
    have hsum_le : (eLpNorm (fun x => ‖u τ x‖ + ‖u r x‖) 2 dx).toReal ≤ 2 * M₂ := by
      have hadd := eLpNorm_toReal_add_le huτ2.norm hur2.norm (by norm_num)
      rw [eLpNorm_norm _ huτ2.aestronglyMeasurable, eLpNorm_norm _ hur2.aestronglyMeasurable] at hadd
      change (eLpNorm (fun x => ‖u τ x‖ + ‖u r x‖) 2 dx).toReal ≤ _ at hadd
      linarith [hM₂ τ hτ, hM₂ r hr]
    exact hmono.trans (hcs.trans (mul_le_mul_of_nonneg_right hsum_le ENNReal.toReal_nonneg))
  have hflux_r_int : (∫ x, ‖Regularity.flux (u r) j x‖ ∂dx) ≤ M₂ ^ 2 := by
    have hr21 : MemLp (u r) (ENNReal.ofReal (2 * 1)) dx := by
      simpa only [mul_one, ENNReal.ofReal_ofNat] using hur2
    have hfn := Regularity.flux_norm zero_lt_one hr21 j
    simp only [mul_one, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hfn
    have heq : (eLpNorm (Regularity.flux (u r) j) 1 dx).toReal =
        ∫ x, ‖Regularity.flux (u r) j x‖ ∂dx := by
      rw [eLpNorm_one_eq_lintegral_eNorm hflux_r.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hflux_r,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    rw [← heq]
    exact hfn.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (hM₂ r hr) 2)
  have hterm1 : |∫ x, ⟪Regularity.flux (u τ) j x - Regularity.flux (u r) j x,
      Fourier.vectorMultiplier m (u τ) x⟫ ∂dx| ≤
      2 * M₂ * (K * M₂) * (eLpNorm (u τ - u r) 2 dx).toReal := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_diff := Regularity.integrable_pair (hflux_τ.sub hflux_r) (hm.smooth_vector (u τ))
    have h1 : (∫ x, |⟪Regularity.flux (u τ) j x - Regularity.flux (u r) j x,
        Fourier.vectorMultiplier m (u τ) x⟫| ∂dx) ≤
        ∫ x, ‖Regularity.flux (u τ) j x - Regularity.flux (u r) j x‖ * (K * M₂) ∂dx :=
      integral_mono hint_diff.abs
        ((hflux_τ.sub hflux_r).norm.mul_const (K * M₂)) fun x =>
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hGτ_sup x) (norm_nonneg _))
    rw [integral_mul_const] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_right hflux_diff_int (mul_nonneg hK0 hM₂0)
    linarith
  have hterm2 : |∫ x, ⟪Regularity.flux (u r) j x,
      Fourier.vectorMultiplier m (u τ - u r) x⟫ ∂dx| ≤
      M₂ ^ 2 * K * (eLpNorm (u τ - u r) 2 dx).toReal := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_sub := Regularity.integrable_pair hflux_r (hm.smooth_vector (u τ - u r))
    have h2' : (∫ x, |⟪Regularity.flux (u r) j x,
        Fourier.vectorMultiplier m (u τ - u r) x⟫| ∂dx) ≤
        ∫ x, ‖Regularity.flux (u r) j x‖ * (K * (eLpNorm (u τ - u r) 2 dx).toReal) ∂dx :=
      integral_mono hint_sub.abs
        (hflux_r.norm.mul_const _) fun x =>
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hGdiff_sup x) (norm_nonneg _))
    rw [integral_mul_const] at h2'
    refine h2'.trans ?_
    have hd_nn : 0 ≤ (eLpNorm (u τ - u r) 2 dx).toReal := ENNReal.toReal_nonneg
    have := mul_le_mul_of_nonneg_right hflux_r_int (mul_nonneg hK0 hd_nn)
    linarith
  have hcomb : |(∫ x, ⟪Regularity.flux (u τ) j x - Regularity.flux (u r) j x,
      Fourier.vectorMultiplier m (u τ) x⟫ ∂dx) +
      (∫ x, ⟪Regularity.flux (u r) j x,
        Fourier.vectorMultiplier m (u τ - u r) x⟫ ∂dx)| ≤
      C_lip * (eLpNorm (u τ - u r) 2 dx).toReal := by
    refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
    dsimp only [C_lip]
    have hd0 : 0 ≤ (eLpNorm (u τ - u r) 2 dx).toReal := ENNReal.toReal_nonneg
    nlinarith [hK0, hM₂0, sq_nonneg M₂]
  have hlt : C_lip * (eLpNorm (u τ - u r) 2 dx).toReal < ε := by
    exact (lt_div_iff₀' hC_pos).mp hdist
  exact hcomb.trans_lt hlt

theorem tendstoUniformlyOn_flux_invLapGrad {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    TendstoUniformlyOn
      (fun n r => ∑ j : Axis, ∫ x,
        ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫ ∂dx)
      (fun r => ∑ j : Axis, ∫ x,
        ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫ ∂dx)
      atTop (Icc 0 T) := by
  have h2 := strongOn_two_Icc hw
  have h12 := strongOn_twelve_fifths_Icc hw
  obtain ⟨M₁₂, hM₁₂0, hM₁₂⟩ := exists_bound_L12_5_Icc hw
  have hunif := tendstoUniformlyOn_project_L2 isCompact_Icc h2
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  let C_b : ℝ := 21 * M₁₂ ^ 2 + 1
  have hC_pos : 0 < C_b := by positivity
  filter_upwards [hunif (ε / C_b) (div_pos hε hC_pos)] with n hn r hr
  rw [Real.dist_eq, abs_sub_comm, ← Finset.sum_sub_distrib]
  have hnr := hn r hr
  simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg ENNReal.toReal_nonneg] at hnr
  have hsum : |∑ j : Axis,
      ((∫ x, ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫ ∂dx) -
       (∫ x, ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫ ∂dx))| ≤
      21 * M₁₂ ^ 2 * (eLpNorm (Regularity.project n (u r) - u r) 2 dx).toReal := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Axis =>
      7 * M₁₂ ^ 2 * (eLpNorm (Regularity.project n (u r) - u r) 2 dx).toReal)
      fun j _ => ?_).trans_eq ?_
    · refine (flux_invLapCube_sub_le n j (h2.1 r hr) (h12.1 r hr)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hM₁₂ r hr) 2)
          (by norm_num)) ENNReal.toReal_nonneg
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hle : 21 * M₁₂ ^ 2 * (eLpNorm (Regularity.project n (u r) - u r) 2 dx).toReal ≤
      C_b * (eLpNorm (Regularity.project n (u r) - u r) 2 dx).toReal :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_b]; linarith) ENNReal.toReal_nonneg
  exact (hsum.trans hle).trans_lt ((lt_div_iff₀' hC_pos).mp hnr)

theorem continuousOn_flux_invLapGrad {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ContinuousOn (fun r => ∑ j : Axis, ∫ x,
      ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫ ∂dx) (Icc 0 T) :=
  continuousOn_of_tendstoUniformlyOn_seq (continuousOn_flux_invLapCube_sum hw)
    (tendstoUniformlyOn_flux_invLapGrad hw)

/-! Exact `Ḣ⁻¹` negative-Sobolev energy balance on any closed subinterval `0 ≤ s ≤ t ≤ T`. -/
theorem negative_energy_balance {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * negativeNormSq (u t) +
      (∫ r in s..t, (eLpNorm (u r) 2 dx).toReal ^ 2) =
    (1 / 2 : ℝ) * negativeNormSq (u s) +
      ∫ r in s..t, ∑ j : Axis, ∫ x,
        ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫ ∂dx := by
  have h2 := strongOn_two_Icc hw
  have hs_mem : s ∈ Icc 0 T := ⟨hs0, hst.trans htT⟩
  have ht_mem : t ∈ Icc 0 T := ⟨hs0.trans hst, htT⟩
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs0 htT
  have hEt : Tendsto (fun n => (1 / 2 : ℝ) * negativeCubeSq n (u t)) atTop
      (𝓝 ((1 / 2 : ℝ) * negativeNormSq (u t))) :=
    (tendsto_negativeCubeSq (h2.1 t ht_mem)).const_mul (1 / 2)
  have hEs : Tendsto (fun n => (1 / 2 : ℝ) * negativeCubeSq n (u s)) atTop
      (𝓝 ((1 / 2 : ℝ) * negativeNormSq (u s))) :=
    (tendsto_negativeCubeSq (h2.1 s hs_mem)).const_mul (1 / 2)
  have hunif_proj : TendstoUniformlyOn
      (fun n r => (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2)
      (fun r => (eLpNorm (u r) 2 dx).toReal ^ 2) atTop (Icc s t) := by
    have hp := (tendstoUniformlyOn_project_L2 isCompact_Icc h2).mono hsub
    rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
    intro ε hε
    filter_upwards [hp (Real.sqrt ε) (Real.sqrt_pos.mpr hε)] with n hn r hr
    have hnr := hn r hr
    simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg ENNReal.toReal_nonneg] at hnr
    have hsq_eq := project_sub_self_sq n (h2.1 r (hsub hr))
    have hpm : Regularity.squareMass n (u r) =
        (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2 := by
      rw [Regularity.project_L2, Real.sq_sqrt (Regularity.squareMass_nonneg n (u r))]
    rw [hpm] at hsq_eq
    rw [Real.dist_eq]
    have hdiff : |(eLpNorm (u r) 2 dx).toReal ^ 2 -
        (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2| =
        (eLpNorm (Regularity.project n (u r) - u r) 2 dx).toReal ^ 2 := by
      rw [← hsq_eq, abs_of_nonneg (sq_nonneg _)]
    rw [hdiff]
    calc
      (eLpNorm (Regularity.project n (u r) - u r) 2 dx).toReal ^ 2
        < (Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ hnr ENNReal.toReal_nonneg two_ne_zero
      _ = ε := Real.sq_sqrt hε.le
  have hD₁ : Tendsto (fun n => ∫ r in s..t,
      (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2) atTop
      (𝓝 (∫ r in s..t, (eLpNorm (u r) 2 dx).toReal ^ 2)) :=
    tendsto_intervalIntegral_of_tendstoUniformlyOn hst
      (fun n => (continuousOn_project_norm_sq h2 n).mono hsub) hunif_proj
  have hD₂ : Tendsto (fun n => ∫ r in s..t, ∑ j : Axis, ∫ x,
      ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫ ∂dx) atTop
      (𝓝 (∫ r in s..t, ∑ j : Axis, ∫ x,
        ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫ ∂dx)) :=
    tendsto_intervalIntegral_of_tendstoUniformlyOn hst
      (fun n => (continuousOn_flux_invLapCube_sum hw n).mono hsub)
      ((tendstoUniformlyOn_flux_invLapGrad hw).mono hsub)
  have htrunc (n : ℕ) :
      (1 / 2 : ℝ) * negativeCubeSq n (u t) +
        (∫ r in s..t, (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2) =
      (1 / 2 : ℝ) * negativeCubeSq n (u s) +
        ∫ r in s..t, ∑ j : Axis, ∫ x,
          ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫ ∂dx :=
    truncated_negative_energy_identity hT hu hw h0 n hs0 hst htT
  exact tendsto_nhds_unique (hEt.add hD₁) ((hEs.add hD₂).congr' (.of_forall fun n => (htrunc n).symm))

end CriticalNS

end Shard_NegativeBalance

section Shard_EndpointUniqueness

/-!
Published Proposition 1.3 (`CriticalNS.proposition13`) and critical-endpoint `L³`, `W^{1,3/2}`
zero-data uniqueness corollaries. Combining the negative-order energy identity (4.28) with the
weak-`L³ × H¹` product estimate (4.29) absorbs the dissipation on a right neighborhood of any
resting time; a continuity argument over the supremum of resting times extends vanishing to
`[0, T]` and yields forward uniqueness from any resting time.
-/

namespace CriticalNS

open MeasureTheory Filter Set
open scoped Real ENNReal Topology RealInnerProductSpace

/-- Absorption constant for the trilinear convective term in the negative-order energy balance. -/
@[expose] def absorbConst : ℝ :=
  Distribution.productConst * Real.sqrt (1 + ((2 * π) ^ 2)⁻¹)

theorem absorbConst_pos : 0 < absorbConst :=
  mul_pos Distribution.productConst_pos (Real.sqrt_pos.mpr (by positivity))

/-- Trilinear convective pairing controlled by the weak-`L³` quasinorm times the squared `L²` norm of `v`. -/
theorem nonlinear_negative_le {v : Slice} {C : ℝ}
    (hv : MemLp v 2 dx) (hc : WeakThreeBound v C) :
    |∑ j : Axis, ∫ x, ⟪Regularity.flux v j x, invLapGrad j v x⟫ ∂dx| ≤
      absorbConst * C ^ (1 / 3 : ℝ) * (eLpNorm v 2 dx).toReal ^ 2 := by
  have hC : 0 ≤ C := Distribution.cube_nonneg (Distribution.torus_cubic.mpr hc)
  have hpair := (Distribution.flux_pairing_le hv hc
    (fun j => memLp_invLapGrad j hv)
    (fun l j => memLp_invLapHess l j hv)
    (fun l j => weakPartial_invLapGrad l j hv)).2
  have hH1 := Real.sqrt_le_sqrt (invLapGrad_H1_le hv)
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + ((2 * π) ^ 2)⁻¹),
    Real.sqrt_sq ENNReal.toReal_nonneg] at hH1
  refine hpair.trans ?_
  calc
    Distribution.productConst * C ^ (1 / 3 : ℝ) * (eLpNorm v 2 dx).toReal *
        Real.sqrt ((∑ j : Axis, (eLpNorm (invLapGrad j v) 2 dx).toReal ^ 2) +
          ∑ l : Axis, ∑ j : Axis, (eLpNorm (invLapHess l j v) 2 dx).toReal ^ 2)
      ≤ Distribution.productConst * C ^ (1 / 3 : ℝ) * (eLpNorm v 2 dx).toReal *
          (Real.sqrt (1 + ((2 * π) ^ 2)⁻¹) * (eLpNorm v 2 dx).toReal) :=
        mul_le_mul_of_nonneg_left hH1
          (mul_nonneg (mul_nonneg Distribution.productConst_pos.le (Real.rpow_nonneg hC _))
            ENNReal.toReal_nonneg)
    _ = absorbConst * C ^ (1 / 3 : ℝ) * (eLpNorm v 2 dx).toReal ^ 2 := by
        unfold absorbConst
        ring

theorem weakThreeBound_of_sub_atRest {v w : Slice} {C : ℝ} (hC : 0 ≤ C)
    (hw : AtRest w) (hb : WeakThreeBound (v - w) C) :
    WeakThreeBound v C := by
  have hae : v - w =ᵐ[dx] v := hw.mono fun x hx => by simp [hx]
  have hcube := (Distribution.weakSize_cube_le hC).mpr (Distribution.torus_cubic.mpr hb)
  rw [Distribution.weakSize_congr hae] at hcube
  exact Distribution.torus_cubic.mp ((Distribution.weakSize_cube_le hC).mp hcube)

theorem eq_zero_on_Icc_of_nonpos_integral {s t : ℝ} {g : ℝ → ℝ}
    (hst : s < t) (hg_cont : ContinuousOn g (Icc s t))
    (hg_nonneg : ∀ r ∈ Icc s t, 0 ≤ g r)
    (hint : (∫ r in s..t, g r) ≤ 0) :
    ∀ r ∈ Icc s t, g r = 0 := by
  intro r₀ hr₀
  by_contra hne
  have hpos : 0 < g r₀ := lt_of_le_of_ne (hg_nonneg r₀ hr₀) (Ne.symm hne)
  have hhalf : 0 < g r₀ / 2 := half_pos hpos
  have hnhds := (Metric.tendsto_nhds.mp (hg_cont r₀ hr₀)) (g r₀ / 2) hhalf
  rw [Filter.Eventually, mem_nhdsWithin] at hnhds
  obtain ⟨U, hU_open, hr₀U, hU_sub⟩ := hnhds
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU_open r₀ hr₀U
  let a : ℝ := max s (r₀ - η / 2)
  let b : ℝ := min t (r₀ + η / 2)
  have hsa : s ≤ a := le_max_left _ _
  have hbt : b ≤ t := min_le_left _ _
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    refine ⟨⟨hst, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hr₀.1, hr₀.2]
  have hsub_ab : Icc a b ⊆ Icc s t := Icc_subset_Icc hsa hbt
  have hlow_ab : ∀ r ∈ Icc a b, g r₀ / 2 ≤ g r := by
    intro r hr
    have hrU : r ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : r₀ - η / 2 ≤ r := (le_max_right s _).trans hr.1
      have h2 : r ≤ r₀ + η / 2 := hr.2.trans (min_le_right t _)
      constructor <;> linarith
    have hdist : dist (g r) (g r₀) < g r₀ / 2 := hU_sub ⟨hrU, hsub_ab hr⟩
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hint_all (x y : ℝ) (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ t) :
      IntervalIntegrable g volume x y := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hxy]
    exact hg_cont.mono (Icc_subset_Icc hx hy)
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint_all s a le_rfl hsa (hab.le.trans hbt))
    (hint_all a t hsa (hab.le.trans hbt) le_rfl)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint_all a b hsa hab.le hbt)
    (hint_all b t (hsa.trans hab.le) hbt le_rfl)).symm
  have hpos_sa : 0 ≤ ∫ r in s..a, g r :=
    intervalIntegral.integral_nonneg hsa fun r hr =>
      hg_nonneg r ⟨hr.1, hr.2.trans (hab.le.trans hbt)⟩
  have hpos_bt : 0 ≤ ∫ r in b..t, g r :=
    intervalIntegral.integral_nonneg hbt fun r hr =>
      hg_nonneg r ⟨(hsa.trans hab.le).trans hr.1, hr.2⟩
  have hmid : (b - a) * (g r₀ / 2) ≤ ∫ r in a..b, g r := by
    have hc_eq : (∫ _ in a..b, (g r₀ / 2)) = (b - a) * (g r₀ / 2) := by
      simp [smul_eq_mul]
      ring
    rw [← hc_eq]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hint_all a b hsa hab.le hbt) hlow_ab
  have hstrict : 0 < (b - a) * (g r₀ / 2) := mul_pos (sub_pos.mpr hab) hhalf
  linarith

theorem atRest_of_eLpNorm_two_toReal_zero {v : Slice} (hv : MemLp v 2 dx)
    (hz : (eLpNorm v 2 dx).toReal = 0) : AtRest v := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hnorm : ‖hv.toLp v‖ = 0 := by rw [Lp.norm_toLp, hz]
  have hzero : hv.toLp v = 0 := norm_eq_zero.mp hnorm
  exact hv.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero Vec 2 dx)

/-- Right-extension of the resting property from any `s ∈ [0, T)` to a nondegenerate interval `[s, t]`. -/
theorem right_extension_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {s : ℝ} (hs : s ∈ Icc 0 T) (hs_lt : s < T)
    (hs_rest : AtRest (u s)) :
    ∃ t ∈ Icc 0 T, s < t ∧ ∀ r ∈ Icc s t, AtRest (u r) := by
  have h2 := strongOn_two_Icc hw
  have hpos_a := absorbConst_pos
  let ε : ℝ := (1 / (2 * absorbConst)) ^ (3 : ℝ)
  have hbase : 0 < 1 / (2 * absorbConst) := by positivity
  have hε : 0 < ε := Real.rpow_pos_of_pos hbase 3
  have heps_mul : absorbConst * ε ^ (1 / 3 : ℝ) = 1 / 2 := by
    dsimp only [ε]
    rw [← Real.rpow_mul hbase.le, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp [hpos_a.ne']
  have hev := hw.tendsto s hs ε hε
  rw [Filter.Eventually, mem_nhdsWithin] at hev
  obtain ⟨U, hU_open, hsU, hU_bound⟩ := hev
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open s hsU
  let t : ℝ := min T (s + δ / 2)
  have hst : s < t := lt_min hs_lt (by linarith)
  have htT : t ≤ T := min_le_left _ _
  have ht_mem : t ∈ Icc 0 T := ⟨hs.1.trans hst.le, htT⟩
  refine ⟨t, ht_mem, hst, ?_⟩
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 htT
  have hweak_on (r : ℝ) (hr : r ∈ Icc s t) : WeakThreeBound (u r) ε := by
    have hrU : r ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hhi : r ≤ s + δ / 2 := hr.2.trans (min_le_right T _)
      constructor <;> linarith [hr.1]
    exact weakThreeBound_of_sub_atRest hε.le hs_rest (hU_bound ⟨hrU, hsub hr⟩)
  have hbal := negative_energy_balance hT hu hw h0 hs.1 hst.le htT
  rw [negativeNormSq_of_atRest hs_rest, mul_zero, zero_add] at hbal
  let g : ℝ → ℝ := fun r => (eLpNorm (u r) 2 dx).toReal ^ 2
  have hg_cont : ContinuousOn g (Icc s t) := by
    have hc2 : ContinuousOn (fun r => (eLpNorm (u r) 2 dx).toReal) (Icc 0 T) := by
      simpa only [ENNReal.ofReal_ofNat] using
        continuousOn_eLpNorm_Icc hw (q := 2) (by norm_num) (by norm_num)
    exact ContinuousOn.pow (hc2.mono hsub) 2
  have hg_int : IntervalIntegrable g volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst.le]
    exact hg_cont
  let D₂ : ℝ → ℝ := fun r => ∑ j : Axis, ∫ x,
    ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫ ∂dx
  have hD₂_int : IntervalIntegrable D₂ volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst.le]
    exact (continuousOn_flux_invLapGrad hw).mono hsub
  have hrhs_le : (∫ r in s..t, D₂ r) ≤ (1 / 2 : ℝ) * ∫ r in s..t, g r := by
    have h1 := intervalIntegral.integral_mono_on hst.le hD₂_int
      (hg_int.const_mul (1 / 2)) fun r hr => by
        have hle := nonlinear_negative_le (h2.1 r (hsub hr)) (hweak_on r hr)
        rw [heps_mul] at hle
        exact (le_abs_self _).trans hle
    rwa [intervalIntegral.integral_const_mul] at h1
  have hE_nonneg : 0 ≤ (1 / 2 : ℝ) * negativeNormSq (u t) :=
    mul_nonneg (by norm_num) (negativeNormSq_nonneg (u t))
  have hint_nonpos : (∫ r in s..t, g r) ≤ 0 := by
    linarith [hbal, hrhs_le, hE_nonneg]
  have hzero := eq_zero_on_Icc_of_nonpos_integral hst hg_cont
    (fun r _ => sq_nonneg _) hint_nonpos
  intro r hr
  have hsq0 : (eLpNorm (u r) 2 dx).toReal ^ 2 = 0 := hzero r hr
  exact atRest_of_eLpNorm_two_toReal_zero (h2.1 r (hsub hr)) (sq_eq_zero_iff.mp hsq0)

/-- **Critical Weak-`L³` Endpoint Uniqueness from Rest**:
every weak Navier–Stokes solution on `(0, T) × 𝕋³` strongly continuous on `[0, T]` into
`L^{3,∞}(𝕋³)` with `u(0) = 0` almost everywhere vanishes almost everywhere on `[0, T]`,
without assuming zero spatial mean or an energy inequality. -/
theorem uniqueness_of_continuous_weakL3 {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) : ∀ t ∈ Icc 0 T, AtRest (u t) := by
  have h2 := strongOn_two_Icc hw
  let S : Set ℝ := {s ∈ Icc 0 T | ∀ r ∈ Icc 0 s, AtRest (u r)}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT.le⟩, fun r hr => ?_⟩
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    rwa [hr0]
  have hbdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
  let sStar : ℝ := sSup S
  have hs0 : 0 ≤ sStar := le_csSup hbdd h0S
  have hsT : sStar ≤ T := csSup_le ⟨0, h0S⟩ fun s hs => hs.1.2
  have hs_mem : sStar ∈ Icc 0 T := ⟨hs0, hsT⟩
  have hlt_rest : ∀ r, 0 ≤ r → r < sStar → AtRest (u r) := by
    intro r hr0 hr_lt
    obtain ⟨s, hsS, hrs⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hr_lt
    exact hsS.2 r ⟨hr0, hrs.le⟩
  have hsStar_rest : AtRest (u sStar) := by
    rcases hs0.eq_or_lt with heq | hpos
    · rwa [← heq]
    · have hnorm_cont : ContinuousOn (fun r => (eLpNorm (u r) 2 dx).toReal) (Icc 0 T) := by
        simpa only [ENNReal.ofReal_ofNat] using
          continuousOn_eLpNorm_Icc hw (q := 2) (by norm_num) (by norm_num)
      let seq : ℕ → ℝ := fun n => sStar * (1 - 1 / ((n : ℝ) + 2))
      have hseq_in (n : ℕ) : seq n ∈ Icc 0 T ∧ seq n < sStar := by
        have hd : 0 < (n : ℝ) + 2 := by positivity
        have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hd
        have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hd]
          linarith
        have hge0 : 0 ≤ seq n := mul_nonneg hpos.le (by linarith)
        have hlt : seq n < sStar := by
          dsimp only [seq]
          nlinarith
        exact ⟨⟨hge0, hlt.le.trans hsT⟩, hlt⟩
      have hseq_tendsto : Tendsto seq atTop (𝓝[Icc 0 T] sStar) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hseq_in n).1⟩
        have h0' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h1.congr fun n => ?_
          push_cast
          ring
        have h1' : Tendsto (fun n : ℕ => sStar * (1 - 1 / ((n : ℝ) + 2))) atTop
            (𝓝 (sStar * (1 - 0))) :=
          (tendsto_const_nhds.sub h0').const_mul sStar
        simpa only [seq, sub_zero, mul_one] using h1'
      have hlim := (hnorm_cont sStar hs_mem).tendsto.comp hseq_tendsto
      have hzero_seq (n : ℕ) : (eLpNorm (u (seq n)) 2 dx).toReal = 0 := by
        have hrest : u (seq n) =ᵐ[dx] 0 := hlt_rest (seq n) (hseq_in n).1.1 (hseq_in n).2
        rw [eLpNorm_congr_ae hrest, eLpNorm_zero, ENNReal.toReal_zero]
      have hnorm0 : (eLpNorm (u sStar) 2 dx).toReal = 0 :=
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (.of_forall fun n => (hzero_seq n).symm))
      exact atRest_of_eLpNorm_two_toReal_zero (h2.1 sStar hs_mem) hnorm0
  have hsStar_S : sStar ∈ S := by
    refine ⟨hs_mem, fun r hr => ?_⟩
    rcases hr.2.eq_or_lt with rfl | hlt
    · exact hsStar_rest
    · exact hlt_rest r hr.1 hlt
  have hs_eq_T : sStar = T := by
    by_contra hne
    have hlt : sStar < T := lt_of_le_of_ne hsT hne
    obtain ⟨t₁, ht₁_mem, hst₁, ht₁_rest⟩ :=
      right_extension_atRest hT hu hw h0 hs_mem hlt hsStar_rest
    have ht₁_S : t₁ ∈ S := by
      refine ⟨ht₁_mem, fun r hr => ?_⟩
      rcases le_or_gt r sStar with hrs | hrs
      · exact hsStar_S.2 r ⟨hr.1, hrs⟩
      · exact ht₁_rest r ⟨hrs.le, hr.2⟩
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

end Shard_EndpointUniqueness
