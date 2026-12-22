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

section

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
    |(∫𝕋 x, ⟪Regularity.flux v j x, Fourier.partialSlice j (invLapCube n v) x⟫) -
        (∫𝕋 x, ⟪Regularity.flux v j x, invLapGrad j v x⟫)| ≤
      7 * ‖v‖_{L[ENNReal.ofReal (12 / 5)]} ^ 2 * ‖Regularity.project n v - v‖_{L[2]} := by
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
  have hsub_eq : (∫𝕋 x, ⟪Regularity.flux v j x, Fourier.partialSlice j (invLapCube n v) x⟫) -
      (∫𝕋 x, ⟪Regularity.flux v j x, invLapGrad j v x⟫) =
      ∫𝕋 x, ⟪Regularity.flux v j x,
        (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v) x⟫ := by
    rw [← integral_sub hint_n hint_g]
    exact integral_congr_ae (ae_of_all _ fun x => (inner_sub_right _ _ _).symm)
  rw [hsub_eq]
  have hinner := Regularity.integral_inner_le holder_six_fifths_six hflux (hgn.sub hg)
  have h6' : ‖Fourier.partialSlice j (invLapCube n v) - invLapGrad j v‖_{L[ENNReal.ofReal 6]} ≤
      7 * ‖Regularity.project n v - v‖_{L[2]} := by
    simpa only [ENNReal.ofReal_ofNat] using invLapGrad_L6_sub_le n j hv2
  calc
    |∫𝕋 x, ⟪Regularity.flux v j x,
        (Fourier.partialSlice j (invLapCube n v) - invLapGrad j v) x⟫|
      ≤ ‖Regularity.flux v j‖_{L[ENNReal.ofReal (6 / 5)]} *
          ‖Fourier.partialSlice j (invLapCube n v) - invLapGrad j v‖_{L[ENNReal.ofReal 6]} := hinner
    _ ≤ ‖v‖_{L[ENNReal.ofReal (12 / 5)]} ^ 2 * (7 * ‖Regularity.project n v - v‖_{L[2]}) := by gcongr
    _ = 7 * ‖v‖_{L[ENNReal.ofReal (12 / 5)]} ^ 2 * ‖Regularity.project n v - v‖_{L[2]} := by ring

theorem continuousOn_project_norm_sq {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) (n : ℕ) :
    ContinuousOn (fun r => ‖Regularity.project n (u r)‖_{L[2]} ^ 2) J := by
  refine ContinuousOn.pow ?_ 2
  intro r hr
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun τ => ‖u τ - u r‖_{L[2]}) (𝓝[J] r) (𝓝 0) := by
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

/-- Uniform pointwise `L^∞` bound for a finite Fourier multiplier in terms of the input `L²` norm. -/
private theorem norm_vectorMultiplier_le_L2 {m : (Axis → ℤ) → ℂ} (hm : Fourier.FiniteSymbol m)
    {w : Slice} (hw2 : MemLp w 2 dx) (x : Torus) :
    ‖Fourier.vectorMultiplier m w x‖ ≤ (∑' k, ‖m k‖) * ‖w‖_{L[2]} := by
  have hw1 : MemLp w 1 dx := hw2.mono_exponent (by norm_num)
  have hw_int : Integrable w dx := hw1.integrable le_rfl
  have hK0 : 0 ≤ ∑' k, ‖m k‖ := tsum_nonneg fun _ => norm_nonneg _
  have hpt : ‖Fourier.vectorMultiplier m w x‖ ≤ (∑' k, ‖m k‖) * ∫𝕋 y, ‖w y‖ := by
    rw [hm.vector_eq_integral hw_int x]
    have hker : Continuous (fun y => Fourier.kernel m (x - y)) :=
      hm.smooth_kernel.continuous.comp (continuous_const.sub continuous_id)
    have hint1 : Integrable (fun y => Fourier.kernel m (x - y) • w y) dx :=
      hw_int.smul_of_top_right (hker.memLp_of_hasCompactSupport (.of_compactSpace _))
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono hint1.norm (hw_int.norm.const_mul _) fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm.abs_kernel_le (x - y)) (norm_nonneg _)
  have hL1_le_L2 : (∫𝕋 y, ‖w y‖) ≤ ‖w‖_{L[2]} := by
    have hle := ENNReal.toReal_mono hw2.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := dx) (f := w) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have heq : ‖w‖_{L[1]} = ∫𝕋 y, ‖w y‖ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hw1.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hw_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    linarith
  exact hpt.trans (mul_le_mul_of_nonneg_left hL1_le_L2 hK0)

/-- Pointwise bilinear difference estimate for the quadratic convective flux `v_j v - w_j w`. -/
private theorem norm_flux_sub_pointwise (v w : Slice) (j : Axis) (x : Torus) :
    ‖Regularity.flux v j x - Regularity.flux w j x‖ ≤ (‖v x‖ + ‖w x‖) * ‖(v - w) x‖ := by
  change ‖v x j • v x - w x j • w x‖ ≤ _
  have hdecomp : v x j • v x - w x j • w x = (v x j - w x j) • v x + w x j • (v x - w x) := by
    ext i
    dsimp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hj1 : |v x j - w x j| ≤ ‖(v - w) x‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, PiLp.sub_apply] using
      PiLp.norm_apply_le ((v - w) x) j
  have hj2 : |w x j| ≤ ‖w x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w x) j
  change |(v x).ofLp j - (w x).ofLp j| * ‖v x‖ + |(w x).ofLp j| * ‖v x - w x‖ ≤
    (‖v x‖ + ‖w x‖) * ‖(v - w) x‖
  have hsub_x : ‖v x - w x‖ = ‖(v - w) x‖ := rfl
  rw [hsub_x]
  nlinarith [norm_nonneg (v x), norm_nonneg (w x), norm_nonneg ((v - w) x)]

/-- `L¹` Lipschitz control for the quadratic convective flux on an `L²` ball of radius `M`. -/
private theorem integral_norm_flux_sub_le {v w : Slice} {M : ℝ} (j : Axis)
    (hv2 : MemLp v 2 dx) (hw2 : MemLp w 2 dx)
    (hvM : ‖v‖_{L[2]} ≤ M) (hwM : ‖w‖_{L[2]} ≤ M) :
    (∫𝕋 x, ‖Regularity.flux v j x - Regularity.flux w j x‖) ≤ 2 * M * ‖v - w‖_{L[2]} := by
  have hfv : Integrable (Regularity.flux v j) dx := by
    have h21 : MemLp v (ENNReal.ofReal (2 * 1)) dx := by simpa only [mul_one, ENNReal.ofReal_ofNat] using hv2
    exact (Regularity.flux_mem zero_lt_one h21 j).integrable (by simp)
  have hfw : Integrable (Regularity.flux w j) dx := by
    have h21 : MemLp w (ENNReal.ofReal (2 * 1)) dx := by simpa only [mul_one, ENNReal.ofReal_ofNat] using hw2
    exact (Regularity.flux_mem zero_lt_one h21 j).integrable (by simp)
  have hsum_mem : MemLp (fun x => ‖v x‖ + ‖w x‖) 2 dx := hv2.norm.add hw2.norm
  have hsub_mem : MemLp (v - w) 2 dx := hv2.sub hw2
  have hmono : (∫𝕋 x, ‖Regularity.flux v j x - Regularity.flux w j x‖) ≤
      ∫𝕋 x, ‖‖v x‖ + ‖w x‖‖ * ‖(v - w) x‖ :=
    integral_mono (hfv.sub hfw).norm (hsum_mem.norm.integrable_mul hsub_mem.norm) fun x => by
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact norm_flux_sub_pointwise v w j x
  have hsum_le : ‖fun x => ‖v x‖ + ‖w x‖‖_{L[2]} ≤ 2 * M := by
    have hadd := eLpNorm_toReal_add_le hv2.norm hw2.norm (by norm_num)
    rw [eLpNorm_norm _ hv2.aestronglyMeasurable, eLpNorm_norm _ hw2.aestronglyMeasurable] at hadd
    change ‖fun x => ‖v x‖ + ‖w x‖‖_{L[2]} ≤ _ at hadd
    linarith
  calc
    (∫𝕋 x, ‖Regularity.flux v j x - Regularity.flux w j x‖)
      ≤ ∫𝕋 x, ‖‖v x‖ + ‖w x‖‖ * ‖(v - w) x‖ := hmono
    _ ≤ ‖fun x => ‖v x‖ + ‖w x‖‖_{L[2]} * ‖v - w‖_{L[2]} :=
        integral_norm_mul_le_eLpNorm_two hsum_mem hsub_mem
    _ ≤ 2 * M * ‖v - w‖_{L[2]} := by gcongr

/-- `L¹` norm bound for the convective flux `w_j w` in terms of `‖w‖_{L²}²`. -/
private theorem integral_norm_flux_le_sq {w : Slice} (j : Axis) (hw2 : MemLp w 2 dx) :
    (∫𝕋 x, ‖Regularity.flux w j x‖) ≤ ‖w‖_{L[2]} ^ 2 := by
  have hw21 : MemLp w (ENNReal.ofReal (2 * 1)) dx := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using hw2
  have hfw : Integrable (Regularity.flux w j) dx :=
    (Regularity.flux_mem zero_lt_one hw21 j).integrable (by simp)
  have hfn := Regularity.flux_norm zero_lt_one hw21 j
  simp only [mul_one, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hfn
  have heq : ‖Regularity.flux w j‖_{L[1]} = ∫𝕋 x, ‖Regularity.flux w j x‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfw.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hfw,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  rwa [← heq]

/-- Bilinear difference splitting for the finite-multiplier convective pairing `⟨flux(v, j), T_m v⟩`. -/
private theorem flux_multiplier_pair_split {m : (Axis → ℤ) → ℂ} (hm : Fourier.FiniteSymbol m)
    {v w : Slice} (j : Axis) (hv2 : MemLp v 2 dx) (hw2 : MemLp w 2 dx) :
    (∫𝕋 x, ⟪Regularity.flux v j x, Fourier.vectorMultiplier m v x⟫) -
      (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m w x⟫) =
      (∫𝕋 x, ⟪Regularity.flux v j x - Regularity.flux w j x, Fourier.vectorMultiplier m v x⟫) +
      (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m (v - w) x⟫) := by
  have hv1 : Integrable v dx := (hv2.mono_exponent (by norm_num)).integrable le_rfl
  have hw1 : Integrable w dx := (hw2.mono_exponent (by norm_num)).integrable le_rfl
  have hfv : Integrable (Regularity.flux v j) dx := by
    have h21 : MemLp v (ENNReal.ofReal (2 * 1)) dx := by simpa only [mul_one, ENNReal.ofReal_ofNat] using hv2
    exact (Regularity.flux_mem zero_lt_one h21 j).integrable (by simp)
  have hfw : Integrable (Regularity.flux w j) dx := by
    have h21 : MemLp w (ENNReal.ofReal (2 * 1)) dx := by simpa only [mul_one, ENNReal.ofReal_ofNat] using hw2
    exact (Regularity.flux_mem zero_lt_one h21 j).integrable (by simp)
  have hi1 := Regularity.integrable_pair hfv (hm.smooth_vector v)
  have hi2 := Regularity.integrable_pair hfw (hm.smooth_vector w)
  have hi_mid := Regularity.integrable_pair hfw (hm.smooth_vector v)
  have h1 : (∫𝕋 x, ⟪Regularity.flux v j x - Regularity.flux w j x, Fourier.vectorMultiplier m v x⟫) =
      (∫𝕋 x, ⟪Regularity.flux v j x, Fourier.vectorMultiplier m v x⟫) -
      (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m v x⟫) := by
    rw [← integral_sub hi1 hi_mid]
    exact integral_congr_ae (ae_of_all _ fun x => inner_sub_left _ _ _)
  have h2 : (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m (v - w) x⟫) =
      (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m v x⟫) -
      (∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m w x⟫) := by
    rw [hm.vector_sub_integrable hv1 hw1, ← integral_sub hi_mid hi2]
    exact integral_congr_ae (ae_of_all _ fun x => inner_sub_right _ _ _)
  linarith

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
  have hfv : Integrable (Regularity.flux v j) dx := by
    have h21 : MemLp v (ENNReal.ofReal (2 * 1)) dx := by simpa only [mul_one, ENNReal.ofReal_ofNat] using hv2
    exact (Regularity.flux_mem zero_lt_one h21 j).integrable (by simp)
  have hfw : Integrable (Regularity.flux w j) dx := by
    have h21 : MemLp w (ENNReal.ofReal (2 * 1)) dx := by simpa only [mul_one, ENNReal.ofReal_ofNat] using hw2
    exact (Regularity.flux_mem zero_lt_one h21 j).integrable (by simp)
  have hterm1 : |∫𝕋 x, ⟪Regularity.flux v j x - Regularity.flux w j x,
      Fourier.vectorMultiplier m v x⟫| ≤ 2 * M * (K * M) * ‖v - w‖_{L[2]} := by
    have h1 : (∫𝕋 x, |⟪Regularity.flux v j x - Regularity.flux w j x,
        Fourier.vectorMultiplier m v x⟫|) ≤
        (∫𝕋 x, ‖Regularity.flux v j x - Regularity.flux w j x‖) * (K * M) := by
      rw [← integral_mul_const]
      refine integral_mono (Regularity.integrable_pair (hfv.sub hfw) (hm.smooth_vector v)).abs
        ((hfv.sub hfw).norm.mul_const (K * M)) fun x =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_vectorMultiplier_le_L2 hm hv2 x).trans (mul_le_mul_of_nonneg_left hvM hK0))
          (norm_nonneg _))
    calc
      |∫𝕋 x, ⟪Regularity.flux v j x - Regularity.flux w j x, Fourier.vectorMultiplier m v x⟫|
        ≤ (∫𝕋 x, ‖Regularity.flux v j x - Regularity.flux w j x‖) * (K * M) :=
          abs_integral_le_integral_abs.trans h1
      _ ≤ (2 * M * ‖v - w‖_{L[2]}) * (K * M) := by
          gcongr; exact integral_norm_flux_sub_le j hv2 hw2 hvM hwM
      _ = 2 * M * (K * M) * ‖v - w‖_{L[2]} := by ring
  have hterm2 : |∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m (v - w) x⟫| ≤
      M ^ 2 * K * ‖v - w‖_{L[2]} := by
    have h2 : (∫𝕋 x, |⟪Regularity.flux w j x, Fourier.vectorMultiplier m (v - w) x⟫|) ≤
        (∫𝕋 x, ‖Regularity.flux w j x‖) * (K * ‖v - w‖_{L[2]}) := by
      rw [← integral_mul_const]
      refine integral_mono (Regularity.integrable_pair hfw (hm.smooth_vector (v - w))).abs
        (hfw.norm.mul_const _) fun x =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (norm_vectorMultiplier_le_L2 hm (hv2.sub hw2) x) (norm_nonneg _))
    calc
      |∫𝕋 x, ⟪Regularity.flux w j x, Fourier.vectorMultiplier m (v - w) x⟫|
        ≤ (∫𝕋 x, ‖Regularity.flux w j x‖) * (K * ‖v - w‖_{L[2]}) :=
          abs_integral_le_integral_abs.trans h2
      _ ≤ (‖w‖_{L[2]} ^ 2) * (K * ‖v - w‖_{L[2]}) := by
          gcongr; exact integral_norm_flux_le_sq j hw2
      _ ≤ M ^ 2 * (K * ‖v - w‖_{L[2]}) := by gcongr
      _ = M ^ 2 * K * ‖v - w‖_{L[2]} := by ring
  rw [flux_multiplier_pair_split hm j hv2 hw2]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

theorem continuousOn_flux_invLapCube_sum {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) (n : ℕ) :
    ContinuousOn (fun r => ∑ j : Axis, ∫𝕋 x,
      ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫)
      (Icc 0 T) := by
  have h2 := strongOn_two_Icc hw
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_bound_L2_Icc hw
  refine continuousOn_finsetSum Finset.univ fun j _ => ?_
  let m := Fourier.derivSymbol j (invLapSymbol n)
  have hm : Fourier.FiniteSymbol m := (invLap_finite n).deriv j
  let K : ℝ := ∑' k, ‖m k‖
  have hK0 : 0 ≤ K := tsum_nonneg fun _ => norm_nonneg _
  intro r hr
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let C_lip : ℝ := 3 * M₂ ^ 2 * K + 1
  have hC_pos : 0 < C_lip := by positivity
  have hlim2 : Tendsto (fun τ => ‖u τ - u r‖_{L[2]}) (𝓝[Icc 0 T] r) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2.2 r hr)
  filter_upwards [self_mem_nhdsWithin,
    hlim2.eventually (gt_mem_nhds (div_pos hε hC_pos))] with τ hτ hdist
  have h_eq (w : Slice) : Fourier.partialSlice j (invLapCube n w) = Fourier.vectorMultiplier m w :=
    (invLap_finite n).partialSlice_vector w j
  rw [Real.dist_eq]
  simp_rw [h_eq]
  have hpair := flux_multiplier_pair_sub_le hm hM₂0 j (h2.1 τ hτ) (h2.1 r hr) (hM₂ τ hτ) (hM₂ r hr)
  have hlt : C_lip * ‖u τ - u r‖_{L[2]} < ε := (lt_div_iff₀' hC_pos).mp hdist
  have hle : 3 * M₂ ^ 2 * K * ‖u τ - u r‖_{L[2]} ≤ C_lip * ‖u τ - u r‖_{L[2]} :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_lip]; linarith) ENNReal.toReal_nonneg
  exact (hpair.trans hle).trans_lt hlt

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
      ((∫𝕋 x, ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫) -
       (∫𝕋 x, ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫))| ≤
      21 * M₁₂ ^ 2 * ‖Regularity.project n (u r) - u r‖_{L[2]} := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Axis =>
      7 * M₁₂ ^ 2 * ‖Regularity.project n (u r) - u r‖_{L[2]})
      fun j _ => ?_).trans_eq ?_
    · calc
        |(∫𝕋 x, ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫) -
            (∫𝕋 x, ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫)|
          ≤ 7 * ‖u r‖_{L[ENNReal.ofReal (12 / 5)]} ^ 2 * ‖Regularity.project n (u r) - u r‖_{L[2]} :=
            flux_invLapCube_sub_le n j (h2.1 r hr) (h12.1 r hr)
        _ ≤ 7 * M₁₂ ^ 2 * ‖Regularity.project n (u r) - u r‖_{L[2]} := by
            gcongr; exact hM₁₂ r hr
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hle : 21 * M₁₂ ^ 2 * ‖Regularity.project n (u r) - u r‖_{L[2]} ≤
      C_b * ‖Regularity.project n (u r) - u r‖_{L[2]} :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_b]; linarith) ENNReal.toReal_nonneg
  exact (hsum.trans hle).trans_lt ((lt_div_iff₀' hC_pos).mp hnr)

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
  have hp := (tendstoUniformlyOn_project_L2 isCompact_Icc h2).mono hsub
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
  intro ε hε
  filter_upwards [hp (Real.sqrt ε) (Real.sqrt_pos.mpr hε)] with n hn r hr
  have hnr := hn r hr
  simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg ENNReal.toReal_nonneg] at hnr
  have hsq_eq := project_sub_self_sq n (h2.1 r (hsub hr))
  have hpm : Regularity.squareMass n (u r) = ‖Regularity.project n (u r)‖_{L[2]} ^ 2 := by
    rw [Regularity.project_L2, Real.sq_sqrt (Regularity.squareMass_nonneg n (u r))]
  rw [hpm] at hsq_eq
  rw [Real.dist_eq, ← hsq_eq, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖Regularity.project n (u r) - u r‖_{L[2]} ^ 2
      < (Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ hnr ENNReal.toReal_nonneg two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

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
  have hEt : Tendsto (fun n => (1 / 2 : ℝ) * negativeCubeSq n (u t)) atTop
      (𝓝 ((1 / 2 : ℝ) * negativeNormSq (u t))) :=
    (tendsto_negativeCubeSq (h2.1 t ⟨hs0.trans hst, htT⟩)).const_mul (1 / 2)
  have hEs : Tendsto (fun n => (1 / 2 : ℝ) * negativeCubeSq n (u s)) atTop
      (𝓝 ((1 / 2 : ℝ) * negativeNormSq (u s))) :=
    (tendsto_negativeCubeSq (h2.1 s ⟨hs0, hst.trans htT⟩)).const_mul (1 / 2)
  have hD₁ : Tendsto (fun n => ∫ r in s..t, ‖Regularity.project n (u r)‖_{L[2]} ^ 2) atTop
      (𝓝 (∫ r in s..t, ‖u r‖_{L[2]} ^ 2)) :=
    tendsto_intervalIntegral_of_tendstoUniformlyOn hst
      (fun n => (continuousOn_project_norm_sq h2 n).mono hsub)
      (tendstoUniformlyOn_project_norm_sq h2 hsub)
  have hD₂ : Tendsto (fun n => ∫ r in s..t, ∑ j : Axis, ∫𝕋 x,
      ⟪Regularity.flux (u r) j x, Fourier.partialSlice j (invLapCube n (u r)) x⟫) atTop
      (𝓝 (∫ r in s..t, ∑ j : Axis, ∫𝕋 x,
        ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫)) :=
    tendsto_intervalIntegral_of_tendstoUniformlyOn hst
      (fun n => (continuousOn_flux_invLapCube_sum hw n).mono hsub)
      ((tendstoUniformlyOn_flux_invLapGrad hw).mono hsub)
  exact tendsto_nhds_unique (hEt.add hD₁) ((hEs.add hD₂).congr'
    (.of_forall fun n => (truncated_negative_energy_identity hT hu hw h0 n hs0 hst htT).symm))

end

/-!
## Endpoint Uniqueness

Published Proposition 1.3 (`CriticalNS.proposition13`) and critical-endpoint `L³`, `W^{1,3/2}`
zero-data uniqueness corollaries. Combining the negative-order energy identity (4.28) with the
weak-`L³ × H¹` product estimate (4.29) absorbs the dissipation on a right neighborhood of any
resting time; a continuity argument over the supremum of resting times extends vanishing to
`[0, T]` and yields forward uniqueness from any resting time.
-/

section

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
    |∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux v j x, invLapGrad j v x⟫| ≤
      absorbConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} ^ 2 := by
  have hC : 0 ≤ C := Distribution.cube_nonneg (Distribution.torus_cubic.mpr hc)
  have hpair := (Distribution.flux_pairing_le hv hc
    (fun j => memLp_invLapGrad j hv)
    (fun l j => memLp_invLapHess l j hv)
    (fun l j => weakPartial_invLapGrad l j hv)).2
  have hH1 := Real.sqrt_le_sqrt (invLapGrad_H1_le hv)
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + ((2 * π) ^ 2)⁻¹),
    Real.sqrt_sq ENNReal.toReal_nonneg] at hH1
  have hprod_nn : 0 ≤ Distribution.productConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} :=
    mul_nonneg (mul_nonneg Distribution.productConst_pos.le (Real.rpow_nonneg hC _))
      ENNReal.toReal_nonneg
  calc
    |∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux v j x, invLapGrad j v x⟫|
      ≤ Distribution.productConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} *
          Real.sqrt ((∑ j : Axis, ‖invLapGrad j v‖_{L[2]} ^ 2) +
            ∑ l : Axis, ∑ j : Axis, ‖invLapHess l j v‖_{L[2]} ^ 2) := hpair
    _ ≤ Distribution.productConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} *
          (Real.sqrt (1 + ((2 * π) ^ 2)⁻¹) * ‖v‖_{L[2]}) := by gcongr
    _ = absorbConst * C ^ (1 / 3 : ℝ) * ‖v‖_{L[2]} ^ 2 := by
        unfold absorbConst
        ring

theorem weakThreeBound_of_sub_atRest {v w : Slice} {C : ℝ} (hC : 0 ≤ C)
    (hw : AtRest w) (hb : WeakThreeBound (v - w) C) :
    WeakThreeBound v C := by
  have hae : v - w =ᵐ[dx] v := hw.mono fun x hx => by simp [hx]
  have hcube := (Distribution.weakSize_cube_le hC).mpr (Distribution.torus_cubic.mpr hb)
  rw [Distribution.weakSize_congr hae] at hcube
  exact Distribution.torus_cubic.mp ((Distribution.weakSize_cube_le hC).mp hcube)

/-- Positive continuity neighborhood inside `[s, t]` where `g` stays at least half its value at `r₀`. -/
private theorem exists_subinterval_ge_half {s t r₀ : ℝ} {g : ℝ → ℝ}
    (hst : s < t) (hg_cont : ContinuousOn g (Icc s t))
    (hr₀ : r₀ ∈ Icc s t) (hpos : 0 < g r₀) :
    ∃ a b : ℝ, s ≤ a ∧ a < b ∧ b ≤ t ∧ ∀ r ∈ Icc a b, g r₀ / 2 ≤ g r := by
  have hnhds := (Metric.tendsto_nhds.mp (hg_cont r₀ hr₀)) (g r₀ / 2) (half_pos hpos)
  rw [Filter.Eventually, mem_nhdsWithin] at hnhds
  obtain ⟨U, hU_open, hr₀U, hU_sub⟩ := hnhds
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU_open r₀ hr₀U
  refine ⟨max s (r₀ - η / 2), min t (r₀ + η / 2), le_max_left _ _, ?_, min_le_left _ _, fun r hr => ?_⟩
  · simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨hst, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hr₀.1, hr₀.2]
  · have hrU : r ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : r₀ - η / 2 ≤ r := (le_max_right s _).trans hr.1
      have h2 : r ≤ r₀ + η / 2 := hr.2.trans (min_le_right t _)
      constructor <;> linarith
    have hdist : dist (g r) (g r₀) < g r₀ / 2 :=
      hU_sub ⟨hrU, Icc_subset_Icc (le_max_left _ _) (min_le_left _ _) hr⟩
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]

theorem eq_zero_on_Icc_of_nonpos_integral {s t : ℝ} {g : ℝ → ℝ}
    (hst : s < t) (hg_cont : ContinuousOn g (Icc s t))
    (hg_nonneg : ∀ r ∈ Icc s t, 0 ≤ g r)
    (hint : (∫ r in s..t, g r) ≤ 0) :
    ∀ r ∈ Icc s t, g r = 0 := by
  intro r₀ hr₀
  by_contra hne
  have hpos : 0 < g r₀ := lt_of_le_of_ne (hg_nonneg r₀ hr₀) (Ne.symm hne)
  obtain ⟨a, b, hsa, hab, hbt, hlow_ab⟩ := exists_subinterval_ge_half hst hg_cont hr₀ hpos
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
      simp [smul_eq_mul]; ring
    rw [← hc_eq]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hint_all a b hsa hab.le hbt) hlow_ab
  have hstrict : 0 < (b - a) * (g r₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith

theorem atRest_of_eLpNorm_two_toReal_zero {v : Slice} (hv : MemLp v 2 dx)
    (hz : ‖v‖_{L[2]} = 0) : AtRest v := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hnorm : ‖hv.toLp v‖ = 0 := by rw [Lp.norm_toLp, hz]
  have hzero : hv.toLp v = 0 := norm_eq_zero.mp hnorm
  exact hv.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero Vec 2 dx)

/-- Right-continuity in `L^{3,∞}` produces a small-quasinorm right neighborhood of any resting time. -/
private theorem exists_right_weakThreeBound {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) {s : ℝ} (hs : s ∈ Icc 0 T) (hs_lt : s < T)
    (hs_rest : AtRest (u s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Icc 0 T, s < t ∧ ∀ r ∈ Icc s t, WeakThreeBound (u r) ε := by
  have hev := hw.tendsto s hs ε hε
  rw [Filter.Eventually, mem_nhdsWithin] at hev
  obtain ⟨U, hU_open, hsU, hU_bound⟩ := hev
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open s hsU
  let t : ℝ := min T (s + δ / 2)
  have hst : s < t := lt_min hs_lt (by linarith)
  have htT : t ≤ T := min_le_left _ _
  refine ⟨t, ⟨hs.1.trans hst.le, htT⟩, hst, fun r hr => ?_⟩
  have hrU : r ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hhi : r ≤ s + δ / 2 := hr.2.trans (min_le_right T _)
    constructor <;> linarith [hr.1]
  exact weakThreeBound_of_sub_atRest hε.le hs_rest (hU_bound ⟨hrU, Icc_subset_Icc hs.1 htT hr⟩)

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
  have heps_mul : absorbConst * ε ^ (1 / 3 : ℝ) = 1 / 2 := by
    dsimp only [ε]
    rw [← Real.rpow_mul hbase.le, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp [hpos_a.ne']
  obtain ⟨t, ht_mem, hst, hweak_on⟩ :=
    exists_right_weakThreeBound hw hs hs_lt hs_rest (Real.rpow_pos_of_pos hbase 3)
  refine ⟨t, ht_mem, hst, ?_⟩
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht_mem.2
  have hbal := negative_energy_balance hT hu hw h0 hs.1 hst.le ht_mem.2
  rw [negativeNormSq_of_atRest hs_rest, mul_zero, zero_add] at hbal
  let g : ℝ → ℝ := fun r => ‖u r‖_{L[2]} ^ 2
  have hg_cont : ContinuousOn g (Icc s t) := by
    have hc2 : ContinuousOn (fun r => ‖u r‖_{L[2]}) (Icc 0 T) := by
      simpa only [ENNReal.ofReal_ofNat] using
        continuousOn_eLpNorm_Icc hw (q := 2) (by norm_num) (by norm_num)
    exact ContinuousOn.pow (hc2.mono hsub) 2
  have hg_int : IntervalIntegrable g volume s t :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst.le])
  let D₂ : ℝ → ℝ := fun r => ∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫
  have hD₂_int : IntervalIntegrable D₂ volume s t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hst.le]; exact (continuousOn_flux_invLapGrad hw).mono hsub)
  have hrhs_le : (∫ r in s..t, D₂ r) ≤ (1 / 2 : ℝ) * ∫ r in s..t, g r := by
    have h1 := intervalIntegral.integral_mono_on hst.le hD₂_int (hg_int.const_mul (1 / 2)) fun r hr => by
      have hle := nonlinear_negative_le (h2.1 r (hsub hr)) (hweak_on r hr)
      rw [heps_mul] at hle
      exact (le_abs_self _).trans hle
    rwa [intervalIntegral.integral_const_mul] at h1
  have hE_nonneg : 0 ≤ (1 / 2 : ℝ) * negativeNormSq (u t) :=
    mul_nonneg (by norm_num) (negativeNormSq_nonneg (u t))
  have hzero := eq_zero_on_Icc_of_nonpos_integral hst hg_cont (fun r _ => sq_nonneg _)
    (by linarith [hbal, hrhs_le, hE_nonneg])
  intro r hr
  exact atRest_of_eLpNorm_two_toReal_zero (h2.1 r (hsub hr)) (sq_eq_zero_iff.mp (hzero r hr))

/-- Left-continuity of the resting property via `L²` norm continuity on `[0, T]`. -/
private theorem atRest_of_left_atRest {T s : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) (hs : s ∈ Icc 0 T) (hpos : 0 < s)
    (hleft : ∀ r, 0 ≤ r → r < s → AtRest (u r)) : AtRest (u s) := by
  have h2 := strongOn_two_Icc hw
  have hnorm_cont : ContinuousOn (fun r => ‖u r‖_{L[2]}) (Icc 0 T) := by
    simpa only [ENNReal.ofReal_ofNat] using
      continuousOn_eLpNorm_Icc hw (q := 2) (by norm_num) (by norm_num)
  let seq : ℕ → ℝ := fun n => s * (1 - 1 / ((n : ℝ) + 2))
  have hseq_in (n : ℕ) : seq n ∈ Icc 0 T ∧ seq n < s := by
    have hd : 0 < (n : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hd
    have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hd]; linarith
    have hlt : seq n < s := by dsimp only [seq]; nlinarith
    exact ⟨⟨mul_nonneg hpos.le (by linarith), hlt.le.trans hs.2⟩, hlt⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝[Icc 0 T] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hseq_in n).1⟩
    have h0' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h1.congr fun n => by push_cast; ring
    simpa only [seq, sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h0').const_mul s
  have hlim := (hnorm_cont s hs).tendsto.comp hseq_tendsto
  have hzero_seq (n : ℕ) : ‖u (seq n)‖_{L[2]} = 0 := by
    have hrest : u (seq n) =ᵐ[dx] 0 := hleft (seq n) (hseq_in n).1.1 (hseq_in n).2
    rw [eLpNorm_congr_ae hrest, eLpNorm_zero, ENNReal.toReal_zero]
  have hnorm0 : ‖u s‖_{L[2]} = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (.of_forall fun n => (hzero_seq n).symm))
  exact atRest_of_eLpNorm_two_toReal_zero (h2.1 s hs) hnorm0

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
  have hs_mem : sStar ∈ Icc 0 T := ⟨hs0, hsT⟩
  have hlt_rest : ∀ r, 0 ≤ r → r < sStar → AtRest (u r) := fun r hr0 hr_lt => by
    obtain ⟨s, hsS, hrs⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hr_lt
    exact hsS.2 r ⟨hr0, hrs.le⟩
  have hsStar_rest : AtRest (u sStar) := by
    rcases hs0.eq_or_lt with heq | hpos
    · rwa [← heq]
    · exact atRest_of_left_atRest hw hs_mem hpos hlt_rest
  have hsStar_S : sStar ∈ S := ⟨hs_mem, fun r hr => by
    rcases hr.2.eq_or_lt with rfl | hlt
    · exact hsStar_rest
    · exact hlt_rest r hr.1 hlt⟩
  have hs_eq_T : sStar = T := by
    by_contra hne
    obtain ⟨t₁, ht₁_mem, hst₁, ht₁_rest⟩ :=
      right_extension_atRest hT hu hw h0 hs_mem (lt_of_le_of_ne hsT hne) hsStar_rest
    have ht₁_S : t₁ ∈ S := ⟨ht₁_mem, fun r hr => by
      rcases le_or_gt r sStar with hrs | hrs
      · exact hsStar_S.2 r ⟨hr.1, hrs⟩
      · exact ht₁_rest r ⟨hrs.le, hr.2⟩⟩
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

end

end CriticalNS
