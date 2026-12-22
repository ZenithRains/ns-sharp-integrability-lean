module

public import CriticalNS.Uniqueness.NegativeOperator
public import CriticalNS.Uniqueness.IntervalEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
从有限频率截断的 Ḣ⁻¹ 能量平衡通过 K → ∞ 取极限，建立闭区间 [0, T] 上任意子区间
[s, t] 的精确负阶 Sobolev 能量恒等式 (4.28)。利用紧像上 L² 投影的一致收敛与
H¹ ↪ L⁶ 嵌入直接传递三线性对流配对项的时间连续性与区间积分。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set
open scoped Real ENNReal Topology RealInnerProductSpace

theorem continuousOn_of_tendstoUniformlyOn_seq {K : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) K) (hu : TendstoUniformlyOn F f atTop K) :
    ContinuousOn f K := by
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu) (ε / 3) hε₃).exists
  have hcont := (Metric.tendsto_nhds.mp (hF N t ht)) (ε / 3) hε₃
  filter_upwards [self_mem_nhdsWithin, hcont] with s hsK hsN
  have h1 := hN s hsK
  have h2 := hN t ht
  rw [Real.dist_eq] at h1 h2 hsN ⊢
  have htri : |f s - f t| ≤ |f s - F N s| + |F N s - F N t| + |F N t - f t| := by
    calc
      |f s - f t| = |(f s - F N s) + (F N s - F N t) + (F N t - f t)| := by ring_nf
      _ ≤ |f s - F N s| + |F N s - F N t| + |F N t - f t| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (F N t) (f t)] at htri
  linarith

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
    have hdiff_mem : MemLp (fun x => ‖u τ x - u r x‖) 2 dx := (huτ2.sub hur2).norm
    have hprod_int := hsum_mem.integrable_mul hdiff_mem
    have hmono : (∫ x, ‖Regularity.flux (u τ) j x - Regularity.flux (u r) j x‖ ∂dx) ≤
        ∫ x, (‖u τ x‖ + ‖u r x‖) * ‖u τ x - u r x‖ ∂dx :=
      integral_mono (hflux_τ.sub hflux_r).norm hprod_int hflux_diff_pt
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := dx) Real.HolderConjugate.two_two
      (ae_of_all _ fun x => add_nonneg (norm_nonneg _) (norm_nonneg _))
      (ae_of_all _ fun x => norm_nonneg _)
      (by simpa using hsum_mem) (by simpa using hdiff_mem)
    have hL2_eq (g : Torus → ℝ) (hg : MemLp g 2 dx) :
        (∫ x, g x ^ (2 : ℝ) ∂dx) ^ (1 / (2 : ℝ)) = (eLpNorm g 2 dx).toReal := by
      have hg' : MemLp g (ENNReal.ofReal 2) dx := by simpa using hg
      have hp := lp_rpow_eq_integral zero_lt_two hg'
      simp only [ENNReal.ofReal_ofNat] at hp
      have hn : (∫ x, ‖g x‖ ^ (2 : ℝ) ∂dx) = ∫ x, g x ^ (2 : ℝ) ∂dx :=
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only
          rw [Real.rpow_two, Real.rpow_two, Real.norm_eq_abs, sq_abs])
      rw [← hn, ← hp, one_div, Real.rpow_rpow_inv ENNReal.toReal_nonneg two_ne_zero]
    rw [hL2_eq _ hsum_mem, hL2_eq _ hdiff_mem] at hcs
    have hsum_le : (eLpNorm (fun x => ‖u τ x‖ + ‖u r x‖) 2 dx).toReal ≤ 2 * M₂ := by
      have hne : eLpNorm (fun x => ‖u τ x‖) 2 dx + eLpNorm (fun x => ‖u r x‖) 2 dx ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨huτ2.norm.eLpNorm_ne_top, hur2.norm.eLpNorm_ne_top⟩
      have hadd := ENNReal.toReal_mono hne
        (eLpNorm_add_le (μ := dx) (p := 2)
          (f := fun x => ‖u τ x‖) (g := fun x => ‖u r x‖) (by norm_num))
      rw [ENNReal.toReal_add huτ2.norm.eLpNorm_ne_top hur2.norm.eLpNorm_ne_top,
        eLpNorm_norm _ huτ2.aestronglyMeasurable,
        eLpNorm_norm _ hur2.aestronglyMeasurable] at hadd
      change (eLpNorm (fun x => ‖u τ x‖ + ‖u r x‖) 2 dx).toReal ≤ _ at hadd
      linarith [hM₂ τ hτ, hM₂ r hr]
    change _ ≤ _ * (eLpNorm (fun x => ‖(u τ - u r) x‖) 2 dx).toReal at hcs
    rw [eLpNorm_norm _ (huτ2.sub hur2).aestronglyMeasurable] at hcs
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

/-- 公开版公式 (4.28)：闭区间上任意 0 ≤ s ≤ t ≤ T 的 Ḣ⁻¹ 负阶 Sobolev 能量等式。 -/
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
