module

public import CriticalNS.Uniqueness.WeakTime
public import CriticalNS.Uniqueness.RegularityMomentum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
闭区间 [0, T] 上具有连续弱 L³ 轨迹的弱解演化理论：
1. 对一切 0 < q < 3 的闭区间 L^q 强连续性及一致范数上界；
2. 闭区间逐时刻切片无散性与空间均值守恒（零初值下零频恒为零）；
3. 闭区间上任意固定光滑无散测试场的时间演化公式、单侧导数与截断 Ḣ⁻¹ 能量平衡恒等式。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set UnitAddTorus
open scoped Real ENNReal NNReal Topology ContDiff Convolution RealInnerProductSpace ComplexConjugate

/-! ### 1. 闭区间上的 L^q 强连续性与一致范数界 -/

theorem strongOn_of_continuousWeakThreeOn {J : Set ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn J u) {q : ℝ} (hq : 0 < q) (hs : q < 3) :
    Distribution.StrongOn dx J u (ENNReal.ofReal q) := by
  have hmem (t : ℝ) (ht : t ∈ J) : MemLp (u t) (ENNReal.ofReal q) dx :=
    Distribution.weak_memLp (hw.weakThree t ht) hq hs
  refine ⟨hmem, fun t ht => ?_⟩
  have hA : 0 < 3 / (3 - q) := div_pos (by norm_num) (sub_pos.mpr hs)
  have hpow : Tendsto (fun s => (eLpNorm (u s - u t) (ENNReal.ofReal q) dx).toReal ^ q)
      (𝓝[J] t) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun s =>
      ha.trans_le (Real.rpow_nonneg ENNReal.toReal_nonneg q), fun δ hδ => ?_⟩
    let ε := (δ / (2 * (3 / (3 - q)))) ^ (3 / q)
    have hbase : 0 < δ / (2 * (3 / (3 - q))) := by positivity
    have hε : 0 < ε := Real.rpow_pos_of_pos hbase _
    filter_upwards [self_mem_nhdsWithin, hw.tendsto t ht ε hε] with s hsJ hbound
    have hm_sub : AEStronglyMeasurable (u s - u t) dx :=
      (hw.weakThree s hsJ).aestronglyMeasurable.sub (hw.weakThree t ht).aestronglyMeasurable
    have hfp := (Distribution.finite_volume_power hm_sub
      (Distribution.torus_cubic.mpr hbound) hq hs).2
    refine hfp.trans_lt ?_
    have hcalc : 3 / (3 - q) * ε ^ (q / 3) = δ / 2 := by
      dsimp only [ε]
      rw [← Real.rpow_mul hbase.le,
        show (3 / q) * (q / 3) = (1 : ℝ) by field_simp, Real.rpow_one]
      field_simp [hA.ne']
    rw [hcalc]
    exact half_lt_self hδ
  have hreal : Tendsto (fun s => (eLpNorm (u s - u t) (ENNReal.ofReal q) dx).toReal)
      (𝓝[J] t) (𝓝 0) := by
    have hinv_pos : 0 < q⁻¹ := inv_pos.mpr hq
    have hcont : ContinuousAt (fun x : ℝ => x ^ q⁻¹) 0 :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr hinv_pos)
    have hcomp := hcont.tendsto.comp hpow
    rw [Real.zero_rpow hinv_pos.ne'] at hcomp
    refine hcomp.congr' (Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_def]
    exact Real.rpow_rpow_inv ENNReal.toReal_nonneg hq.ne'
  have henn := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at henn
  refine henn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hsJ
  exact ENNReal.ofReal_toReal ((hmem s hsJ).sub (hmem t ht)).eLpNorm_ne_top

theorem strongOn_mono_exponent {J : Set ℝ} {u : Velocity} {p q : ℝ≥0∞}
    (hu : Distribution.StrongOn dx J u q) (hpq : p ≤ q) :
    Distribution.StrongOn dx J u p :=
  ⟨fun t ht => (hu.1 t ht).mono_exponent hpq, fun t ht =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu.2 t ht)
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hpq)⟩

theorem strongOn_one_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u 1 := by
  simpa only [ENNReal.ofReal_one] using
    strongOn_of_continuousWeakThreeOn hw (q := 1) (by norm_num) (by norm_num)

theorem strongOn_two_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u 2 := by
  simpa only [ENNReal.ofReal_ofNat] using
    strongOn_of_continuousWeakThreeOn hw (q := 2) (by norm_num) (by norm_num)

theorem strongOn_twelve_fifths_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    Distribution.StrongOn dx (Icc 0 T) u (ENNReal.ofReal (12 / 5)) :=
  strongOn_of_continuousWeakThreeOn hw (by norm_num) (by norm_num)

theorem continuousOn_eLpNorm_of_strongOn {J : Set ℝ} {u : Velocity} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hu : Distribution.StrongOn dx J u p) :
    ContinuousOn (fun t => (eLpNorm (u t) p dx).toReal) J := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun s => (eLpNorm (u s - u t) p dx).toReal) (𝓝[J] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.2 t ht)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with s hsJ hst
  let fs := (hu.1 s hsJ).toLp (u s)
  let ft := (hu.1 t ht).toLp (u t)
  have htri : |‖fs‖ - ‖ft‖| ≤ ‖fs - ft‖ := abs_norm_sub_norm_le fs ft
  have hns : ‖fs‖ = (eLpNorm (u s) p dx).toReal := Lp.norm_toLp _ _
  have hnt : ‖ft‖ = (eLpNorm (u t) p dx).toReal := Lp.norm_toLp _ _
  have hnsub : ‖fs - ft‖ = (eLpNorm (u s - u t) p dx).toReal := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
  rw [hns, hnt, hnsub] at htri
  rw [Real.dist_eq]
  exact htri.trans_lt hst

theorem continuousOn_eLpNorm_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) {q : ℝ} (hq : 1 ≤ q) (hs : q < 3) :
    ContinuousOn (fun t => (eLpNorm (u t) (ENNReal.ofReal q) dx).toReal) (Icc 0 T) :=
  continuousOn_eLpNorm_of_strongOn
    (by simpa using ENNReal.ofReal_le_ofReal hq)
    (strongOn_of_continuousWeakThreeOn hw (zero_lt_one.trans_le hq) hs)

theorem exists_bound_Lq_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) {q : ℝ} (hq : 1 ≤ q) (hs : q < 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, (eLpNorm (u t) (ENNReal.ofReal q) dx).toReal ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_eLpNorm_Icc hw hq hs)
  exact ⟨max M 0, le_max_right _ _, fun t ht =>
    (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))⟩

theorem exists_bound_L2_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ t ∈ Icc 0 T, (eLpNorm (u t) 2 dx).toReal ≤ M₂ := by
  simpa only [ENNReal.ofReal_ofNat] using
    exists_bound_Lq_Icc hw (q := 2) (by norm_num) (by norm_num)

theorem exists_bound_L12_5_Icc {T : ℝ} {u : Velocity}
    (hw : ContinuousWeakThreeOn (Icc 0 T) u) :
    ∃ M₁₂ : ℝ, 0 ≤ M₁₂ ∧
      ∀ t ∈ Icc 0 T, (eLpNorm (u t) (ENNReal.ofReal (12 / 5)) dx).toReal ≤ M₁₂ :=
  exists_bound_Lq_Icc hw (by norm_num) (by norm_num)

/-! ### 2. 闭区间上的配对连续性与切片无散性 -/

theorem continuousOn_scalar_pair {J : Set ℝ} {u : Velocity}
    (h1 : Distribution.StrongOn dx J u 1) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) (i : Axis) :
    ContinuousOn (fun t => ∫ x, u t x i * ψ x ∂dx) J := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg (ψ 0)).trans (hC 0 (mem_univ 0))
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun s => (eLpNorm (u s - u t) 1 dx).toReal) (𝓝[J] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.2 t ht)
  have hδ : 0 < ε / (C + 1) := div_pos hε (by positivity)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hδ)] with s hsJ hst
  have hus : Integrable (u s) dx := (h1.1 s hsJ).integrable le_rfl
  have hut : Integrable (u t) dx := (h1.1 t ht).integrable le_rfl
  rw [Real.dist_eq, ← integral_sub (Regularity.integrable_test hus i hψ)
    (Regularity.integrable_test hut i hψ)]
  have hsub_int : Integrable (fun x => ‖(u s - u t) x‖) dx := (hus.sub hut).norm
  have hpt : ∀ x, |(u s x i - u t x i) * ψ x| ≤ C * ‖(u s - u t) x‖ := by
    intro x
    rw [abs_mul, mul_comm]
    refine mul_le_mul (by simpa only [Real.norm_eq_abs] using hC x (mem_univ x)) ?_
      (abs_nonneg _) hC₀
    simpa only [Real.norm_eq_abs, Pi.sub_apply, PiLp.sub_apply] using
      PiLp.norm_apply_le (u s x - u t x) i
  have hle : |∫ x, (u s x i * ψ x - u t x i * ψ x) ∂dx| ≤
      C * ∫ x, ‖(u s - u t) x‖ ∂dx := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hsub_int.const_mul C) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, ← sub_mul]
    exact hpt x
  have hnorm1 : (∫ x, ‖(u s - u t) x‖ ∂dx) = (eLpNorm (u s - u t) 1 dx).toReal := by
    have hm1 : MemLp (u s - u t) (ENNReal.ofReal 1) dx := by
      simpa only [ENNReal.ofReal_one] using (h1.1 s hsJ).sub (h1.1 t ht)
    have hr := lp_rpow_eq_integral zero_lt_one hm1
    simpa only [ENNReal.ofReal_one, Real.rpow_one] using hr.symm
  rw [hnorm1] at hle
  have hmul : (C + 1) * (eLpNorm (u s - u t) 1 dx).toReal < ε :=
    (lt_div_iff₀' (by positivity : (0 : ℝ) < C + 1)).mp hst
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (u s - u t) 1 dx)]

theorem continuousOn_gradient_pair {J : Set ℝ} {u : Velocity}
    (h1 : Distribution.StrongOn dx J u 1) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    ContinuousOn (fun t => ∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) J :=
  (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_scalar_pair h1 (hψ.partialX i) i).congr fun t ht =>
    integral_finsetSum Finset.univ fun i _ =>
      Regularity.integrable_test ((h1.1 t ht).integrable le_rfl) i (hψ.partialX i)

theorem continuousOn_pair {J : Set ℝ} {u : Velocity}
    (h1 : Distribution.StrongOn dx J u 1) {w : Slice} (hw : Fourier.SmoothSlice w) :
    ContinuousOn (fun t => Regularity.pair (u t) w) J :=
  (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_scalar_pair h1 (hw i) i).congr fun t ht =>
    Regularity.pair_sum ((h1.1 t ht).integrable le_rfl) hw

theorem continuousOn_flux_pair {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) {w : Slice} (hw : Fourier.SmoothSlice w) (j : Axis) :
    ContinuousOn (fun t => Regularity.pair (Regularity.flux (u t) j) w) J := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg (w 0)).trans (hC 0 (mem_univ 0))
  have hnorm_cont := continuousOn_eLpNorm_of_strongOn (by norm_num) h2
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hdiff_lim : Tendsto (fun s => (eLpNorm (u s - u t) 2 dx).toReal) (𝓝[J] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2.2 t ht)
  have hprod_lim : Tendsto (fun s => C * (eLpNorm (u s - u t) 2 dx).toReal *
      ((eLpNorm (u s) 2 dx).toReal + (eLpNorm (u t) 2 dx).toReal)) (𝓝[J] t) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (hdiff_lim.const_mul C).mul (Tendsto.add (hnorm_cont t ht) tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin, hprod_lim.eventually (gt_mem_nhds hε)] with s hsJ hst
  have hus : MemLp (u s) (ENNReal.ofReal (2 * 1)) dx := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 s hsJ
  have hut : MemLp (u t) (ENNReal.ofReal (2 * 1)) dx := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 t ht
  have hfs : Integrable (Regularity.flux (u s) j) dx := by
    simpa only [ENNReal.ofReal_one] using
      (Regularity.flux_mem zero_lt_one hus j).integrable (by norm_num)
  have hft : Integrable (Regularity.flux (u t) j) dx := by
    simpa only [ENNReal.ofReal_one] using
      (Regularity.flux_mem zero_lt_one hut j).integrable (by norm_num)
  rw [Real.dist_eq, ← Regularity.pair_sub hfs hft hw]
  unfold Regularity.pair
  rw [← Real.norm_eq_abs]
  have hsub2 : MemLp (u s - u t) 2 dx := (h2.1 s hsJ).sub (h2.1 t ht)
  have hhpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs1 : (∫ x, ‖(u s - u t) x‖ * ‖u s x‖ ∂dx) ≤
      (eLpNorm (u s - u t) 2 dx).toReal * (eLpNorm (u s) 2 dx).toReal := by
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := dx) hhpq
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
      (by simpa using hsub2.norm) (by simpa using (h2.1 s hsJ).norm)
    have h1 := lp_rpow_eq_integral (by norm_num : (0 : ℝ) < 2)
      (by simpa using hsub2 : MemLp (u s - u t) (ENNReal.ofReal 2) dx)
    have h2' := lp_rpow_eq_integral (by norm_num : (0 : ℝ) < 2)
      (by simpa using h2.1 s hsJ : MemLp (u s) (ENNReal.ofReal 2) dx)
    simp only [ENNReal.ofReal_ofNat, Pi.sub_apply] at h1 h2'
    rw [← h1, ← h2', one_div, Real.rpow_rpow_inv ENNReal.toReal_nonneg (by norm_num),
      Real.rpow_rpow_inv ENNReal.toReal_nonneg (by norm_num)] at hh
    simpa only [Pi.sub_apply] using hh
  have hcs2 : (∫ x, ‖(u s - u t) x‖ * ‖u t x‖ ∂dx) ≤
      (eLpNorm (u s - u t) 2 dx).toReal * (eLpNorm (u t) 2 dx).toReal := by
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := dx) hhpq
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
      (by simpa using hsub2.norm) (by simpa using (h2.1 t ht).norm)
    have h1 := lp_rpow_eq_integral (by norm_num : (0 : ℝ) < 2)
      (by simpa using hsub2 : MemLp (u s - u t) (ENNReal.ofReal 2) dx)
    have h2' := lp_rpow_eq_integral (by norm_num : (0 : ℝ) < 2)
      (by simpa using h2.1 t ht : MemLp (u t) (ENNReal.ofReal 2) dx)
    simp only [ENNReal.ofReal_ofNat, Pi.sub_apply] at h1 h2'
    rw [← h1, ← h2', one_div, Real.rpow_rpow_inv ENNReal.toReal_nonneg (by norm_num),
      Real.rpow_rpow_inv ENNReal.toReal_nonneg (by norm_num)] at hh
    simpa only [Pi.sub_apply] using hh
  have hint1 : Integrable (fun x => ‖(u s - u t) x‖ * ‖u s x‖) dx :=
    hsub2.norm.integrable_mul (h2.1 s hsJ).norm
  have hint2 : Integrable (fun x => ‖(u s - u t) x‖ * ‖u t x‖) dx :=
    hsub2.norm.integrable_mul (h2.1 t ht).norm
  have hpt : ∀ x, ‖⟪(Regularity.flux (u s) j - Regularity.flux (u t) j) x, w x⟫‖ ≤
      C * (‖(u s - u t) x‖ * ‖u s x‖ + ‖(u s - u t) x‖ * ‖u t x‖) := by
    intro x
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul (hC x (mem_univ x)) ?_ (norm_nonneg _) hC₀
    have hid : (Regularity.flux (u s) j - Regularity.flux (u t) j) x =
        (u s x j - u t x j) • u s x + u t x j • (u s x - u t x) := by
      ext i
      change u s x j * u s x i - u t x j * u t x i =
        (u s x j - u t x j) * u s x i + u t x j * (u s x i - u t x i)
      ring
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le ((u s - u t) x) j) (norm_nonneg _)
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u t x) j) (norm_nonneg _)
  have hint12 : Integrable
      (fun x => ‖(u s - u t) x‖ * ‖u s x‖ + ‖(u s - u t) x‖ * ‖u t x‖) dx :=
    hint1.add hint2
  have hbound : ‖∫ x, ⟪(Regularity.flux (u s) j - Regularity.flux (u t) j) x, w x⟫ ∂dx‖ ≤
      C * (eLpNorm (u s - u t) 2 dx).toReal *
        ((eLpNorm (u s) 2 dx).toReal + (eLpNorm (u t) 2 dx).toReal) := by
    refine (norm_integral_le_of_norm_le (hint12.const_mul C)
      (ae_of_all _ hpt)).trans ?_
    rw [integral_const_mul, integral_add hint1 hint2]
    calc
      C * ((∫ x, ‖(u s - u t) x‖ * ‖u s x‖ ∂dx) + ∫ x, ‖(u s - u t) x‖ * ‖u t x‖ ∂dx) ≤
          C * ((eLpNorm (u s - u t) 2 dx).toReal * (eLpNorm (u s) 2 dx).toReal +
            (eLpNorm (u s - u t) 2 dx).toReal * (eLpNorm (u t) 2 dx).toReal) :=
        mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) hC₀
      _ = _ := by ring
  exact hbound.trans_lt hst

theorem continuousOn_directionalPair_sum {J : Set ℝ} {u : Velocity}
    (h2 : Distribution.StrongOn dx J u 2) {w : Slice} (hw : Fourier.SmoothSlice w) :
    ContinuousOn (fun r => ∑ j : Axis, Regularity.directionalPair (u r) w j) J := by
  have h1 : Distribution.StrongOn dx J u 1 := strongOn_mono_exponent h2 (by norm_num)
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (continuousOn_pair h1 (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw j) j)).add
    (continuousOn_flux_pair h2 (Fourier.smooth_partialSlice hw j) j)

private theorem bumpSeq_normed_zero_of_abs_ge (n : ℕ) {c r : ℝ}
    (hr : (Regularity.bumpSeq n).rOut ≤ |c - r|) :
    (Regularity.bumpSeq n).normed volume (c - r) = 0 := by
  apply Function.notMem_support.mp
  rw [(Regularity.bumpSeq n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
  exact not_lt.mpr hr

private theorem eqOn_Icc_of_eqOn_Ioo {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : EqOn f g (Ioo 0 T)) : EqOn f g (Icc 0 T) := by
  intro t ht
  have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
  have : (𝓝[Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hf_lim : Tendsto f (𝓝[Ioo 0 T] t) (𝓝 (f t)) := (hf t ht).mono Ioo_subset_Icc_self
  have hg_lim : Tendsto g (𝓝[Ioo 0 T] t) (𝓝 (g t)) := (hg t ht).mono Ioo_subset_Icc_self
  exact tendsto_nhds_unique hf_lim
    (hg_lim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => (hfg hs).symm))

private theorem smooth_time_scalar_test_on {I K : Set ℝ} {f : ℝ → ℝ} {ψ : Torus → ℝ}
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hKI : K ⊆ I) (hf0 : ∀ t ∉ K, f t = 0)
    (hψ : SmoothScalar ψ) :
    Test I (fun t x => f t * ψ x) :=
  ⟨(hf.comp contDiff_fst).mul (ContDiff.comp (g := fun y => ψ (project y)) hψ contDiff_snd),
    K, hK, hKI, fun t ht x => by simp [hf0 t ht]⟩

theorem solenoidal_slice_Icc_of_strongOn {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (h1 : Distribution.StrongOn dx (Icc 0 T) u 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 := by
  let P : ℝ → ℝ := fun r => ∫ x, ∑ i, u r x i * partialX i ψ x ∂dx
  have hP_cont : ContinuousOn P (Icc 0 T) := continuousOn_gradient_pair h1 hψ
  let P_ext : ℝ → ℝ := fun r => P (projIcc 0 T hT.le r)
  have hP_ext_cont : Continuous P_ext :=
    hP_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r => (projIcc 0 T hT.le r).2
  have hP_Ioo : ∀ t₀ ∈ Ioo 0 T, P t₀ = 0 := by
    intro t₀ ht₀
    have hδ : 0 < min t₀ (T - t₀) := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
    have hrOut : Tendsto (fun n => (Regularity.bumpSeq n).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev : ∀ᶠ n in atTop,
        ((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] P_ext) t₀ = 0 := by
      filter_upwards [hrOut.eventually (gt_mem_nhds hδ)] with n hn
      let α : ℝ → ℝ := fun r => (Regularity.bumpSeq n).normed volume (t₀ - r)
      let K : Set ℝ := Icc (t₀ - (Regularity.bumpSeq n).rOut) (t₀ + (Regularity.bumpSeq n).rOut)
      have hα_avg : Regularity.average α := Regularity.bump_average (Regularity.bumpSeq n) t₀
      have hK_sub : K ⊆ Ioo 0 T := by
        intro r hr
        exact ⟨by linarith [hr.1, lt_of_lt_of_le hn (min_le_left _ _)],
          by linarith [hr.2, lt_of_lt_of_le hn (min_le_right _ _)]⟩
      have hα0 : ∀ r ∉ K, α r = 0 := by
        intro r hr
        apply bumpSeq_normed_zero_of_abs_ge
        by_contra hlt
        have habs := abs_lt.mp (not_le.mp hlt)
        exact hr ⟨by linarith, by linarith⟩
      obtain ⟨hi, hz⟩ := hu.div_free _ (smooth_time_scalar_test_on hα_avg.1 isCompact_Icc hK_sub hα0 hψ)
      unfold timeSpace at hi hz
      rw [integral_prod _ hi] at hz
      rw [Regularity.bump_value]
      change (∫ r, α r * P_ext r) = 0
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo 0 T) (fun r hr => by rw [hα0 r (fun hk => hr (hK_sub hk)), zero_mul])]
      refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)).trans hz
      have hr_icc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
      dsimp only [P_ext, P]
      rw [projIcc_of_mem hT.le hr_icc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [divPair, Fourier.partialX_const_mul hψ, Finset.mul_sum, mul_left_comm (α r)]
    have hlim := Regularity.tendsto_bump hP_ext_cont t₀
    have hval : P_ext t₀ = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    simpa only [P_ext, projIcc_of_mem hT.le (Ioo_subset_Icc_self ht₀)] using hval
  exact eqOn_Icc_of_eqOn_Ioo hT hP_cont continuousOn_const (fun r hr => hP_Ioo r hr) ht

theorem solenoidal_slice_Icc {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {t : ℝ} (ht : t ∈ Icc 0 T) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 :=
  solenoidal_slice_Icc_of_strongOn hT hu (strongOn_one_Icc hw) ht hψ

/-! ### 3. 无散测试场在 [0, T] 上的演化公式、空间均值守恒与截断 Ḣ⁻¹ 能量恒等式 -/

private theorem momentum_product_smooth (u : Velocity) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : Slice} (hw : Fourier.SmoothSlice w) (t : ℝ) (x : Torus) :
    momentumPair u (fun s y => ψ s • w y) (t, x) =
      deriv ψ t * ⟪u t x, w x⟫ + ψ t * ∑ j, Regularity.directionalValue (u t) w j x := by
  have hd (i : Axis) : deriv (fun s => ψ s * w x i) t = deriv ψ t * w x i :=
    (((hψ.differentiable (by simp)) t).hasDerivAt.mul_const _).deriv
  simp only [momentumPair, PiLp.smul_apply, smul_eq_mul, hd, laplacianX,
    Fourier.partialX_const_mul (hw _), Fourier.partialX_const_mul ((hw _).partialX _),
    Regularity.directionalValue, Regularity.inner_coords, Fourier.partialSlice_apply,
    show ∀ (f : Slice) (j : Axis) (x : Torus), Regularity.flux f j x = f x j • f x from
      fun _ _ _ => rfl]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => u t x i * partialX j (partialX j (fun y => w y i)) x +
      (u t x j * u t x i) * partialX j (fun y => w y i) x)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)

private theorem momentum_integral_smooth {u : Velocity} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : Slice} (hw : Fourier.SmoothSlice w) (t : ℝ) (hf : Integrable (u t) dx)
    (hi : ∀ j, Integrable (Regularity.flux (u t) j) dx) :
    (∫ x, momentumPair u (fun s y => ψ s • w y) (t, x) ∂dx) =
      deriv ψ t * Regularity.pair (u t) w + ψ t * ∑ j, Regularity.directionalPair (u t) w j := by
  have h₁ (j : Axis) :=
    Regularity.integrable_pair hf (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw j) j)
  have h₂ (j : Axis) :=
    Regularity.integrable_pair (hi j) (Fourier.smooth_partialSlice hw j)
  have h₃ (j : Axis) : Integrable (Regularity.directionalValue (u t) w j) dx := (h₁ j).add (h₂ j)
  simp_rw [momentum_product_smooth u hψ hw]
  rw [integral_add ((Regularity.integrable_pair hf hw).const_mul _)
      ((integrable_finsetSum _ (fun j _ => h₃ j)).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ (fun j _ => h₃ j)]
  congr 2
  exact Finset.sum_congr rfl fun j _ => integral_add (h₁ j) (h₂ j)

private theorem contDiff_primitive_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun r => ∫ τ in (0 : ℝ)..r, g τ) := by
  let Ψ : ℝ → ℝ := fun r => ∫ τ in (0 : ℝ)..r, g τ
  have hderiv (r : ℝ) : HasDerivAt Ψ (g r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable 0 r)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 r))
      hg.continuous.continuousAt
  have hdiff : Differentiable ℝ Ψ := fun r => (hderiv r).differentiableAt
  have hdeq : deriv Ψ = g := funext fun r => (hderiv r).deriv
  refine contDiff_infty.mpr fun m => ?_
  induction m with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ m _ =>
    rw [Nat.cast_add, Nat.cast_one]
    exact show ContDiff ℝ ((m : ℕ∞ω) + 1) Ψ from
      contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hdeq ▸ hg.of_le (by simp)⟩

private theorem test_vector_on {I K : Set ℝ} {ψ : ℝ → ℝ} {w : Slice}
    (hψ : ContDiff ℝ ∞ ψ) (hK : IsCompact K) (hKI : K ⊆ I) (hψ0 : ∀ t ∉ K, ψ t = 0)
    (hw : Fourier.SmoothSlice w) :
    Test I (fun t x => ψ t • w x) :=
  ⟨(hψ.comp contDiff_fst).smul (hw.contDiff.comp contDiff_snd),
    K, hK, hKI, fun t ht x => by simp [hψ0 t ht]⟩

theorem solenoidal_pair_evolution_of_strongOn {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (h2 : Distribution.StrongOn dx (Icc 0 T) u 2)
    {w : Slice} (hw : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Regularity.pair (u t) w - Regularity.pair (u s) w =
      ∫ r in s..t, ∑ j : Axis, Regularity.directionalPair (u r) w j := by
  have h1 : Distribution.StrongOn dx (Icc 0 T) u 1 := strongOn_mono_exponent h2 (by norm_num)
  let A : ℝ → ℝ := fun r => Regularity.pair (u r) w
  let B : ℝ → ℝ := fun r => ∑ j : Axis, Regularity.directionalPair (u r) w j
  have hA_cont : ContinuousOn A (Icc 0 T) := continuousOn_pair h1 hw
  have hB_cont : ContinuousOn B (Icc 0 T) := continuousOn_directionalPair_sum h2 hw
  let A_ext : ℝ → ℝ := fun r => A (projIcc 0 T hT.le r)
  let B_ext : ℝ → ℝ := fun r => B (projIcc 0 T hT.le r)
  have hA_ext : Continuous A_ext :=
    hA_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r => (projIcc 0 T hT.le r).2
  have hB_ext : Continuous B_ext :=
    hB_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r => (projIcc 0 T hT.le r).2
  have h_open : ∀ {a b : ℝ}, 0 < a → a < b → b < T →
      A b - A a = ∫ r in a..b, B r := by
    intro a b ha hab hbT
    have hδ : 0 < min (a / 2) (min ((b - a) / 2) ((T - b) / 2)) :=
      lt_min (half_pos ha) (lt_min (half_pos (sub_pos.mpr hab)) (half_pos (sub_pos.mpr hbT)))
    have hrOut : Tendsto (fun n => (Regularity.bumpSeq n).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    let α (n : ℕ) (τ : ℝ) : ℝ := (Regularity.bumpSeq n).normed volume (a - τ)
    let β (n : ℕ) (τ : ℝ) : ℝ := (Regularity.bumpSeq n).normed volume (b - τ)
    let Ψ (n : ℕ) (r : ℝ) : ℝ := ∫ τ in (0 : ℝ)..r, (α n τ - β n τ)
    let K : Set ℝ := Icc (a / 2) ((b + T) / 2)
    have hK_sub : K ⊆ Ioo 0 T := by
      intro r hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hα_avg (n : ℕ) : Regularity.average (α n) :=
      Regularity.bump_average (Regularity.bumpSeq n) a
    have hβ_avg (n : ℕ) : Regularity.average (β n) :=
      Regularity.bump_average (Regularity.bumpSeq n) b
    have hΨ_smooth (n : ℕ) : ContDiff ℝ ∞ (Ψ n) :=
      contDiff_primitive_zero ((hα_avg n).1.sub (hβ_avg n).1)
    have hΨ_deriv (n : ℕ) (r : ℝ) : deriv (Ψ n) r = α n r - β n r := by
      have hg : Continuous (fun τ => α n τ - β n τ) := ((hα_avg n).1.sub (hβ_avg n).1).continuous
      exact (intervalIntegral.integral_hasDerivAt_right
        (hg.intervalIntegrable 0 r)
        (hg.stronglyMeasurableAtFilter volume (𝓝 r))
        hg.continuousAt).deriv
    have hα_int (n : ℕ) : Integrable (α n) volume :=
      (hα_avg n).1.continuous.integrable_of_hasCompactSupport (hα_avg n).2.1
    have hβ_int (n : ℕ) : Integrable (β n) volume :=
      (hβ_avg n).1.continuous.integrable_of_hasCompactSupport (hβ_avg n).2.1
    have hΨ_props : ∀ᶠ n in atTop,
        (∀ r ∉ K, Ψ n r = 0) ∧ (∀ r ∉ K, deriv (Ψ n) r = 0) ∧
        (∀ r, 0 ≤ Ψ n r ∧ Ψ n r ≤ 1) ∧
        (∀ r, a + (Regularity.bumpSeq n).rOut ≤ r → r ≤ b - (Regularity.bumpSeq n).rOut →
          Ψ n r = 1) ∧
        (∀ r, r ≤ a - (Regularity.bumpSeq n).rOut ∨ b + (Regularity.bumpSeq n).rOut ≤ r →
          Ψ n r = 0) := by
      filter_upwards [hrOut.eventually (gt_mem_nhds hδ)] with n hn
      let rn := (Regularity.bumpSeq n).rOut
      have hrn_pos : 0 < rn := (Regularity.bumpSeq n).rOut_pos
      have hrn1 : rn < a / 2 := lt_of_lt_of_le hn (min_le_left _ _)
      have hrn2 : rn < (b - a) / 2 :=
        lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_left _ _))
      have hrn3 : rn < (T - b) / 2 :=
        lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_right _ _))
      have hα0 (τ : ℝ) (hτ : rn ≤ |a - τ|) : α n τ = 0 :=
        bumpSeq_normed_zero_of_abs_ge n hτ
      have hβ0 (τ : ℝ) (hτ : rn ≤ |b - τ|) : β n τ = 0 :=
        bumpSeq_normed_zero_of_abs_ge n hτ
      have h_out : ∀ r, r ≤ a - rn ∨ b + rn ≤ r → Ψ n r = 0 := by
        intro r hr
        rcases hr with hleft | hright
        · have hzero : ∀ τ ∈ uIcc 0 r, α n τ - β n τ = 0 := by
            intro τ hτ
            have hτ_max : τ ≤ max 0 r := hτ.2.trans (by simp)
            have h1 : rn ≤ |a - τ| := by
              rw [abs_of_nonneg (by linarith [max_le (by linarith : 0 ≤ a - rn) hleft])]
              linarith [max_le (by linarith : 0 ≤ a - rn) hleft]
            have h2 : rn ≤ |b - τ| := by
              rw [abs_of_nonneg (by linarith [max_le (by linarith : 0 ≤ a - rn) hleft])]
              linarith [max_le (by linarith : 0 ≤ a - rn) hleft]
            rw [hα0 τ h1, hβ0 τ h2, sub_self]
          dsimp only [Ψ]
          rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
        · have hr0 : 0 ≤ r := by linarith
          dsimp only [Ψ]
          rw [intervalIntegral.integral_sub (hα_int n).intervalIntegrable
            (hβ_int n).intervalIntegrable,
            intervalIntegral.integral_of_le hr0, intervalIntegral.integral_of_le hr0,
            MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun τ hτ => by
              apply hα0
              by_contra hlt
              have habs := abs_lt.mp (not_le.mp hlt)
              exact hτ ⟨by linarith, by linarith⟩),
            MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun τ hτ => by
              apply hβ0
              by_contra hlt
              have habs := abs_lt.mp (not_le.mp hlt)
              exact hτ ⟨by linarith, by linarith⟩),
            (hα_avg n).2.2.2, (hβ_avg n).2.2.2, sub_self]
      have h_mid : ∀ r, a + rn ≤ r → r ≤ b - rn → Ψ n r = 1 := by
        intro r hra hrb
        have hr0 : 0 ≤ r := by linarith
        dsimp only [Ψ]
        rw [intervalIntegral.integral_sub (hα_int n).intervalIntegrable
          (hβ_int n).intervalIntegrable,
          intervalIntegral.integral_of_le hr0, intervalIntegral.integral_of_le hr0,
          MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun τ hτ => by
            apply hα0
            by_contra hlt
            have habs := abs_lt.mp (not_le.mp hlt)
            exact hτ ⟨by linarith, by linarith⟩),
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun τ hτ => by
            apply hβ0
            rw [abs_of_nonneg (by linarith [hτ.2])]
            linarith [hτ.2]),
          (hα_avg n).2.2.2, sub_zero]
      have h_bounds : ∀ r, 0 ≤ Ψ n r ∧ Ψ n r ≤ 1 := by
        intro r
        by_cases hr0 : r ≤ 0
        · rw [h_out r (Or.inl (by linarith))]
          exact ⟨le_rfl, zero_le_one⟩
        have hr0' : 0 < r := not_le.mp hr0
        dsimp only [Ψ]
        rw [intervalIntegral.integral_sub (hα_int n).intervalIntegrable
          (hβ_int n).intervalIntegrable,
          intervalIntegral.integral_of_le hr0'.le, intervalIntegral.integral_of_le hr0'.le]
        have hIα_0 : 0 ≤ ∫ τ in Ioc 0 r, α n τ :=
          setIntegral_nonneg measurableSet_Ioc fun τ _ => (hα_avg n).2.2.1 τ
        have hIα_1 : (∫ τ in Ioc 0 r, α n τ) ≤ 1 :=
          (setIntegral_le_integral (hα_int n) (ae_of_all _ (hα_avg n).2.2.1)).trans_eq
            (hα_avg n).2.2.2
        have hIβ_0 : 0 ≤ ∫ τ in Ioc 0 r, β n τ :=
          setIntegral_nonneg measurableSet_Ioc fun τ _ => (hβ_avg n).2.2.1 τ
        have hIβ_1 : (∫ τ in Ioc 0 r, β n τ) ≤ 1 :=
          (setIntegral_le_integral (hβ_int n) (ae_of_all _ (hβ_avg n).2.2.1)).trans_eq
            (hβ_avg n).2.2.2
        by_cases hrb : r ≤ b - rn
        · have hβ_zero : (∫ τ in Ioc 0 r, β n τ) = 0 :=
            MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => by
              apply hβ0
              rw [abs_of_nonneg (by linarith [hτ.2])]
              linarith [hτ.2]
          rw [hβ_zero, sub_zero]
          exact ⟨hIα_0, hIα_1⟩
        · have hrb' : b - rn < r := not_le.mp hrb
          have hα_one : (∫ τ in Ioc 0 r, α n τ) = 1 := by
            rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun τ hτ => by
              apply hα0
              by_contra hlt
              have habs := abs_lt.mp (not_le.mp hlt)
              exact hτ ⟨by linarith, by linarith⟩)]
            exact (hα_avg n).2.2.2
          rw [hα_one]
          exact ⟨by linarith, by linarith⟩
      have hK_Ψ : ∀ r ∉ K, Ψ n r = 0 := by
        intro r hr
        apply h_out
        by_cases hl : r < a / 2
        · exact Or.inl (by linarith)
        · have hgt : (b + T) / 2 < r := lt_of_not_ge fun hge => hr ⟨not_lt.mp hl, hge⟩
          exact Or.inr (by linarith)
      have hK_dΨ : ∀ r ∉ K, deriv (Ψ n) r = 0 := by
        intro r hr
        rw [hΨ_deriv]
        by_cases hl : r < a / 2
        · rw [hα0 r (by rw [abs_of_nonneg (by linarith)]; linarith),
            hβ0 r (by rw [abs_of_nonneg (by linarith)]; linarith), sub_self]
        · have hgt : (b + T) / 2 < r := lt_of_not_ge fun hge => hr ⟨not_lt.mp hl, hge⟩
          rw [hα0 r (by rw [abs_of_nonpos (by linarith)]; linarith),
            hβ0 r (by rw [abs_of_nonpos (by linarith)]; linarith), sub_self]
      exact ⟨hK_Ψ, hK_dΨ, h_bounds, h_mid, h_out⟩
    have heq_ev : ∀ᶠ n in atTop,
        (((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A_ext) a -
          ((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A_ext) b) +
          (∫ r, Ψ n r * B_ext r) = 0 := by
      filter_upwards [hΨ_props] with n ⟨hK_Ψ, hK_dΨ, _, _, _⟩
      have htest := test_vector_on (hΨ_smooth n) isCompact_Icc hK_sub hK_Ψ hw
      have hsol := Regularity.test_solenoidal (Ψ n) hw hd
      obtain ⟨hi, hz⟩ := hu.momentum _ htest hsol
      unfold timeSpace at hi hz
      rw [integral_prod _ hi] at hz
      have h_inner : ∀ r ∈ Ioo 0 T,
          (∫ x, momentumPair u (fun s y => Ψ n s • w y) (r, x) ∂dx) =
            deriv (Ψ n) r * A_ext r + Ψ n r * B_ext r := by
        intro r hr
        have hr_icc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
        have hur2 : MemLp (u r) (ENNReal.ofReal (2 * 1)) dx := by
          simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 r hr_icc
        have hur_int : Integrable (u r) dx := (h1.1 r hr_icc).integrable le_rfl
        have hflux_int (j : Axis) : Integrable (Regularity.flux (u r) j) dx := by
          simpa only [ENNReal.ofReal_one] using
            (Regularity.flux_mem zero_lt_one hur2 j).integrable (by norm_num)
        rw [momentum_integral_smooth (hΨ_smooth n) hw r hur_int hflux_int]
        simp only [A_ext, B_ext, A, B, projIcc_of_mem hT.le hr_icc]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_inner] at hz
      have hαA : Integrable (fun r => α n r * A_ext r) volume :=
        ((hα_avg n).1.continuous.mul hA_ext).integrable_of_hasCompactSupport
          (hα_avg n).2.1.mul_right
      have hβA : Integrable (fun r => β n r * A_ext r) volume :=
        ((hβ_avg n).1.continuous.mul hA_ext).integrable_of_hasCompactSupport
          (hβ_avg n).2.1.mul_right
      have hdΨ_int : Integrable (fun r => deriv (Ψ n) r * A_ext r) volume := by
        have heq_sub : (fun r => deriv (Ψ n) r * A_ext r) =
            fun r => α n r * A_ext r - β n r * A_ext r := by
          funext r
          rw [hΨ_deriv, sub_mul]
        rw [heq_sub]
        exact hαA.sub hβA
      have hΨ_cs : HasCompactSupport (Ψ n) :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          (fun r hr => by by_contra hnot; exact hr (hK_Ψ r hnot))
      have hΨB_int : Integrable (fun r => Ψ n r * B_ext r) volume :=
        ((hΨ_smooth n).continuous.mul hB_ext).integrable_of_hasCompactSupport
          hΨ_cs.mul_right
      rw [integral_add hdΨ_int.integrableOn hΨB_int.integrableOn,
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
          rw [hK_dΨ r (fun hk => hr (hK_sub hk)), zero_mul]),
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
          rw [hK_Ψ r (fun hk => hr (hK_sub hk)), zero_mul])] at hz
      have hconv : (∫ r, deriv (Ψ n) r * A_ext r) =
          ((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A_ext) a -
          ((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A_ext) b := by
        simp_rw [hΨ_deriv, sub_mul]
        rw [integral_sub hαA hβA, Regularity.bump_value, Regularity.bump_value]
      rwa [← hconv]
    have hlim1 : Tendsto (fun n =>
        ((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A_ext) a -
        ((Regularity.bumpSeq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A_ext) b)
        atTop (𝓝 (A_ext a - A_ext b)) :=
      (Regularity.tendsto_bump hA_ext a).sub (Regularity.tendsto_bump hA_ext b)
    obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_ext.continuousOn
    have hMB₀ : 0 ≤ MB := (norm_nonneg (B_ext 0)).trans (hMB 0 ⟨le_rfl, hT.le⟩)
    let bound : ℝ → ℝ := (Icc 0 T).indicator (fun _ => MB)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hae_ne : ∀ᵐ r : ℝ ∂volume, r ≠ a ∧ r ≠ b := by
      have ha_ae : ∀ᵐ r : ℝ ∂volume, r ≠ a := ae_iff.mpr (by simp)
      have hb_ae : ∀ᵐ r : ℝ ∂volume, r ≠ b := ae_iff.mpr (by simp)
      exact ha_ae.and hb_ae
    have hlim2 : Tendsto (fun n => ∫ r, Ψ n r * B_ext r) atTop
        (𝓝 (∫ r, (Ioc a b).indicator B_ext r)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
        (Eventually.of_forall fun n => ((hΨ_smooth n).continuous.mul hB_ext).aestronglyMeasurable)
        ?_ hbound_int ?_
      · filter_upwards [hΨ_props] with n ⟨hK_Ψ, _, h_bounds, _, _⟩
        exact ae_of_all _ fun r => by
          by_cases hrK : r ∈ K
          · have hr_icc : r ∈ Icc 0 T := Ioo_subset_Icc_self (hK_sub hrK)
            dsimp only [bound]
            rw [indicator_of_mem hr_icc, norm_mul, Real.norm_of_nonneg (h_bounds r).1]
            exact (mul_le_mul_of_nonneg_right (h_bounds r).2 (norm_nonneg _)).trans
              (by simpa only [one_mul] using hMB r hr_icc)
          · rw [hK_Ψ r hrK, zero_mul, norm_zero]
            dsimp only [bound]
            by_cases hr_icc : r ∈ Icc 0 T
            · rw [indicator_of_mem hr_icc]
              exact hMB₀
            · rw [indicator_of_notMem hr_icc]
      · filter_upwards [hae_ne] with r hr_ne
        obtain ⟨hra, hrb⟩ := hr_ne
        by_cases hrab : r ∈ Ioo a b
        · have h_ind : (Ioc a b).indicator B_ext r = B_ext r :=
            indicator_of_mem (s := Ioc a b) ⟨hrab.1, hrab.2.le⟩ B_ext
          rw [h_ind]
          have hgap : 0 < min (r - a) (b - r) :=
            lt_min (sub_pos.mpr hrab.1) (sub_pos.mpr hrab.2)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hΨ_props, hrOut.eventually (gt_mem_nhds hgap)] with n ⟨_, _, _, h_mid, _⟩ hn
          have h1 : a + (Regularity.bumpSeq n).rOut ≤ r := by
            linarith [lt_of_lt_of_le hn (min_le_left _ _)]
          have h2 : r ≤ b - (Regularity.bumpSeq n).rOut := by
            linarith [lt_of_lt_of_le hn (min_le_right _ _)]
          rw [h_mid r h1 h2, one_mul]
        · have h_not_ioc : r ∉ Ioc a b := by
            intro hmem
            rcases hmem.2.lt_or_eq with hlt | heq
            · exact hrab ⟨hmem.1, hlt⟩
            · exact hrb heq
          rw [indicator_of_notMem h_not_ioc]
          have h_out_r : r < a ∨ b < r := by
            rcases lt_trichotomy r a with hlt | rfl | hgt
            · exact Or.inl hlt
            · exact (hra rfl).elim
            · rcases lt_trichotomy r b with hltb | rfl | hgtb
              · exact (hrab ⟨hgt, hltb⟩).elim
              · exact (hrb rfl).elim
              · exact Or.inr hgtb
          refine tendsto_const_nhds.congr' ?_
          rcases h_out_r with hl | hr
          · filter_upwards [hΨ_props,
              hrOut.eventually (gt_mem_nhds (sub_pos.mpr hl))] with n ⟨_, _, _, _, h_out⟩ hn
            rw [h_out r (Or.inl (by linarith)), zero_mul]
          · filter_upwards [hΨ_props,
              hrOut.eventually (gt_mem_nhds (sub_pos.mpr hr))] with n ⟨_, _, _, _, h_out⟩ hn
            rw [h_out r (Or.inr (by linarith)), zero_mul]
    have hsum_zero : (A_ext a - A_ext b) + ∫ r, (Ioc a b).indicator B_ext r = 0 :=
      tendsto_nhds_unique (hlim1.add hlim2)
        (tendsto_const_nhds.congr' (heq_ev.mono fun _ h => h.symm))
    have ha_icc : a ∈ Icc 0 T := ⟨ha.le, (hab.trans hbT).le⟩
    have hb_icc : b ∈ Icc 0 T := ⟨(ha.trans hab).le, hbT.le⟩
    have hAa : A_ext a = A a := by simp [A_ext, projIcc_of_mem hT.le ha_icc]
    have hAb : A_ext b = A b := by simp [A_ext, projIcc_of_mem hT.le hb_icc]
    have hB_int : (∫ r, (Ioc a b).indicator B_ext r) = ∫ r in a..b, B r := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hab.le]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hab.le] at hr
      have hr_icc : r ∈ Icc 0 T := ⟨ha.le.trans hr.1, hr.2.trans hbT.le⟩
      simp [B_ext, projIcc_of_mem hT.le hr_icc]
    rw [hAa, hAb, hB_int] at hsum_zero
    linarith
  let t₀ : ℝ := T / 2
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  let G : ℝ → ℝ := fun τ => ∫ r in t₀..τ, B_ext r
  have hG_deriv (τ : ℝ) : HasDerivAt G (B_ext τ) τ :=
    intervalIntegral.integral_hasDerivAt_right
      (hB_ext.intervalIntegrable t₀ τ)
      (hB_ext.stronglyMeasurableAtFilter volume (𝓝 τ))
      hB_ext.continuousAt
  have hG_cont : Continuous G := Differentiable.continuous fun τ => (hG_deriv τ).differentiableAt
  have hAG_Ioo : EqOn (fun τ => A τ - A t₀) G (Ioo 0 T) := by
    intro τ hτ
    have hG_eq : G τ = ∫ r in t₀..τ, B r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr_icc : r ∈ Icc 0 T :=
        uIcc_subset_Icc (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hτ) hr
      simp [B_ext, projIcc_of_mem hT.le hr_icc]
    rw [hG_eq]
    rcases lt_trichotomy t₀ τ with hlt | rfl | hgt
    · exact h_open ht₀.1 hlt hτ.2
    · simp
    · have hrev := h_open hτ.1 hgt ht₀.2
      rw [intervalIntegral.integral_symm]
      linarith
  have hAG_Icc : EqOn (fun τ => A τ - A t₀) G (Icc 0 T) :=
    eqOn_Icc_of_eqOn_Ioo hT (hA_cont.sub continuousOn_const) hG_cont.continuousOn hAG_Ioo
  have hAt := hAG_Icc ht
  have hAs := hAG_Icc hs
  have hG_diff : G t - G s = ∫ r in s..t, B_ext r := by
    dsimp only [G]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hB_ext.intervalIntegrable (μ := volume) t₀ s)
      (hB_ext.intervalIntegrable (μ := volume) s t)
    linarith
  have hB_st : (∫ r in s..t, B_ext r) = ∫ r in s..t, B r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr_icc : r ∈ Icc 0 T := uIcc_subset_Icc hs ht hr
    simp [B_ext, projIcc_of_mem hT.le hr_icc]
  dsimp only at hAt hAs
  linarith

theorem solenoidal_pair_evolution {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {w : Slice} (hws : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Regularity.pair (u t) w - Regularity.pair (u s) w =
      ∫ r in s..t, ∑ j : Axis, Regularity.directionalPair (u r) w j :=
  solenoidal_pair_evolution_of_strongOn hT hu (strongOn_two_Icc hw) hws hd
    ⟨hs0, hst.trans htT⟩ ⟨hs0.trans hst, htT⟩

theorem hasDerivWithinAt_solenoidal_pair {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {w : Slice} (hws : Fourier.SmoothSlice w) (hd : Fourier.divergenceX w = 0)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => Regularity.pair (u τ) w)
      (∑ j : Axis, Regularity.directionalPair (u r) w j) (Icc 0 T) r := by
  have h2 := strongOn_two_Icc hw
  let B : ℝ → ℝ := fun τ => ∑ j : Axis, Regularity.directionalPair (u τ) w j
  have hB_cont : ContinuousOn B (Icc 0 T) := continuousOn_directionalPair_sum h2 hws
  let B_ext : ℝ → ℝ := fun τ => B (projIcc 0 T hT.le τ)
  have hB_ext : Continuous B_ext :=
    hB_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ => (projIcc 0 T hT.le τ).2
  let F : ℝ → ℝ := fun τ => Regularity.pair (u 0) w + ∫ σ in (0 : ℝ)..τ, B_ext σ
  have hF_deriv : HasDerivAt F (B_ext r) r :=
    (intervalIntegral.integral_hasDerivAt_right
      (hB_ext.intervalIntegrable 0 r)
      (hB_ext.stronglyMeasurableAtFilter volume (𝓝 r))
      hB_ext.continuousAt).const_add (Regularity.pair (u 0) w)
  have hBr : B_ext r = B r := by simp [B_ext, projIcc_of_mem hT.le hr]
  rw [hBr] at hF_deriv
  have h0_icc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hcongr : ∀ τ ∈ Icc 0 T, Regularity.pair (u τ) w = F τ := by
    intro τ hτ
    have hev := solenoidal_pair_evolution_of_strongOn hT hu h2 hws hd h0_icc hτ
    have hint : (∫ σ in (0 : ℝ)..τ, B_ext σ) = ∫ σ in (0 : ℝ)..τ, B σ := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      have hσ_icc : σ ∈ Icc 0 T := uIcc_subset_Icc h0_icc hτ hσ
      simp [B_ext, projIcc_of_mem hT.le hσ_icc]
    dsimp only [F, B] at hint ⊢
    linarith
  exact hF_deriv.hasDerivWithinAt.congr hcongr (hcongr r hr)

theorem integral_coord_conservation_Icc {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (i : Axis) :
    (∫ x, u t x i ∂dx) = ∫ x, u s x i ∂dx := by
  let w : Slice := fun _ => EuclideanSpace.single i (1 : ℝ)
  have hws : Fourier.SmoothSlice w := fun _ => contDiff_const
  have hd : Fourier.divergenceX w = 0 := by
    ext x
    simp [Fourier.divergenceX, partialX, w]
  have hdir (r : ℝ) (j : Axis) : Regularity.directionalPair (u r) w j = 0 := by
    have hp1 : Fourier.partialSlice j w = 0 := by
      ext x l
      simp [Fourier.partialSlice_apply, partialX, w]
    have hp2 : Fourier.partialSlice j (Fourier.partialSlice j w) = 0 := by
      rw [hp1]
      ext x l
      simp [Fourier.partialSlice_apply, partialX]
    rw [Regularity.directionalPair, hp2, hp1]
    simp [Regularity.pair]
  have hev := solenoidal_pair_evolution_of_strongOn hT hu (strongOn_two_Icc hw) hws hd hs ht
  simp only [hdir, Finset.sum_const_zero, intervalIntegral.integral_zero] at hev
  have hpair (r : ℝ) : Regularity.pair (u r) w = ∫ x, u r x i ∂dx := by
    unfold Regularity.pair
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [w, Regularity.inner_coords]
  rw [hpair t, hpair s] at hev
  linarith

theorem integral_conservation_Icc {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (∫ x, u t x ∂dx) = ∫ x, u s x ∂dx := by
  have h1 := strongOn_one_Icc hw
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, u t x ∂dx) = L (∫ x, u s x ∂dx)
  rw [← L.integral_comp_comm ((h1.1 t ht).integrable le_rfl),
    ← L.integral_comp_comm ((h1.1 s hs).integrable le_rfl)]
  exact integral_coord_conservation_Icc hT hu hw hs ht i

theorem integral_zero_Icc_of_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, u t x ∂dx) = 0 := by
  rw [integral_conservation_Icc hT hu hw ⟨le_rfl, hT.le⟩ ht]
  exact integral_eq_zero_of_ae h0

theorem sliceCoeff_zero_Icc_of_atRest {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Fourier.sliceCoeff (u t) 0 = 0 := by
  have h1 := strongOn_one_Icc hw
  funext i
  change mFourierCoeff (fun x => (u t x i : ℂ)) 0 = 0
  rw [Fourier.mFourierCoeff_zero_frequency]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have hi : (∫ x, u t x i ∂dx) = L (∫ x, u t x ∂dx) :=
    (L.integral_comp_comm ((h1.1 t ht).integrable le_rfl))
  rw [hi, integral_zero_Icc_of_atRest hT hu hw h0 ht, map_zero, Complex.ofReal_zero]

/-! ### 4. 截断逆 Laplace 乘子与截断 Ḣ⁻¹ 能量平衡恒等式 -/

/-- 与 `NegativeOperator.invLapSymbol` 定义全等的有限立方体逆 Laplace 符号。 -/
def gSymbol (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ Fourier.frequencyCube n then ((Fourier.frequencySquare k : ℂ))⁻¹ else 0

theorem gSymbol_finite (n : ℕ) : Fourier.FiniteSymbol (gSymbol n) := by
  refine ⟨(Fourier.frequencyCube n).finite_toSet.subset ?_, ?_⟩
  · intro k hk
    by_contra h
    exact hk (ite_eq_right h)
  · intro k
    simp only [gSymbol, Fourier.mem_frequencyCube, norm_neg, Fourier.frequencySquare_neg]
    split_ifs <;> simp

theorem gSymbol_zero (n : ℕ) : gSymbol n 0 = 0 := by
  simp [gSymbol, Fourier.frequencySquare_zero]

private def modeTestRe (k : Axis → ℤ) (i : Axis) : Slice :=
  fun x => (mFourier (-k) x).re • EuclideanSpace.single i (1 : ℝ)

private def modeTestIm (k : Axis → ℤ) (i : Axis) : Slice :=
  fun x => (mFourier (-k) x).im • EuclideanSpace.single i (1 : ℝ)

private theorem smooth_modeTestRe (k : Axis → ℤ) (i : Axis) :
    Fourier.SmoothSlice (modeTestRe k i) := by
  intro j
  change SmoothScalar (fun x => (mFourier (-k) x).re * EuclideanSpace.single i (1 : ℝ) j)
  exact (Fourier.smooth_mFourier (-k) Complex.reCLM).mul contDiff_const

private theorem smooth_modeTestIm (k : Axis → ℤ) (i : Axis) :
    Fourier.SmoothSlice (modeTestIm k i) := by
  intro j
  change SmoothScalar (fun x => (mFourier (-k) x).im * EuclideanSpace.single i (1 : ℝ) j)
  exact (Fourier.smooth_mFourier (-k) Complex.imCLM).mul contDiff_const

private theorem pair_modeTestRe {f : Slice} (hf : Integrable f dx) (k : Axis → ℤ) (i : Axis) :
    Regularity.pair f (modeTestRe k i) = (Fourier.sliceCoeff f k i).re := by
  have hi : Integrable (fun x => f x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hf
  unfold Fourier.sliceCoeff
  rw [Fourier.mFourierCoeff_eq_integral_dx]
  change Regularity.pair f (modeTestRe k i) =
    Complex.reCLM (∫ x, (f x i : ℂ) * mFourier (-k) x ∂dx)
  rw [← Complex.reCLM.integral_comp_comm (Fourier.integrable_mul_mFourier hi (-k))]
  unfold Regularity.pair
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [modeTestRe, Regularity.inner_coords, Complex.mul_re]

private theorem pair_modeTestIm {f : Slice} (hf : Integrable f dx) (k : Axis → ℤ) (i : Axis) :
    Regularity.pair f (modeTestIm k i) = (Fourier.sliceCoeff f k i).im := by
  have hi : Integrable (fun x => f x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hf
  unfold Fourier.sliceCoeff
  rw [Fourier.mFourierCoeff_eq_integral_dx]
  change Regularity.pair f (modeTestIm k i) =
    Complex.imCLM (∫ x, (f x i : ℂ) * mFourier (-k) x ∂dx)
  rw [← Complex.imCLM.integral_comp_comm (Fourier.integrable_mul_mFourier hi (-k))]
  unfold Regularity.pair
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [modeTestIm, Regularity.inner_coords, Complex.mul_im]

private theorem pair_leray_eq_pair {f η : Slice} (hf : Integrable f dx)
    (hm : (∫ x, f x ∂dx) = 0)
    (hd : ∀ ψ : Torus → ℝ, SmoothScalar ψ → (∫ x, ∑ i, f x i * partialX i ψ x ∂dx) = 0)
    (hη : Fourier.SmoothSlice η) :
    Regularity.pair f (Fourier.leray η) = Regularity.pair f η := by
  let b := Fourier.solvePoisson (Fourier.divergenceX η)
  have hb : SmoothScalar b := Fourier.smooth_solvePoisson (Fourier.smooth_divergenceX hη)
  let c : Vec := ∫ y, η y ∂dx
  have hc_smooth : Fourier.SmoothSlice (fun _ => c) := fun _ => contDiff_const
  have hgrad_smooth : Fourier.SmoothSlice (Fourier.gradientX b) := Fourier.smooth_gradientX hb
  have h_const : Regularity.pair f (fun _ => c) = 0 := by
    unfold Regularity.pair
    dsimp only
    simp_rw [real_inner_comm c]
    rw [integral_inner hf, hm, inner_zero_right]
  have h_grad : Regularity.pair f (Fourier.gradientX b) = 0 := by
    unfold Regularity.pair
    simp_rw [Regularity.inner_coords]
    exact hd b hb
  unfold Regularity.pair at h_const h_grad ⊢
  have hi_η : Integrable (fun x => ⟪f x, η x⟫) dx := Regularity.integrable_pair hf hη
  have hi_c : Integrable (fun x => ⟪f x, c⟫) dx := Regularity.integrable_pair hf hc_smooth
  have hi_g : Integrable (fun x => ⟪f x, Fourier.gradientX b x⟫) dx :=
    Regularity.integrable_pair hf hgrad_smooth
  have hi_sub : Integrable (fun x => ⟪f x, η x⟫ - ⟪f x, c⟫) dx := hi_η.sub hi_c
  have heq : (fun x => ⟪f x, Fourier.leray η x⟫) =
      fun x => (⟪f x, η x⟫ - ⟪f x, c⟫) - ⟪f x, Fourier.gradientX b x⟫ := by
    funext x
    simp only [Fourier.leray, b, c, inner_sub_right]
  rw [heq, integral_sub hi_sub hi_g, integral_sub hi_η hi_c, h_const, h_grad, sub_zero, sub_zero]

private theorem smoothSlice_finsetSum {ι : Type*} (s : Finset ι) {f : ι → Slice}
    (hf : ∀ a ∈ s, Fourier.SmoothSlice (f a)) :
    Fourier.SmoothSlice (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => contDiff_const
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem leray_finsetSum {ι : Type*} (s : Finset ι) {f : ι → Slice}
    (hf : ∀ a ∈ s, Fourier.SmoothSlice (f a)) :
    Fourier.leray (∑ a ∈ s, f a) = ∑ a ∈ s, Fourier.leray (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Fourier.leray_const 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Fourier.leray_add (hf a (Finset.mem_insert_self a s))
        (smoothSlice_finsetSum s fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private theorem partialSlice_add {w₁ w₂ : Slice}
    (hw₁ : Fourier.SmoothSlice w₁) (hw₂ : Fourier.SmoothSlice w₂) (j : Axis) :
    Fourier.partialSlice j (w₁ + w₂) = Fourier.partialSlice j w₁ + Fourier.partialSlice j w₂ := by
  ext x i
  have h1 := Fourier.hasDerivAt_shift (hw₁ i) j x 0
  have h2 := Fourier.hasDerivAt_shift (hw₂ i) j x 0
  have hzero : project (Pi.single j 0) = 0 := by
    ext l
    simp [project, Pi.single_apply]
  rw [hzero, add_zero] at h1 h2
  have hsum : HasDerivAt (fun s : ℝ => (w₁ + w₂) (x + project (Pi.single j s)) i)
      (partialX j (fun y => w₁ y i) x + partialX j (fun y => w₂ y i) x) 0 := h1.add h2
  exact hsum.deriv

private theorem partialSlice_smul {w : Slice} (hw : Fourier.SmoothSlice w) (c : ℝ) (j : Axis) :
    Fourier.partialSlice j (c • w) = c • Fourier.partialSlice j w := by
  ext x i
  exact congrFun (Fourier.partialX_const_mul (hw i) c j) x

private theorem pair_add_right {f w₁ w₂ : Slice} (hf : Integrable f dx)
    (hw₁ : Fourier.SmoothSlice w₁) (hw₂ : Fourier.SmoothSlice w₂) :
    Regularity.pair f (w₁ + w₂) = Regularity.pair f w₁ + Regularity.pair f w₂ := by
  unfold Regularity.pair
  simp_rw [Pi.add_apply, inner_add_right]
  exact integral_add (Regularity.integrable_pair hf hw₁) (Regularity.integrable_pair hf hw₂)

private theorem pair_smul_right (f w : Slice) (c : ℝ) :
    Regularity.pair f (c • w) = c * Regularity.pair f w := by
  unfold Regularity.pair
  simp_rw [Pi.smul_apply, real_inner_smul_right]
  exact integral_const_mul c _

private theorem pair_finsetSum_right {ι : Type*} (s : Finset ι) {f : Slice} {w : ι → Slice}
    (hf : Integrable f dx) (hw : ∀ a ∈ s, Fourier.SmoothSlice (w a)) :
    Regularity.pair f (∑ a ∈ s, w a) = ∑ a ∈ s, Regularity.pair f (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Regularity.pair]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pair_add_right hf (hw a (Finset.mem_insert_self a s))
        (smoothSlice_finsetSum s fun b hb => hw b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hw b (Finset.mem_insert_of_mem hb)]

private theorem partialSlice_finsetSum {ι : Type*} (s : Finset ι) {w : ι → Slice}
    (hw : ∀ a ∈ s, Fourier.SmoothSlice (w a)) (j : Axis) :
    Fourier.partialSlice j (∑ a ∈ s, w a) = ∑ a ∈ s, Fourier.partialSlice j (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x i
    simp [Fourier.partialSlice_apply, partialX]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      partialSlice_add (hw a (Finset.mem_insert_self a s))
        (smoothSlice_finsetSum s fun b hb => hw b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hw b (Finset.mem_insert_of_mem hb)]

private theorem directionalPair_add_right {f w₁ w₂ : Slice} {j : Axis} (hf : Integrable f dx)
    (hflux : Integrable (Regularity.flux f j) dx)
    (hw₁ : Fourier.SmoothSlice w₁) (hw₂ : Fourier.SmoothSlice w₂) :
    Regularity.directionalPair f (w₁ + w₂) j =
      Regularity.directionalPair f w₁ j + Regularity.directionalPair f w₂ j := by
  unfold Regularity.directionalPair
  rw [partialSlice_add hw₁ hw₂ j,
    partialSlice_add (Fourier.smooth_partialSlice hw₁ j) (Fourier.smooth_partialSlice hw₂ j) j,
    pair_add_right hf (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw₁ j) j)
      (Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hw₂ j) j),
    pair_add_right hflux (Fourier.smooth_partialSlice hw₁ j) (Fourier.smooth_partialSlice hw₂ j)]
  ring

private theorem directionalPair_smul_right {f w : Slice} {j : Axis}
    (hw : Fourier.SmoothSlice w) (c : ℝ) :
    Regularity.directionalPair f (c • w) j = c * Regularity.directionalPair f w j := by
  unfold Regularity.directionalPair
  rw [partialSlice_smul hw c j,
    partialSlice_smul (Fourier.smooth_partialSlice hw j) c j,
    pair_smul_right f _ c, pair_smul_right (Regularity.flux f j) _ c]
  ring

private theorem directionalPair_finsetSum_right {ι : Type*} (s : Finset ι) {f : Slice}
    {w : ι → Slice} {j : Axis} (hf : Integrable f dx)
    (hflux : Integrable (Regularity.flux f j) dx)
    (hw : ∀ a ∈ s, Fourier.SmoothSlice (w a)) :
    Regularity.directionalPair f (∑ a ∈ s, w a) j =
      ∑ a ∈ s, Regularity.directionalPair f (w a) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp1 : Fourier.partialSlice j (0 : Slice) = 0 := by
      ext x i
      simp [Fourier.partialSlice_apply, partialX]
    simp [Regularity.directionalPair, Regularity.pair, hp1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      directionalPair_add_right hf hflux (hw a (Finset.mem_insert_self a s))
        (smoothSlice_finsetSum s fun b hb => hw b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hw b (Finset.mem_insert_of_mem hb)]

private theorem gOperator_basis_expansion (n : ℕ) (v : Slice) :
    Fourier.vectorMultiplier (gSymbol n) v =
      ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ •
        ∑ i : Axis, ((Fourier.sliceCoeff v k i).re • modeTestRe k i +
          (Fourier.sliceCoeff v k i).im • modeTestIm k i) := by
  ext x l
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj l
  change Fourier.scalarMultiplier (gSymbol n) (fun y => v y l) x =
    L ((∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ •
      ∑ i : Axis, ((Fourier.sliceCoeff v k i).re • modeTestRe k i +
        (Fourier.sliceCoeff v k i).im • modeTestIm k i)) x)
  rw [Finset.sum_apply, map_sum]
  have hsum_c : (Fourier.scalarMultiplier (gSymbol n) (fun y => v y l) x : ℂ) =
      ∑ k ∈ Fourier.frequencyCube n,
        gSymbol n k * mFourierCoeff (fun y => (v y l : ℂ)) k * mFourier k x := by
    refine (((gSymbol_finite n).apply_real (fun y => v y l)).kernel_sum
      (s := Fourier.frequencyCube n) (fun k hk => by simp [gSymbol, hk]) x)
  have hre := congrArg Complex.re hsum_c
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Pi.smul_apply, Finset.sum_apply, map_smul, map_sum]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · have h_lhs : (gSymbol n k * mFourierCoeff (fun y => (v y l : ℂ)) k * mFourier k x).re =
        ((Fourier.frequencySquare k : ℂ)⁻¹ * Fourier.sliceCoeff v k l * mFourier k x).re := by
      rw [gSymbol, ite_eq_left hk]
      rfl
    have h_rhs : L (((Fourier.sliceCoeff v k l).re • modeTestRe k l +
        (Fourier.sliceCoeff v k l).im • modeTestIm k l) x) =
        (Fourier.sliceCoeff v k l).re * (conj (mFourier k x)).re +
          (Fourier.sliceCoeff v k l).im * (conj (mFourier k x)).im := by
      simp [L, modeTestRe, modeTestIm, UnitAddTorus.mFourier_neg]
    rw [h_lhs, h_rhs, ← Complex.ofReal_inv, mul_assoc, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · intro i _ hil
    simp [L, modeTestRe, modeTestIm, hil.symm]

private theorem laplacian_gOperator_eq_neg_project (n : ℕ) {v : Slice}
    (hv0 : Fourier.sliceCoeff v 0 = 0) :
    (∑ j : Axis, Fourier.partialSlice j
      (Fourier.partialSlice j (Fourier.vectorMultiplier (gSymbol n) v))) =
      -Regularity.project n v := by
  have hm := gSymbol_finite n
  have hterm (j : Axis) :
      Fourier.partialSlice j (Fourier.partialSlice j (Fourier.vectorMultiplier (gSymbol n) v)) =
        Fourier.vectorMultiplier (Fourier.derivSymbol j (Fourier.derivSymbol j (gSymbol n))) v := by
    rw [hm.partialSlice_vector, (hm.deriv j).partialSlice_vector]
  simp_rw [hterm]
  rw [← Fourier.vectorMultiplier_sum Finset.univ (fun j _ => (hm.deriv j).deriv j) v]
  ext x i
  change Fourier.scalarMultiplier
      (fun k => ∑ j : Axis, Fourier.derivSymbol j (Fourier.derivSymbol j (gSymbol n)) k)
      (fun y => v y i) x =
    -Fourier.scalarMultiplier (Regularity.cubeSymbol n) (fun y => v y i) x
  unfold Fourier.scalarMultiplier Fourier.realSynthesis Fourier.synthesis
  rw [← Complex.neg_re, ← tsum_neg]
  congr 1
  refine tsum_congr fun k => ?_
  dsimp only
  rw [← neg_mul]
  congr 1
  by_cases hk0 : k = 0
  · have hc0 : mFourierCoeff (fun y => (v y i : ℂ)) 0 = 0 := congrFun hv0 i
    rw [hk0, hc0, mul_zero, mul_zero, neg_zero]
  have hsum_sq : (∑ j : Axis, Fourier.derivSymbol j (Fourier.derivSymbol j (gSymbol n)) k) =
      -(Fourier.frequencySquare k : ℂ) * gSymbol n k := by
    unfold Fourier.derivSymbol Fourier.frequencySquare
    rw [Complex.ofReal_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [← mul_assoc (2 * (π : ℂ) * Complex.I * (k j : ℂ)), ← sq,
      mul_pow, mul_pow, Complex.I_sq]
    ring
  by_cases hk : k ∈ Fourier.frequencyCube n
  · have hne : (Fourier.frequencySquare k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Fourier.frequencySquare_pos hk0).ne'
    rw [hsum_sq]
    simp only [gSymbol, Regularity.cubeSymbol, ite_eq_left hk, neg_mul]
    rw [mul_inv_cancel₀ hne]
  · rw [hsum_sq]
    simp [gSymbol, Regularity.cubeSymbol, ite_eq_right hk]

theorem hasDerivWithinAt_negativeCubeEnergy {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun τ => (1 / 2 : ℝ) * ∑ k ∈ Fourier.frequencyCube n,
        (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy (u τ) k)
      (-(eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2 +
        ∑ j : Axis, ∫ x, ⟪Regularity.flux (u r) j x,
          Fourier.partialSlice j (Fourier.vectorMultiplier (gSymbol n) (u r)) x⟫ ∂dx)
      (Icc 0 T) r := by
  have h1 := strongOn_one_Icc hw
  have h2 := strongOn_two_Icc hw
  let wre (k : Axis → ℤ) (i : Axis) : Slice := Fourier.leray (modeTestRe k i)
  let wim (k : Axis → ℤ) (i : Axis) : Slice := Fourier.leray (modeTestIm k i)
  have hwre_s (k : Axis → ℤ) (i : Axis) : Fourier.SmoothSlice (wre k i) :=
    Fourier.smooth_leray (smooth_modeTestRe k i)
  have hwim_s (k : Axis → ℤ) (i : Axis) : Fourier.SmoothSlice (wim k i) :=
    Fourier.smooth_leray (smooth_modeTestIm k i)
  have hpair_re : ∀ τ ∈ Icc 0 T, ∀ k i,
      Regularity.pair (u τ) (wre k i) = (Fourier.sliceCoeff (u τ) k i).re := by
    intro τ hτ k i
    have hτ_int : Integrable (u τ) dx := (h1.1 τ hτ).integrable le_rfl
    rw [pair_leray_eq_pair hτ_int (integral_zero_Icc_of_atRest hT hu hw h0 hτ)
      (fun ψ hψ => solenoidal_slice_Icc hT hu hw hτ hψ) (smooth_modeTestRe k i),
      pair_modeTestRe hτ_int]
  have hpair_im : ∀ τ ∈ Icc 0 T, ∀ k i,
      Regularity.pair (u τ) (wim k i) = (Fourier.sliceCoeff (u τ) k i).im := by
    intro τ hτ k i
    have hτ_int : Integrable (u τ) dx := (h1.1 τ hτ).integrable le_rfl
    rw [pair_leray_eq_pair hτ_int (integral_zero_Icc_of_atRest hT hu hw h0 hτ)
      (fun ψ hψ => solenoidal_slice_Icc hT hu hw hτ hψ) (smooth_modeTestIm k i),
      pair_modeTestIm hτ_int]
  have hmode_eq : ∀ τ ∈ Icc 0 T, ∀ k,
      Fourier.modeEnergy (u τ) k =
        ∑ i : Axis, (Regularity.pair (u τ) (wre k i) ^ 2 +
          Regularity.pair (u τ) (wim k i) ^ 2) := by
    intro τ hτ k
    unfold Fourier.modeEnergy
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpair_re τ hτ k i, hpair_im τ hτ k i, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd_re (k : Axis → ℤ) (i : Axis) :
      HasDerivWithinAt (fun τ => Regularity.pair (u τ) (wre k i) ^ 2)
        (2 * (Fourier.sliceCoeff (u r) k i).re *
          ∑ j : Axis, Regularity.directionalPair (u r) (wre k i) j)
        (Icc 0 T) r := by
    have hd1 := hasDerivWithinAt_solenoidal_pair hT hu hw (hwre_s k i)
      (Fourier.divergenceX_leray (smooth_modeTestRe k i)) hr
    have hd2 := hd1.pow 2
    rw [hpair_re r hr k i] at hd2
    convert hd2 using 1
    push_cast
    ring
  have hd_im (k : Axis → ℤ) (i : Axis) :
      HasDerivWithinAt (fun τ => Regularity.pair (u τ) (wim k i) ^ 2)
        (2 * (Fourier.sliceCoeff (u r) k i).im *
          ∑ j : Axis, Regularity.directionalPair (u r) (wim k i) j)
        (Icc 0 T) r := by
    have hd1 := hasDerivWithinAt_solenoidal_pair hT hu hw (hwim_s k i)
      (Fourier.divergenceX_leray (smooth_modeTestIm k i)) hr
    have hd2 := hd1.pow 2
    rw [hpair_im r hr k i] at hd2
    convert hd2 using 1
    push_cast
    ring
  have hd_sum := (HasDerivWithinAt.fun_sum (u := Fourier.frequencyCube n) fun k _ =>
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (hd_re k i).add (hd_im k i)).const_mul ((Fourier.frequencySquare k)⁻¹)).const_mul (1 / 2 : ℝ)
  have hfn_congr : ∀ τ ∈ Icc 0 T,
      ((1 / 2 : ℝ) * ∑ k ∈ Fourier.frequencyCube n,
        (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy (u τ) k) =
      ((1 / 2 : ℝ) * ∑ k ∈ Fourier.frequencyCube n,
        (Fourier.frequencySquare k)⁻¹ *
          ∑ i : Axis, (Regularity.pair (u τ) (wre k i) ^ 2 +
            Regularity.pair (u τ) (wim k i) ^ 2)) := by
    intro τ hτ
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmode_eq τ hτ k]
  have hd_congr := hd_sum.congr hfn_congr (hfn_congr r hr)
  convert hd_congr using 1
  symm
  have hur_int : Integrable (u r) dx := (h1.1 r hr).integrable le_rfl
  have hur2 : MemLp (u r) (ENNReal.ofReal (2 * 1)) dx := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 r hr
  have hflux_int (j : Axis) : Integrable (Regularity.flux (u r) j) dx := by
    simpa only [ENNReal.ofReal_one] using
      (Regularity.flux_mem zero_lt_one hur2 j).integrable (by norm_num)
  let Gn : Slice := Fourier.vectorMultiplier (gSymbol n) (u r)
  have hGn_smooth : Fourier.SmoothSlice Gn := (gSymbol_finite n).smooth_vector (u r)
  have hGn_mean : (∫ x, Gn x ∂dx) = 0 :=
    (gSymbol_finite n).integral_vector_zero (gSymbol_zero n) (u r)
  have hGn_div : Fourier.divergenceX Gn = 0 := by
    refine Regularity.solenoidal_multiplier (gSymbol_finite n) hur_int fun b hb => ?_
    unfold Regularity.pair
    simp_rw [Regularity.inner_coords]
    exact solenoidal_slice_Icc hT hu hw hr hb
  have hGn_leray : Fourier.leray Gn = Gn := Fourier.leray_eq_self hGn_mean hGn_div
  have hW_eq : Gn =
      ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ •
        ∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re • wre k i +
          (Fourier.sliceCoeff (u r) k i).im • wim k i) := by
    conv_lhs =>
      rw [← hGn_leray]
      dsimp only [Gn]
      rw [gOperator_basis_expansion n (u r)]
    have hinner_smooth (k : Axis → ℤ) (i : Axis) :
        Fourier.SmoothSlice ((Fourier.sliceCoeff (u r) k i).re • modeTestRe k i +
          (Fourier.sliceCoeff (u r) k i).im • modeTestIm k i) :=
      ((smooth_modeTestRe k i).smul _).add ((smooth_modeTestIm k i).smul _)
    have hsum_smooth (k : Axis → ℤ) :
        Fourier.SmoothSlice (∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re • modeTestRe k i +
          (Fourier.sliceCoeff (u r) k i).im • modeTestIm k i)) :=
      smoothSlice_finsetSum Finset.univ fun i _ => hinner_smooth k i
    rw [leray_finsetSum (Fourier.frequencyCube n)
      (fun k _ => (hsum_smooth k).smul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fourier.leray_smul (hsum_smooth k),
      leray_finsetSum Finset.univ (fun i _ => hinner_smooth k i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fourier.leray_add ((smooth_modeTestRe k i).smul _) ((smooth_modeTestIm k i).smul _),
      Fourier.leray_smul (smooth_modeTestRe k i),
      Fourier.leray_smul (smooth_modeTestIm k i)]
  have hlin : (1 / 2 : ℝ) * (∑ k ∈ Fourier.frequencyCube n,
      (Fourier.frequencySquare k)⁻¹ *
        ∑ i : Axis, (2 * (Fourier.sliceCoeff (u r) k i).re *
            (∑ j : Axis, Regularity.directionalPair (u r) (wre k i) j) +
          2 * (Fourier.sliceCoeff (u r) k i).im *
            (∑ j : Axis, Regularity.directionalPair (u r) (wim k i) j))) =
      ∑ j : Axis, Regularity.directionalPair (u r) Gn j := by
    have hinner_w (k : Axis → ℤ) (i : Axis) :
        Fourier.SmoothSlice ((Fourier.sliceCoeff (u r) k i).re • wre k i +
          (Fourier.sliceCoeff (u r) k i).im • wim k i) :=
      ((hwre_s k i).smul _).add ((hwim_s k i).smul _)
    have hsum_w (k : Axis → ℤ) :
        Fourier.SmoothSlice (∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re • wre k i +
          (Fourier.sliceCoeff (u r) k i).im • wim k i)) :=
      smoothSlice_finsetSum Finset.univ fun i _ => hinner_w k i
    have hj_eq (j : Axis) : Regularity.directionalPair (u r) Gn j =
        ∑ k ∈ Fourier.frequencyCube n, (Fourier.frequencySquare k)⁻¹ *
          ∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re *
              Regularity.directionalPair (u r) (wre k i) j +
            (Fourier.sliceCoeff (u r) k i).im *
              Regularity.directionalPair (u r) (wim k i) j) := by
      rw [hW_eq, directionalPair_finsetSum_right (Fourier.frequencyCube n) hur_int (hflux_int j)
        (fun k _ => (hsum_w k).smul _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [directionalPair_smul_right (hsum_w k),
        directionalPair_finsetSum_right Finset.univ hur_int (hflux_int j)
          (fun i _ => hinner_w k i)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [directionalPair_add_right hur_int (hflux_int j) ((hwre_s k i).smul _)
          ((hwim_s k i).smul _),
        directionalPair_smul_right (hwre_s k i),
        directionalPair_smul_right (hwim_s k i)]
    simp_rw [hj_eq]
    rw [Finset.sum_comm (s := Finset.univ) (t := Fourier.frequencyCube n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hlin]
  unfold Regularity.directionalPair
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← pair_finsetSum_right Finset.univ hur_int
    (fun j _ => Fourier.smooth_partialSlice (Fourier.smooth_partialSlice hGn_smooth j) j)]
  dsimp only [Gn]
  rw [laplacian_gOperator_eq_neg_project n (sliceCoeff_zero_Icc_of_atRest hT hu hw h0 hr),
    ← neg_one_smul ℝ (Regularity.project n (u r)),
    pair_smul_right (u r) (Regularity.project n (u r)) (-1),
    neg_one_mul]
  unfold Regularity.pair
  rw [Regularity.mass_inner n hur_int, Regularity.project_L2,
    Real.sq_sqrt (Regularity.squareMass_nonneg n (u r))]

theorem truncated_negative_energy_identity {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) (n : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * (∑ k ∈ Fourier.frequencyCube n,
        (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy (u t) k) +
      (∫ r in s..t, (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2) =
    (1 / 2 : ℝ) * (∑ k ∈ Fourier.frequencyCube n,
        (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy (u s) k) +
      ∫ r in s..t, ∑ j : Axis, ∫ x,
        ⟪Regularity.flux (u r) j x,
          Fourier.partialSlice j (Fourier.vectorMultiplier (gSymbol n) (u r)) x⟫ ∂dx := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have h1 := strongOn_one_Icc hw
  have h2 := strongOn_two_Icc hw
  let E : ℝ → ℝ := fun r => (1 / 2 : ℝ) * ∑ k ∈ Fourier.frequencyCube n,
    (Fourier.frequencySquare k)⁻¹ * Fourier.modeEnergy (u r) k
  let D₁ : ℝ → ℝ := fun r => (eLpNorm (Regularity.project n (u r)) 2 dx).toReal ^ 2
  let D₂ : ℝ → ℝ := fun r => ∑ j : Axis, ∫ x,
    ⟪Regularity.flux (u r) j x,
      Fourier.partialSlice j (Fourier.vectorMultiplier (gSymbol n) (u r)) x⟫ ∂dx
  have hmode_cont (k : Axis → ℤ) : ContinuousOn (fun r => Fourier.modeEnergy (u r) k) (Icc 0 T) := by
    refine (continuousOn_finsetSum Finset.univ fun i _ =>
      ((continuousOn_pair h1 (smooth_modeTestRe k i)).pow 2).add
        ((continuousOn_pair h1 (smooth_modeTestIm k i)).pow 2)).congr fun r hr => ?_
    have hr_int := (h1.1 r hr).integrable le_rfl
    unfold Fourier.modeEnergy
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Pi.add_apply, Pi.pow_apply]
    rw [pair_modeTestRe hr_int, pair_modeTestIm hr_int, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul (hmode_cont k))
  have hD₁_cont : ContinuousOn D₁ (Icc 0 T) := by
    refine (continuousOn_finsetSum (Fourier.frequencyCube n) fun k _ => hmode_cont k).congr
      fun r _ => ?_
    dsimp only [D₁]
    rw [Regularity.project_L2, Real.sq_sqrt (Regularity.squareMass_nonneg n (u r))]
    rfl
  have hD₂_cont : ContinuousOn D₂ (Icc 0 T) := by
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    refine (continuousOn_finsetSum (Fourier.frequencyCube n) fun k _ =>
      (continuousOn_const (c := (Fourier.frequencySquare k)⁻¹)).mul
      (continuousOn_finsetSum Finset.univ fun i _ =>
        ((continuousOn_pair h1 (smooth_modeTestRe k i)).mul
          (continuousOn_flux_pair h2
            (Fourier.smooth_partialSlice (smooth_modeTestRe k i) j) j)).add
        ((continuousOn_pair h1 (smooth_modeTestIm k i)).mul
          (continuousOn_flux_pair h2
            (Fourier.smooth_partialSlice (smooth_modeTestIm k i) j) j)))).congr fun r hr => ?_
    have hr_int := (h1.1 r hr).integrable le_rfl
    have hr2 : MemLp (u r) (ENNReal.ofReal (2 * 1)) dx := by
      simpa only [mul_one, ENNReal.ofReal_ofNat] using h2.1 r hr
    have hflux_int : Integrable (Regularity.flux (u r) j) dx := by
      simpa only [ENNReal.ofReal_one] using
        (Regularity.flux_mem zero_lt_one hr2 j).integrable (by norm_num)
    change Regularity.pair (Regularity.flux (u r) j)
      (Fourier.partialSlice j (Fourier.vectorMultiplier (gSymbol n) (u r))) = _
    have hinner_s (k : Axis → ℤ) (i : Axis) :
        Fourier.SmoothSlice ((Fourier.sliceCoeff (u r) k i).re • modeTestRe k i +
          (Fourier.sliceCoeff (u r) k i).im • modeTestIm k i) :=
      ((smooth_modeTestRe k i).smul _).add ((smooth_modeTestIm k i).smul _)
    have hsum_s (k : Axis → ℤ) :
        Fourier.SmoothSlice (∑ i : Axis, ((Fourier.sliceCoeff (u r) k i).re • modeTestRe k i +
          (Fourier.sliceCoeff (u r) k i).im • modeTestIm k i)) :=
      smoothSlice_finsetSum Finset.univ fun i _ => hinner_s k i
    rw [gOperator_basis_expansion n (u r),
      partialSlice_finsetSum (Fourier.frequencyCube n) (fun k _ => (hsum_s k).smul _) j,
      pair_finsetSum_right (Fourier.frequencyCube n) hflux_int
        (fun k _ => Fourier.smooth_partialSlice ((hsum_s k).smul _) j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [Pi.mul_apply, Pi.add_apply]
    rw [partialSlice_smul (hsum_s k) _ j,
      pair_smul_right (Regularity.flux (u r) j) _ _,
      partialSlice_finsetSum Finset.univ (fun i _ => hinner_s k i) j,
      pair_finsetSum_right Finset.univ hflux_int
        (fun i _ => Fourier.smooth_partialSlice (hinner_s k i) j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialSlice_add ((smooth_modeTestRe k i).smul _) ((smooth_modeTestIm k i).smul _) j,
      pair_add_right hflux_int
        (Fourier.smooth_partialSlice ((smooth_modeTestRe k i).smul _) j)
        (Fourier.smooth_partialSlice ((smooth_modeTestIm k i).smul _) j),
      partialSlice_smul (smooth_modeTestRe k i) _ j,
      partialSlice_smul (smooth_modeTestIm k i) _ j,
      pair_smul_right (Regularity.flux (u r) j) (Fourier.partialSlice j (modeTestRe k i)),
      pair_smul_right (Regularity.flux (u r) j) (Fourier.partialSlice j (modeTestIm k i)),
      pair_modeTestRe hr_int, pair_modeTestIm hr_int]
  have hsub : uIcc s t ⊆ Icc 0 T :=
    uIcc_subset_Icc ⟨hs0, hlt.le.trans htT⟩ ⟨hs0.trans hlt.le, htT⟩
  have hD₁_int : IntervalIntegrable D₁ volume s t := (hD₁_cont.mono hsub).intervalIntegrable
  have hD₂_int : IntervalIntegrable D₂ volume s t := (hD₂_cont.mono hsub).intervalIntegrable
  have hftc : (∫ r in s..t, (-D₁ r + D₂ r)) = E t - E s := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hE_cont.mono hsub) (fun r hr => ?_) (hD₁_int.neg.add hD₂_int)
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hr
    have hr_icc : r ∈ Icc 0 T := ⟨hs0.trans hr.1.le, hr.2.le.trans htT⟩
    have hnhds : Icc 0 T ∈ 𝓝 r :=
      Icc_mem_nhds (lt_of_le_of_lt hs0 hr.1) (lt_of_lt_of_le hr.2 htT)
    exact ((hasDerivWithinAt_negativeCubeEnergy hT hu hw h0 n hr_icc).hasDerivAt hnhds).hasDerivWithinAt
  change (∫ r in s..t, (-D₁) r + D₂ r) = E t - E s at hftc
  rw [intervalIntegral.integral_add hD₁_int.neg hD₂_int] at hftc
  dsimp only [Pi.neg_apply] at hftc
  rw [intervalIntegral.integral_neg] at hftc
  dsimp only [E, D₁, D₂] at hftc
  linarith

end CriticalNS
