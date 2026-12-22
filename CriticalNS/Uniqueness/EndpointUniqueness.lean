module

public import CriticalNS.Uniqueness.NegativeBalance
public import CriticalNS.Uniqueness.WeakProduct
public import CriticalNS.Uniqueness.SobolevContinuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
公开版命题 1.3（`CriticalNS.proposition13`）及临界端点 L³、W^{1,3/2} 零初值唯一性推论。
由 (4.28) 负阶能量等式与 (4.29) 弱 L³ × H¹ 乘积估计在任意静止时刻右侧小区间上吸收耗散项，
再取最大静止区间上确界延续至整个闭区间 [0, T]，并导出任意时刻静止后的前向唯一性。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set
open scoped Real ENNReal Topology RealInnerProductSpace

/-- 负阶能量右端三线性对流项吸收常数。 -/
def absorbConst : ℝ :=
  Distribution.productConst * Real.sqrt (1 + ((2 * π) ^ 2)⁻¹)

theorem absorbConst_pos : 0 < absorbConst :=
  mul_pos Distribution.productConst_pos (Real.sqrt_pos.mpr (by positivity))

/-- 英文第 2278 至 2281 行：三线性配对受弱 L³ 拟范数乘速度 L² 范数平方控制。 -/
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

/-- 从任意静止时刻 s ∈ [0, T) 向右取得非退化静止区间 [s, t]。 -/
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
