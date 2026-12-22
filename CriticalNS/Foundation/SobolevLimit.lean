module

public import CriticalNS.Foundation.Pairing
public import CriticalNS.Foundation.ListPartials

/-!
强 L¹ 极限统一处理有限测度空间上的 Sobolev 两端。
逐阶弱偏导通过 StrongLimit.weakPartial 传递。
先传递带权总和，再逐项读出有限性，避免任何维数损失。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set
open scoped ENNReal Topology

section Limit
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
  {f : ℕ → X → Vec} {u : X → Vec}

theorem strongLimit_of_cauchy [Fact (1 ≤ p)] (hf : ∀ n, MemLp (f n) p μ)
    (hc : CauchySeq fun n ↦ (hf n).toLp (f n)) : ∃ u, StrongLimit μ p f u := by
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u,hf,Lp.memLp u,(Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u (Lp.memLp u)).mp ?_⟩
  simpa using hu

/-- 传递到目标指数 q 的下半连续性。无需 q 与原强收敛指数存在次序关系。 -/
theorem StrongLimit.eLpNorm_le_liminf (h : StrongLimit μ p f u) (hp : p ≠ 0) (q : ℝ≥0∞) :
    eLpNorm u q μ ≤ liminf (fun n ↦ eLpNorm (f n) q μ) atTop := by
  obtain ⟨σ, hσ, htop⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun n ↦ eLpNorm (f n) q μ)
  have ht : TendstoInMeasure μ (f ∘ σ) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm hp (h.2.2.comp htop)
  obtain ⟨ρ,hρ,hae⟩ := ht.exists_seq_tendsto_ae
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun i ↦ f (σ (ρ i)))
    (fun i ↦ (h.1 _).aestronglyMeasurable) u h.2.1.aestronglyMeasurable hae).trans_eq
      (hσ.comp hρ.tendsto_atTop).liminf_eq

theorem StrongLimit.eLpNorm_le (h : StrongLimit μ p f u) (hp : p ≠ 0)
    {q C : ℝ≥0∞} (hb : ∀ᶠ n in atTop, eLpNorm (f n) q μ ≤ C) : eLpNorm u q μ ≤ C :=
  (h.eLpNorm_le_liminf hp q).trans (liminf_le_of_frequently_le hb.frequently)

theorem weighted_eLpNorm_le_liminf {ι : Type*} {s : Finset ι}
    {u : ι → X → Vec} {f : ι → ℕ → X → Vec}
    (h : ∀ i ∈ s, StrongLimit μ p (f i) (u i)) (hp : p ≠ 0) (q : ℝ≥0∞) (w : ι → ℝ≥0∞) :
    (∑ i ∈ s, w i * eLpNorm (u i) q μ) ≤
      liminf (fun n ↦ ∑ i ∈ s, w i * eLpNorm (f i n) q μ) atTop := by
  let _ : MeasurableSpace s := ⊤
  let _ : MeasurableSingletonClass s := ⟨fun _ ↦ trivial⟩
  have hf := lintegral_liminf_le (μ := Measure.count) (u := atTop)
    (f := fun n (i : s) ↦ w i * eLpNorm (f i n) q μ) (fun _ ↦ measurable_of_finite _)
  simp only [lintegral_count, tsum_fintype] at hf
  simp_rw [← Finset.sum_coe_sort s]
  refine le_trans (Finset.sum_le_sum ?_) hf
  intro i _
  refine (mul_le_mul_right ((h i i.property).eLpNorm_le_liminf hp q) (w i)).trans ?_
  exact (congrArg (· * liminf (fun n ↦ eLpNorm (f i n) q μ) atTop)
    (liminf_const (f := atTop (α := ℕ)) (w i)).symm).le.trans ENNReal.le_liminf_mul

theorem weighted_eLpNorm_le {ι : Type*} {s : Finset ι}
    {u : ι → X → Vec} {f : ι → ℕ → X → Vec} {w : ι → ℝ≥0∞} {q C : ℝ≥0∞}
    (h : ∀ i ∈ s, StrongLimit μ p (f i) (u i)) (hp : p ≠ 0)
    (hb : ∀ᶠ n in atTop, (∑ i ∈ s, w i * eLpNorm (f i n) q μ) ≤ C) :
    (∑ i ∈ s, w i * eLpNorm (u i) q μ) ≤ C :=
  (weighted_eLpNorm_le_liminf h hp q w).trans (liminf_le_of_frequently_le hb.frequently)

end Limit

section Pullback
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
  {f : ℕ → X → Vec} {u : X → Vec} {F : X → X} {a : X → ℝ}

/-- 保测特征流乘上模至多为一的阻尼，在每个 Lᵖ 中都连续。 -/
theorem StrongLimit.damped_pullback (h : StrongLimit μ p f u)
    (hF : MeasurePreserving F μ μ) (ha : AEStronglyMeasurable a μ)
    (ha' : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1) :
    StrongLimit μ p (fun n ↦ a • (f n ∘ F)) (a • (u ∘ F)) := by
  have hnorm (v : X → Vec) : ∀ᵐ x ∂μ, ‖(a • v) x‖ ≤ ‖v x‖ := by
    filter_upwards [ha'] with x hx
    change ‖a x • v x‖ ≤ ‖v x‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have hmem {v : X → Vec} (hv : MemLp v p μ) : MemLp (a • (v ∘ F)) p μ :=
    (hv.comp_measurePreserving hF).mono (ha.smul (hv.comp_measurePreserving hF).aestronglyMeasurable) (hnorm _)
  refine ⟨fun n ↦ hmem (h.1 n), hmem h.2.1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  rw [← smul_sub, ← eLpNorm_comp_measurePreserving ((h.1 n).sub h.2.1).aestronglyMeasurable hF]
  exact eLpNorm_mono_ae (hmem ((h.1 n).sub h.2.1)).aestronglyMeasurable (hnorm _)

end Pullback

section Family
open Fourier

/-- 平滑初值的 L¹ 差分估计给出任意固定空间偏导的极限。
常数 A 允许依赖所考察的分量和阶数。 -/
theorem strongLimit_of_difference {ι : Type*} {s : Finset ι}
    {u : ι → Slice} {f : ι → ℕ → Slice} {w : ι → ℝ≥0∞} {A : ℝ≥0∞}
    {g : ℕ → Slice} (hf : ∀ i ∈ s, StrongLimit dx 1 (f i) (u i))
    (hw : ∀ i ∈ s, w i ≠ ∞) (hA : A ≠ ∞)
    (hg : ∀ n, MemLp (g n) 1 dx)
    (hbound : ∀ m n, eLpNorm (g m - g n) 1 dx ≤
      A * ∑ i ∈ s, w i * eLpNorm (f i m - f i n) 1 dx) :
    ∃ v, StrongLimit dx 1 g v := by
  have hz : Tendsto (fun n ↦ A * ∑ i ∈ s, w i * eLpNorm (f i n - u i) 1 dx)
      atTop (𝓝 0) := by
    have hc := tendsto_finsetSum s (f := fun i n ↦ w i * eLpNorm (f i n - u i) 1 dx)
      (a := fun i ↦ w i * 0) (fun i hi ↦ ENNReal.Tendsto.const_mul (hf i hi).2.2 (.inr (hw i hi)))
    simpa using ENNReal.Tendsto.const_mul (a := A) hc (.inr hA)
  refine strongLimit_of_cauchy hg (EMetric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  have hsum : Tendsto (fun n ↦ A * (∑ i ∈ s, w i * eLpNorm (f i n - u i) 1 dx)
      + A * (∑ i ∈ s, w i * eLpNorm (f i n - u i) 1 dx)) atTop (𝓝 0) := by
    simpa using hz.add hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hsum.eventually (gt_mem_nhds hε))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Lp.edist_toLp_toLp]
  apply lt_of_le_of_lt (hbound m n)
  have hle (i : ι) : eLpNorm (f i m - f i n) 1 dx ≤
      eLpNorm (f i m - u i) 1 dx + eLpNorm (f i n - u i) 1 dx := by
    simpa only [sub_sub_sub_cancel_right] using
      (eLpNorm_sub_le (μ := dx) (f := f i m - u i) (g := f i n - u i) le_rfl)
  apply lt_of_le_of_lt (mul_le_mul_right (Finset.sum_le_sum
    (fun i (_ : i ∈ s) ↦ mul_le_mul_right (hle i) (w i))) A)
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  have ht : ∀ a b : ℝ≥0∞, a + a < ε → b + b < ε → a + b < ε := by
    intro a b ha hb
    rcases le_total a b with h|h
    · exact (add_le_add_left h b).trans_lt hb
    · exact (add_le_add_right h a).trans_lt ha
  exact ht _ _ (hN m hm) (hN n hn)

end Family

section Sobolev
open Fourier

/-- 第 3.1 引理的极限步骤。s 为取到指定阶数的偏导列表族，通常 w l = d ^ l.length。
输入各阶导数的平滑逼近只需要 L¹ 强收敛。输出零阶的极限由特征公式给出。
对 p = 1 与 p = ∞ 直接传递相同的带权常数 C。 -/
theorem exists_weak_partials_of_smooth_estimate
    {s : Finset (List Axis)} {w : List Axis → ℝ≥0∞} {p A C : ℝ≥0∞}
    {f : List Axis → ℕ → Slice} {u : List Axis → Slice} {Y : ℕ → Slice} {v : Slice}
    (hs : [] ∈ s) (hw : ∀ l ∈ s, w l ≠ 0 ∧ w l ≠ ∞) (hA : A ≠ ∞) (hC : C ≠ ∞)
    (hf : ∀ l ∈ s, StrongLimit dx 1 (f l) (u l))
    (hY : ∀ n, SmoothSlice (Y n)) (hv : StrongLimit dx 1 Y v)
    (hdiff : ∀ m n, (∑ l ∈ s, w l *
      eLpNorm (partialsSlice l (Y m) - partialsSlice l (Y n)) 1 dx) ≤
      A * ∑ l ∈ s, w l * eLpNorm (f l m - f l n) 1 dx)
    (hb : ∀ᶠ n in atTop, (∑ l ∈ s, w l * eLpNorm (partialsSlice l (Y n)) p dx) ≤ C) :
    ∃ g : List Axis → Slice, g [] = v ∧
      (∀ l ∈ s, StrongLimit dx 1 (fun n ↦ partialsSlice l (Y n)) (g l)) ∧
      (∀ l ∈ s, MemLp (g l) p dx) ∧
      (∀ l ∈ s, ∀ j, j :: l ∈ s → WeakPartial j (g l) (g (j :: l))) ∧
      (∑ l ∈ s, w l * eLpNorm (g l) p dx) ≤ C := by
  have hlim (l : List Axis) (hl : l ∈ s) :
      ∃ z, (l = [] → z = v) ∧ StrongLimit dx 1 (fun n ↦ partialsSlice l (Y n)) z := by
    by_cases he : l = []
    · subst l
      exact ⟨v,fun _ ↦ rfl,hv⟩
    have hcoef : (w l)⁻¹ * A ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (hw l hl).1) hA
    have hm (n : ℕ) : MemLp (partialsSlice l (Y n)) 1 dx :=
      memLp_one_iff_integrable.mpr (smooth_partialsSlice (hY n) l).integrable
    suffices ∃ z, StrongLimit dx 1 (fun n ↦ partialsSlice l (Y n)) z by
      obtain ⟨z,hz⟩ := this
      exact ⟨z,fun hl ↦ (he hl).elim,hz⟩
    apply strongLimit_of_difference hf (fun i hi ↦ (hw i hi).2) hcoef hm
    intro m n
    have h := mul_le_mul_right
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) hl).trans (hdiff m n)) (w l)⁻¹
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel (hw l hl).1 (hw l hl).2, one_mul]
      using h
  choose! g hnil hg using hlim
  have hsum := weighted_eLpNorm_le hg one_ne_zero hb
  refine ⟨g, hnil [] hs rfl, hg, ?_, ?_, hsum⟩
  · intro l hl
    have hle : w l * eLpNorm (g l) p dx < ∞ :=
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) hl).trans hsum).trans_lt
        (lt_top_iff_ne_top.mpr hC)
    by_contra hn
    have he := not_lt.mp hn
    change ∞ ≤ eLpNorm (g l) p dx at he
    rw [top_unique he, ENNReal.mul_top (hw l hl).1] at hle
    exact lt_irrefl _ hle
  · intro l hl j hj
    exact (hg l hl).weakPartial (hg (j :: l) hj) le_rfl j
      (fun n ↦ weakPartial_partialsSlice (hY n) j l)

end Sobolev

end CriticalNS
