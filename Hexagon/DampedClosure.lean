module

public import Hexagon.DampedNorm
public import Hexagon.SobolevApprox

/-!
# 阻尼输运的弱偏导与点态估计

输入与输出均只取 L¹ 强极限。在有限个偏导上共同取子列后，沿轨道的点态估计
逐项通过极限。由此 L∞ 以及中间指数都不损失逼近核的 L¹ 范数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Chart Flow Hexagon.Fourier Set MeasureTheory Filter PDE.Analysis.ODE
open scoped ENNReal NNReal Topology

section Limit

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {J : Finset ι}

/-- 同时实现有限个依测度极限。 -/
theorem joint_subsequence {E : Type*} [PseudoEMetricSpace E]
    {G : ι → ℕ → X → E} {g : ι → X → E}
    (h : ∀ j ∈ J, TendstoInMeasure μ (G j) atTop (g j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, ∀ j ∈ J, Tendsto (fun n => G j (σ n) x) atTop (𝓝 (g j x)) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, .of_forall fun _ _ hj => (Finset.notMem_empty _ hj).elim⟩
  | @insert i J hi ih =>
    obtain ⟨σ, hσ, hs⟩ := ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))
    obtain ⟨τ, hτ, ht⟩ := ((h i (Finset.mem_insert_self i J)).comp
      hσ.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    filter_upwards [hs, ht] with x hx hx'
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hx'
    · exact (hx j hj).comp hτ.tendsto_atTop

/-- 保测轨道上通过极限保留点态权重。系数可以随空间点变化。 -/
theorem ae_bound_of_strong_limits {G : ι → ℕ → X → Vec} {g : ι → X → Vec}
    {H : ℕ → X → Vec} {h : X → Vec} {F : X → X}
    {A B : X → ℝ} {C : ι → ℝ}
    (hF : MeasurePreserving F μ μ) (hg : ∀ i ∈ J, StrongLimit μ 1 (G i) (g i))
    (hh : StrongLimit μ 1 H h)
    (hb : ∀ n x, A x * ‖H n (F x)‖ ≤ B x * ∑ i ∈ J, C i * ‖G i n x‖) :
    ∀ᵐ x ∂μ, A x * ‖h (F x)‖ ≤ B x * ∑ i ∈ J, C i * ‖g i x‖ := by
  obtain ⟨σ, hσ, hs⟩ := joint_subsequence (μ := μ) (G := G) (g := g) (J := J)
    (fun i hi => tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hg i hi).2.2)
  have hH : TendstoInMeasure μ H atTop h :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hh.2.2
  obtain ⟨τ, hτ, ht⟩ := (hH.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hs, hF.quasiMeasurePreserving.ae ht] with x hx hx'
  have hr := (tendsto_finsetSum J (f := fun i n => C i * ‖G i (σ (τ n)) x‖)
    (a := fun i => C i * ‖g i x‖) (fun i hi =>
      ((hx i hi).comp hτ.tendsto_atTop).norm.const_mul (C i))).const_mul (B x)
  exact le_of_tendsto_of_tendsto (hx'.norm.const_mul (A x)) hr
    (.of_forall fun n => hb (σ (τ n)) x)

end Limit

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {m : ℝ → Vec → ℝ} {g : List Axis → Slice} {p : ℝ≥0∞}

theorem weightedNorm_ne_top (d : ℝ)
    (hg : ∀ l : List Axis, l.length ≤ k → MemLp (g l) p dx) :
    weightedNorm d k p g ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun l hl => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (hg l (mem_words.mp hl)).eLpNorm_ne_top

/-- 由强收敛取得任意一列逼近的有限上界。只用于构造弱偏导，
不作为定量结论的一部分。 -/
theorem eventually_weightedNorm_bounded {Y : ℕ → Slice} {A : ℝ≥0∞} (d : ℝ)
    (hA : A ≠ ∞)
    (hg : ∀ l : List Axis, l.length ≤ k → StrongLimit dx 1 (fun n => partialsSlice l (Y n)) (g l)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      ∀ᶠ n in atTop, A * weightedNorm d k 1 (fun l => partialsSlice l (Y n)) ≤ B := by
  have ht : Tendsto (fun n => weightedNorm d k 1 (fun l => partialsSlice l (Y n))) atTop
      (𝓝 (weightedNorm d k 1 g)) := by
    refine tendsto_finsetSum (words k) fun l hl => ?_
    have h := (hg l (mem_words.mp hl)).tendsto.eNorm
    simp only [Lp.eNorm_toLp] at h
    exact ENNReal.Tendsto.const_mul h (.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have hfinite := ENNReal.mul_ne_top hA
    (weightedNorm_ne_top d (k := k) (g := g) fun l hl => (hg l hl).2.1)
  obtain ⟨B, h₁, h₂⟩ := exists_between (lt_top_iff_ne_top.mpr hfinite)
  exact ⟨B, h₂.ne, ((ENNReal.Tendsto.const_mul (a := A) ht (.inr hA)).eventually
    (gt_mem_nhds h₁)).mono fun _ h => le_of_lt h⟩

/-- 输入输出的每一阶均有 L¹ 强收敛。这里只用光滑解的 L¹ 估计。 -/
theorem pullback_approximation {F : Torus → Torus} {w : Torus → ℝ} {A : ℝ≥0∞}
    (hd : 0 < d) (hA : A ≠ ∞) (hF : MeasurePreserving F dx dx)
    (hw : AEStronglyMeasurable w dx) (hw' : ∀ᵐ x ∂dx, ‖w x‖ ≤ 1)
    (hsmooth : ∀ f : Slice, SmoothSlice f → SmoothSlice (w • (f ∘ F)))
    (hb : ∀ f : Slice, SmoothSlice f →
      weightedNorm d k 1 (fun l => partialsSlice l (w • (f ∘ F))) ≤
        A * weightedNorm d k 1 (fun l => partialsSlice l f))
    (hg : ∀ l : List Axis, l.length ≤ k → Integrable (g l) dx)
    (hD : ∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ (Y : ℕ → Slice) (G : List Axis → Slice), (∀ n, SmoothSlice (Y n)) ∧
      G [] = w • (g [] ∘ F) ∧
      (∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (G l) (G (j :: l))) ∧
      ∀ l : List Axis, l.length ≤ k →
        StrongLimit dx 1 (fun n => partialsSlice l (Y n)) (g l) ∧
        StrongLimit dx 1 (fun n => partialsSlice l (w • (Y n ∘ F))) (G l) := by
  obtain ⟨Y, hY, hlim⟩ := exists_smooth_weakPartials hg hD
  let T (f : Slice) := w • (f ∘ F)
  let W (l : List Axis) := ENNReal.ofReal d ^ l.length
  have hW (l : List Axis) (_ : l ∈ words k) : W l ≠ 0 ∧ W l ≠ ∞ :=
    ⟨pow_ne_zero _ (ENNReal.ofReal_pos.mpr hd).ne', ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
  have hT (n : ℕ) : SmoothSlice (T (Y n)) := hsmooth _ (hY n)
  have hdiff (i j : ℕ) :
      (∑ l ∈ words k, W l * eLpNorm (partialsSlice l (T (Y i)) - partialsSlice l (T (Y j))) 1 dx) ≤
      A * ∑ l ∈ words k, W l * eLpNorm (partialsSlice l (Y i) - partialsSlice l (Y j)) 1 dx := by
    have he : T (Y i - Y j) = T (Y i) - T (Y j) := smul_sub w _ _
    have h := hb _ ((hY i).sub (hY j))
    change weightedNorm d k 1 (fun l => partialsSlice l (T (Y i - Y j))) ≤ _ at h
    simp_rw [weightedNorm, he, partialsSlice_sub (hT i) (hT j),
      partialsSlice_sub (hY i) (hY j)] at h
    exact h
  have hf (l : List Axis) (hl : l ∈ words k) := (hlim l (mem_words.mp hl)).1
  have h0 : StrongLimit dx 1 Y (g []) := (hlim [] (Nat.zero_le k)).1
  obtain ⟨B, hB, hbound⟩ := eventually_weightedNorm_bounded (Y := Y) (g := g) (k := k) d hA
    (fun l hl => (hlim l hl).1)
  obtain ⟨G, hG0, hG, _, hGD, _⟩ := exists_weak_partials_of_smooth_estimate
    (Y := T ∘ Y) (p := 1) (by simp) hW hA hB hf hT
    (h0.damped_pullback hF hw hw') hdiff (hbound.mono fun n hn => (hb _ (hY n)).trans hn)
  exact ⟨Y, G, hY, hG0, fun l hl j => hGD l (mem_words.mpr hl.le) j (mem_words.mpr hl),
    fun l hl => ⟨(hlim l hl).1, hG l (mem_words.mpr hl)⟩⟩

/-- 粗初值保留每阶的指数衰减。此处先只要求所有输入弱偏导在 L¹ 中，
不需要输入本身已有逐点导数。 -/
theorem advect_weak_decay (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b))
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Du r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hd : 0 < d) (hc : 0 ≤ c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (hcost : cost c θ S V k ≤ c)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x)
    (hg : ∀ l : List Axis, l.length ≤ k → Integrable (g l) dx)
    (hD : ∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ G : List Axis → Slice, G [] = advect u (fun r y => c * m r y) a b t s (g []) ∧
      (∀ l : List Axis, l.length ≤ k → Integrable (G l) dx) ∧
      (∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (G l) (G (j :: l))) ∧
      ∀ l : List Axis, l.length ≤ k → ∀ᵐ y ∂dx,
        Real.exp ((c - cost c θ S V l.length) * ∫ r in s..t, m r (flowOn u a b r s (rep y))) *
          (θ * d) ^ l.length * ‖G l (torusFlow u a b t s y)‖ ≤
        ∑ j ∈ words l.length, (θ * d) ^ j.length * ‖g j y‖ := by
  let κ (r : ℝ) (x : Vec) := c * m r x
  have hκ : ∀ r ∈ Icc s t, ∀ x, 0 ≤ κ r x :=
    fun r hr x => mul_nonneg hc (hmaj r hr x).nonneg
  have hw := smooth_weight hv hu (hm.scaled c) hp (hq.scaled c) hs ht
  have hF := measurePreserving_torusFlow hv hp htr ht hs
  obtain ⟨Y, G, hY, hG, hGD, hlim⟩ := pullback_approximation hd (factor_ne_top θ k) hF
    hw.continuous.aestronglyMeasurable (.of_forall (weight_le_one hst hκ u a b))
    (fun _ hf => smooth_advect hv hu (hm.scaled c) hp (hq.scaled c) hs ht hf)
    (fun _ hf => advect_bound hv hu hm hp hq htr hs ht hst hf hd.le hc hθ hθ1 hS hV
      hcost hmaj le_rfl) hg hD
  refine ⟨G, hG, fun l hl => (hlim l hl).2.2.1.integrable le_rfl, hGD, ?_⟩
  intro l hl
  let A (y : Torus) :=
    Real.exp ((c - cost c θ S V l.length) * ∫ r in s..t, m r (flowOn u a b r s (rep y))) *
      (θ * d) ^ l.length
  have h := ae_bound_of_strong_limits (J := words l.length)
    (G := fun j n => partialsSlice j (Y n)) (g := g) (A := A) (B := fun _ => 1)
    (C := fun j => (θ * d) ^ j.length) (measurePreserving_torusFlow hv hp htr hs ht)
    (fun j hj => (hlim j ((mem_words.mp hj).trans hl)).1) (hlim l hl).2
  simp only [one_mul] at h
  refine h (fun n y => ?_)
  have h₁ := advect_decay hv hu hm hp hq hs ht hst (hY n) hd.le hc hθ.le hS hV (rep y)
    (fun r hr => (hmaj r hr _).mono hl) (l := l) le_rfl
  rw [wrap_rep] at h₁
  exact h₁

end Hexagon.Damped
