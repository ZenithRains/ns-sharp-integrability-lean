module

public import CriticalNS.Uniqueness.RegularityModes
import Mathlib.Tactic.Linarith

/-! 连续时间族的统一 Lᵖ 控制。紧时间支撑只用于全局界。
弱导数在速度为零的时刻可以直接取零。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier
open scoped ENNReal Topology Real

variable {u : Velocity} {f g v w : Slice} {p M C : ℝ} {j : Axis}

theorem sub_lp (hf : MemLp f (ENNReal.ofReal p) dx)
    (hg : MemLp g (ENNReal.ofReal p) dx) (hp : 1 ≤ p) :
    (eLpNorm (f-g) (ENNReal.ofReal p) dx).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) dx).toReal + (eLpNorm g (ENNReal.ofReal p) dx).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal hp))

theorem integrable_test (hf : Integrable f dx) (i : Axis) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    Integrable (fun x => f x i * ψ x) dx := by
  have hi : Integrable (fun x => f x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hf
  simp_rw [mul_comm]
  exact hi.smul_of_top_right (hψ.memLp ⊤)

theorem weak_sub (hf : Integrable f dx) (hg : Integrable g dx)
    (hv : Integrable v dx) (hw : Integrable w dx)
    (h₁ : WeakPartial j f v) (h₂ : WeakPartial j g w) :
    WeakPartial j (f-g) (v-w) := by
  intro i ψ hψ
  simp only [Pi.sub_apply,PiLp.sub_apply,sub_mul]
  rw [integral_sub (integrable_test hv i hψ) (integrable_test hw i hψ),
    integral_sub (integrable_test hf i (hψ.partialX j)) (integrable_test hg i (hψ.partialX j)),
    h₁ i ψ hψ,h₂ i ψ hψ, neg_sub_neg,neg_sub]

theorem gradientControl.sub (h : gradientControl p M f) (h' : gradientControl p C g)
    (hp : 1 ≤ p) (hf : Integrable f dx) (hg : Integrable g dx) :
    gradientControl p (M+C) (f-g) := by
  intro i
  obtain ⟨v,hv,hm,hM⟩ := h i
  obtain ⟨w,hw,hn,hC⟩ := h' i
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  exact ⟨v-w,weak_sub hf hg (hm.integrable hp') (hn.integrable hp') hv hw,
    hm.sub hn,(sub_lp hm hn hp).trans (add_le_add hM hC)⟩

theorem gradient_zero (h : AtRest f) (hM : 0 ≤ M) : gradientControl p M f := by
  intro i
  refine ⟨0,?_,MemLp.zero,by simpa using hM⟩
  intro j ψ _
  rw [show (∫ x, f x j * partialX i ψ x ∂dx) = ∫ _ : Torus, (0:ℝ) ∂dx from ?_]
  · simp
  exact integral_congr_ae (h.mono fun x hx => by simp [hx])

theorem diff_norm_limit (h : ContinuousLp p u) (t : ℝ) :
    Tendsto (fun s => (eLpNorm (u s - u t) (ENNReal.ofReal p) dx).toReal)
      (𝓝 t) (𝓝 0) := by
  simpa only [Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.tendsto t)

theorem continuous_norm (h : ContinuousLp p u) (hp : 1 ≤ p) :
    Continuous (fun t => (eLpNorm (u t) (ENNReal.ofReal p) dx).toReal) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let F (t : ℝ) := (h.memLp t).toLp (u t)
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    simpa only [F,dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp] using diff_norm_limit h t
  simpa only [F,Lp.norm_toLp] using hc.norm

theorem compact_norm (h : ContinuousLp p u) (hp : 1 ≤ p)
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ S, (eLpNorm (u t) (ENNReal.ofReal p) dx).toReal ≤ M := by
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (continuous_norm h hp).continuousOn
  exact ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),fun t ht =>
    (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))⟩

theorem uniform_norm (h : ContinuousLp p u) (hp : 1 ≤ p)
    (hS : IsCompact (timeSupport u)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, (eLpNorm (u t) (ENNReal.ofReal p) dx).toReal ≤ M := by
  obtain ⟨M,hM,hb⟩ := compact_norm h hp hS
  refine ⟨M,hM,fun t => ?_⟩
  by_cases ht : t ∈ timeSupport u
  · exact hb t ht
  have hz : AtRest (u t) := by
    by_contra h
    exact ht (subset_closure h)
  rw [eLpNorm_congr_ae hz]
  simpa using hM.le

theorem compact_control (h : ContinuousW1p p u) (hp : 1 ≤ p)
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ S, gradientControl p M (u t) := by
  choose v hv hg using h.weak_partials
  choose M hM hb using fun j => compact_norm (hv j) hp hS
  let A := Finset.univ.sup' Finset.univ_nonempty M
  have hm (j : Axis) : M j ≤ A :=
    Finset.le_sup' M (Finset.mem_univ j)
  exact ⟨A,(hM 0).trans_le (hm 0),fun t ht i =>
    ⟨v i t,hg i t,(hv i).memLp t,(hb i t ht).trans (hm i)⟩⟩

theorem uniform_control (h : ContinuousW1p p u) (hp : 1 ≤ p) (hS : IsCompact (timeSupport u)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, gradientControl p M (u t) := by
  obtain ⟨M,hM,hb⟩ := compact_control h hp hS
  refine ⟨M,hM,fun t => ?_⟩
  by_cases ht : t ∈ timeSupport u
  · exact hb t ht
  exact gradient_zero (by
    by_contra h'
    exact ht (subset_closure h')) hM.le

end CriticalNS.Regularity
