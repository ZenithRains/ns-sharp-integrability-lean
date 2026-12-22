module

public import CriticalNS.Foundation.Profile
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

/-! 第 4.3 节与第 5.3 节共用的级数极限。代表元的选取不依赖 p。 -/

@[expose] public section
noncomputable section
namespace CriticalNS
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- 第 n 步开始时的速度，初值为零。 -/
def approx (w : ℕ → Velocity) (n : ℕ) : Velocity :=
  fun t x => ∑ k ∈ Finset.range n, w k t x

def limitField (w : ℕ → Velocity) : Velocity := fun t x => ∑' n, w n t x

theorem approx_zero (w : ℕ → Velocity) : approx w 0 = 0 := by ext; simp [approx]

theorem approx_succ (w : ℕ → Velocity) (n : ℕ) :
    approx w (n + 1) = approx w n + w n := by
  funext t x
  exact Finset.sum_range_succ _ _

theorem measurable_limitField {w : ℕ → Velocity}
    (h : ∀ n, Measurable (Function.uncurry (w n))) :
    Measurable (Function.uncurry (limitField w)) :=
  Measurable.tsum (f := fun n => Function.uncurry (w n)) h

/-- 以实数级数表示一致可和的增量界。 -/
def SummableIn (p : ℝ) (w : ℕ → Velocity) : Prop :=
  (∀ n, ContinuousLp p (w n)) ∧
  ∃ a : ℕ → ℝ, Summable a ∧ ∀ n t, (eLpNorm (w n t) (ENNReal.ofReal p) dx).toReal ≤ a n

theorem ContinuousLp.mono {p q : ℝ} {u : Velocity} (h : ContinuousLp q u) (hp : p ≤ q) :
    ContinuousLp p u := by
  have hpq := ENNReal.ofReal_le_ofReal hp
  exact ⟨fun t => (h.memLp t).mono_exponent hpq, fun t =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto t)
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hpq)⟩

theorem SummableIn.mono {p q : ℝ} {w : ℕ → Velocity} (h : SummableIn q w) (hp : p ≤ q) :
    SummableIn p w := by
  obtain ⟨hw, a, hs, ha⟩ := h
  exact ⟨fun n => (hw n).mono hp, a, hs, fun n t =>
    (ENNReal.toReal_mono ((hw n).memLp t).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp))).trans (ha n t)⟩

/-- 不固定代表元时的强收敛。 -/
def StrongLimit {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    (f : ℕ → X → Vec) (u : X → Vec) : Prop :=
  (∀ n, MemLp (f n) p μ) ∧ MemLp u p μ ∧
    Tendsto (fun n => eLpNorm (f n - u) p μ) atTop (𝓝 0)

theorem StrongLimit.tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : ℕ → X → Vec} {u : X → Vec} (h : StrongLimit μ p f u) :
    Tendsto (fun n => (h.1 n).toLp (f n)) atTop (𝓝 (h.2.1.toLp u)) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [Lp.edist_toLp_toLp]
  exact h.2.2

theorem StrongLimit.mono {p q : ℝ≥0∞} {f : ℕ → Slice} {u : Slice}
    (h : StrongLimit dx q f u) (hp : p ≤ q) : StrongLimit dx p f u := by
  exact ⟨fun n => (h.1 n).mono_exponent hp, h.2.1.mono_exponent hp,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hp)⟩

/-- 对每个 t 分别在空间几乎处处识别 Lᵖ 的和，同一个逐点公式适用于全部指数。 -/
theorem SummableIn.limit {p : ℝ} {w : ℕ → Velocity} (h : SummableIn p w) (hp : 1 ≤ p) :
    ContinuousLp p (limitField w) ∧
      ∀ t, StrongLimit dx (ENNReal.ofReal p) (fun n => approx w n t) (limitField w t) := by
  let P := ENNReal.ofReal p
  have : Fact (1 ≤ P) := ⟨by simpa [P] using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨hw, a, hs, ha⟩ := h
  let v : ℕ → ℝ → Lp Vec P dx := fun n t => ((hw n).memLp t).toLp (w n t)
  have hc (n : ℕ) : Continuous (v n) := by
    rw [continuous_iff_continuousAt]
    intro t
    unfold ContinuousAt
    rw [tendsto_iff_edist_tendsto_0]
    simp only [v, Lp.edist_toLp_toLp]
    exact (hw n).tendsto t
  have hb (n : ℕ) (t : ℝ) : ‖v n t‖ ≤ a n := by
    simpa only [v, Lp.norm_toLp] using ha n t
  have hsum (t : ℝ) : Summable (fun n => ‖v n t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n t) hs
  let V : ℝ → Lp Vec P dx := fun t => ∑' n, v n t
  have hV : Continuous V := continuous_tsum hc hs hb
  have hv (t : ℝ) : V t =ᵐ[dx] limitField w t := by
    refine (Lp.coeFn_tsum (f := fun n => v n t)
      (tsum_eNorm_ne_top_iff_summable_norm.mpr (hsum t))).trans ?_
    have he : ∀ᵐ x ∂dx, ∀ n, v n t x = w n t x :=
      ae_all_iff.mpr fun n => ((hw n).memLp t).coeFn_toLp
    filter_upwards [he] with x hx
    exact tsum_congr hx
  have hmem (t : ℝ) : MemLp (limitField w t) P dx :=
    (memLp_congr_ae (hv t)).mp (Lp.memLp (V t))
  have hed (t s : ℝ) : edist (V s) (V t) =
      eLpNorm (limitField w s - limitField w t) P dx :=
    (Lp.edist_def _ _).trans (eLpNorm_congr_ae ((hv s).sub (hv t)))
  constructor
  · refine ⟨hmem, fun t => ?_⟩
    have hct := tendsto_iff_edist_tendsto_0.mp (hV.tendsto t)
    simp_rw [hed] at hct
    exact hct
  · intro t
    refine ⟨fun n => memLp_finsetSum (f := fun k => w k t) _ (fun k _ => (hw k).memLp t),
      hmem t, ?_⟩
    have ht := (hsum t).of_norm.tendsto_sum_tsum_nat
    have hd := tendsto_iff_edist_tendsto_0.mp ht
    refine hd.congr' (Eventually.of_forall fun n => ?_)
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    apply EventuallyEq.sub _ (hv t)
    refine (Lp.coeFn_fun_finsetSum (Finset.range n) (fun k => v k t)).trans ?_
    have he : ∀ᵐ x ∂dx, ∀ k, v k t x = w k t x :=
      ae_all_iff.mpr fun k => ((hw k).memLp t).coeFn_toLp
    filter_upwards [he] with x hx
    exact Finset.sum_congr rfl (fun k _ => hx k)

end CriticalNS
