module

public import CriticalNS.Scales.Interpolation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 一致的 Lᵖ 级数上界。多项式损失放在可和序列中，不进入随 p 发散的指数常数。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Tail

open MeasureTheory Filter Scale
open scoped ENNReal Real Topology

variable {w : ℕ → Velocity} {N : ℕ} {p k σ C G : ℝ}

theorem limit_bound {a : ℕ → ℝ} (hp : 1 ≤ p) (hs : Summable a)
    (hw : ∀ n, ContinuousLp p (w n))
    (ha : ∀ n t, (eLpNorm (w n t) (ENNReal.ofReal p) dx).toReal ≤ a n)
    (t : ℝ) :
    MemLp (limitField w t) (ENNReal.ofReal p) dx ∧
    (eLpNorm (limitField w t) (ENNReal.ofReal p) dx).toReal ≤ ∑' n, a n := by
  let P := ENNReal.ofReal p
  have : Fact (1 ≤ P) := ⟨by simpa [P] using ENNReal.ofReal_le_ofReal hp⟩
  let v : ℕ → Lp Vec P dx := fun n => ((hw n).memLp t).toLp (w n t)
  have hb (n : ℕ) : ‖v n‖ ≤ a n := by simpa only [v,Lp.norm_toLp] using ha n t
  have hsum : Summable (fun n => ‖v n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  have hv : ⇑(∑' n, v n) =ᵐ[dx] limitField w t := by
    refine (Lp.coeFn_tsum (f := v) (tsum_eNorm_ne_top_iff_summable_norm.mpr hsum)).trans ?_
    have he : ∀ᵐ x ∂dx, ∀ n, v n x = w n t x :=
      ae_all_iff.mpr fun n => ((hw n).memLp t).coeFn_toLp
    filter_upwards [he] with x hx
    exact tsum_congr hx
  refine ⟨(memLp_congr_ae hv).mp (Lp.memLp _),?_⟩
  rw [← eLpNorm_congr_ae hv, ← Lp.norm_def]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hb hs)

theorem m_ge_one (hN : 1 ≤ N) (n : ℕ) : 1 ≤ m N n :=
  le_add_of_le_of_nonneg (by exact_mod_cast hN) (Nat.cast_nonneg n)

def polyWeight (N : ℕ) (k σ : ℝ) (n : ℕ) :=
  m N n ^ k * Real.exp (-σ * m N n)

theorem polyWeight_nonneg (N : ℕ) (k σ : ℝ) (n : ℕ) : 0 ≤ polyWeight N k σ n :=
  mul_nonneg (Real.rpow_nonneg (m_nonneg N n) _) (Real.exp_pos _).le

theorem polyWeight_summable (hN : 1 ≤ N) (k : ℝ) (hσ : 0 < σ) :
    Summable (polyWeight N k σ) := by
  have h := (summable_nat_add_iff N).mpr (Real.summable_pow_mul_exp_neg_nat_mul ⌈k⌉₊ hσ)
  refine Summable.of_nonneg_of_le (polyWeight_nonneg N k σ) (fun n => ?_) h
  simp only [Nat.cast_add,add_comm (n:ℝ) (N:ℝ)]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (m_ge_one hN n) (Nat.le_ceil k)).trans_eq
      (Real.rpow_natCast _ _)) (Real.exp_pos _).le

def seriesCost (N : ℕ) (k σ C : ℝ) := max 1 (C * ∑' n, polyWeight N k σ n)

theorem series_bound (hN : 1 ≤ N) (hσ : 0 < σ) (hp : 1 ≤ p)
    (hw : ∀ n, ContinuousLp p (w n))
    (ha : ∀ n t, (eLpNorm (w n t) (ENNReal.ofReal p) dx).toReal ≤
      C * polyWeight N k σ n * Real.exp G) (t : ℝ) :
    MemLp (limitField w t) (ENNReal.ofReal p) dx ∧
    (eLpNorm (limitField w t) (ENNReal.ofReal p) dx).toReal ≤ seriesCost N k σ C * Real.exp G := by
  obtain ⟨hf,h⟩ := limit_bound hp (((polyWeight_summable hN k hσ).mul_left C).mul_right
    (Real.exp G)) hw ha t
  rw [tsum_mul_right,tsum_mul_left] at h
  exact ⟨hf,h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩

end CriticalNS.Tail
