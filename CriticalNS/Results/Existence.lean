module

public import CriticalNS.Iteration.RateSeries
public import CriticalNS.Iteration.IterateConstruction
public import CriticalNS.Iteration.WeakTimeEquation
public import CriticalNS.Foundation.ProfileTranslate

/-! 公开版定理 1.2 与定理 1.1。先在原点完成构造，再平移同一极限场。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped Real ENNReal Topology

namespace Scheme
open Scale
variable {E : ℝ → ℝ} {c : ℝ} {N : ℕ} {w : ℕ → Velocity}

theorem Iterates.localized {pace : Pace} (h : Iterates pace E c N w) (hE : LipEnergy E) (hc : 0 < c) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x 0 < c * √(E t)} := by
  obtain ⟨C,hC,hi⟩ := h.2.2
  have hd := start_pos hE
  refine pace.localized (G := 10) hi hd γ₁_pos hC hE hc ?_ ?_ ?_ ?_
    (fun _ ht => h.peaks hE ht) ?_
  · intro n t
    obtain ⟨s,hs⟩ := h.1 n
    rw [hs]
    exact s.gap_bound hE t
  · intro n
    obtain ⟨s,hs⟩ := h.1 n
    rw [hs]
    exact s.mean_zero
  · intro n ψ hψ
    obtain ⟨s,hs⟩ := h.1 n
    rw [hs]
    exact s.div hψ
  · intro φ hφ hdiv
    obtain ⟨D,hD,hr⟩ := stage_residual (pace := pace) (c := c) hE hφ hdiv
    refine ⟨D,Eventually.of_forall fun n => ?_⟩
    obtain ⟨s,hs⟩ := h.1 n
    rw [hs]
    exact (hr N n s).trans (mul_le_of_le_one_right
      (mul_nonneg hD (pace.δ_pos hd γ₁ N n).le) (pace.ρ_le_one N n))
  · intro t _
    refine Eventually.of_forall fun n => ?_
    obtain ⟨s,hs⟩ := h.1 n
    rw [hs]
    exact s.localized hc t

theorem centered (E : ℝ → ℝ) (hE : LipEnergy E) (c : ℝ)
    (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40) :
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x 0 < c * √(E t)} := by
  obtain ⟨N,w,hw⟩ := (construct Pace.cubic hE hc hsmall).exists
  exact ⟨limitField w,hw.localized hE hc⟩

end Scheme

theorem theorem12 : Theorem12 := localized_of_centered Scheme.centered

theorem theorem11 : Theorem11 := main_of_localized theorem12

theorem theorem12_chinese : ChineseTheorem12 := chinese_of_public theorem12

end CriticalNS
