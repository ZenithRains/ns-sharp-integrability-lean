module

public import CriticalNS.Iteration.MovingTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 归纳原像的逐层支撑。只在原像上使用半径，投影后的速度保留等变性，允许非局部尾部。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

theorem layer_mono_weak (n : ℕ) {R : ℝ} (hr : 0 ≤ R) : Monotone (layer n R) := by
  rcases hr.eq_or_lt with h|h
  · subst R
    intro i j _
    simp [layer]
  exact (layer_strict n h).monotone

theorem LayerTrace.mono (h : LayerTrace n E c b a D k q W Y)
    (hc : 0 ≤ c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D) (hkj : k ≤ j) (hr : r ≤ q) :
    LayerTrace n E c b a D j r W Y := by
  refine ⟨h.trace,fun t => ?_⟩
  obtain ⟨hz,he,hl⟩ := h.localAt t
  exact ⟨fun ht => hz (ht.trans hr), he, fun x hx => hl x <|
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (layer_mono_weak n (shellRadius_nonneg hc hb ha E t) hkj) hD.le) hx⟩

theorem LayerTrace.add (h : LayerTrace n E c b a D k q W Y)
    (g : LayerTrace n E c b a D k q Z H) :
    LayerTrace n E c b a D k q (W+Z) (Y+H) := by
  refine ⟨h.trace.add g.trace,fun t => ?_⟩
  obtain ⟨hz,he,hl⟩ := h.localAt t
  obtain ⟨gz,ge,gl⟩ := g.localAt t
  refine ⟨fun ht => by rw [Pi.add_apply,hz ht,gz ht,zero_add], gridEquivariant_add he ge,?_⟩
  intro x hx
  rw [Pi.add_apply,Pi.add_apply,hl x hx,gl x hx,zero_add]

theorem LocatedInput.rescaled_trace (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) :
    LayerTrace n E c b a (1/l) 0 2 (rescaledVelocity b l W) (rescaledSlope b l Y) := by
  subst a
  refine ⟨h.trace.rescale hb hl,fun t => ⟨?_,equivariant_scale (h.equiv _) _,?_⟩⟩
  · intro ht
    rw [rescaledVelocity,h.quiet _ ((quiet_physical hb hl t E 2).mp ht),smul_zero]
  intro x hx
  rw [layer_zero,radius_physical hb hl] at hx
  rw [rescaledVelocity,Pi.smul_apply,h.outside _ _ hx,smul_zero]

theorem LocatedInput.next_layer {P M : Velocity} (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (hc : 0 ≤ c) (hq : 0 < q) (hsmall : 2*q ≤ 2)
    (hz : LayerTrace n E c b a (1/l) 17 (2*q) Z H)
    (hw : LayerTrace n E c b a (1/l) 10 (6*q) P M) :
    LayerTrace n E c b a (1/l) 17 (2*q)
      (rescaledVelocity b l W + Z + P) (rescaledSlope b l Y + H + M) := by
  have ha := he ▸ mul_pos hb hl
  have hd := one_div_pos.mpr hl
  exact (((h.rescaled_trace hb hl he).mono hc hb ha hd (by norm_num) hsmall).add hz).add
    (hw.mono hc hb ha hd (by norm_num) (by linarith))


end CriticalNS.Scheme
