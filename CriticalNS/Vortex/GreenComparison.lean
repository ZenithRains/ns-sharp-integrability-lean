module

public import CriticalNS.Vortex.HillPeriodic
public import CriticalNS.Vortex.HillCommutator
public import CriticalNS.Vortex.BogovskiiCoords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 引理 2.4 的中心副本误差。a = r/D。坐标导数均为单位周期上的导数，物理空间的每阶另乘 D 的倒数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff


open Chart Bogovskii

def GreenComparison (a : ℝ) (K : Kernel) (ξ : Vec) (H : ℕ → ℝ) : Prop :=
  ∀ (js : List Axis) (i : Axis) (x : Vec), x ∈ cube →
    ‖partials js (fun z => periodVelocity a K ξ z i) (wrap x) -
      dirs (js.map axis) (scaled a (average K (component ξ i))) x‖ ≤ H js.length * a^3

theorem GreenComparison.value {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}
    (h : GreenComparison a K ξ H) (i : Axis) {x : Vec} (hx : x ∈ cube) :
    ‖periodVelocity a K ξ (wrap x) i - average K (component ξ i) (a⁻¹ • x)‖ ≤ H 0 * a^3 :=
  h [] i x hx

theorem GreenComparison.first {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}
    (h : GreenComparison a K ξ H) (i j : Axis) {x : Vec} (hx : x ∈ cube) :
    ‖partialX j (fun z => periodVelocity a K ξ z i) (wrap x) -
      fderiv ℝ (scaled a (average K (component ξ i))) x (axis j)‖ ≤ H 1 * a^3 :=
  h [j] i x hx


end CriticalNS.Hill
