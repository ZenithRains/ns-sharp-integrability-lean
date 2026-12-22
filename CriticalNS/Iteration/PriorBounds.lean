module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorCopies
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旧代有限族在当前坐标中的逐项估计。窄核直接给混合项所需的半径、对数与能量，宽核求和不损失代数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {p : Copy w}

theorem Valid.packet {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (hp : p ∈ active pace w Q d g N t) :
    let r := currentRadius pace w Q d g N p
    let l := pace.L d g N n
    0 < r ∧ l*r ≤ 1/100 ∧ ‖currentAxis w p‖ = 1 ∧
      |currentAmplitude pace w Q d g N t p| * r ≤
        priorPulseFactor Q * (pace.B N p.1 / pace.B N n) * √(pace.B N n) ∧
      profileLog (l*r) ≤ gridProfileLog (pace.L d g N p.1) (pace.B N p.1) Q :=
  prior_gridCopy (pace.L_pos hd g N n) (pace.L_pos hd g N p.1) (pace.B_pos N p.1) (pace.B_pos N n)
    (h p.1).bands (h p.1).gate (h p.1).gap ((mem_active pace).mp hp)
    ((h p.1).small _ (active_mem (pace := pace) hp).1)

theorem Valid.small {pace : Pace} (h : Valid pace w Q d γ₁ N) (hd : 0 < d) (t : ℝ) :
    PriorSmallAt pace d Q N n (narrow pace w Q d γ₁ N t) Sigma.fst (currentRadius pace w Q d γ₁ N)
      (currentAmplitude pace w Q d γ₁ N t) (currentKernel w) (currentAxis w) := by
  have hi : narrow pace w Q d γ₁ N t ⊆ active pace w Q d γ₁ N t := Finset.filter_subset _ _
  refine ⟨active_level_card (pace := pace) hi,?_,fun p _ => (h p.1).kernel,
    fun p hp => (h.packet hd (hi hp)).2.2.1,fun p hp => (h.packet hd (hi hp)).2.2.2.1,
    fun p hp => (h.packet hd (hi hp)).2.2.2.2⟩
  intro p hp
  have hh := h.packet hd (hi hp)
  exact ⟨hh.1,hh.2.1,(Finset.mem_filter.mp hp).2.le⟩

def wideValue (Q : ℝ) := valueTailCost greenCost * (48 * priorPulseFactor Q)
def wideGradient (Q : ℝ) := gradientTailCost greenCost * (48 * priorPulseFactor Q)

theorem wideValue_pos (Q : ℝ) : 0 < wideValue Q :=
  mul_pos value_cost_pos (mul_pos (by norm_num) (priorPulseFactor_pos Q))

theorem wideGradient_pos (Q : ℝ) : 0 < wideGradient Q :=
  mul_pos gradient_cost_pos (mul_pos (by norm_num) (priorPulseFactor_pos Q))

theorem Valid.broad {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (t : ℝ) :
    let v := broadField pace w Q d g N t
    SmoothSlice v ∧ divergenceX v = 0 ∧
    ∀ x, ‖v x‖ ≤ wideValue Q * pace.B N n^((19/20:ℝ)) ∧
      ‖spatialGradient (1/pace.L d g N n) v x‖ ≤ wideGradient Q * pace.B N n^((7/5:ℝ)) := by
  have hi : wide pace w Q d g N t ⊆ active pace w Q d g N t := Finset.filter_subset _ _
  have hl := pace.L_pos hd g N n
  have hpkt := fun (p : Copy w) (hp : p ∈ wide pace w Q d g N t) => h.packet hd (hi hp)
  have hr := fun p hp => (hpkt p hp).1
  have hs := fun p hp => (hpkt p hp).2.1
  have hk : ∀ p ∈ wide pace w Q d g N t, (currentKernel w p).rOut ≤ 1 := fun p _ => (h p.1).kernel
  refine ⟨smoothSlice_sum _ (smooth_wave_family hl hr hs hk (currentAxis w) (currentCenter pace w d g N t)),
    waves_solenoidal hl hr hs hk _ _ _,?_⟩
  intro x
  rw [one_div]
  exact broad_sum (A := currentAmplitude pace w Q d g N t) hl (pace.B_pos N n)
    (fun p hp => (Finset.mem_filter.mp hp).2) hs hk
    (fun p hp => (h.packet hd (hi hp)).2.2.1)
    (fun p hp => (h.packet hd (hi hp)).2.2.2.1)
    (prior_grid_weight (pace := pace) (level := Sigma.fst) (active_level_card (pace := pace) hi) Q N) (currentCenter pace w d g N t) x

end Prior


end CriticalNS.Scheme
