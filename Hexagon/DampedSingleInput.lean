module

public import Hexagon.StepInput
public import Hexagon.TraceMeasurable
public import Hexagon.DampedSingleTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 公开单步命题的物理输入

直接对原速度要求空间平滑、局部全阶时间 Lipschitz、逐时均值零及无散。
时间导数代表取所有空间点共用的满测时间集。不引入投影原像或空间局域条件。
-/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter Hexagon.Fourier Chart Damped Scale Hexagon.Positive
open scoped Real NNReal ENNReal

variable {E : ℝ → ℝ} {v H : Velocity} {F : ℝ → Residual}
    {D b a l r C ν : ℝ}

theorem Damped.GlobalTrace.slope_zero (h : GlobalTrace v H) (I : Set ℝ)
    (hz : ∀ t ∈ I, v t = 0) :
    ∀ᵐ t, t ∈ I → H t = 0 := by
  filter_upwards [h.derivative,ae_zero_epochs (E := Vec) I] with t hd ht
  intro hm
  funext x
  exact ht hm _ _ (fun s hs => congrFun (hz s hs) x) (hd x)

theorem Damped.GlobalTrace.zero_source (h : GlobalTrace v H) (I : Set ℝ)
    (hz : ∀ t ∈ I, v t = 0) (hf : ∀ᵐ t, StepEquation D ν (v t) (H t) (F t)) :
    ∀ᵐ t, t ∈ I → F t = 0 := by
  filter_upwards [h.slope_zero I hz,hf] with t ht he
  intro hm
  rw [hz t hm,ht hm] at he
  ext φ
  exact (he φ).trans ((StepEquation.null D ν) φ).symm

namespace Positive.Plain

structure Input (E : ℝ → ℝ) (a : ℝ) (v H : Velocity) : Prop where
  trace : GlobalTrace v H
  quiet : ∀ t, E t ≤ 2*a → v t = 0
  mean : ∀ t, (∫ x, v t x ∂dx) = 0
  div : ∀ t, divergenceX (v t) = 0

namespace Input

theorem rescaled_div (h : Input E a v H) (b l t : ℝ) :
    divergenceX (rescaledVelocity b l v t) = 0 := by
  rw [rescaledVelocity,divergenceX_smul (h.trace.smooth _),h.div]
  funext x
  simp

theorem rescaled_mean (h : Input E a v H) (b l t : ℝ) :
    (∫ x, rescaledVelocity b l v t x ∂dx) = 0 :=
  rescaledVelocity_mean (h.mean _)

theorem rescaled_quiet (h : Input E a v H) (hb : 0 < b) (hl : 0 < l)
    (heq : b*l = a) (t : ℝ) (ht : energyTime E b a t ≤ 2) :
    rescaledVelocity b l v t = 0 := by
  subst a
  rw [rescaledVelocity,h.quiet _ ((quiet_physical hb hl _ _ _).mp ht),smul_zero]

theorem rescaled_eqn (h : Input E a v H) (g : PhysicalBounds E b a r v H F)
    (hb : 0 < b) (hl : 0 < l) :
    ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (rescaledVelocity b l v t) (rescaledSlope b l H t)
      (rescaledResidual b l F t) := by
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) g.equation] with t ht
  exact (StepEquation.rescale_iff hb hl (h.trace.smooth _) (h.div _)).mpr ht

theorem rescaled_budget (g : PhysicalBounds E b a r v H F)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) :
    ∀ᵐ t, forceNorm (rescaledResidual b l F t) + stressNorm (1/l) (rescaledResidual b l F t)
      ≤ ENNReal.ofReal r := by
  subst a
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) g.residual] with t ht
  rwa [rescaledResidual,budget_scaled hb hl]

theorem quiet_source (h : Input E a v H) (g : PhysicalBounds E b a r v H F)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) :
    ∀ᵐ t, energyTime E b a t ≤ 2 → rescaledResidual b l F t = 0 :=
  (h.trace.rescale hb hl).zero_source {t | energyTime E b a t ≤ 2}
    (h.rescaled_quiet hb hl heq) (h.rescaled_eqn g hb hl)

theorem gap_rate (h : Input E a v H) (g : PhysicalBounds E b a r v H F)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (hC : 0 ≤ C)
    (hη : η b γ₁ ≤ 1/16) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (htop : ∀ t x, ‖v t x‖ ≤ C * (b^2/l)) (s t : ℝ) :
    |gapAt E v b a s - gapAt E v b a t| ≤ (1/4+4*C) * |s-t| := by
  subst a
  have hv := h.trace.rescale hb hl
  exact old_gap_rate hb hl hC hη hr hr' he htop rfl hv.smooth
    (h.rescaled_div b l) (h.rescaled_mean b l) hv.lip
    (fun _ => rescaledVelocity_laplace hb hl (h.trace.smooth _) (g.laplace _))
    ((rescaled_budget g hb hl rfl).mono fun _ ht => le_trans le_self_add ht)
    (hv.grid_data (h.rescaled_eqn g hb hl)) s t

end Input
end Positive.Plain
end Hexagon
