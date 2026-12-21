module

public import Hexagon.DampedSingleInput
public import Hexagon.NextTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! 全环面构造的时间延拓和物理单位恢复。速度及其时间导数直接入方程，
不在此步骤另行施加 Leray 投影。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale
open scoped Real Topology ENNReal

variable {E : ℝ → ℝ} {V W Y : Velocity} {F : ℝ → Residual}
    {b a l D ν q T α β r b' : ℝ}

def stepResidual (D ν : ℝ) (V Y : Velocity) (t : ℝ) :=
  momentumResidual D ν (V t) (Y t)

theorem stepResidual_equation (h : GlobalTrace V Y) (D ν : ℝ) :
    ∀ᵐ t, StepEquation D ν (V t) (Y t) (stepResidual D ν V Y t) := by
  filter_upwards [h.slope] with t ht
  intro φ
  rw [stepResidual,momentumResidual,dite_eq_left (momentum_smooth (h.smooth _) ht D ν)]
  rfl

theorem stepResidual_transfer (h : GlobalTrace V Y)
    (hz : ∀ t ∉ Icc α β, V t = 0)
    {P : Residual → Prop} (h₀ : P 0)
    (he : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R, StepEquation D ν (V t) (Y t) R ∧ P R) :
    ∀ᵐ t, StepEquation D ν (V t) (Y t) (stepResidual D ν V Y t) ∧ P (stepResidual D ν V Y t) := by
  have hq := h.zero_source (Icc α β)ᶜ hz (stepResidual_equation h D ν)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he,
    h.slope,hq,stepResidual_equation h D ν] with t ht hy hx heq
  refine ⟨heq,?_⟩
  by_cases hm : t ∈ Icc α β
  · obtain ⟨R,hR,hp⟩ := ht hm
    rw [stepResidual,hR.residual_eq (h.smooth t) hy]
    exact hp
  rw [hx hm]
  exact h₀

theorem restore_input (h : GlobalTrace V Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a)
    (hz : ∀ t, energyTime E b a t ≤ 2*q → V t = 0)
    (hm : ∀ t, (∫ x, V t x ∂dx) = 0) (hd : ∀ t, divergenceX (V t) = 0) :
    Input E (a*q) (restoreVelocity b l V) (restoreSlope b l Y) := by
  subst a
  refine ⟨trace_restored h hb hl,?_,?_,?_⟩
  · intro s hs
    have h₀ := hz ((timeUnit b l)⁻¹*s)
    rw [quiet_physical hb hl,mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne'] at h₀
    rw [restoreVelocity,pullVelocity,h₀ (by linarith),smul_zero]
  · intro s
    simp only [restoreVelocity,pullVelocity,Pi.smul_apply,integral_smul,hm,smul_zero]
  · intro s
    rw [restoreVelocity,pullVelocity,divergenceX_smul (h.smooth _),hd]
    funext x
    simp

theorem restore_bounds (h : GlobalTrace V Y) (hb : 0 < b) (hl : 0 < l)
    (hd : ∀ t, divergenceX (V t) = 0)
    (he : ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (V t) (Y t) (F t) ∧
      residualBudget b' a (b • F t) ≤ ENNReal.ofReal r)
    (hΔ : ∀ t, √b * physicalL1 (1/l) (physicalLaplace (1/l) (V t)) ≤ b')
    (hg : ∀ t, gap (E (timeUnit b l * t)) a (∫ x, ‖(U b l • V t) x‖^2 ∂dx)) :
    PhysicalBounds E b' a r (restoreVelocity b l V) (restoreSlope b l Y)
      (restoreResidual b l F) := by
  have ht := timeUnit_pos hb hl
  have hu := U_pos hb hl
  refine ⟨?_,ae_pull_time (inv_pos.mpr ht) (he.mono fun _ ht => ht.2),?_,?_⟩
  · filter_upwards [ae_pull_time (inv_pos.mpr ht) he] with s hs
    have hdiv : divergenceX (restoreVelocity b l V s) = 0 := by
      rw [restoreVelocity,pullVelocity,divergenceX_smul (h.smooth _),hd]
      funext x
      simp
    apply (StepEquation.rescale_iff hb hl ((trace_restored h hb hl).smooth s) hdiv).mp
    rw [restoreVelocity,restoreSlope,pullVelocity,pullVelocity,
      restoreResidual,inv_smul_smul₀ hu.ne',inv_smul_smul₀ hb.ne',smul_smul,
      show (U b l)⁻¹ * timeUnit b l * (U b l * (timeUnit b l)⁻¹) = 1 by field_simp,one_smul]
    exact hs.1
  · intro s
    rw [restore_laplace h.smooth hb hl,← physicalL1_laplace (one_div_pos.mpr hl)]
    exact hΔ _
  intro s
  have hi := hg ((timeUnit b l)⁻¹*s)
  rwa [mul_inv_cancel_left₀ ht.ne'] at hi

theorem restore_step {A S : ℝ} (h : GlobalTrace V Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (hq : 0 ≤ q) (hb' : 0 ≤ b')
    (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hz : ∀ t, energyTime E b a t ≤ 2*q → V t = 0)
    (hm : ∀ t, (∫ x, V t x ∂dx) = 0) (hd : ∀ t, divergenceX (V t) = 0)
    (heq : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation (1/l) (√b)⁻¹ (V t) (Y t) R ∧
      DualPrice (1/l) R A S ∧ residualBudget b' (a*q) (b • R) ≤ ENNReal.ofReal r)
    (hg : ∀ t ∈ Icc α β,
      √b * physicalL1 (1/l) (physicalLaplace (1/l) (V t)) ≤ b' ∧
      gap (E (timeUnit b l * t)) (a*q) (∫ x, ‖(U b l • V t) x‖^2 ∂dx)) :
    let R := stepResidual (1/l) (√b)⁻¹ V Y
    (∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (V t) (Y t) (R t) ∧ DualPrice (1/l) (R t) A S) ∧
    (∀ t, gap (E (timeUnit b l * t)) (a*q) (∫ x, ‖(U b l • V t) x‖^2 ∂dx)) ∧
    Input E (a*q) (restoreVelocity b l V) (restoreSlope b l Y) ∧
    PhysicalBounds E b' (a*q) r (restoreVelocity b l V) (restoreSlope b l Y)
      (restoreResidual b l R) := by
  subst a
  intro R
  have ha := mul_pos hb hl
  have h₀ (t) (ht : t ∉ Icc α β) : energyTime E b (b*l) t = 0 :=
    energyTime_external hb ha hT hwin (fun ht' => ht (Ioo_subset_Icc_self ht'))
  have hout (t) (ht : t ∉ Icc α β) := hz t ((h₀ t ht).trans_le (by positivity))
  have hp : DualPrice (1/l) 0 A S ∧
      residualBudget b' (b*l*q) (b • (0:Residual)) ≤ ENNReal.ofReal r :=
    ⟨(DualPrice.zero _).mono hA hS,by simp [residualBudget,forceNorm,stressNorm,dualSize]⟩
  have href := stepResidual_transfer h hout hp heq
  have hfull (t : ℝ) :
      √b * physicalL1 (1/l) (physicalLaplace (1/l) (V t)) ≤ b' ∧
      gap (E (timeUnit b l * t)) (b*l*q) (∫ x, ‖(U b l • V t) x‖^2 ∂dx) := by
    by_cases ht : t ∈ Icc α β
    · exact hg t ht
    have hE := h₀ t ht
    rw [energyTime,mul_div_cancel_left₀ _ hb.ne',div_eq_iff ha.ne',zero_mul] at hE
    rw [hout t ht,hE]
    have hq' := mul_nonneg ha.le hq
    simp [physicalLaplace,laplacian_null,physicalL1,gap,hb',hq']
  exact ⟨href.mono (fun _ ht => ⟨ht.1,ht.2.1⟩),fun t => (hfull t).2,
    restore_input h hb hl rfl hz hm hd,
    restore_bounds h hb hl hd (href.mono fun _ ht => ⟨ht.1,ht.2.2⟩)
      (fun t => (hfull t).1) (fun t => (hfull t).2)⟩

end Hexagon.Positive.Plain
