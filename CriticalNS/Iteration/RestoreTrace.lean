module

public import CriticalNS.Iteration.TraceEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从单步归一化坐标返回物理坐标，时间斜率同时计入振幅与时间倍率。 -/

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

def restoreVelocity (b l : ℝ) := pullVelocity (timeUnit b l)⁻¹ (U b l)
def restoreSlope (b l : ℝ) := pullVelocity (timeUnit b l)⁻¹ (U b l * (timeUnit b l)⁻¹)
def restoreResidual (b l : ℝ) (F : ℝ → Residual) (s : ℝ) :=
  b • F ((timeUnit b l)⁻¹ * s)

theorem trace_restored (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l) :
    GlobalTrace (restoreVelocity b l W) (restoreSlope b l Y) :=
  h.pull (inv_pos.mpr (timeUnit_pos hb hl)) (U b l)

theorem restore_project (h : ∀ t, SmoothSlice (W t)) (b l : ℝ) :
    projectVelocity (restoreVelocity b l W) = restoreVelocity b l (projectVelocity W) := by
  funext s
  exact leray_smul (h _) _

theorem restore_project_slope (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l) :
    ∀ᵐ s, projectVelocity (restoreSlope b l Y) s = restoreSlope b l (projectVelocity Y) s := by
  filter_upwards [ae_pull_time (inv_pos.mpr (timeUnit_pos hb hl)) h.slope] with s hs
  exact leray_smul hs _

theorem rescale_restore (hb : 0 < b) (hl : 0 < l) (V : Velocity) :
    rescaledVelocity b l (restoreVelocity b l V) = V := by
  funext t
  rw [rescaledVelocity,restoreVelocity,pullVelocity,inv_mul_cancel_left₀ (timeUnit_pos hb hl).ne',
    inv_smul_smul₀ (U_pos hb hl).ne']

theorem restore_rescale (hb : 0 < b) (hl : 0 < l) (V : Velocity) :
    restoreVelocity b l (rescaledVelocity b l V) = V := by
  funext t
  rw [restoreVelocity,pullVelocity,rescaledVelocity,mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne',
    smul_inv_smul₀ (U_pos hb hl).ne']

theorem restore_add (b l : ℝ) (V W : Velocity) :
    restoreVelocity b l (V+W) = restoreVelocity b l V + restoreVelocity b l W := by
  funext t
  simp only [restoreVelocity,pullVelocity,Pi.add_apply,smul_add]

theorem LayerTrace.restore (h : LayerTrace n E c b a (1/l) 17 (2*q) W Y)
    (hc : 0 ≤ c) (hb : 0 < b) (hl : 0 < l) (he : b*l = a) :
    LocatedInput (n+1) E c (a*q) (restoreVelocity b l W) (restoreSlope b l Y) := by
  subst a
  have ht := (timeUnit_pos hb hl).ne'
  have g := h.mono hc hb (mul_pos hb hl) (one_div_pos.mpr hl)
    (by norm_num : (17:ℝ) ≤ 20) le_rfl
  refine ⟨trace_restored h.trace hb hl, fun s => equivariant_scale (h.localAt _).2.1 _,?_,?_⟩
  · intro s x hx
    have h' := (g.localAt ((timeUnit b l)⁻¹ * s)).2.2 x
    rw [layer_twenty,radius_physical hb hl,mul_inv_cancel_left₀ ht] at h'
    rw [restoreVelocity,pullVelocity,Pi.smul_apply,h' hx,smul_zero]
  intro s hs
  have hz := (h.localAt ((timeUnit b l)⁻¹ * s)).1
  rw [quiet_physical hb hl,mul_inv_cancel_left₀ ht] at hz
  rw [restoreVelocity,pullVelocity,hz (by linarith),smul_zero]


end CriticalNS.Scheme
