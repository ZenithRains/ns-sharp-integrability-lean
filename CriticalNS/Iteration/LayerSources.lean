module

public import CriticalNS.Iteration.DampedLocalStep
public import CriticalNS.Iteration.GridImpulseSum
public import CriticalNS.Iteration.GridEnergyStep
public import CriticalNS.Iteration.GridWaveTrace
public import CriticalNS.Iteration.ResidualSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 两类源在移动局域化下的恒等式。先利用原始支撑与振幅零点，再分解滤波后的残差。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Radial Directions ChoiceSpace
open scoped ENNReal
variable {n : ℕ} {E : ℝ → ℝ} {D b a q c R r t g s : ℝ} {F : ℝ → Residual}

theorem LocalResidualAt.fixed {G : Residual} (h : LocalResidualAt s G)
    (hR : 0 < R) (hD : R ≤ D/40) (hs : s ≤ layer n R 13 / D) :
    gatedLayer n hR hD 1 G = G := by
  rw [gatedLayer,one_smul,activeLayer]
  exact layerLocalize_eq_of_agree n hR hD _ _ _ (h.mono hs)

theorem LocalSource.fixed (h : LocalSource n E c b a D r F)
    (ha : 0 < a) (hq : 0 < q) (hsmall : 5*q ≤ 2) :
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a q t)
      (hD : extendedRadius E c b a q t ≤ D/40),
      gatedLayer n hR hD (gateTime E b a q t) (F t) = F t := by
  filter_upwards [h.quiet,h.localAt] with t ht hl
  intro hR hD
  rcases le_or_gt (energyTime E b a t) 2 with he|he
  · rw [ht he,map_zero]
  have hg : gateTime E b a q t = 1 := switch_one hq (hsmall.trans he.le)
  have hr := extendedRadius_eq ha (by linarith : q ≤ energyTime E b a t) c
  rw [hg]
  refine hl.fixed hR hD (div_le_div_of_nonneg_right ?_ (by linarith))
  rw [← hr,← layer_zero]
  exact (layer_strict n hR (by norm_num : (0:ℝ) < 13)).le

theorem filtered_sources {F F₀ G : Residual} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (C : Residual →ₗ[ℝ] Residual) (hf : C F = F) (hg : C G = G) :
    F - C (lowResidual hℓ F₀) = C (F - lowResidual hℓ F₀) ∧
    lowResidual hℓ G - C (lowResidual hℓ G) =
      C (highResidual hℓ G) - highResidual hℓ G := by
  rw [map_sub,hf,highResidual_eq,map_sub,hg]
  exact ⟨rfl,by abel⟩

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q m l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

theorem gridPointSource_zero {p : GridCopy J} (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (h : gridAmplitude Q d b m e G z p.1 t = 0) :
    gridPointSource D Q d b m e G z t p = 0 := by
  rw [gridPointSource,gridAmplitude_deriv_zero hb hd h,mul_zero,zero_smul]

theorem gridPointSource_local {p : GridCopy J} :
    LocalResidualAt (flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z p.1 t)) 0)
      (projectForce (gridPointSource D Q d b m e G z t p)) := by
  intro φ ψ h
  have he : flatDist (gridCopyPos D⁻¹ (gridCenter D Q d b m e G z) t p) 0 =
      flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z p.1 t)) 0 := by
    unfold gridCopyPos
    rw [← act_zero p.2,flatDist_act,act_zero]
  rw [projectForce_apply,projectForce_apply,gridPointSource_apply,gridPointSource_apply,h _ he.le]

theorem impulseSum_fixed (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hR : 0 < R) (hD : R ≤ D/40)
    (h : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t ≠ 0 →
      g = 1 ∧ flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t)) 0 ≤ layer n R 10 / D) :
    let μ := impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t
    gatedLayer n hR hD g μ = μ := by
  have hD₀ : 0 < D := by linarith
  dsimp only
  rw [impulseSum_copies hD₀ hb hd,map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hz : gridAmplitude Q d b m e G z p.1 t = 0
  · rw [gridPointSource_zero (p := p) hb hd hz]
    have : projectForce 0 = 0 := by ext; rfl
    rw [this,map_zero]
  obtain ⟨hg,hp⟩ := h _ (copies_mem.mp hp) hz
  rw [hg]
  exact gridPointSource_local.fixed hR hD (hp.trans (div_le_div_of_nonneg_right
    ((layer_strict n hR) (by norm_num : (10:ℝ) < 13)).le hD₀.le))


end CriticalNS.Scheme
