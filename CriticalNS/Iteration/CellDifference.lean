module

public import CriticalNS.Iteration.CellChoice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 原文 fdata。在真实格上旧力与修正力的差逐点等于本格误差，格外几乎处处为零。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Radial ChoiceSpace
open scoped ENNReal NNReal
variable {b a c D r T P S : ℝ} {E : ℝ → ℝ} {n : ℕ} {F : ℝ → Residual}
    {I : Finset ℤ} {A : ↥I → Residual}

theorem difference_on (hb : 0 < b) (F : ℝ → Residual) (A : ↥I → Residual)
    (j : ↥I) {t : ℝ} (ht : t ∈ cell (τ b) (midpoint b j)) :
    F t - corrected (τ b) (midpoint b) F A t = A j := by
  rw [corrected_on (midpoint_spaced hb I) j ht,sub_sub_cancel]

theorem difference_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J : SpatialTest →ₗ[ℝ] X}
    (hb : 0 < b) (hP : 0 ≤ P) (hA : ∀ j, dualSize J (A j) ≤ ENNReal.ofReal P)
    (hgrid : ∀ᵐ t, (∀ j : ↥I, t ∉ cell (τ b) (midpoint b j)) → F t = 0) :
    ∀ᵐ t, dualSize J (F t - corrected (τ b) (midpoint b) F A t) ≤ ENNReal.ofReal P := by
  filter_upwards [hgrid] with t ht
  by_cases h : ∃ j : ↥I, t ∈ cell (τ b) (midpoint b j)
  · obtain ⟨j,hj⟩ := h
    rw [difference_on hb F A j hj]
    exact hA j
  push Not at h
  rw [ht h,corrected_off h,sub_zero]
  exact (dualSize_le_iff hP).mpr fun _ _ => by simp [hP]

theorem LocalSource.fdata (h : LocalSource n E c b a D r F)
    (hb : 0 < b) (ha : 0 < a) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hr : 0 ≤ r) (hp : 0 ≤ P) (hs : 0 ≤ S)
    {A : ↥(timeCells (T/spacing b a)) → Residual}
    (hf : ∀ j, forceNorm (A j) ≤ ENNReal.ofReal P)
    (ht : ∀ j, stressNorm D (A j) ≤ ENNReal.ofReal S)
    (he : ∀ j, EquivariantResidual (A j)) :
    let F' := corrected (τ b) (midpoint b) F A
    (∀ φ, AEStronglyMeasurable (fun t => F' t φ) volume) ∧
    (∀ᵐ t, EquivariantResidual (F' t)) ∧
    (∀ᵐ t, forceNorm (F' t) ≤ ENNReal.ofReal (r + P)) ∧
    (∀ᵐ t, forceNorm (F t - F' t) ≤ ENNReal.ofReal P) ∧
    (∀ᵐ t, stressNorm D (F t - F' t) ≤ ENNReal.ofReal S) := by
  have ho := h.off_grid hb ha hT
  exact ⟨fun φ => corrected_measurable (h.measurable φ) _ _ _,
    h.equiv.mono fun _ hx => corrected_equivariant hx he,
    h.force.mono fun _ hx => corrected_dual (midpoint_spaced hb _) hr hp hx hf,
    difference_dual hb hp hf ho,difference_dual hb hs ht ho⟩


end CriticalNS.Scheme
