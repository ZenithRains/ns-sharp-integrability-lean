module

public import CriticalNS.Foundation.Tests
public import CriticalNS.Iteration.StepInput
public import CriticalNS.Iteration.DampedSpatialTest
import Mathlib.Tactic.Positivity

/-! 测试场的统一空间界和误差的应力部分。测试场可有非零空间均值。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Topology ENNReal ContDiff

variable {I : Set ℝ} {φ : Velocity}

theorem Test.smoothScalar {ψ : ℝ → Torus → ℝ} (h : Test I ψ) (t : ℝ) :
    SmoothScalar (ψ t) :=
  h.smooth.comp (f := fun x : Axis → ℝ => (t,x)) (contDiff_const.prodMk contDiff_id)

theorem Test.smoothSlice (h : Test I φ) (t : ℝ) : SmoothSlice (φ t) :=
  fun i => (h.component i).smoothScalar t

theorem SolenoidalTest.divergence (h : SolenoidalTest φ) (t : ℝ) :
    divergenceX (φ t) = 0 := funext (h t)

theorem Test.gradient (h : Test I φ) (D : ℝ) :
    Test I (fun t => spatialGradient D (φ t)) := by
  constructor
  · refine (contDiff_piLp 2).mpr (fun j => ?_)
    simp only [spatialGradient_apply]
    have hp : ContDiff ℝ ∞ (fun z : ℝ × (Axis → ℝ) => partialSlice j (φ z.1) (project z.2)) :=
      (contDiff_piLp 2).mpr fun i => ((h.component i).partialX j).smooth
    exact (contDiff_const (c := D⁻¹)).smul hp
  obtain ⟨K,hK,hI,hz⟩ := h.compact_time
  refine ⟨K,hK,hI,fun t ht x => ?_⟩
  ext j i
  simp only [spatialGradient_apply,PiLp.smul_apply,partialSlice_apply,CriticalNS.partialX,hz t ht,
    PiLp.zero_apply,deriv_const,smul_zero]

theorem Test.gradient_bound (h : Test I φ) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, ‖spatialGradient D (φ t) x‖ ≤ C := by
  have hg := h.gradient D
  obtain ⟨C,hC⟩ := hg.compact.exists_bound_of_continuous hg.continuous
  exact ⟨C,(norm_nonneg _).trans (hC (0,0)),fun t x => hC (t,x)⟩

variable [Scale.Exponents] {b a C r : ℝ}

theorem Scheme.stressNorm_of_budget {F : Residual} (ha : 0 < a)
    (h : Scheme.residualBudget b a F ≤ ENNReal.ofReal r) :
    stressNorm 1 F ≤ ENNReal.ofReal (a*r) := by
  have hh : ENNReal.ofReal a⁻¹ * stressNorm 1 F ≤ ENNReal.ofReal r :=
    le_add_self.trans h
  rw [ENNReal.ofReal_mul ha.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hh (ENNReal.ofReal a))
  rw [← mul_assoc,← ENNReal.ofReal_mul ha.le,mul_inv_cancel₀ ha.ne',ENNReal.ofReal_one,one_mul]

theorem Scheme.residual_test_bound {F : Residual} {ψ : Slice} (ha : 0 < a) (hr : 0 ≤ r)
    (h : Scheme.residualBudget b a F ≤ ENNReal.ofReal r) (hs : SmoothSlice ψ)
    (hd : divergenceX ψ = 0) (hC : ∀ x, ‖spatialGradient 1 ψ x‖ ≤ C) :
    |F (projectTest ψ hs)| ≤ C * a * r := by
  refine (stressNorm_bound (mul_nonneg ha.le hr) (Scheme.stressNorm_of_budget ha h)
    (projectTest ψ hs) (by rw [Scheme.spatialGradient_project_solenoidal hs hd]; exact hC)).trans_eq ?_
  rw [mul_comm _ C,← mul_assoc]

variable {E : ℝ → ℝ} {W Y : Velocity} {G : ℝ → Residual}

theorem Scheme.PhysicalBounds.test_bound
    (h : Scheme.PhysicalBounds E b a r W Y G) (ha : 0 < a) (hr : 0 ≤ r)
    (hφ : Test I φ) (hd : SolenoidalTest φ)
    (hC : ∀ t x, ‖spatialGradient 1 (φ t) x‖ ≤ C) :
    ∀ᵐ t, |G t (projectTest (φ t) (hφ.smoothSlice t))| ≤ C * a * r := by
  filter_upwards [h.residual] with t ht
  exact Scheme.residual_test_bound ha hr ht (hφ.smoothSlice t) (hd.divergence t) (hC t)

theorem Test.residual_budget (hφ : Test I φ) (hd : SolenoidalTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : ℝ → ℝ} {W Y : Velocity} {G : ℝ → Residual} {b a r : ℝ},
      Scheme.PhysicalBounds E b a r W Y G → 0 < a → 0 ≤ r →
      ∀ᵐ t, |G t (projectTest (φ t) (hφ.smoothSlice t))| ≤ C * a * r := by
  obtain ⟨C,hC,hg⟩ := hφ.gradient_bound 1
  exact ⟨C,hC,fun h ha hr => h.test_bound ha hr hφ hd hg⟩

open Scale

theorem Test.step_budget (hφ : Test I φ) (hd : SolenoidalTest φ) (hE : LipEnergy E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N n : ℕ) {W Y : Velocity} {G : ℝ → Residual},
      let a := δ (1+supEnergy E) γ₁ N n
      Scheme.PhysicalBounds E (B N n) a (ρ N n) W Y G →
      ∀ᵐ t, |G t (projectTest (φ t) (hφ.smoothSlice t))| ≤ C * a * ρ N n ∧
        C * a * ρ N n ≤ C * a := by
  obtain ⟨C,hC,h⟩ := hφ.residual_budget hd
  refine ⟨C,hC,?_⟩
  intro N n W Y G a hg
  have ha : 0 < a := δ_pos (start_pos hE) γ₁ N n
  filter_upwards [h hg ha (ρ_pos N n).le] with t ht
  exact ⟨ht,mul_le_of_le_one_right (mul_nonneg hC ha.le) (ρ_le_one N n)⟩

end CriticalNS
