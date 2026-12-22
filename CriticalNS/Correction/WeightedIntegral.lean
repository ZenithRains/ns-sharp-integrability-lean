module

public import CriticalNS.Vortex.PhysicalPairing
import Mathlib.Tactic.Ring

/-! 带权物理 L¹ 范数的积分估计。空间偏导的表示单独给出，可用于跳跃时刻。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {F : α → List Axis → Slice} {g : List Axis → Slice} {k : ℕ} {ν L d D : ℝ}

/-- 先合并所有偏导的模长，再积分。 -/
theorem jetMass_integral_le (w : ℝ) (x : Torus)
    (hF : ∀ j ∈ words k, Integrable (fun r => F r j x) μ)
    (he : ∀ j ∈ words k, g j x = ν • ∫ r, F r j x ∂μ) :
    jetMass w k g x ≤ |ν| * ∫ r, jetMass w k (F r) x ∂μ := by
  have hi (j : List Axis) (hj : j ∈ words k) :
      Integrable (fun r => ‖w ^ j.length • F r j x‖) μ :=
    ((hF j hj).smul (w ^ j.length)).norm
  unfold jetMass
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [he j hj, smul_comm, norm_smul, Real.norm_eq_abs, ← integral_smul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)

theorem integrable_jetMass_prod (w : ℝ)
    (hF : ∀ j ∈ words k, Integrable (Function.uncurry fun r => F r j) (μ.prod dx)) :
    Integrable (Function.uncurry fun r => jetMass w k (F r)) (μ.prod dx) :=
  integrable_finsetSum (f := fun j (p : α × Torus) => ‖w ^ j.length • F p.1 j p.2‖)
    (words k) fun j hj => ((hF j hj).smul (w ^ j.length)).norm

variable [SFinite μ]

theorem integral_jetMass_le (w : ℝ)
    (hF : ∀ j ∈ words k, Integrable (Function.uncurry fun r => F r j) (μ.prod dx))
    (he : ∀ j ∈ words k, ∀ x, g j x = ν • ∫ r, F r j x ∂μ) :
    (∫ x, jetMass w k g x ∂dx) ≤ |ν| * ∫ r, ∫ x, jetMass w k (F r) x ∂dx ∂μ := by
  have hi := integrable_jetMass_prod w hF
  have hg (j : List Axis) (hj : j ∈ words k) : Integrable (g j) dx :=
    ((hF j hj).integral_prod_right.smul ν).congr (.of_forall fun x => (he j hj x).symm)
  have ha : ∀ᵐ x ∂dx, ∀ j ∈ words k, Integrable (fun r => F r j x) μ :=
    (words k).eventually_all.mpr fun j hj => (hF j hj).prod_left_ae
  rw [integral_integral_swap hi, ← integral_const_mul]
  refine integral_mono_ae (jetMass_integrable w hg) (hi.integral_prod_right.const_mul _) ?_
  filter_upwards [ha] with x hx
  exact jetMass_integral_le w x hx fun j hj => he j hj x

/-- D 可取物理 d²。时间权重与积分测度均不必归一化。 -/
theorem physicalNorm_integral_le {C : α → ℝ} (hL : 0 < L) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hF : ∀ j ∈ words k, Integrable (Function.uncurry fun r => F r j) (μ.prod dx))
    (he : ∀ j ∈ words k, ∀ x, g j x = ν • ∫ r, F r j x ∂μ)
    (hC : Integrable C μ) (hC₀ : ∀ᵐ r ∂μ, 0 ≤ C r)
    (hb : ∀ᵐ r ∂μ, ENNReal.ofReal D * physicalNorm L d k 1 (F r) ≤ ENNReal.ofReal (C r)) :
    ENNReal.ofReal D * physicalNorm L d k 1 g ≤ ENNReal.ofReal (|ν| * ∫ r, C r ∂μ) := by
  have hi := integrable_jetMass_prod (d / L) hF
  have hg (j : List Axis) (hj : j ∈ words k) : Integrable (g j) dx :=
    ((hF j hj).integral_prod_right.smul ν).congr (.of_forall fun x => (he j hj x).symm)
  have ha : ∀ᵐ r ∂μ, ∀ j ∈ words k, Integrable (F r j) dx :=
    (words k).eventually_all.mpr fun j hj => (hF j hj).prod_right_ae
  rw [physicalNorm_one_jetMass hL hd hg, ← ENNReal.ofReal_mul hD]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_jetMass_le (d / L) hF he) (pow_nonneg hL.le 3)) hD).trans ?_
  calc
    _ = |ν| * ∫ r, D * (L ^ 3 * ∫ x, jetMass (d/L) k (F r) x ∂dx) ∂μ := by
        rw [integral_const_mul, integral_const_mul]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae
          ((hi.integral_prod_left.const_mul _).const_mul _) hC ?_) (abs_nonneg _)
        filter_upwards [ha, hb, hC₀] with r hr h₁ h₂
        rw [physicalNorm_one_jetMass hL hd hr, ← ENNReal.ofReal_mul hD] at h₁
        exact (ENNReal.ofReal_le_ofReal_iff h₂).mp h₁

end CriticalNS.Damped
