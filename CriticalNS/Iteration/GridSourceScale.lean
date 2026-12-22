module

public import CriticalNS.Iteration.RateCell
public import CriticalNS.Iteration.GridSourcePrice
public import CriticalNS.Iteration.AdvectionFactors
public import CriticalNS.Iteration.UniformCellLaw
public import CriticalNS.Iteration.StepBudget
public import CriticalNS.Iteration.DampedLocalSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旧源与点力的代价。截断增长分别为 m² 和 m⁴。先保留单元误差与实际波长，最后代入迭代预算。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse Scale Radial ChoiceSpace
open scoped ENNReal
variable {N n : ℕ} {A P M U ℓ D : ℝ}

def filterBase (C K A P M : ℝ) := C * (K*A + lowMass*P) + (1+C) * (K*M)

theorem filterBase_scale {C c K x : ℝ} (hx : 1 ≤ x) (hcx : c ≤ C*x)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    filterBase c K A P M ≤ filterBase C K A P M * x := by
  have hp := lowMass_pos
  have hx' := zero_le_one.trans hx
  unfold filterBase
  calc
    _ ≤ C*x * (K*A + lowMass*P) + (x+C*x) * (K*M) :=
      add_le_add (mul_le_mul_of_nonneg_right hcx (by positivity))
        (mul_le_mul_of_nonneg_right (add_le_add hx hcx) (by positivity))
    _ = _ := by ring

theorem filterBase_mono {C K : ℝ} (hc : 0 ≤ C) (hK : 0 ≤ K)
    (hA : A ≤ 1) (hP : P ≤ 1) (M : ℝ) :
    filterBase C K A P M ≤ filterBase C K 1 1 M :=
  add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA hK)
    (mul_le_mul_of_nonneg_left hP lowMass_pos.le)) hc) _

theorem filterBase_nonneg {C K : ℝ} (hc : 0 ≤ C) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    0 ≤ filterBase C K A P M := by
  have hp := lowMass_pos
  unfold filterBase
  positivity

def priorForceBase (A P M : ℝ) := filterBase activeForceBase (1+lowMass) A P M
def priorStressBase (A P M : ℝ) := filterBase activeStressBase lowMoment A P M

theorem filtered_scale (hN : 2 ≤ N) (n : ℕ) (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    filteredForce n A P M ≤ priorForceBase A P M * m N n ^ 2 ∧
    filteredStress n A P M ≤ priorStressBase A P M * m N n ^ 4 := by
  have hm := adv_m_ge_one hN n
  exact ⟨filterBase_scale (one_le_pow₀ hm)
    (activeForce_scale hN n) (add_nonneg zero_le_one lowMass_pos.le) hA hP hM,
    filterBase_scale (one_le_pow₀ hm)
    (activeStress_scale hN n) lowMoment_pos.le hA hP hM⟩


def switchForceBase (U : ℝ) := priorForceBase 1 1 (switchBudget U)
def switchStressBase (U : ℝ) := 2 * priorStressBase 1 1 (switchBudget U)

theorem switchForceBase_nonneg (hU : 0 ≤ U) : 0 ≤ switchForceBase U :=
  filterBase_nonneg activeForceBase_nonneg (add_nonneg zero_le_one lowMass_pos.le)
    zero_le_one zero_le_one (switchBudget_nonneg hU)

theorem switchStressBase_nonneg (hU : 0 ≤ U) : 0 ≤ switchStressBase U :=
  mul_nonneg (by norm_num) (filterBase_nonneg activeStressBase_nonneg lowMoment_pos.le
    zero_le_one zero_le_one (switchBudget_nonneg hU))

theorem eventual_filtered_grid (d : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ℓ < 2*η (pace.B N n) γ₂ →
      filteredForce n (pace.ρ N n) (pace.cellPrice d N n) (switchBudget U) ≤
        switchForceBase U * m N n ^ 2 ∧
      filteredStress n (pace.ρ N n) (pace.cellPrice d N n) (switchBudget U) * ℓ ≤
        switchStressBase U * m N n ^ 4 * η (pace.B N n) γ₂ := by
  filter_upwards [eventually_ge_atTop 2, pace.eventually_cellPrice_small d zero_lt_one] with N hN hP
  intro n ℓ hℓ hr
  have hu := switchBudget_nonneg hU
  obtain ⟨hf,hs⟩ := filtered_scale hN n (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n) hu
  have h := m_nonneg N n
  have hK := add_nonneg zero_le_one lowMass_pos.le
  refine ⟨hf.trans (mul_le_mul_of_nonneg_right (filterBase_mono activeForceBase_nonneg hK
    (pace.ρ_le_one N n) (hP n).le _) (by positivity)), ?_⟩
  have hs' : priorStressBase (pace.ρ N n) (pace.cellPrice d N n) (switchBudget U) ≤
      priorStressBase 1 1 (switchBudget U) :=
    filterBase_mono activeStressBase_nonneg lowMoment_pos.le (pace.ρ_le_one N n) (hP n).le _
  have hb : 0 ≤ priorStressBase 1 1 (switchBudget U) :=
    filterBase_nonneg activeStressBase_nonneg lowMoment_pos.le zero_le_one zero_le_one hu
  refine (mul_le_mul (hs.trans (mul_le_mul_of_nonneg_right hs' (by positivity)))
    hr.le hℓ.le (by positivity)).trans (le_of_eq ?_)
  unfold switchStressBase
  ring

theorem eventual_price_restore {d g h C S : ℝ} (hd : 0 < d) (hgh : g < h)
    (hC : 0 ≤ C) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ F : Residual,
      DualPrice (1 / L d g N n) F (C * m N n ^ i) (S * m N n ^ j * η (B N n) h) →
      residualBudget (B N (n+1)) (δ d g N (n+1)) (B N n • F) ≤
        ENNReal.ofReal (ρ N (n+1)) := by
  filter_upwards [eventually_ge_atTop 2, absorb_ratios hgh (max C S) (↑(max i j))]
    with N hN hb
  intro n F hf
  have h₁ := adv_m_ge_one hN n
  have h₂ := m_nonneg N n
  have hp := hC.trans (le_max_left C S)
  have hη := η_pos (B_pos N n) h
  have hA : C * m N n ^ i ≤ max C S * m N n ^ (max i j) :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h₁ (le_max_left i j))
      (by positivity) hp
  have hS : S * m N n ^ j ≤ max C S * m N n ^ (max i j) :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ h₁ (le_max_right i j))
      (by positivity) hp
  have hf' := hf.mono hA (mul_le_mul_of_nonneg_right hS hη.le)
  exact budget_next hd hf'.force_nonneg hf'.force hf'.stress
    (by simpa only [Real.rpow_natCast] using hb n)


theorem filtered_and_local {R r g A' S' : ℝ} {v z w y : Slice}
    {F F' G T : Residual} (hR : 0 < R) (hr : R ≤ D/40) (h : 0 < r)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (hf : let C := gatedLayer n hR hr g
      DualPrice D (F - C (lowResidual h F') + (lowResidual h G - C (lowResidual h G))) A P)
    (hl : DualPrice D (localRemainder n hR hr g hv hz hw hy T) A' S') :
    DualPrice D (F + localResidual n hR hr h g hv hz hw hy F' G T + lowResidual h G)
      (A+A') (P+S') := by
  rw [localResidual_source]
  exact hf.add hl


end CriticalNS.Scheme
