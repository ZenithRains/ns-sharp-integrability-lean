module

public import CriticalNS.Iteration.RateDepth
public import CriticalNS.Iteration.SlowCellLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 单格概率保留慢频率的 m⁻⁶(1+log m)³ 修正界。四次粗深度只在输出时使用。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

open MeasureTheory Damped Radial ChoiceSpace CriticalNS.Scheme CriticalNS.Fourier
open scoped ENNReal

variable (pace : Pace) {N n : ℕ} {d g : ℝ} {q γ p : ℝ}

def price (d g q : ℝ) (N n : ℕ) :=
  if pace.slow N then Slow.cellPrice pace.r d g q pace.K N n else
    cellScale (depthCost d g q) * m N n ^ 20 * Scale.ρ N n

def cellPrice (d : ℝ) (N n : ℕ) := pace.price d γ₁ γ₂ N n

theorem cellPrice_nonneg (d : ℝ) (N n : ℕ) : 0 ≤ pace.cellPrice d N n := by
  have hq := (γ₁_pos.trans γ₁_lt_γ₂).le
  unfold cellPrice price
  split
  · have hN := pace.slow_start ‹_›
    have h := cellScale_pos (Slow.depthScale_pos d γ₁_pos.le hq pace.K_pos.le).le
    have hl := Slow.logFactor_ge hN n
    have ht := zero_lt_one.trans_le hl
    have hm := Slow.m_pos hN n
    unfold Slow.cellPrice Slow.patchGain Slow.patchWeight
    positivity
  · have h := cellScale_pos (depthCost_pos d γ₁_pos.le hq).le
    have hr := Scale.ρ_pos N n
    positivity

theorem eventually_cellPrice_small (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n, pace.cellPrice d N n < ε := by
  filter_upwards [Slow.eventual_cellPrice_small pace.r_gt d γ₁ γ₂ pace.K hε,
    polynomial_ρ_small (cellScale (depthCost d γ₁ γ₂)) 20 hε] with N hs hc
  intro n
  unfold cellPrice price
  split
  · exact hs n
  · exact hc n

theorem eventual_cell_misfit_uniform (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ)
    (hq : 0 < q) (hp : q < 11 * p) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let D := 1 / pace.L d g N n
      let r := pace.ρ N n
      let C := pace.price d g q N n
      Scale.η (pace.B N n) q ≤ wavelength D k → wavelength D k ≤ 1 →
      ∀ d₀ : ℝ, 1 ≤ d₀ → d₀ < 2 → ∀ l ≤ k, wavelength d₀ l = wavelength D k →
      ∀ R : ℝ, pace.B N n ^ p ≤ R → R ≤ D / 40 →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
        stressNorm D G ≤ ENNReal.ofReal r →
      ∀ s ≤ layer n R 2 / D,
        (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
        CellLaw n l D γ d₀ R G C (C * wavelength D k) := by
  filter_upwards [Slow.eventual_cell_misfit_uniform pace.r_gt pace.K_pos hd hg hγ hq hp,
    Fourier.eventual_cell_misfit_uniform hd hg hγ hq hp] with N h₁ h₂
  intro n k
  by_cases hs : pace.slow N
  · simpa only [pace.L_slow hs, B, ρ, price, ite_eq_left hs] using h₁ n k
  · simpa only [pace.L_cubic hs, B, ρ, price, ite_eq_right hs] using h₂ n k

theorem eventual_cell_misfit (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / pace.L d g N n
      let r := pace.ρ N n
      let a := Scale.η (pace.B N n) Scale.γ₂
      let A := Scale.depthCost d g Scale.γ₂
      let C := pace.price d g Scale.γ₂ N n
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ A * Scale.m N n ^ 4 ∧
        a ≤ wavelength D k ∧ wavelength D k < 2*a ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ R : ℝ, pace.B N n ^ (19/20:ℝ) ≤ R → R ≤ D/40 →
        ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
          stressNorm D G ≤ ENNReal.ofReal r →
        ∀ s ≤ layer n R 2 / D,
          (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
          CellLaw n (k-j) D γ (wavelength D j) R G C (C * wavelength D k) := by
  have hq := Scale.γ₁_pos.trans Scale.γ₁_lt_γ₂
  filter_upwards [pace.eventual_cell_misfit_uniform hd hg hγ hq
    (by linarith [Scale.γ₂_lt_one_fifteenth] : Scale.γ₂ < 11 * (19 / 20 : ℝ)),
    pace.eventual_depth hd hg hq.le, pace.eventually_η_small hq,
    pace.eventually_B (eventually_ge_atTop d)] with N he hdepth hη hB
  intro n
  let D := 1 / pace.L d g N n
  have hD : 1 ≤ D := (one_le_div (pace.L_pos hd g N n)).mpr
    ((div_le_one (pace.B_pos N n)).mpr ((pace.δ_le_start hd hg N n).trans (hB n)))
  obtain ⟨k,hl,hu,hk⟩ := hdepth n
  have ht : wavelength D k ≤ 1 := hu.le.trans (by linarith [hη n])
  obtain ⟨j,hj,h₀,h₂,heq,_⟩ := position_depth hD ht
  exact ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,
    he n k hl ht _ h₀ h₂ (k-j) (Nat.sub_le k j) heq⟩

end CriticalNS.Pace
