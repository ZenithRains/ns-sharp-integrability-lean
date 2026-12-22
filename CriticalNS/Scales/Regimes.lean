module

public import Mathlib.Tactic.Positivity.Core
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Logarithmic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract Scale Regimes, Cubic vs. Logarithmic Pace Realizations, and Step Contexts

Monograph chapter `CriticalNS.Scales.Regimes` consolidating 4 topological layer sections.
-/

public section
noncomputable section

section Shard_RateScale

/-!
# Axiomatic Stage-Scale Regimes (`ScaleRegime`) and Unified Growth Mode (`Pace`)

Defines the abstract `ScaleRegime N` structure encapsulating the 8 core algebraic, monotonic, and
summability axioms shared by rapid cubic growth (`ScaleRegime.cubic`, `B_n = exp(m_n³)`) and
parametric slow polynomial growth (`ScaleRegime.logarithmic`, `B_n = m_n^{K m_n}`, `ρ_n = m_n^{-r}`
for `8 + 4 * shellExp < r` and `r + shellExp < K`, allowing `r → 12⁺` and `K → 13⁺` as
`shellDecay → 0⁺`). All regime-generic step calculus (`RateGrowth`, `RateUnits`,
`RatePeaks`, `RateSeries`) factors cleanly through `ScaleRegime`.
-/

namespace CriticalNS

open Scale Filter
open scoped Real Topology

/-! Abstract stage-scale regime at base threshold `N : ℕ`, unifying cubic exponential and slow
logarithmic convex-integration schedules behind a single axiomatic interface. -/
structure ScaleRegime (N : ℕ) where
  B : ℕ → ℝ
  δ : ℝ → ℝ → ℕ → ℝ
  ρ : ℕ → ℝ
  B_pos : ∀ n, 0 < B n
  B_ge_one : ∀ n, 1 ≤ B n
  B_double : ∀ n, 2 * B n ≤ B (n + 1)
  B_tendsto : Tendsto B atTop atTop
  log_B_le : ∀ n, Real.log (B n) ≤ Scale.m N n ^ 3
  m_le_B : ∀ n, Scale.m N n ≤ B n
  ρ_pos : ∀ n, 0 < ρ n
  ρ_le_one : ∀ n, ρ n ≤ 1
  δ_pos : ∀ {d : ℝ}, 0 < d → ∀ g n, 0 < δ d g n
  δ_zero : ∀ d g, δ d g 0 = d
  δ_succ : ∀ d g n, δ d g (n + 1) = δ d g n * B n ^ (-g)
  log_domain_le : ∀ {d g : ℝ}, 0 < d → 0 ≤ g → ∀ n,
    Real.log (1 / (δ d g n / B n)) ≤ Real.log (1 / Scale.L d g N n)

namespace ScaleRegime

variable {N : ℕ} (R : ScaleRegime N)

/-- Characteristic spatial box length `L_n = δ_n / B_n`. -/
@[expose] def L (d g : ℝ) (n : ℕ) : ℝ := R.δ d g n / R.B n

theorem L_pos {d : ℝ} (hd : 0 < d) (g : ℝ) (n : ℕ) : 0 < R.L d g n :=
  div_pos (R.δ_pos hd g n) (R.B_pos n)

theorem B_mul_L (d g : ℝ) (n : ℕ) : R.B n * R.L d g n = R.δ d g n :=
  mul_div_cancel₀ _ (R.B_pos n).ne'

/-- Standard cubic exponential regime `B_n = exp(m_n³)`, `ρ_n = exp(-m_n)`. -/
@[expose] def cubic (N : ℕ) : ScaleRegime N where
  B := Scale.B N
  δ := fun d g n => Scale.δ d g N n
  ρ := Scale.ρ N
  B_pos := Scale.B_pos N
  B_ge_one := Scale.B_ge_one N
  B_double := Scale.B_double N
  B_tendsto := Scale.B_tendsto N
  log_B_le := fun n => by simp [Scale.B]
  m_le_B := Scale.m_le_B N
  ρ_pos := Scale.ρ_pos N
  ρ_le_one := Scale.ρ_le_one N
  δ_pos := fun hd g n => Scale.δ_pos hd g N n
  δ_zero := fun d g => Scale.δ_zero d g N
  δ_succ := fun d g n => Scale.δ_succ d g N n
  log_domain_le := fun _ _ _ => le_rfl

/-- Slow logarithmic regime `B_n = m_n^{K m_n}`, `ρ_n = m_n^{-r}` at `N ≥ K > 13`, `r > 0`. -/
@[expose] def logarithmic {r K : ℝ} (hr : 0 < r) (hK : 13 < K) {N : ℕ} (hN : K ≤ (N : ℝ)) :
    ScaleRegime N :=
  have hK₀ : 0 < K := lt_trans (by norm_num) hK
  have h₁ : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (lt_trans (by norm_num) hK) hN
    exact_mod_cast this.le
  { B := Slow.B K N
    δ := fun d g n => Slow.δ d g K N n
    ρ := Slow.ρ r N
    B_pos := Slow.B_pos h₁ K
    B_ge_one := Slow.B_ge_one h₁ hK₀.le
    B_double := fun n => by
      have hK₂ : (2 : ℝ) ≤ K := by linarith
      have hK₁ : (1 : ℝ) ≤ K := by linarith
      have h₂ : (2 : ℝ) ≤ Scale.m N n :=
        hK₂.trans (hN.trans (le_add_of_nonneg_right (Nat.cast_nonneg n)))
      rw [← le_div_iff₀ (Slow.B_pos h₁ K n)]
      exact (h₂.trans (Real.self_le_rpow_of_one_le (Tail.m_ge_one h₁ n) hK₁)).trans
        (Slow.B_ratio h₁ hK₀.le n)
    B_tendsto := Slow.B_tendsto h₁ hK₀
    log_B_le := Slow.log_B_le h₁ hK₀.le hN
    m_le_B := fun n => by
      have hm := Tail.m_ge_one h₁ n
      exact Real.self_le_rpow_of_one_le hm (by nlinarith [hK, hm])
    ρ_pos := fun n => Real.rpow_pos_of_pos (Slow.m_pos h₁ n) _
    ρ_le_one := fun n =>
      Real.rpow_le_one_of_one_le_of_nonpos (Tail.m_ge_one h₁ n) (neg_nonpos.mpr hr.le)
    δ_pos := fun hd g n => Slow.δ_pos hd g K N n
    δ_zero := fun d g => Slow.δ_zero d g K N
    δ_succ := fun d g n => Slow.δ_succ h₁ d g K n
    log_domain_le := fun hd hg n => by
      simpa only [Slow.L] using Slow.log_domain_le h₁ hd hg hK₀.le hN n }

end ScaleRegime

/-- Stage-frequency schedule selector: standard cubic growth or parametric logarithmic growth
coupled to the active radial shell exponent `Scale.shellExp ∈ (1, 2]`. -/
inductive Pace [Scale.Exponents] where
  | cubic : Pace
  | logarithmic (r K : ℝ) (hr : 8 + 4 * Scale.shellExp < r) (hK : r + Scale.shellExp < K) : Pace

namespace Pace

variable [Scale.Exponents]

@[expose, simp] def isLog : Pace → Bool
  | cubic => false
  | logarithmic _ _ _ _ => true

@[expose, simp] def r : Pace → ℝ
  | cubic => 20
  | logarithmic r _ _ _ => r

@[expose, simp] def K : Pace → ℝ
  | cubic => 28
  | logarithmic _ K _ _ => K

theorem r_gt (pace : Pace) : 8 + 4 * Scale.shellExp < pace.r := by
  cases pace with
  | cubic => simp only [r]; linarith [Scale.shellExp_le_two]
  | logarithmic _ _ hr _ => exact hr

theorem K_gt (pace : Pace) : pace.r + Scale.shellExp < pace.K := by
  cases pace with
  | cubic => simp only [r, K]; linarith [Scale.shellExp_le_two]
  | logarithmic _ _ _ hK => exact hK

theorem r_gt_12 (pace : Pace) : 12 < pace.r := by
  linarith [pace.r_gt, Scale.one_lt_shellExp]

theorem r_pos (pace : Pace) : 0 < pace.r := lt_trans (by norm_num) pace.r_gt_12

theorem K_gt_13 (pace : Pace) : 13 < pace.K := by
  linarith [pace.r_gt_12, pace.K_gt, Scale.one_lt_shellExp]

theorem K_pos (pace : Pace) : 0 < pace.K := lt_trans (by norm_num) pace.K_gt_13

variable (pace : Pace) {N n : ℕ} {d g : ℝ}

@[expose] def slow (N : ℕ) : Prop := pace.isLog = true ∧ pace.K ≤ (N : ℝ)

open Classical in
instance (N : ℕ) : Decidable (pace.slow N) := inferInstance

theorem slow_start (h : pace.slow N) : 1 ≤ N := by
  have h₁ : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (lt_trans (by norm_num) pace.K_gt_13) h.2
  exact_mod_cast h₁.le

/-- Canonical `ScaleRegime N` realization associated to `pace` at base index `N`. -/
@[expose] def regime (N : ℕ) : ScaleRegime N :=
  if h : pace.slow N then ScaleRegime.logarithmic pace.r_pos pace.K_gt_13 h.2
  else ScaleRegime.cubic N

@[expose] def B (N n : ℕ) := if pace.slow N then Slow.B pace.K N n else Scale.B N n

@[expose] def δ (d g : ℝ) (N n : ℕ) :=
  if pace.slow N then Slow.δ d g pace.K N n else Scale.δ d g N n

@[expose] def ρ (N n : ℕ) := if pace.slow N then Slow.ρ pace.r N n else Scale.ρ N n

@[expose] def L (d g : ℝ) (N n : ℕ) := pace.δ d g N n / pace.B N n

@[simp] theorem regime_B (N n : ℕ) : (pace.regime N).B n = pace.B N n := by
  unfold regime B; split_ifs <;> rfl

@[simp] theorem regime_δ (d g : ℝ) (N n : ℕ) : (pace.regime N).δ d g n = pace.δ d g N n := by
  unfold regime δ; split_ifs <;> rfl

@[simp] theorem regime_ρ (N n : ℕ) : (pace.regime N).ρ n = pace.ρ N n := by
  unfold regime ρ; split_ifs <;> rfl

@[simp] theorem regime_L (d g : ℝ) (N n : ℕ) : (pace.regime N).L d g n = pace.L d g N n := by
  simp [ScaleRegime.L, L]

theorem B_pos (N n : ℕ) : 0 < pace.B N n := by rw [← pace.regime_B]; exact (pace.regime N).B_pos n
theorem B_ge_one (N n : ℕ) : 1 ≤ pace.B N n := by rw [← pace.regime_B]; exact (pace.regime N).B_ge_one n
theorem B_tendsto (N : ℕ) : Tendsto (pace.B N) atTop atTop := by
  simpa only [funext (pace.regime_B N)] using (pace.regime N).B_tendsto
theorem ρ_pos (N n : ℕ) : 0 < pace.ρ N n := by rw [← pace.regime_ρ]; exact (pace.regime N).ρ_pos n
theorem ρ_le_one (N n : ℕ) : pace.ρ N n ≤ 1 := by rw [← pace.regime_ρ]; exact (pace.regime N).ρ_le_one n
theorem δ_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) : 0 < pace.δ d g N n := by
  rw [← pace.regime_δ]; exact (pace.regime N).δ_pos hd g n
theorem L_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) : 0 < pace.L d g N n :=
  div_pos (pace.δ_pos hd g N n) (pace.B_pos N n)
theorem B_mul_L (d g : ℝ) (N n : ℕ) : pace.B N n * pace.L d g N n = pace.δ d g N n :=
  mul_div_cancel₀ _ (pace.B_pos N n).ne'
theorem δ_zero (d g : ℝ) (N : ℕ) : pace.δ d g N 0 = d := by
  rw [← pace.regime_δ]; exact (pace.regime N).δ_zero d g
theorem δ_succ (d g : ℝ) (N n : ℕ) :
    pace.δ d g N (n + 1) = pace.δ d g N n * pace.B N n ^ (-g) := by
  simp only [← pace.regime_δ, ← pace.regime_B, (pace.regime N).δ_succ]

end Pace
end CriticalNS

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Scale.m N n ≥ 0`. -/
@[positivity CriticalNS.Scale.m _ _]
meta def evalScaleM : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.m $N $n) =>
    assertInstancesCommute
    pure (.nonnegative q(CriticalNS.Scale.m_nonneg $N $n))
  | _, _, _ => throwError "not Scale.m"

/-- `positivity` extension: `Scale.B N n > 0`. -/
@[positivity CriticalNS.Scale.B _ _]
meta def evalScaleB : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.B $N $n) =>
    assertInstancesCommute
    pure (.positive q(CriticalNS.Scale.B_pos $N $n))
  | _, _, _ => throwError "not Scale.B"

/-- `positivity` extension: `Scale.ρ N n > 0`. -/
@[positivity CriticalNS.Scale.ρ _ _]
meta def evalScaleRho : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.ρ $N $n) =>
    assertInstancesCommute
    pure (.positive q(CriticalNS.Scale.ρ_pos $N $n))
  | _, _, _ => throwError "not Scale.ρ"

/-- `positivity` extension: `Scale.δ d g N n > 0` when `d > 0`. -/
@[positivity CriticalNS.Scale.δ _ _ _ _]
meta def evalScaleDelta : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.δ $d $g $N $n) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(CriticalNS.Scale.δ_pos $pd $g $N $n))
    | _ => failure
  | _, _, _ => throwError "not Scale.δ"

/-- `positivity` extension: `Scale.L d g N n > 0` when `d > 0`. -/
@[positivity CriticalNS.Scale.L _ _ _ _]
meta def evalScaleL : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.L $d $g $N $n) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(CriticalNS.Scale.L_pos $pd $g $N $n))
    | _ => failure
  | _, _, _ => throwError "not Scale.L"

/-- `positivity` extension: `Scale.τ b > 0` when `b > 0`. -/
@[positivity CriticalNS.Scale.τ _]
meta def evalScaleTau : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.τ $b) =>
    assertInstancesCommute
    let rb ← core q(inferInstance) (some q(inferInstance)) b
    match rb with
    | .positive pb => pure (.positive q(CriticalNS.Scale.τ_pos $pb))
    | _ => failure
  | _, _, _ => throwError "not Scale.τ"

/-- `positivity` extension: `Scale.η b g > 0` when `b > 0`. -/
@[positivity CriticalNS.Scale.η _ _]
meta def evalScaleEta : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.η $b $g) =>
    assertInstancesCommute
    let rb ← core q(inferInstance) (some q(inferInstance)) b
    match rb with
    | .positive pb => pure (.positive q(CriticalNS.Scale.η_pos $pb $g))
    | _ => failure
  | _, _, _ => throwError "not Scale.η"

/-- `positivity` extension: `Scale.U b l > 0` when `b > 0` and `l > 0`. -/
@[positivity CriticalNS.Scale.U _ _]
meta def evalScaleU : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.U $b $l) =>
    assertInstancesCommute
    let rb ← core q(inferInstance) (some q(inferInstance)) b
    let rl ← core q(inferInstance) (some q(inferInstance)) l
    match rb, rl with
    | .positive pb, .positive pl => pure (.positive q(CriticalNS.Scale.U_pos $pb $pl))
    | _, _ => failure
  | _, _, _ => throwError "not Scale.U"

/-- `positivity` extension: `Scale.timeUnit b l > 0` when `b > 0` and `l > 0`. -/
@[positivity CriticalNS.Scale.timeUnit _ _]
meta def evalScaleTimeUnit : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.timeUnit $b $l) =>
    assertInstancesCommute
    let rb ← core q(inferInstance) (some q(inferInstance)) b
    let rl ← core q(inferInstance) (some q(inferInstance)) l
    match rb, rl with
    | .positive pb, .positive pl => pure (.positive q(CriticalNS.Scale.timeUnit_pos $pb $pl))
    | _, _ => failure
  | _, _, _ => throwError "not Scale.timeUnit"

/-- `positivity` extension: `Scale.spacing b a > 0` when `b > 0` and `a > 0`. -/
@[positivity CriticalNS.Scale.spacing _ _]
meta def evalScaleSpacing : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scale.spacing $b $a) =>
    assertInstancesCommute
    let rb ← core q(inferInstance) (some q(inferInstance)) b
    let ra ← core q(inferInstance) (some q(inferInstance)) a
    match rb, ra with
    | .positive pb, .positive pa => pure (.positive q(CriticalNS.Scale.spacing_pos $pb $pa))
    | _, _ => failure
  | _, _, _ => throwError "not Scale.spacing"

/-- `positivity` extension: `Pace.B pace N n > 0`. -/
@[positivity CriticalNS.Pace.B _ _ _]
meta def evalPaceB : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Pace.B $inst $p $N $n) =>
    assertInstancesCommute
    pure (.positive q(@CriticalNS.Pace.B_pos $inst $p $N $n))
  | _, _, _ => throwError "not Pace.B"

/-- `positivity` extension: `Pace.ρ pace N n > 0`. -/
@[positivity CriticalNS.Pace.ρ _ _ _]
meta def evalPaceRho : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Pace.ρ $inst $p $N $n) =>
    assertInstancesCommute
    pure (.positive q(@CriticalNS.Pace.ρ_pos $inst $p $N $n))
  | _, _, _ => throwError "not Pace.ρ"

/-- `positivity` extension: `Pace.δ pace d g N n > 0` when `d > 0`. -/
@[positivity CriticalNS.Pace.δ _ _ _ _ _]
meta def evalPaceDelta : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Pace.δ $inst $p $d $g $N $n) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(@CriticalNS.Pace.δ_pos $inst $p $d $pd $g $N $n))
    | _ => failure
  | _, _, _ => throwError "not Pace.δ"

/-- `positivity` extension: `Pace.L pace d g N n > 0` when `d > 0`. -/
@[positivity CriticalNS.Pace.L _ _ _ _ _]
meta def evalPaceL : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Pace.L $inst $p $d $g $N $n) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(@CriticalNS.Pace.L_pos $inst $p $d $pd $g $N $n))
    | _ => failure
  | _, _, _ => throwError "not Pace.L"

end Mathlib.Meta.Positivity

end Shard_RateScale

section Shard_RateGrowth

/-!
# Regime-Generic Growth and Comparison Calculus

Proves monotonicity, cubic-regime upper/lower comparisons, and polynomial-loss absorption directly
from the abstract `ScaleRegime` axioms, then specializes to `Pace` in one line per property.
-/

namespace CriticalNS.Pulse
open Scale Filter

theorem polynomial_rpow_lt {θ C ε : ℝ} (hθ : 0 < θ) (hc : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * B N n ^ (-θ) < ε := by
  filter_upwards [absorb_ratios hθ (C / ε) k] with N hN n
  have hl := hN n
  rw [add_zero] at hl
  have ht : ρ N (n + 1) < 1 := by
    rw [ρ, m_succ, Real.exp_lt_one_iff]
    linarith [m_nonneg N n]
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (div_nonneg (B_pos N n).le (B_pos N (n + 1)).le)) (by positivity))
      (hl.trans_lt ht)
  rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one hε] at hlt

end CriticalNS.Pulse

namespace CriticalNS.ScaleRegime

open Scale Filter
open scoped Real Topology

variable {N : ℕ} (R : ScaleRegime N) {d g : ℝ}

theorem B_le (n : ℕ) : R.B n ≤ Scale.B N n :=
  (Real.log_le_iff_le_exp (R.B_pos n)).mp (R.log_B_le n)

theorem L_ge (hd : 0 < d) (hg : 0 ≤ g) (n : ℕ) :
    Scale.L d g N n ≤ R.L d g n := by
  apply le_of_one_div_le_one_div (R.L_pos hd g n)
  apply (Real.log_le_log_iff (one_div_pos.mpr (R.L_pos hd g n))
    (one_div_pos.mpr (Scale.L_pos hd g N n))).mp
  exact R.log_domain_le hd hg n

theorem δ_ge (hd : 0 < d) (hg : 0 ≤ g) (n : ℕ) :
    Scale.δ d g N n ≤ R.δ d g n := by
  induction n with
  | zero => rw [R.δ_zero, Scale.δ_zero]
  | succ n ih =>
    rw [R.δ_succ, Scale.δ_succ]
    exact mul_le_mul ih
      (Real.rpow_le_rpow_of_nonpos (R.B_pos n) (R.B_le n) (neg_nonpos.mpr hg))
      (Real.rpow_nonneg (Scale.B_pos N n).le _) (R.δ_pos hd g n).le

theorem B_monotone : Monotone R.B :=
  monotone_nat_of_le_succ fun n =>
    (le_mul_of_one_le_left (R.B_pos n).le (by norm_num : (1 : ℝ) ≤ 2)).trans (R.B_double n)

end CriticalNS.ScaleRegime

namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

variable [Scale.Exponents] (pace : Pace) {N n : ℕ} {d g : ℝ}

theorem slow_large (h : pace.slow N) : pace.K ≤ (N : ℝ) := h.2

theorem L_slow (hs : pace.slow N) (d g : ℝ) :
    pace.L d g N = Slow.L d g pace.K N := by funext n; simp [L, δ, B, hs, Slow.L]

theorem L_cubic (hs : ¬ pace.slow N) (d g : ℝ) :
    pace.L d g N = Scale.L d g N := by funext n; simp [L, δ, B, hs, Scale.L]

theorem log_B_le (N n : ℕ) : Real.log (pace.B N n) ≤ m N n ^ 3 := by
  simpa only [pace.regime_B] using (pace.regime N).log_B_le n

theorem B_le (N n : ℕ) : pace.B N n ≤ Scale.B N n := by
  simpa only [pace.regime_B] using (pace.regime N).B_le n

theorem L_ge (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    Scale.L d g N n ≤ pace.L d g N n := by
  simpa only [pace.regime_L] using (pace.regime N).L_ge hd hg n

theorem δ_ge (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    Scale.δ d g N n ≤ pace.δ d g N n := by
  simpa only [pace.regime_δ] using (pace.regime N).δ_ge hd hg n

theorem B_double (N n : ℕ) : 2 * pace.B N n ≤ pace.B N (n + 1) := by
  simpa only [pace.regime_B] using (pace.regime N).B_double n

theorem B_monotone (N : ℕ) : Monotone (pace.B N) := by
  simpa only [funext (pace.regime_B N)] using (pace.regime N).B_monotone

theorem m_le_B (N n : ℕ) : m N n ≤ pace.B N n := by
  simpa only [pace.regime_B] using (pace.regime N).m_le_B n

theorem eventually_B {Q : ℝ → Prop} (h : ∀ᶠ b in atTop, Q b) :
    ∀ᶠ N in atTop, ∀ n : ℕ, Q (pace.B N n) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_m (eventually_ge_atTop M)] with N hN n
  exact hM _ ((hN n).trans (pace.m_le_B N n))

theorem polynomial_rpow_lt {θ ε C : ℝ} (hθ : 0 < θ) (hc : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * pace.B N n ^ (-θ) < ε := by
  filter_upwards [Slow.polynomial_rpow_lt pace.K_pos hθ hc k hε,
    Pulse.polynomial_rpow_lt hθ hc k hε] with N hs hc' n
  by_cases h : pace.slow N
  · simpa [B, h] using hs n pace.K le_rfl
  · simpa [B, h] using hc' n

end CriticalNS.Pace

end Shard_RateGrowth

section Shard_RateUnits

/-! Normalized time windows, energy gaps, and single-step margins across scale regimes.
Negative power rates couple to frequency scales solely through asymptotic divergence at infinity. -/

namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology NNReal

section
variable [Scale.Exponents] (pace : Pace) {N n : ℕ} {d g : ℝ}

theorem δ_le_start (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) : pace.δ d g N n ≤ d := by
  induction n with
  | zero => exact (pace.δ_zero d g N).le
  | succ n ih =>
    rw [pace.δ_succ]
    exact (mul_le_of_le_one_right (pace.δ_pos hd g N n).le (η_le_one (pace.B_ge_one N n) hg)).trans ih

private theorem η_tendsto (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => η (pace.B N n) g) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hg).comp (pace.B_tendsto N)

theorem δ_ratio_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => pace.B N (n+1) * pace.L d g N (n+1) /
      (pace.B N n * pace.L d g N n)) atTop (𝓝 0) := by
  simp_rw [pace.B_mul_L]
  refine (pace.η_tendsto hg N).congr fun n => ?_
  rw [pace.δ_succ,mul_div_cancel_left₀ _ (pace.δ_pos hd g N n).ne']
  rfl

theorem δ_tendsto (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (pace.δ d g N) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => pace.δ d g N (n+1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (pace.δ_pos hd _ _ _).le) (fun n => ?_)
      (show Tendsto (fun n => d * η (pace.B N n) g) atTop (𝓝 0) by
        simpa using (pace.η_tendsto hg N).const_mul d)
    rw [pace.δ_succ]
    exact mul_le_mul_of_nonneg_right (pace.δ_le_start hd hg.le N n) (η_pos (pace.B_pos N n) g).le
  exact (tendsto_add_atTop_iff_nat 1).mp ht

theorem eventually_η_small (hg : 0 < g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, η (pace.B N n) g ≤ 1/16 := by
  have h : Tendsto (fun b : ℝ => η b g) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hg
  exact pace.eventually_B (h.eventually_le_const (by norm_num : (0:ℝ) < 1/16))

theorem eventually_scaled_lip {E : ℝ → ℝ} {K : ℝ≥0} (he : LipschitzWith K E)
    (hd : 0 < d) (hg : 0 ≤ g) (hg' : g ≤ 2) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (s t : ℝ),
      |energyAt E (pace.B N n) (pace.δ d g N n) s - energyAt E (pace.B N n) (pace.δ d g N n) t| ≤
        √(η (pace.B N n) g) * |s-t| := by
  have hB : ∀ᶠ b : ℝ in atTop, K * d ≤ b^3 :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (eventually_ge_atTop _)
  filter_upwards [pace.eventually_B hB] with N hN
  intro n s t
  exact (scaled_lipschitz he (pace.B_pos N n) (pace.δ_pos hd g N n) s t).trans
    (mul_le_mul_of_nonneg_right
      (scaled_rate K.coe_nonneg (pace.B_ge_one N n) (pace.δ_le_start hd hg N n) (hN n) hg') (abs_nonneg _))

private theorem eventually_spacing_small (hd : 0 < d) (hg : 0 ≤ g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, spacing (pace.B N n) (pace.δ d g N n) ≤ 1 := by
  have hB : ∀ᶠ b : ℝ in atTop, d^2 ≤ b^4 :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually (eventually_ge_atTop _)
  filter_upwards [pace.eventually_B hB] with N hN
  intro n
  have hb := pace.B_pos N n
  rw [spacing, div_le_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_left₀ (pace.δ_pos hd g N n).le (pace.δ_le_start hd hg N n) 2).trans (hN n)

theorem δ_antitone (hd : 0 < d) (hg : 0 ≤ g) (N : ℕ) :
    Antitone (pace.δ d g N) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [pace.δ_succ]
  exact mul_le_of_le_one_right (pace.δ_pos hd _ _ _).le (η_le_one (pace.B_ge_one _ _) hg)
theorem L_antitone {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (N : ℕ) :
    Antitone (pace.L d g N) := by
  intro i j hij
  exact (div_le_div_of_nonneg_right (pace.δ_antitone hd hg N hij) (pace.B_pos N j).le).trans
    (div_le_div_of_nonneg_left (pace.δ_pos hd g N i).le (pace.B_pos N i) (pace.B_monotone N hij))

theorem earlier_ratio_precise (N n : ℕ) :
    (∑ i ∈ Finset.range n, pace.B N i / pace.B N n) ≤ 1 - pace.B N 0 / pace.B N n := by
  have h := previous_sum (pace.B_double N) n
  norm_num at h
  rw [← Finset.sum_div, ← div_self (pace.B_pos N n).ne',← sub_div]
  exact div_le_div_of_nonneg_right h (pace.B_pos N n).le

private theorem earlier_ratio (N n : ℕ) :
    (∑ i ∈ Finset.range n, pace.B N i / pace.B N n) ≤ 1 :=
  (pace.earlier_ratio_precise N n).trans (sub_le_self _ (div_pos (pace.B_pos N 0) (pace.B_pos N n)).le)

variable {i : ℕ}

theorem earlier_jet (hd : 0 < d) (hg : 0 ≤ g) (hi : i ≤ n) (k : ℕ) :
    let b := pace.B N i
    let β := pace.B N n
    let α := U b (pace.L d g N i) / U β (pace.L d g N n)
    let Λ := pace.L d g N i / pace.L d g N n
    α / Λ^k = (b/β)^((k:ℝ)+3/2) * (pace.δ d g N n / pace.δ d g N i)^(k+1) ∧
    α / Λ^k ≤ (b/β)^((k:ℝ)+3/2) ∧ (b/β)^((k:ℝ)+3/2) ≤ b/β := by
  have hδ : pace.B N n * pace.L d g N n ≤ pace.B N i * pace.L d g N i := by
    rw [pace.B_mul_L,pace.B_mul_L]
    exact pace.δ_antitone hd hg N hi
  have h := prior_jet_factor (pace.B_pos N i) (pace.B_monotone N hi) (pace.L_pos hd g N n) hδ k
  rw [pace.B_mul_L,pace.B_mul_L] at h
  exact ⟨h.1,h.2,Real.rpow_le_self_of_le_one
    (div_pos (pace.B_pos N i) (pace.B_pos N n)).le ((div_le_one (pace.B_pos N n)).mpr (pace.B_monotone N hi))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩

end

section StepContext

variable [Scale.Exponents]

/-! Bundled single-step physical parameters `(b, a, l, D, q₁, q₂, ρ, m)` at stage `(N, n)`,
eliminating repetitive multi-line scale-positivity preambles in inductive step proofs. -/
structure StepContext (pace : Pace) (d g₁ g₂ : ℝ) (N n : ℕ) where
  hd : 0 < d

namespace StepContext

variable {pace : Pace} {d g₁ g₂ : ℝ} {N n : ℕ}

@[expose, simp] def b (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := pace.B N n
@[expose, simp] def a (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := pace.δ d g₁ N n
@[expose, simp] def l (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := pace.L d g₁ N n
@[expose, simp] def D (ctx : StepContext pace d g₁ g₂ N n) : ℝ := 1 / ctx.l
@[expose, simp] def q₁ (ctx : StepContext pace d g₁ g₂ N n) : ℝ := η ctx.b g₁
@[expose, simp] def q₂ (ctx : StepContext pace d g₁ g₂ N n) : ℝ := η ctx.b g₂
@[expose, simp] def ρ (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := pace.ρ N n
@[expose, simp] def m (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := Scale.m N n

theorem b_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.b := pace.B_pos N n
theorem b_ge_one (ctx : StepContext pace d g₁ g₂ N n) : 1 ≤ ctx.b := pace.B_ge_one N n
theorem a_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.a := pace.δ_pos ctx.hd g₁ N n
theorem l_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.l := pace.L_pos ctx.hd g₁ N n
private theorem D_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.D := one_div_pos.mpr ctx.l_pos
theorem b_mul_l (ctx : StepContext pace d g₁ g₂ N n) : ctx.b * ctx.l = ctx.a :=
  pace.B_mul_L d g₁ N n
theorem q₁_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.q₁ := η_pos ctx.b_pos g₁
theorem q₂_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.q₂ := η_pos ctx.b_pos g₂
theorem ρ_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.ρ := pace.ρ_pos N n
theorem ρ_le_one (ctx : StepContext pace d g₁ g₂ N n) : ctx.ρ ≤ 1 := pace.ρ_le_one N n

end StepContext
end StepContext

end CriticalNS.Pace

end Shard_RateUnits

section Shard_RatePeaks

/-! Shared peak-comparison estimates for both frequency regimes, using exact adjacent-peak ratios to control both prior-field perturbations and core volumes. -/

namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

variable [Scale.Exponents] (pace : Pace) {N n : ℕ} {d g : ℝ} {C : ℝ} {w : ℕ → Velocity}

open MeasureTheory

@[expose] def peakLevel (d g : ℝ) (N n : ℕ) : ℝ := pace.B N n ^ 2 / pace.L d g N n
@[expose] def coreRadius (d g : ℝ) (N n : ℕ) : ℝ := pace.L d g N n / pace.B N n / 4

theorem peakLevel_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    0 < pace.peakLevel d g N n :=
  div_pos (pow_pos (pace.B_pos _ _) 2) (pace.L_pos hd _ _ _)

private theorem coreRadius_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    0 < pace.coreRadius d g N n :=
  div_pos (div_pos (pace.L_pos hd _ _ _) (pace.B_pos _ _)) (by norm_num)

private theorem coreRadius_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (pace.coreRadius d g N) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (pace.coreRadius_pos hd _ _ _).le) (fun n => ?_)
    (pace.δ_tendsto hd hg N)
  have hu := pace.B_ge_one N n
  have h₁ := (div_le_self (pace.δ_pos hd g N n).le hu)
  have h₂ := div_le_self (pace.L_pos hd g N n).le hu
  exact (div_le_self (div_pos (pace.L_pos hd g N n) (pace.B_pos N n)).le
    (by norm_num : (1:ℝ) ≤ 4)).trans (h₂.trans h₁)

private theorem peakLevel_ratio (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    pace.peakLevel d g N n / pace.peakLevel d g N (n+1) =
      (pace.B N n / pace.B N (n+1)) ^ 3 * η (pace.B N n) g := by
  have h₁ := pace.B_pos N n
  have h₂ := pace.B_pos N (n+1)
  have h₃ := pace.δ_pos hd g N n
  have h₄ := η_pos h₁ g
  rw [peakLevel,peakLevel,L,L,pace.δ_succ,← show η (pace.B N n) g =
      pace.B N n ^ (-g) from rfl]
  field_simp

theorem peakLevel_growth (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    2 * pace.peakLevel d g N n ≤ pace.peakLevel d g N (n+1) := by
  rw [peakLevel,peakLevel,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right ?_ (pace.L_pos hd g N n).le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (pace.L_pos hd _ _ _)
      (pace.L_antitone hd hg N (Nat.le_succ n)))
  have h := pace.B_double N n
  nlinarith [pow_le_pow_left₀ (mul_pos (by norm_num : (0:ℝ) < 2) (pace.B_pos N n)).le h 2]

private theorem peakLevel_ratio_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => pace.peakLevel d g N n / pace.peakLevel d g N (n+1)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (div_pos (pace.peakLevel_pos hd _ _ _)
    (pace.peakLevel_pos hd _ _ _)).le) (fun n => ?_) (pace.η_tendsto hg N)
  rw [pace.peakLevel_ratio hd]
  exact mul_le_of_le_one_left (η_pos (pace.B_pos _ _) _).le
    (pow_le_one₀ (div_pos (pace.B_pos _ _) (pace.B_pos _ _)).le
      ((div_le_one (pace.B_pos _ _)).mpr (pace.B_monotone _ (Nat.le_succ _))))

private theorem prior_velocity_bound (hd : 0 < d) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * pace.peakLevel d g N n) (n : ℕ) (t : ℝ) (x : Torus) :
    ‖approx w n t x‖ ≤ C * pace.peakLevel d g N n := by
  induction n with
  | zero =>
    rw [approx_zero]
    simpa only [Pi.zero_apply, norm_zero] using mul_nonneg hC (pace.peakLevel_pos hd g N 0).le
  | succ n ih =>
    rw [approx_succ, Pi.add_apply, Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add ih (hw n t x)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (pace.peakLevel_growth hd hg N n) hC]

private theorem prior_velocity_small (hd : 0 < d) (hg : 0 < g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * pace.peakLevel d g N n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t x, ‖approx w n t x‖ ≤ ε * pace.peakLevel d g N n := by
  have ht : Tendsto (fun n => 2 * C * (pace.peakLevel d g N n / pace.peakLevel d g N (n + 1)))
      atTop (𝓝 0) := by simpa using (pace.peakLevel_ratio_zero hd hg N).const_mul (2 * C)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ht.eventually_le_const he)
  filter_upwards [eventually_ge_atTop (K + 1)] with n hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ n =>
    intro t x
    have h := hK n (Nat.le_of_succ_le_succ hn)
    change 2 * C * (_ / _) ≤ ε at h
    rw [← mul_div_assoc, div_le_iff₀ (pace.peakLevel_pos hd g N (n + 1))] at h
    rw [approx_succ, Pi.add_apply, Pi.add_apply]
    refine (norm_add_le _ _).trans
      ((add_le_add (pace.prior_velocity_bound hd hg.le hC hw n t x) (hw n t x)).trans ?_)
    linarith

theorem hasPeaks_of_core (hd : 0 < d) (hg : 0 < g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * pace.peakLevel d g N n) {t a : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ n in atTop, ∃ y : Torus, ∀ x, flatDist x y ≤ pace.coreRadius d g N n →
      a * pace.peakLevel d g N n ≤ ‖w n t x‖) :
    HasPeaks (pace.B N) (pace.L d g N) w t := by
  refine ⟨a / 6, 1 / 64, by positivity, by norm_num, ?_⟩
  filter_upwards [hp, (pace.coreRadius_zero hd hg N).eventually_le_const zero_lt_one,
    pace.prior_velocity_small hd hg hC hw (show 0 < a / 2 by positivity)] with n hn hr hv
  obtain ⟨y, hy⟩ := hn
  refine ⟨{x | flatDist x y ≤ pace.coreRadius d g N n}, ?_, fun x hx => ?_⟩
  · refine le_trans ?_ (flat_ball_lower y (pace.coreRadius_pos hd g N n).le hr)
    unfold coreRadius
    exact le_of_eq (by ring)
  · have h := hy x hx
    have hv' := hv t x
    rw [approx_succ, Pi.add_apply, Pi.add_apply]
    have htr : ‖w n t x‖ ≤ ‖approx w n t x + w n t x‖ + ‖approx w n t x‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (approx w n t x + w n t x)
        (approx w n t x)
    unfold peakLevel at hv' h
    rw [mul_div_assoc]
    linarith

end CriticalNS.Pace

end Shard_RatePeaks
