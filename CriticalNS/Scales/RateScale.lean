module

public import CriticalNS.Scales.SlowTransition
public import CriticalNS.Scales.Units
public import CriticalNS.Scales.PriorScale
public import CriticalNS.Scales.Budget
public import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Axiomatic Stage-Scale Regimes (`ScaleRegime`) and Unified Growth Mode (`Pace`)

Defines the abstract `ScaleRegime N` structure encapsulating the 8 core algebraic, monotonic, and
summability axioms shared by rapid cubic growth (`ScaleRegime.cubic`, `B_n = exp(m_n³)`) and
parametric slow polynomial growth (`ScaleRegime.logarithmic`, `B_n = m_n^{K m_n}`, `ρ_n = m_n^{-r}`
for `16 < r` and `r + 2 < K`). All regime-generic step calculus (`RateGrowth`, `RateUnits`,
`RatePeaks`, `RateSeries`) factors cleanly through `ScaleRegime`.
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open Scale Filter
open scoped Real Topology

/-- Abstract stage-scale regime at base threshold `N : ℕ`, unifying cubic exponential and slow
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
def L (d g : ℝ) (n : ℕ) : ℝ := R.δ d g n / R.B n

theorem L_pos {d : ℝ} (hd : 0 < d) (g : ℝ) (n : ℕ) : 0 < R.L d g n :=
  div_pos (R.δ_pos hd g n) (R.B_pos n)

theorem B_mul_L (d g : ℝ) (n : ℕ) : R.B n * R.L d g n = R.δ d g n :=
  mul_div_cancel₀ _ (R.B_pos n).ne'

/-- Standard cubic exponential regime `B_n = exp(m_n³)`, `ρ_n = exp(-m_n)`. -/
def cubic (N : ℕ) : ScaleRegime N where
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

/-- Slow logarithmic regime `B_n = m_n^{K m_n}`, `ρ_n = m_n^{-r}` at `N ≥ K > 18`, `r > 0`. -/
def logarithmic {r K : ℝ} (hr : 0 < r) (hK : 18 < K) {N : ℕ} (hN : K ≤ (N : ℝ)) :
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

/-- Stage-frequency schedule selector: standard cubic growth or parametric logarithmic growth. -/
inductive Pace where
  | cubic : Pace
  | logarithmic (r K : ℝ) (hr : 16 < r) (hK : r + 2 < K) : Pace

namespace Pace

@[simp] def isLog : Pace → Bool
  | cubic => false
  | logarithmic _ _ _ _ => true

@[simp] def r : Pace → ℝ
  | cubic => 20
  | logarithmic r _ _ _ => r

@[simp] def K : Pace → ℝ
  | cubic => 28
  | logarithmic _ K _ _ => K

theorem r_gt (pace : Pace) : 16 < pace.r := by
  cases pace with
  | cubic => norm_num [r]
  | logarithmic _ _ hr _ => exact hr

theorem K_gt (pace : Pace) : pace.r + 2 < pace.K := by
  cases pace with
  | cubic => norm_num [r, K]
  | logarithmic _ _ _ hK => exact hK

theorem r_pos (pace : Pace) : 0 < pace.r := lt_trans (by norm_num) pace.r_gt

theorem K_gt_18 (pace : Pace) : 18 < pace.K := by
  linarith [pace.r_gt, pace.K_gt]

theorem K_pos (pace : Pace) : 0 < pace.K := lt_trans (by norm_num) pace.K_gt_18

variable (pace : Pace) {N n : ℕ} {d g : ℝ}

def slow (N : ℕ) : Prop := pace.isLog = true ∧ pace.K ≤ (N : ℝ)

open Classical in
instance (N : ℕ) : Decidable (pace.slow N) := inferInstance

theorem slow_start (h : pace.slow N) : 1 ≤ N := by
  have h₁ : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (lt_trans (by norm_num) pace.K_gt_18) h.2
  exact_mod_cast h₁.le

/-- Canonical `ScaleRegime N` realization associated to `pace` at base index `N`. -/
def regime (N : ℕ) : ScaleRegime N :=
  if h : pace.slow N then ScaleRegime.logarithmic pace.r_pos pace.K_gt_18 h.2
  else ScaleRegime.cubic N

def B (N n : ℕ) := if pace.slow N then Slow.B pace.K N n else Scale.B N n

def δ (d g : ℝ) (N n : ℕ) :=
  if pace.slow N then Slow.δ d g pace.K N n else Scale.δ d g N n

def ρ (N n : ℕ) := if pace.slow N then Slow.ρ pace.r N n else Scale.ρ N n

def L (d g : ℝ) (N n : ℕ) := pace.δ d g N n / pace.B N n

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
  | 0, ~q(ℝ), ~q(CriticalNS.Pace.B $p $N $n) =>
    assertInstancesCommute
    pure (.positive q(CriticalNS.Pace.B_pos $p $N $n))
  | _, _, _ => throwError "not Pace.B"

/-- `positivity` extension: `Pace.ρ pace N n > 0`. -/
@[positivity CriticalNS.Pace.ρ _ _ _]
meta def evalPaceRho : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pace.ρ $p $N $n) =>
    assertInstancesCommute
    pure (.positive q(CriticalNS.Pace.ρ_pos $p $N $n))
  | _, _, _ => throwError "not Pace.ρ"

/-- `positivity` extension: `Pace.δ pace d g N n > 0` when `d > 0`. -/
@[positivity CriticalNS.Pace.δ _ _ _ _ _]
meta def evalPaceDelta : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pace.δ $p $d $g $N $n) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(CriticalNS.Pace.δ_pos $p $pd $g $N $n))
    | _ => failure
  | _, _, _ => throwError "not Pace.δ"

/-- `positivity` extension: `Pace.L pace d g N n > 0` when `d > 0`. -/
@[positivity CriticalNS.Pace.L _ _ _ _ _]
meta def evalPaceL : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pace.L $p $d $g $N $n) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(CriticalNS.Pace.L_pos $p $pd $g $N $n))
    | _ => failure
  | _, _, _ => throwError "not Pace.L"

end Mathlib.Meta.Positivity
