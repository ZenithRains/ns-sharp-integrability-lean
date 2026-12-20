module

public import Hexagon.TraceLaw
public import Hexagon.BandDepth
public import Hexagon.BandStressMass
public import Hexagon.DampedDyadic
public import Hexagon.CompensationCore
public import Hexagon.PrimaryEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对任意固定正 γ 统一控制所有时间格的主脉冲占用率。取 γ 时同时容纳 24 个副本。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse
open scoped ENNReal
variable {d g q D γ : ℝ}

def amplitudeFactor : ℝ := 1/(384*CV)

theorem amplitudeFactor_pos : 0 < amplitudeFactor := by
  have h := CV_pos
  unfold amplitudeFactor
  positivity

theorem primaryWeight_le {r : ℕ} (hr : r ≤ 24) (Q : ℝ) (hd : 0 < d) :
    weight r CV amplitudeFactor (travelLength Q d) ∈ Icc (0:ℝ) (1/16) :=
  small_weight hr CV_pos (travelLength_unit _ hd) ⟨amplitudeFactor_pos.le, le_rfl⟩

def gridBand (D : ℝ) (k : ℕ) (b : Fin (k+1)) := wavelength D b.val

theorem gridBand_pos (hD : 0 < D) (k : ℕ) (b : Fin (k+1)) : 0 < gridBand D k b :=
  wavelength_pos hD _

def occupation (hD : 0 < D) (γ : ℝ) (k : ℕ) (G : Residual) :=
  activeRate D γ 2 (gridBand D k) (fun b => bandStress (gridBand_pos hD k b) hD G)

theorem occupation_le (hg : 0 < γ) :
    ∃ C > (0:ℝ), ∀ {D r : ℝ} (hD : 0 < D) (k : ℕ) (G : Residual), 0 ≤ r →
      forceNorm G ≤ ENNReal.ofReal r → stressNorm D G ≤ ENNReal.ofReal r →
      occupation hD γ k G ≤ ((k : ℝ)+1) * (traceRate 2 γ * (C * r)) := by
  obtain ⟨C,hC,h⟩ := bandStress_mass
  refine ⟨C,hC,?_⟩
  intro D r hD k G hr hf hs
  have he := activeRate_le D (gridBand_pos hD k) (by norm_num : (0:ℝ) < 2) hg
    (fun b => h (gridBand_pos hD k b) hD hr hf hs)
  simpa only [occupation,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using he

/-- 给定任意允许的占用率 ε，N 可在所有步数、时间格和残差之前取定。 -/
theorem eventual_occupation (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hγ : 0 < γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∃ k : ℕ,
      let D := 1 / Scale.L d g N n
      let a := Scale.η (Scale.B N n) q
      let r := Scale.ρ N n
      a ≤ wavelength D k ∧ wavelength D k < 2*a ∧
      (k : ℝ) + 1 ≤ Scale.depthCost d g q * Scale.m N n ^ 4 ∧
      ∀ (G : Residual), forceNorm G ≤ ENNReal.ofReal r → stressNorm D G ≤ ENNReal.ofReal r →
        occupation (show 0 < D from one_div_pos.mpr (Scale.L_pos hd g N n)) γ k G < ε := by
  obtain ⟨C,hC,h⟩ := occupation_le hγ
  filter_upwards [Scale.eventual_depth hd hg hq, Scale.polynomial_ρ_small
    (Scale.depthCost d g q * traceRate 2 γ * C) 4 hε] with N hN hsmall
  intro n
  obtain ⟨k,hl,hu,hk⟩ := hN n
  refine ⟨k,hl,hu,hk,?_⟩
  intro G hf hs
  have hr := Scale.ρ_pos N n
  have ht := traceRate_nonneg (by norm_num : (0:ℝ) < 2) hγ
  apply lt_of_le_of_lt ((h (one_div_pos.mpr (Scale.L_pos hd g N n)) k G hr.le hf hs).trans
    (mul_le_mul_of_nonneg_right hk (by positivity)))
  exact lt_of_eq_of_lt (by ring) (hsmall n)

end Hexagon.Positive
