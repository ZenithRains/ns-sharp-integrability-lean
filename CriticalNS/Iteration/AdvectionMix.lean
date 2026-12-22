module

public import CriticalNS.Iteration.AdvectionBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 实际频带的内球、外区和全局乘积。先保留 R、d 与 h 的各自导数损失。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale HarmonicMean
open scoped Real

variable {D R B C d h P Q M : ℝ} {n : ℕ} {v w z : Slice}

def advVelocity (n : ℕ) := innerVelocityFactor jetLeading * (zeta n)⁻¹^3
def advGradient (n : ℕ) := innerGradientFactor jetLeading * (zeta n)⁻¹^4

theorem advVelocity_nonneg (n : ℕ) : 0 ≤ advVelocity n :=
  mul_nonneg (innerVelocityFactor_nonneg jetLeading_nonneg)
    (pow_nonneg (inv_nonneg.mpr (zeta_pos _).le) _)

theorem advGradient_nonneg (n : ℕ) : 0 ≤ advGradient n :=
  mul_nonneg (innerGradientFactor_nonneg jetLeading_nonneg)
    (pow_nonneg (inv_nonneg.mpr (zeta_pos _).le) _)

abbrev advLocal (B R d : ℝ) := (√B)⁻¹ * bandMass B d / R
abbrev advDrift (B R d : ℝ) := √B * bandMass B d / R^2
abbrev advShort (B R d : ℝ) := advLocal B R d + advDrift B R d
abbrev advFar (B R d : ℝ) := advLocal B R d * (1+d⁻¹)
abbrev advLong (B R d : ℝ) := √B * R^2 * bandPeak B d

theorem advLocal_nonneg (hb : 0 < B) (hr : 0 < R) (hd : 0 < d) : 0 ≤ advLocal B R d :=
  div_nonneg (mul_nonneg (by positivity) (bandMass_pos hb hd).le) hr.le

theorem advDrift_nonneg (hb : 0 < B) (R : ℝ) (hd : 0 < d) : 0 ≤ advDrift B R d :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (bandMass_pos hb hd).le) (sq_nonneg _)

theorem advShort_nonneg (hb : 0 < B) (hr : 0 < R) (hd : 0 < d) : 0 ≤ advShort B R d :=
  add_nonneg (advLocal_nonneg hb hr hd) (advDrift_nonneg hb _ hd)

theorem advFar_nonneg (hb : 0 < B) (hr : 0 < R) (hd : 0 < d) : 0 ≤ advFar B R d :=
  mul_nonneg (advLocal_nonneg hb hr hd) (by positivity)

theorem advLong_nonneg (hb : 0 < B) (R : ℝ) (hd : 0 < d) : 0 ≤ advLong B R d :=
  mul_nonneg (by positivity) (bandPeak_pos hb hd).le

theorem AdvectionBase.inner_exact (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) (hw : SmoothSlice w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let I := mixInterior n D R
    mixMass D I v (w-z) ≤ innerOldCost C * advVelocity n * Q * advLocal B R d ∧
    mixSlope D I v (w-z) ≤
      innerOldCost C * advGradient n * Q * (advLocal B R d / R) +
      velocityGradientCost * advVelocity n * Q * advDrift B R d := by
  intro I
  have hD : 0 < D := by linarith
  have hZ := Z.mass
  have hM := Z.mass_nonneg hD
  have hp := leray_eq_self Z.mean Z.solenoidal
  have hv := advVelocity_nonneg n
  have hg := advGradient_nonneg n
  have hi (x : Torus) (hx : D * flatDist x 0 ≤ layer n R 8) :
      ‖(w-z) x‖ ≤ advVelocity n * (Q * bandMass B d / R^3) ∧
      ‖spatialGradient D (w-z) x‖ ≤ advGradient n * (Q * bandMass B d / R^3) / R := by
    rw [he,le_div_iff₀' hR]
    have h := innerComponents n hR hr Z.smooth hp hx
    have h' := div_le_div_of_nonneg_right hZ (by positivity : 0 ≤ R^3)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left h' hv),
      h.2.trans (mul_le_mul_of_nonneg_left h' hg)⟩
  have h := mix_inner n hD hR V.smooth (hw.sub Z.smooth) V.inner V.slope
    (mul_nonneg hv (div_nonneg hM (by positivity)))
    (div_nonneg (mul_nonneg hg (div_nonneg hM (by positivity))) hR.le)
    (fun x hx => (hi x hx).1) (fun x hx => (hi x hx).2)
  refine ⟨h.1.trans_eq ?_,h.2.trans_eq ?_⟩
  · unfold advLocal
    field_simp
  · unfold advLocal advDrift
    field_simp

theorem AdvectionBase.outer_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) :
    let J := mixExterior n D R
    mixMass D J v z ≤ outerOldCost n C * Q * advLocal B R d ∧
    mixSlope D J v z ≤ outerOldCost n C * Q * (advLocal B R d * (R⁻¹ + d⁻¹)) := by
  intro J
  have ho := outerOldCost_nonneg n C
  have h₁ (x : Torus) (hx : layer n R 2 ≤ D * flatDist x 0) :
      ‖v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R :=
    (le_add_of_nonneg_right (mul_nonneg hR.le (norm_nonneg _))).trans (V.outer x hx)
  have h₂ (x : Torus) (hx : layer n R 2 ≤ D * flatDist x 0) :
      ‖spatialGradient D v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R / R :=
    (le_div_iff₀' hR).mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans (V.outer x hx))
  have h := mix_outer n hD R V.smooth Z.smooth Z.mass Z.gradientMass
    (by positivity) (by positivity) h₁ h₂
  exact ⟨h.1.trans_eq (by unfold advLocal; ring),h.2.trans_eq (by unfold advLocal; ring)⟩

theorem AdvectionBase.large_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D h (P * bandPeak B d) M z) :
    mixMass D univ v z ≤ localVelocityCost D R * P * advLong B R d ∧
    mixSlope D univ v z ≤
      (localVelocityCost D R / h + velocityGradientCost / R) * P * advLong B R d := by
  have h := mix_large hD V.smooth Z.smooth V.mass V.slope Z.value Z.gradient
  refine ⟨h.1.trans_eq ?_,h.2.trans_eq ?_⟩
  · unfold advLong
    ring
  · unfold advLong
    field_simp

end CriticalNS.Fourier
