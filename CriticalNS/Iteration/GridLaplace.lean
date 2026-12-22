module

public import CriticalNS.Iteration.NextTrace
public import CriticalNS.Iteration.GridViscosity
public import CriticalNS.Iteration.AdvectionFactors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 恢复拉普拉斯质量预算。保留旧解、修正场、网格脉冲三项系数，只有修正场的代价含步数多项式。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

variable {u v w : Slice} {X Y₀ Q : ℝ}

theorem laplace_triangle (hD : 0 < D) (hu : SmoothSlice u) (hv : SmoothSlice v) :
    physicalL1 D (physicalLaplace D (u+v)) ≤
      physicalL1 D (physicalLaplace D u) + physicalL1 D (physicalLaplace D v) := by
  rw [physicalLaplace_add hu hv]
  exact physicalL1_add hD (smooth_physicalLaplace hu D) (smooth_physicalLaplace hv D)

theorem laplace_restore_sum (hD : 0 < D) (hb : 0 < b)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hw : SmoothSlice w)
    (h₀ : physicalL1 D (physicalLaplace D u) ≤ √b)
    (h₁ : physicalL1 D (physicalLaplace D v) ≤ X * √b)
    (h₂ : physicalL1 D (physicalLaplace D w) ≤ Y₀ * √b) :
    √b * physicalL1 D (physicalLaplace D (u+v+w)) ≤ (1+X+Y₀) * b := by
  have h := (laplace_triangle hD (hu.add hv) hw).trans
    (add_le_add ((laplace_triangle hD hu hv).trans (add_le_add h₀ h₁)) h₂)
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
  calc
    _ = (1+X+Y₀) * (√b)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hb.le]

theorem LocatedInput.laplace (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) F)
    (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    physicalL1 (1/l) (physicalLaplace (1/l) (rescaledVelocity b l (projectVelocity W) t))
      ≤ √b := by
  rw [physicalL1_laplace (one_div_pos.mpr hl)]
  exact rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _)

theorem eventual_laplace_factor (Q : ℝ) (hX : 0 ≤ X) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1+X*m N n^j+48*gridLaplaceCost Q)*B N n ≤ B N (n+1) := by
  filter_upwards [eventually_ge_atTop 2,
    absorb_ratios γ₁_lt_γ₂ (1+X+48*gridLaplaceCost Q) j] with N hN hh
  intro n
  have h := hh n
  rw [Real.rpow_natCast] at h
  have hc := gridLaplaceCost_pos Q
  have hx : 1 ≤ m N n ^ j := one_le_pow₀ (adv_m_ge_one hN n)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (B_pos N n).le)
    (absorb_laplacian (by positivity) h)
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx)]


open Directions ChoiceSpace
theorem LocatedInput.grid_laplace {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {d : ι → ℝ} {e G : ℝ → ℝ} {m₀ : ℝ} {K : Hill.Kernel} {Z : GridIndex J → ℝ → Vec}
    (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) F)
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ i, 0 < d i)
    (hK : K.rOut ≤ 1) (hs : ∀ i ∈ selectedOrbits z, l*gridRadius Q d b z i ≤ 1/100)
    (hm : 0 < m₀) (hG : ∀ s, G s ≤ 10) (hv : SmoothSlice v)
    (h₁ : physicalL1 (1/l) (physicalLaplace (1/l) v) ≤ X * √b) :
    let u := rescaledVelocity b l (projectVelocity W) t
    let w := gridWave l Q d b m₀ e G z K Z t
    √b * physicalL1 (1/l) (physicalLaplace (1/l) (u+v+w)) ≤ (1+X+48*gridLaplaceCost Q)*b := by
  intro u w
  have hw : SmoothSlice w := by
    refine gridWave_smooth hb hl hd (fun i hi => ?_)
    have hi' := (mem_openOrbits.mp hi).1
    nlinarith [mul_pos hl (gridRadius_pos hb hd Q hi'),hs i hi']
  refine laplace_restore_sum (one_div_pos.mpr hl) hb
    ((h.trace.leray.rescale hb hl).smooth _) hv hw (h.laplace g hb hl t) h₁ ?_
  rw [physicalL1_boxVolume (one_div_pos.mpr hl),one_div,inv_inv,mul_assoc]
  exact (gridWave_derivatives (X := Z) (t := t) (z := z) (e := e) hb hl hd hK
    (fun i hi => hs i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hm hG).2


end CriticalNS.Scheme
