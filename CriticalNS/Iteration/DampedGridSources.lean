module

public import CriticalNS.Iteration.GridSourceScale
public import CriticalNS.Iteration.GridSourceFixed
public import CriticalNS.Iteration.StepInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 实际选项的两个主源

由旧速度的方程、峰值和 Laplace 质量重得能量差的时间控制，
据此验证整轨道点力在第十三层测试下保持不变以及时间切换的质量。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set Filter ChoiceSpace
open scoped Real NNReal ENNReal

variable {l b a c r C D ℓ P T : ℝ} {n k : ℕ} {E : ℝ → ℝ} {K : ℝ≥0}
  {W H : Velocity} {A F : ℝ → Residual}

theorem LocatedInput.gap_rate (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (hC : 0 ≤ C)
    (hη : η b γ₁ ≤ 1/16) (hr : 0 ≤ r) (hr' : r ≤ 1) (hE : Continuous E)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (htop : ∀ t x, ‖projectVelocity W t x‖ ≤ C * (b^2/l)) (s t : ℝ) :
    |gapAt E (projectVelocity W) b a s - gapAt E (projectVelocity W) b a t| ≤
      (1/4+4*C) * |s-t| := by
  subst a
  have hv := h.trace.leray.rescale hb hl
  have hw := h.trace.rescale hb hl
  refine prior_gap_rate hb hl hC hη hr hr' he htop rfl hv.smooth ?_ ?_ hv.lip
    (fun _ => rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _))
    (h.source hb hl hE g).force (hv.grid_data (h.project_eqn hb hl g)) s t
  · rw [rescale_project h.trace.smooth]
    exact fun t => divergenceX_leray (hw.smooth t)
  rw [rescale_project h.trace.smooth]
  exact fun t => integral_leray (hw.smooth t)

variable {d : Fin (k+1) → ℝ} {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}

theorem SupportedOptions.filtered_price {v : Velocity}
    (hz : SupportedOptions (energyAt E b a) z) (hA : LocalSource n E c b a D r A)
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D) (hℓ : 0 < ℓ)
    (hη : η b γ₁ ≤ 1/16) (hr : 0 ≤ r) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hw : windowRate K b a γ₁ < zeta n/20)
    (hd : ∀ i, 0 < d i) (hg : ∀ t, gap (E t) a (energy v t))
    (he₀ : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (hg₀ : ∀ s t, |gapAt E v b a s - gapAt E v b a t| ≤ (1/4+4*C) * |s-t|)
    (hbase : ∀ j, D * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : ∀ t, 2*η b γ₁ ≤ energyTime E b a t →
      travelBudget 2 ≤ 117/40 * (zeta n * shellRadius E c b a t))
    (heF : ∀ᵐ t, EquivariantResidual (F t))
    (hf : ∀ᵐ t, forceNorm (A t - F t) ≤ ENNReal.ofReal P)
    (hs : ∀ᵐ t, stressNorm D (A t - F t) ≤ ENNReal.ofReal (P*ℓ)) :
    let J := timeCells (T/spacing b a)
    let V := fun j : ↥J => rawCell D b 2 (η b γ₁) d (energyAt E b a) (gapAt E v b a) j
    let G := impulseSum V z
    let U := switchBudget (amplitudePrice C)
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a (η b γ₁) t)
      (hD' : extendedRadius E c b a (η b γ₁) t ≤ D/40),
      let L := gatedLayer n hR hD' (gateTime E b a (η b γ₁) t)
      let hh := div_pos hℓ hD
      DualPrice D (A t - L (lowResidual hh (F t)) +
        (lowResidual hh (G t) - L (lowResidual hh (G t))))
        (filteredForce n r P U) (filteredStress n r P U * ℓ) := by
  intro J V G U
  have h₁ := cellAmp_uniform hd hb ha hη hg he₀ hg₀ 2
  have h₂ := gridAmplitude_uniform hb ha hd hη hg he₀ hg₀ 2 z
  have h₃ := grid_filtered_price (z := z) hA ha hb (by linarith) hD hℓ hr hP
    (amplitudePrice_nonneg hC) heF hf hs hd (fun j => h₁ j (kind (z j).1))
  have he' (s t) := (he₀ s t).trans (mul_le_mul_of_nonneg_right (small_sqrt hη) (abs_nonneg _))
  filter_upwards [h₃] with t ht
  intro hR hD'
  exact ht hR hD' (grid_source_fixed he hK hc hb ha hD hw hd (fun s => (gapAt_mem ha hg s).2.1)
    (fun i => (h₂ i).continuous.continuousOn)
    (fun h => hz.low_amplitude hb ha hd hT hη he' hg h 2) hbase (hbudget t) hR hD')
theorem LocatedInput.filtered_price (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hz : SupportedOptions (energyAt E b a) z)
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hl : 0 < l) (heq : b*l = a) (hℓ : 0 < ℓ)
    (hη : η b γ₁ ≤ 1/16) (hr : 0 ≤ r) (hr' : r ≤ 1) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hw : windowRate K b a γ₁ < zeta n/20) (hd : ∀ i, 0 < d i)
    (he₀ : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (htop : ∀ t x, ‖projectVelocity W t x‖ ≤ C * (b^2/l))
    (hbase : ∀ j, (1/l) * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : ∀ t, 2*η b γ₁ ≤ energyTime E b a t →
      travelBudget 2 ≤ 117/40 * (zeta n * shellRadius E c b a t))
    (heF : ∀ᵐ t, EquivariantResidual (F t))
    (hf : ∀ᵐ t, forceNorm (rescaledResidual b l A t - F t) ≤ ENNReal.ofReal P)
    (hs : ∀ᵐ t, stressNorm (1/l) (rescaledResidual b l A t - F t) ≤ ENNReal.ofReal (P*ℓ)) :
    let D := 1/l
    let J := timeCells (T/spacing b a)
    let V := fun j : ↥J => rawCell D b 2 (η b γ₁) d (energyAt E b a) (gapAt E (projectVelocity W) b a) j
    let G := impulseSum V z
    let U := switchBudget (amplitudePrice C)
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a (η b γ₁) t)
      (hD' : extendedRadius E c b a (η b γ₁) t ≤ D/40),
      let L := gatedLayer n hR hD' (gateTime E b a (η b γ₁) t)
      let hh := div_pos hℓ (one_div_pos.mpr hl)
      DualPrice D (rescaledResidual b l A t - L (lowResidual hh (F t)) +
        (lowResidual hh (G t) - L (lowResidual hh (G t))))
        (filteredForce n r P U) (filteredStress n r P U * ℓ) :=
  hz.filtered_price (h.source_eq hb hl heq hK.continuous g) he hK hT hc hb ha
    (one_div_pos.mpr hl) hℓ hη hr hP hC hw hd g.energy_gap he₀
    (h.gap_rate g hb hl heq hC hη hr hr' hK.continuous he₀ htop) hbase hbudget heF hf hs

end CriticalNS.Scheme
