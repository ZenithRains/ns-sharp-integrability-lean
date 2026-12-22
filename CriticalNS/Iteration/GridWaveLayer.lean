module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.GridAdvance
public import CriticalNS.Iteration.PriorCenters
public import CriticalNS.Iteration.GridWaveTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 中心方程产生的轨道同时给出本步的全时间导数与支撑，以及后续各步所需的旧波数据。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {E : ℝ → ℝ} {K : ℝ≥0} {b c T F C d : ℝ}

theorem grid_drift_speed (hb : 1 ≤ b) (h : 4 * τ b/3 * F ≤ separation b) :
    F ≤ b^(3/2:ℝ) := by
  have hb₀ := zero_lt_one.trans_le hb
  have hh : τ b * F ≤ 1 := by
    have hs : separation b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
    linarith
  rw [τ_rpow hb₀, Real.rpow_neg hb₀.le,← div_eq_inv_mul,div_le_iff₀
    (Real.rpow_pos_of_pos hb₀ _),one_mul] at hh
  exact hh

theorem eventual_grid_layer (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hd : 0 < d) (Q : ℝ)
    (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ {ℓ : ℝ} {W Y V : Velocity} {G : ℝ → Residual}
      {old : Fin n → SavedWave} {w : Fin (k+1) → ℝ} {K₀ : Hill.Kernel},
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let b := pace.B N n
      let D := 1/l
      let J := timeCells (T/spacing b a)
      let q := η b γ₁
      let e := energyAt E b a
      let g := gapAt E (projectVelocity W) b a
      ∀ {z : ↥J → OptionSpace (Fin (k+1))} {X : GridIndex J → ℝ → Vec},
      let M := gridWaveInput l Q w b q e g z K₀ X
      let M' := gridWaveRate l Q w b q e g z K₀ X V
      let wave : SavedWave := ⟨J,k,w,z,q,e,g,K₀,X⟩
      LocatedInput n E c a W Y →
      PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) G →
      (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
      SupportedOptions e z → (∀ i, η b γ₂ ≤ w i) → K₀.rOut ≤ 1 →
      (∀ g y, K₀.normed volume (rotate g y) = K₀.normed volume y) →
      (∀ i, D * flatDist (anchor (z i).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i)) 7) →
      (∀ t, Equivariant (V t)) → (∀ t x, ‖V t x‖ ≤ F * b^((19/20:ℝ))) →
      ℓ ≤ 2*η b γ₂ → Prior.Motion pace old d γ₁ N Q w q e g z V ℓ X →
      LayerTrace n E c b a D 10 (6*q) M M' ∧ wave.Valid Q b l ∧
      ∀ t, ∀ i ∈ openOrbits b z t,
        dist (gridCenter D Q w b q e g z i t) (X i t) ≤ ℓ + 4*τ b/3*(F * b^((19/20:ℝ))) := by
  filter_upwards [eventual_grid_geometry (pace := pace) d Q, eventual_grid_drift (pace := pace) hF,
    travelBudget_eventual (pace := pace) hE.nonneg K hc hd Q, pace.eventually_η_small γ₁_pos,
    pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_fifteenth])]
    with N hgeo hdrift ht hη he
  intro n k ℓ W Y V G old w K₀ l a b D J q e g z X M M' wave
    h hphys hpeak hz hw hk hrot hbase heV hV hℓ hmotion
  have hb := pace.B_pos N n
  have hb' := pace.B_ge_one N n
  have ha := pace.δ_pos hd γ₁ N n
  have hl := pace.L_pos hd γ₁ N n
  have hw₀ (i) := (η_pos hb γ₂).trans_le (hw i)
  have hg (s) : g s ≤ 10 := (gapAt_mem ha hphys.energy_gap s).2.1
  have he₀ (s t : ℝ) :=
    (he n s t).trans (mul_le_mul_of_nonneg_right (small_sqrt (hη n)) (abs_nonneg _))
  have hg₀ := h.gap_rate hphys hb hl (pace.B_mul_L d γ₁ N n) hC (hη n) (pace.ρ_pos N n).le
    (pace.ρ_le_one N n) hK.continuous (he n) hpeak
  have hamp := gridAmplitude_uniform hb ha hw₀ (hη n) hphys.energy_gap (he n) hg₀ Q z
  have hA (i : GridIndex J) : ContinuousOn (gridAmplitude Q w b q e g z i) (gridWindow b i) :=
    (hamp i).continuous.continuousOn
  have hdist := fun t i hi => hmotion.displacement (t := t) hA hV (i := i) hi
  obtain ⟨y,hy,hx,_⟩ := hmotion
  have hvalid : wave.Valid Q b l := SavedWave.valid_of_motion (w := wave) hb hw₀ (η_pos hb γ₁)
    hg hk hrot (grid_radius_uniform (pace := pace) hd hw (hgeo n).1)
    (fun i _ => (hamp i).continuous) (fun i hi => (hx i hi).2)
    (fun t x => (hV t x).trans (grid_drift_speed hb' (hdrift n)))
  refine ⟨⟨?_,?_⟩,hvalid,hdist⟩
  · exact gridWaveInput_trace hb hl hw₀ (fun i hi => hvalid.support hb hl hi) heV
      (fun i hi => (hx i hi).2) (fun i hi => ⟨_,hvalid.speed i hi⟩) (fun i _ => ⟨_,hamp i⟩)
  intro t
  have hlow := fun hh => hz.low_amplitude hb ha hw₀ hT (hη n) he₀ hphys.energy_gap
    (t := t) hh Q
  have hX (i) (hi : i ∈ selectedOrbits z) :
      X i (gridStart b i) = gridCenter D Q w b q e g z i (gridStart b i) + y i ∧
      CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q w b q e g z i) (gridDir z i) (X i) := by
    simpa only [D,one_div,inv_inv] using hx i hi
  have hm : 0 ≤ F * b^((19/20:ℝ)) := mul_nonneg hF (Real.rpow_pos_of_pos hb _).le
  have hh := grid_input_local hE.nonneg hK hc hb' ha (one_div_pos.mpr hl) (ht n).1 hw hg hA
    hlow hbase ((ht n).2 t) hk hrot hℓ hy hm (hdrift n) hX (fun _ _ s _ => hV s _)
  simpa only [M,D,one_div,inv_inv] using hh

end CriticalNS.Scheme
