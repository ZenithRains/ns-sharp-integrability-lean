module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.GridCorrectionTrace
public import CriticalNS.Iteration.DampedEnergyGrid
public import CriticalNS.Iteration.GridWaveLayer
public import CriticalNS.Iteration.PriorCorrection
public import CriticalNS.Iteration.TraceMeasurable
import Mathlib.Tactic.Positivity

/-! 时间修正与新波合成的单步更新。先固定选项和两个误差源，再输入中心与时间修正。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {p κ ρ₀ c C T F H : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

theorem LayerTrace.goodCorrection {n : ℕ} {b a D i q : ℝ} {W Y : Velocity}
    (h : LayerTrace n E c b a D i q W Y)
    (ht : ∀ t x x', ‖projectVelocity W t x‖ + ‖spatialGradient D (projectVelocity W t) x'‖ ≤ 1) :
    Prior.GoodCorrection D (projectVelocity W) := by
  refine ⟨h.trace.leray.smooth,?_,fun t => equivariant_leray (h.trace.smooth t) (h.localAt t).2.1,
    fun t => divergenceX_leray (h.trace.smooth t),?_,?_⟩
  · exact fun x => h.trace.leray.continuous.comp
      (continuous_id.prodMk (continuous_const (y := x)))
  · exact fun t x => (le_add_of_nonneg_right (norm_nonneg _)).trans (ht t x x)
  · exact fun t x => (le_add_of_nonneg_left (norm_nonneg _)).trans (ht t x x)

theorem eventual_grid_corrected (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k j : ℕ, ∀ d₀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let I := timeCells (T/spacing b a)
      let U := amplitudePrice C
      let q := η b γ₁
      let P := pace.cellPrice d N n
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R₀ := pace.ρ N n + P + rawBudget U
      let J := errorConstant R₀ 0 0
        (longConstant b (gridSelection pace T d γ₁ N n ℓ) (2*orbitBudget U) p hκ none ρ₀)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let w := gridBand d₀ j
      η b γ₂ ≤ ℓ → ℓ < 2*η b γ₂ → 0 < d₀ → η b γ₂ ≤ wavelength d₀ j → α ≤ β →
      Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β →
      ∀ {W Y V : Velocity} {A F' : ℝ → Residual} {z : ↥I → OptionSpace (Fin (j+1))}
        {X : GridIndex I → ℝ → Vec} {K₀ : Hill.Kernel} {old : Fin n → SavedWave},
        let v := rescaledVelocity b l (projectVelocity W)
        let F₀ := rescaledResidual b l A
        let e := energyAt E b a
        let g := gapAt E (projectVelocity W) b a
        let μ := impulseSum (fun i : ↥I => rawCell D b 2 q w e g i) z
        let M₀ := gridWaveInput l 2 w b q e g z K₀ X
        let M₁ := gridWaveRate l 2 w b q e g z K₀ X V
        let wave : SavedWave := ⟨I,j,w,z,q,e,g,K₀,X⟩
        LocatedInput n E c a W Y →
        PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) A →
        (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
        SupportedOptions e z →
        (∀ i, D * flatDist (anchor (z i).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i)) 7) →
        (∀ᵐ t, EquivariantResidual (F' t)) →
        (∀ᵐ t, forceNorm (F₀ t - F' t) ≤ ENNReal.ofReal P) →
        (∀ᵐ t, stressNorm D (F₀ t - F' t) ≤ ENNReal.ofReal (P*ℓ)) →
        K₀.rOut ≤ 1/b^4 → (∀ g y, K₀.normed volume (rotate g y) = K₀.normed volume y) →
        (∀ t, SmoothSlice (V t) ∧ divergenceX (V t) = 0) → (∀ t, Equivariant (V t)) →
        (∀ t x, ‖V t x‖ ≤ F * b^((19/20:ℝ))) →
        (∀ t x, ‖spatialGradient D (V t) x‖ ≤ H * b^((7/5:ℝ))) →
        Prior.Valid pace old 2 d γ₁ N →
        (∀ t, v t = V t + Prior.smallField pace old 2 d γ₁ N t) →
        Prior.Motion pace old d γ₁ N 2 w q e g z V ℓ X →
        ∀ {R S B₀ : Bands D ℓ → Velocity}
          (Z : TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F' μ R S B₀),
          (∀ i, BoundedPartialsOn (S i) α β) →
          (∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl D (R i t))) →
          (∀ t, EquivariantResidual (Z.residual t)) →
          let u := totalVelocity D R
          let u' := totalVelocity D S
          let y := M.localInput u
          let y' := extendZero α β (M.slope u u')
          let I' := rescaledVelocity b l W + y + M₀
          let J' := rescaledSlope b l Y + y' + M₁
          let W' := restoreVelocity b l I'
          let Y' := restoreSlope b l J'
          let G' := restoreResidual b l (traceResidual D (√b)⁻¹ I' J')
          LocatedInput (n+1) E c (pace.δ d γ₁ N (n+1)) W' Y' ∧
            PhysicalBounds E (pace.B N (n+1)) (pace.δ d γ₁ N (n+1)) (pace.ρ N (n+1))
              (projectVelocity W') (projectVelocity Y') G' ∧
            projectVelocity W' =
              projectVelocity W + restoreVelocity b l (projectVelocity y + projectVelocity M₀) ∧
            wave.Valid 2 b l ∧ projectVelocity M₀ = wave.wave 2 b l ∧
            LayerTrace n E c b a D 10 (6*q) M₀ M₁ ∧
            LayerTrace n E c b a D 17 (2*q) y y' ∧
            Prior.GoodCorrection D (projectVelocity y) := by
  have hd := start_pos hE
  have hU := amplitudePrice_nonneg hC
  filter_upwards [eventual_grid_advance (pace := pace) hd 2 hK hbound hc.le hC hF hH
      (correction_laplace_nonneg hU hκ) 9 (by norm_num) zero_le_one γ₁_lt_forceDecay,
    eventual_grid_layer (pace := pace) hE hK hc hbound hd 2 hC hF,
    eventual_corrected_step (pace := pace) hE hK hc hsmall hT hbound hC hp hκ₀ hκ hρ,
    eventual_projected_top (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventual_projected_derivatives (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ zero_lt_one,
    eventual_correction_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ hρ
      forceDecay_lt_stressDecay zero_lt_one]
    with N hnext hlayer hcorrect htop hlap hcost
  intro n k j d₀ α β d b a l D hD ℓ I U q P P₀ Q₀ R₀ J M w hℓ hℓ' hd₀ hw hab hwin
    W Y V A F' z X K₀ old v F₀ e g μ M₀ M₁ wave h hphys hpeak hz hbase heF hf hs hk hrot
    hV heV h₀ h₁ hold hsplit hmotion R S B₀ Z hS heR heZ u u' y y'
  have hw' := gridBand_lower hd₀ (γ := γ₂) (b := b) hw
  obtain ⟨hM,hvalid,hmove⟩ := hlayer n j h hphys hpeak hz hw'
    (kernel_radius_le_one (pace.B_ge_one N n) hk) hrot hbase heV h₀ hℓ'.le hmotion
  have hproj : projectVelocity M₀ = wave.wave 2 b l := by
    funext t
    exact gridWaveInput_project (pace.B_pos N n) (pace.L_pos hd γ₁ N n) (gridBand_pos hd₀ j)
      (fun i hi => hvalid.support (pace.B_pos N n) (pace.L_pos hd γ₁ N n) hi)
  have henergy := hcost n k α β hℓ hℓ'.le hwin h hphys Z
  have hZ := correction_trace (pace := pace) hE hc hsmall hbound hwin hab Z hS heR
  have ht := htop n k α β hℓ hℓ'.le hwin Z
  have hΔ := hlap n k α β hℓ hℓ'.le hwin Z
  have hstep := hcorrect n k j d₀ α β hℓ hℓ' hd₀ hab h hphys hpeak hz hbase
    heF hf hs Z hS heR heZ
  obtain ⟨h',g',hp'⟩ := hnext n j α β ℓ h hphys hpeak hz hw' hk hℓ hℓ'.le
    hwin hZ hM (fun t _ => hV t) (fun t _ => h₀ t) (fun t _ => h₁ t)
    (fun t _ => hmotion.separated t) (fun t _ => hmotion.prior_separated hold hd (hsplit t))
    (fun t _ => hmove t) (fun t _ x => (ht t x x).2.2)
    (fun t _ => (hΔ t).2) (fun t _ => henergy t) (by
      filter_upwards [hstep,ae_restrict_mem measurableSet_Icc] with t ht htm
      rw [project_extendZero_on M u u' htm]
      exact ht)
  exact ⟨h',g',hp',hvalid,hproj,hM,hZ,hZ.goodCorrection (fun t x x' => (ht t x x').2.2)⟩

end CriticalNS.Scheme
