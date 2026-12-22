module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.GridStepGap
public import CriticalNS.Iteration.DampedGridSources
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Inductive grid advancement step. Each time slice may witness separation against its own
finite set of prior Hill vortex cores without splicing index sets across window transitions. -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {d Q F H P C C₀ T θ : ℝ} {E : ℝ → ℝ}

/-- Time-slice separation between the prior core decomposition and active new grid orbits. -/
def PriorSeparatedAt {ι : Type} {J : Finset ℤ} (d Q : ℝ) (N n : ℕ)
    (z : ↥J → OptionSpace ι) (X : GridIndex J → ℝ → Vec) (t : ℝ) (u v : Slice) : Prop :=
  ∃ (κ : Type) (I : Finset κ) (level : κ → Fin n) (r A : κ → ℝ)
      (K : κ → Hill.Kernel) (ξ : κ → Vec) (Y : κ → Torus),
    PriorSmallAt pace d Q N n I level r A K ξ ∧
    u = v + ∑ i ∈ I, A i • profile (pace.L d γ₁ N n) (r i) (K i) (ξ i) (Y i) ∧
    ∀ p ∈ copies (openOrbits (pace.B N n) z t), ∀ i ∈ I,
      pace.L d γ₁ N n * separation (pace.B N n) ≤ flatDist (gridCopyPos (pace.L d γ₁ N n) X t p) (Y i)

theorem eventual_grid_drift (hF : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      4*τ (pace.B N n)/3*(F * pace.B N n^((19/20:ℝ))) ≤ separation (pace.B N n) := by
  filter_upwards [drift_small (pace := pace) (by positivity : 0 ≤ 4*F/3) 0] with N h
  intro n
  refine le_trans (le_of_eq ?_) (h n).le
  rw [Real.rpow_zero]
  ring

theorem eventual_grid_advance {A : ℝ≥0} {c : ℝ}
    (hd : 0 < d) (Q : ℝ) (hE : LipschitzWith A E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hP : 0 ≤ P) (j : ℕ) (hj : (j : ℝ) ≤ 18) (hC₀ : 0 ≤ C₀) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β ℓ : ℝ, ∀ {W Y Z H₀ V : Velocity}
      {G : ℝ → Residual} {w : Fin (k+1) → ℝ} {K : Hill.Kernel},
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let b := pace.B N n
      let D := 1/l
      let J := timeCells (T/spacing b a)
      let q := η b γ₁
      let e := energyAt E b a
      let g := gapAt E (projectVelocity W) b a
      let u := rescaledVelocity b l (projectVelocity W)
      let u' := rescaledSlope b l (projectVelocity Y)
      let y := projectVelocity Z
      let U := amplitudePrice C
      ∀ {z : ↥J → OptionSpace (Fin (k+1))} {X : GridIndex J → ℝ → Vec},
      let μ := impulseSum (fun i : ↥J => rawCell D b Q q w e g i) z
      let M := gridWaveInput l Q w b q e g z K X
      let M' := gridWaveRate l Q w b q e g z K X V
      LocatedInput n E c a W Y →
      PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) G →
      (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
      SupportedOptions e z → (∀ i, η b γ₂ ≤ w i) → K.rOut ≤ 1/b^4 →
      ∀ hℓ : η b γ₂ ≤ ℓ, ℓ ≤ 2*η b γ₂ →
      Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β →
      LayerTrace n E c b a D 17 (2*q) Z H₀ → LayerTrace n E c b a D 10 (6*q) M M' →
      (∀ t ∈ Icc α β, SmoothSlice (V t) ∧ divergenceX (V t) = 0) →
      (∀ t ∈ Icc α β, ∀ x, ‖V t x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ t ∈ Icc α β, ∀ x, ‖spatialGradient D (V t) x‖ ≤ H * b^((7/5:ℝ))) →
      (∀ t ∈ Icc α β, GridSeparated l b z X t) →
      (∀ t ∈ Icc α β, PriorSeparatedAt pace d Q N n z X t (u t) (V t)) →
      (∀ t ∈ Icc α β, ∀ i ∈ openOrbits b z t,
        dist (gridCenter D Q w b q e g z i t) (X i t) ≤ ℓ + 4*τ b/3*(F * b^((19/20:ℝ)))) →
      (∀ t ∈ Icc α β, ∀ x, ‖y t x‖ + ‖spatialGradient D (y t) x‖ ≤ 1) →
      (∀ t ∈ Icc α β, physicalL1 D (physicalLaplace D (y t)) ≤ P*m N n^j*√b) →
      (∀ t ∈ Icc α β, 2*|energyPair l (u t) (y t)| + physicalEnergy l⁻¹ (y t) ≤ C₀*b^(-θ)) →
      (∀ᵐ t ∂volume.restrict (Icc α β),
        CorrectedStep D (√b)⁻¹
          (div_pos ((η_pos (pace.B_pos N n) γ₂).trans_le hℓ) (one_div_pos.mpr (pace.L_pos hd γ₁ N n)))
          (u t) (y t) (u' t + projectVelocity H₀ t) (μ t)
          ((switchForceBase U+1)*m N n^2) ((switchStressBase U+1)*m N n^4*η b γ₂)) →
      let I := rescaledVelocity b l W + Z + M
      let J' := rescaledSlope b l Y + H₀ + M'
      let W' := restoreVelocity b l I
      let Y' := restoreSlope b l J'
      let G' := restoreResidual b l (traceResidual D (√b)⁻¹ I J')
      LocatedInput (n+1) E c (pace.δ d γ₁ N (n+1)) W' Y' ∧
        PhysicalBounds E (pace.B N (n+1)) (pace.δ d γ₁ N (n+1)) (pace.ρ N (n+1))
          (projectVelocity W') (projectVelocity Y') G' ∧
        projectVelocity W' = projectVelocity W + restoreVelocity b l (y + projectVelocity M) := by
  filter_upwards [eventual_grid_equation (pace := pace) hd Q (amplitudePrice_nonneg hC) hF hH,
    eventual_grid_gap (pace := pace) hd Q hE hT hF hP j hj hC₀ hθ, eventual_grid_drift (pace := pace) hF,
    pace.eventually_η_small γ₁_pos, pace.eventually_scaled_lip hE hd γ₁_pos.le (by linarith [γ₁_lt_one_fifteenth])]
    with N heq hgap hdrift hη he
  intro n k α β ℓ W Y Z H₀ V G w K l a b D J q e g u u' y U z X μ M M'
    h hphys hpeak hz hw hk hℓ hℓ' hwin hZ hM hV h₀ h₁ hsep ho hmove hy hyLap hyEnergy hstep
  let ctx : Pace.StepContext pace d γ₁ γ₂ N n := ⟨hd⟩
  have hw₀ (i) := ctx.q₂_pos.trans_le (hw i)
  have hg (s) : g s ≤ 10 := (gapAt_mem ctx.a_pos hphys.energy_gap s).2.1
  have he₀ (s t : ℝ) :=
    (he n s t).trans (mul_le_mul_of_nonneg_right (small_sqrt (hη n)) (abs_nonneg _))
  have hg₀ := h.gap_rate hphys ctx.b_pos ctx.l_pos ctx.b_mul_l hC (hη n) ctx.ρ_pos.le ctx.ρ_le_one
    hE.continuous (he n) hpeak
  have hy₀ (t) (ht : t ∈ Icc α β) (x) : ‖y t x‖ ≤ 1 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hy t ht x)
  have hy₁ (t) (ht : t ∈ Icc α β) (x) : ‖spatialGradient D (y t) x‖ ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hy t ht x)
  rw [pace.δ_succ]
  refine h.next_bounds ctx.b_pos ctx.l_pos ctx.b_mul_l hc ctx.q₁_pos
    (mul_le_of_le_one_right zero_le_two (η_le_one ctx.b_ge_one γ₁_pos.le))
    (by positivity) hT hwin hZ hM ?_ ?_
  · filter_upwards [hstep,ae_restrict_mem measurableSet_Icc] with t hcorrect ht
    obtain ⟨κ,I,level,r,A,K',ξ,Y',hsmall,hsplit,hxy⟩ := ho t ht
    have hdist (i) (hi : i ∈ openOrbits b z t) :=
      (hmove t ht i hi).trans (add_le_add_right (hdrift n) ℓ)
    exact heq n (V := V) (e := e) hsmall hsplit hw ctx.q₁_pos hg hk hℓ hℓ'
      (hsep t ht) hxy hdist
      (fun i => cellAmp_uniform hw₀ ctx.b_pos ctx.a_pos (hη n) hphys.energy_gap (he n) hg₀ Q i (kind (z i).1))
      (hz.nominal_le ctx.b_pos ctx.a_pos hw₀ Q hT (hη n) he₀ hphys.energy_gap t)
      (hV t ht).1 (hV t ht).2 (h₀ t ht) (h₁ t ht) (hy₀ t ht) (hy₁ t ht) hcorrect
  · intro t ht
    obtain ⟨κ,I,level,r,A,K',ξ,Y',hsmall,hsplit,hxy⟩ := ho t ht
    exact hgap n k h hphys hz hZ hsmall hsplit hw hk (hsep t ht) hxy (h₀ t ht) (hy₀ t ht)
      (hyLap t ht) (hyEnergy t ht)

end CriticalNS.Scheme
