module

public import Hexagon.GridStepGap
public import Hexagon.DampedGridSources
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 网格更新的归纳结论。每个时刻允许使用不同的有限旧核集，无需在换窗时拼接该指标集。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {d Q F H P C C₀ T θ : ℝ} {E : ℝ → ℝ}

/-- 旧场分解与实际新轨道的分离，按单个时间切片给出。 -/
def OldSeparatedAt {ι : Type} {J : Finset ℤ} (d Q : ℝ) (N n : ℕ)
    (z : ↥J → OptionSpace ι) (X : GridIndex J → ℝ → Vec) (t : ℝ) (u v : Slice) : Prop :=
  ∃ (κ : Type) (I : Finset κ) (level : κ → Fin n) (r A : κ → ℝ)
      (K : κ → Hill.Kernel) (ξ : κ → Vec) (Y : κ → Torus),
    OldSmallAt d Q N n I level r A K ξ ∧
    u = v + ∑ i ∈ I, A i • profile (L d γ₁ N n) (r i) (K i) (ξ i) (Y i) ∧
    ∀ p ∈ copies (openOrbits (B N n) z t), ∀ i ∈ I,
      L d γ₁ N n * separation (B N n) ≤ flatDist (gridCopyPos (L d γ₁ N n) X t p) (Y i)

theorem eventual_grid_drift (hF : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      4*τ (B N n)/3*(F * B N n^((19/20:ℝ))) ≤ separation (B N n) := by
  filter_upwards [drift_small (by positivity : 0 ≤ 4*F/3) 0] with N h
  intro n
  refine le_trans (le_of_eq ?_) (h n).le
  rw [Real.rpow_zero]
  ring

theorem eventual_grid_advance {A : ℝ≥0} {c : ℝ}
    (hd : 0 < d) (Q : ℝ) (hE : LipschitzWith A E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hP : 0 ≤ P) (j : ℕ) (hC₀ : 0 ≤ C₀) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β ℓ : ℝ, ∀ {W Y Z H₀ V : Velocity}
      {G : ℝ → Residual} {w : Fin (k+1) → ℝ} {K : Hill.Kernel},
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let b := B N n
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
      PhysicalBounds E b a (ρ N n) (projectVelocity W) (projectVelocity Y) G →
      (∀ t x, ‖projectVelocity W t x‖ ≤ C * peakLevel d γ₁ N n) →
      SupportedOptions e z → (∀ i, η b γ₂ ≤ w i) → K.rOut ≤ 1/b^4 →
      ∀ hℓ : η b γ₂ ≤ ℓ, ℓ ≤ 2*η b γ₂ →
      Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β →
      LayerTrace n E c b a D 17 (2*q) Z H₀ → LayerTrace n E c b a D 10 (6*q) M M' →
      (∀ t ∈ Icc α β, SmoothSlice (V t) ∧ divergenceX (V t) = 0) →
      (∀ t ∈ Icc α β, ∀ x, ‖V t x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ t ∈ Icc α β, ∀ x, ‖spatialGradient D (V t) x‖ ≤ H * b^((7/5:ℝ))) →
      (∀ t ∈ Icc α β, GridSeparated l b z X t) →
      (∀ t ∈ Icc α β, OldSeparatedAt d Q N n z X t (u t) (V t)) →
      (∀ t ∈ Icc α β, ∀ i ∈ openOrbits b z t,
        dist (gridCenter D Q w b q e g z i t) (X i t) ≤ ℓ + 4*τ b/3*(F * b^((19/20:ℝ)))) →
      (∀ t ∈ Icc α β, ∀ x, ‖y t x‖ + ‖spatialGradient D (y t) x‖ ≤ 1) →
      (∀ t ∈ Icc α β, physicalL1 D (physicalLaplace D (y t)) ≤ P*m N n^j*√b) →
      (∀ t ∈ Icc α β, 2*|energyPair l (u t) (y t)| + physicalEnergy l⁻¹ (y t) ≤ C₀*b^(-θ)) →
      (∀ᵐ t ∂volume.restrict (Icc α β),
        CorrectedStep D (√b)⁻¹
          (div_pos ((η_pos (B_pos N n) γ₂).trans_le hℓ) (one_div_pos.mpr (L_pos hd γ₁ N n)))
          (u t) (y t) (u' t + projectVelocity H₀ t) (μ t)
          ((switchForceBase U+1)*m N n^2) ((switchStressBase U+1)*m N n^4*η b γ₂)) →
      let I := rescaledVelocity b l W + Z + M
      let J' := rescaledSlope b l Y + H₀ + M'
      let W' := restoreVelocity b l I
      let Y' := restoreSlope b l J'
      let G' := restoreResidual b l (traceResidual D (√b)⁻¹ I J')
      LocatedInput (n+1) E c (δ d γ₁ N (n+1)) W' Y' ∧
        PhysicalBounds E (B N (n+1)) (δ d γ₁ N (n+1)) (ρ N (n+1))
          (projectVelocity W') (projectVelocity Y') G' ∧
        projectVelocity W' = projectVelocity W + restoreVelocity b l (y + projectVelocity M) := by
  filter_upwards [eventual_grid_equation hd Q (amplitudePrice_nonneg hC) hF hH,
    eventual_grid_gap hd Q hE hT hF hP j hC₀ hθ, eventual_grid_drift hF,
    eventually_η_small γ₁_pos, eventually_scaled_lip hE hd γ₁_pos.le (by norm_num [γ₁])]
    with N heq hgap hdrift hη he
  intro n k α β ℓ W Y Z H₀ V G w K l a b D J q e g u u' y U z X μ M M'
    h hphys hpeak hz hw hk hℓ hℓ' hwin hZ hM hV h₀ h₁ hsep ho hmove hy hyLap hyEnergy hstep
  have hb := B_pos N n
  have ha := δ_pos hd γ₁ N n
  have hl := L_pos hd γ₁ N n
  have hscale := B_mul_L d γ₁ N n
  have hw₀ (i) := (η_pos hb γ₂).trans_le (hw i)
  have hg (s) : g s ≤ 10 := (gapAt_mem ha hphys.energy_gap s).2.1
  have he₀ (s t : ℝ) :=
    (he n s t).trans (mul_le_mul_of_nonneg_right (small_sqrt (hη n)) (abs_nonneg _))
  have hg₀ := h.gap_rate hphys hb hl hscale hC (hη n) (ρ_pos N n).le (ρ_le_one N n)
    hE.continuous (he n) hpeak
  have hy₀ (t) (ht : t ∈ Icc α β) (x) : ‖y t x‖ ≤ 1 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hy t ht x)
  have hy₁ (t) (ht : t ∈ Icc α β) (x) : ‖spatialGradient D (y t) x‖ ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hy t ht x)
  rw [δ_succ]
  refine h.next_bounds hb hl hscale hc (η_pos hb γ₁)
    (mul_le_of_le_one_right zero_le_two (η_le_one (B_ge_one N n) γ₁_pos.le))
    (B_pos N (n+1)).le hT hwin hZ hM ?_ ?_
  · filter_upwards [hstep,ae_restrict_mem measurableSet_Icc] with t hcorrect ht
    obtain ⟨κ,I,level,r,A,K',ξ,Y',hsmall,hsplit,hxy⟩ := ho t ht
    have hdist (i) (hi : i ∈ openOrbits b z t) :=
      (hmove t ht i hi).trans (add_le_add_right (hdrift n) ℓ)
    exact heq n (V := V) (e := e) hsmall hsplit hw (η_pos hb γ₁) hg hk hℓ hℓ'
      (hsep t ht) hxy hdist
      (fun i => cellAmp_uniform hw₀ hb ha (hη n) hphys.energy_gap (he n) hg₀ Q i (kind (z i).1))
      (hz.nominal_le hb ha hw₀ Q hT (hη n) he₀ hphys.energy_gap t)
      (hV t ht).1 (hV t ht).2 (h₀ t ht) (h₁ t ht) (hy₀ t ht) (hy₁ t ht) hcorrect
  · intro t ht
    obtain ⟨κ,I,level,r,A,K',ξ,Y',hsmall,hsplit,hxy⟩ := ho t ht
    exact hgap n k h hphys hz hZ hsmall hsplit hw hk (hsep t ht) hxy (h₀ t ht) (hy₀ t ht)
      (hyLap t ht) (hyEnergy t ht)

end Hexagon.Positive
