module

public import Hexagon.SingleUpdateTrace
public import Hexagon.GridAdvance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 全环面单步的逐时结论及下一步输入。空间尺度、修正的 W¹,¹ 代价、
力和应力预算均直接列出，方便把时间修正与中心安放分开替换。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal NNReal

/-- b 和 l 是当前速度与长度尺度参数，a 是原能量间隙，q 是其收缩比例。
P、A、S 分别控制修正的空间导数、剩余力、剩余应力。Y 是新速度的时间导数代表。 -/
structure StepOutput (E : ℝ → ℝ) (Q b l a q P A S b' r : ℝ) (u y w Y : Velocity) : Prop where
  regular : Input (energyTime E b a) q (u+y+w) Y
  balance : ∀ᵐ t,
    let R := stepResidual (1/l) (√b)⁻¹ (u+y+w) Y t
    StepEquation (1/l) (√b)⁻¹ ((u+y+w) t) (Y t) R ∧ DualPrice (1/l) R A S
  energy_gap : ∀ t, gap (energyTime E b a t) q (physicalEnergy (1/l) ((u+y+w) t))
  increment : ∀ t, IncrementBounds Q l b P (u t) (y t) (w t)
  physical : Input E (a*q) (restoreVelocity b l (u+y+w)) (restoreSlope b l Y)
  bounds : PhysicalBounds E b' (a*q) r (restoreVelocity b l (u+y+w)) (restoreSlope b l Y)
    (restoreResidual b l (stepResidual (1/l) (√b)⁻¹ (u+y+w) Y))

variable {d c C C₀ F H P T : ℝ} {E : ℝ → ℝ}

theorem eventual_single_advance {A : ℝ≥0}
    (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) (Q : ℝ)
    (hE : LipschitzWith A E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hH : 0 ≤ H) (hP : 0 ≤ P) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ {ℓ : ℝ} {W Y y y' V : Velocity}
      {G : ℝ → Residual} {w : Fin (k+1) → ℝ} {K : Hill.Kernel},
      let b := B N n
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let D := 1/l
      let J := timeCells (T/spacing b a)
      let R := gridEnd b (T/spacing b a)
      let q := η b γ₁
      let e := energyAt E b a
      let g := gapAt E W b a
      let u := rescaledVelocity b l W
      let u' := rescaledSlope b l Y
      let U := amplitudePrice C₀
      ∀ {z : ↥J → OptionSpace (Fin (k+1))} {X : GridIndex J → ℝ → Vec},
      let μ := impulseSum (fun i : ↥J => singleRaw D b Q q w e g i) z
      let M := singleWave l Q w b q e g z K X
      let M' := projectVelocity (singleWaveRate l Q w b q e g z K X V)
      Input E a W Y → PhysicalBounds E b a (ρ N n) W Y G →
      (∀ t x, ‖W t x‖ ≤ C₀ * peakLevel d γ₁ N n) →
      SupportedOptions e z → (∀ i, η b γ₂ ≤ w i) → K.rOut ≤ 1/b^4 →
      ∀ hℓ : η b γ₂ ≤ ℓ, ℓ ≤ 2*η b γ₂ →
      (∀ i ∈ selectedOrbits z,
        CenterMotion l (gridWindow b i) V (gridAmplitude Q w b q e g z i) (gridDir z i) (X i)) →
      (∀ t x, ‖V t x‖ ≤ b^(3/2:ℝ)) →
      (∀ t, SmoothSlice (V t) ∧ divergenceX (V t) = 0) →
      (∀ t x, ‖V t x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ t x, ‖spatialGradient D (V t) x‖ ≤ H * b^((7/5:ℝ))) →
      (∀ t, GridSeparated l b z X t) →
      (∀ t, OldSeparatedAt d c C N n z X t (u t) (V t)) →
      (∀ t, ∀ i ∈ openOrbits b z t,
        dist (gridCenter D Q w b q e g z i t) (X i t) ≤ ℓ + 4*τ b/3*(F * b^((19/20:ℝ)))) →
      GlobalTrace y y' → (∀ t, energyTime E b a t ≤ 2*q → y t = 0) →
      (∀ t, (∫ x, y t x ∂dx) = 0) → (∀ t, divergenceX (y t) = 0) →
      (∀ t x x', ‖y t x‖ + ‖spatialGradient D (y t) x'‖ ≤ 1) →
      (∀ t, (∫ x, ‖spatialGradient D (y t) x‖ ∂boxVolume D⁻¹) +
        physicalL1 D (physicalLaplace D (y t)) ≤ P*m N n^4*√b) →
      (∀ t, 2*|energyPair l (u t) (y t)| + physicalEnergy D (y t) ≤ 2*b^(-(7/100:ℝ))) →
      (∀ᵐ t ∂volume.restrict (Icc (-R) R),
        CorrectedStep D (√b)⁻¹
          (div_pos ((η_pos (B_pos N n) γ₂).trans_le hℓ) (one_div_pos.mpr (L_pos hd γ₁ N n)))
          (u t) (y t) (u' t + y' t) (μ t) 1 (η b γ₂)) →
      (∀ i, ∃ L, LipschitzWith L (gridAmplitude Q w b q e g z i)) ∧
      StepOutput E Q b l a q (P*m N n^4) (singleStepForce Q U)
        (singleStepStress Q U * η b γ₂) (B N (n+1)) (ρ N (n+1)) u y M (u'+y'+M') := by
  have hU := amplitudePrice_nonneg hC₀
  have hθ : γ₁ < 7/100 := by norm_num [γ₁]
  filter_upwards [eventual_single_equation_price hd hc C Q hU hF hH,
    eventual_single_gap hd hc hC Q hE hT hF hP 4 zero_le_two hθ,
    eventual_single_gap_budget Q hd.le (le_refl 0) (le_refl 0) (le_refl 0) zero_le_two hθ,
    eventual_grid_drift Pace.cubic hF, eventual_single_geometry d Q, eventually_η_small γ₁_pos,
    eventually_scaled_lip hE hd γ₁_pos.le (by norm_num [γ₁])]
    with N heq hgap hbudget hdrift hgeo hη he
  intro n k ℓ W Y y y' V G w K b l a D J R q e g u u' U z X μ M M'
    h hphys hpeak hz hw hk hℓ hℓ' hX hspeed hV h₀ h₁ hsep ho hmove
    hy hyquiet hym hyd hytop hyLap hyEnergy hstep
  have hb := B_pos N n
  have hb' := B_ge_one N n
  have ha := δ_pos hd γ₁ N n
  have hl := L_pos hd γ₁ N n
  have hscale := B_mul_L d γ₁ N n
  have hl' : l ≤ d/b := div_le_div_of_nonneg_right (δ_le_start hd γ₁_pos.le N n) hb.le
  have hw₀ (i) := (η_pos hb γ₂).trans_le (hw i)
  have hg (s) : g s ≤ 10 := (gapAt_mem ha hphys.energy_gap s).2.1
  have hq : 0 < q := η_pos hb _
  have hq' : q ≤ 1 := η_le_one hb' γ₁_pos.le
  have he₀ (s t : ℝ) :=
    (he n s t).trans (mul_le_mul_of_nonneg_right (small_sqrt (hη n)) (abs_nonneg _))
  have hg₀ := h.gap_rate hphys hb hl hscale hC₀ (hη n) (ρ_pos N n).le (ρ_le_one N n)
    (he n) hpeak
  have hA (i : GridIndex J) : ∃ L, LipschitzWith L (gridAmplitude Q w b q e g z i) :=
    ⟨_,gridAmplitude_uniform hb ha hw₀ (hη n) hphys.energy_gap (he n) hg₀ Q z i⟩
  have hn := hz.nominal_le hb ha hw₀ Q hT (hη n) he₀ hphys.energy_gap
  obtain ⟨hs,hcore⟩ := hgeo n
  have hr := single_radius_uniform (z := z) hd hw hs
  have hp (i) (hi : i ∈ selectedOrbits z) : l * singleRadius Q w b z i * K.rOut < 1/2 :=
    (mul_le_of_le_one_right (mul_pos hl (singleRadius_pos hb hw₀ Q hi)).le
      (kernel_radius_le_one hb' hk)).trans_lt ((hr i hi).trans_lt (by norm_num))
  have hproj : projectVelocity (singleWaveInput l Q w b q e g z K X) = M :=
    singleWave_project hb hl hw₀ hp
  have hreg := update_trace h hb hl hscale hq hq' hy hym hyd hyquiet hw₀ hp hg hA
    (fun _ ht => hz.low_amplitude hb ha hw₀ hT (hη n) he₀ hphys.energy_gap ht Q) hX hspeed
  have hy₀ (t x) : ‖y t x‖ ≤ 1 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hytop t x x)
  have hy₁ (t x) : ‖spatialGradient D (y t) x‖ ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hytop t x x)
  have hΔ (t) : physicalL1 D (physicalLaplace D (y t)) ≤ P*m N n^4*√b :=
    (le_add_of_nonneg_left (integral_nonneg (fun x => norm_nonneg (spatialGradient D (y t) x)))).trans
      (hyLap t)
  have hyE (t) : 2*|energyPair l (u t) (y t)| + physicalEnergy l⁻¹ (y t) ≤ 2*b^(-(7/100:ℝ)) := by
    simpa only [D,one_div] using hyEnergy t
  have hinc (t) : IncrementBounds Q l b (P*m N n^4) (u t) (y t) (M t) := by
    have hΔ₀ : physicalL1 D (physicalLaplace D (u t)) ≤ √b := by
      rw [physicalL1_laplace (one_div_pos.mpr hl)]
      exact rescaledVelocity_laplace hb hl (h.trace.smooth _) (hphys.laplace _)
    exact single_increment hb' hl hl' hk hw hs hcore hq hg (hsep t) (hn t)
      ((h.trace.rescale hb hl).smooth t) (hy.smooth t) hΔ₀ (hyLap t) (hy₀ t)
      ((le_add_of_nonneg_left (mul_nonneg zero_le_two (abs_nonneg _))).trans (hyE t))
      ((hbudget n).trans (div_le_div_of_nonneg_right hq' (by norm_num)))
  have hfull := restore_step (r := ρ N (n+1)) (b' := B N (n+1))
    hreg.trace hb hl hscale hq.le (B_pos N (n+1)).le
    (singleStepForce_pos Q hU).le (mul_pos (singleStepStress_pos Q hU) (η_pos hb γ₂)).le
    hT (Subset.refl (Icc (-R) R)) hreg.quiet hreg.mean hreg.div
  refine ⟨hA,?_⟩
  have hstate := hfull (by
    filter_upwards [hstep] with t hcorrect
    have hdist (i) (hi : i ∈ openOrbits b z t) :=
      (hmove t i hi).trans (add_le_add_right (hdrift n) ℓ)
    have hh := heq n (V := V) (e := e) (ho t) hw hq hg hk hℓ hℓ' (hsep t) hdist
      (fun i => cellAmp_uniform hw₀ hb ha (hη n) hphys.energy_gap (he n) hg₀ Q i (kind (z i).1))
      (hn t) (hV t).1 (hV t).2 (h₀ t) (h₁ t) (hy₀ t) (hy₁ t) hcorrect
    rw [hproj] at hh
    exact hh) (by
    intro t _
    have hh := hgap n k h hphys hz (hy.smooth t) (hym t) (hyd t) (hyquiet t)
      (ho t) hw hk (hsep t) (h₀ t) (hy₀ t) (hΔ t) (hyE t)
    dsimp only at hh
    rw [hproj] at hh
    exact hh)
  exact ⟨hreg,hstate.1,fun t => single_gap_scaled hb hl hscale (hstate.2.1 t),
    hinc,hstate.2.2.1,hstate.2.2.2⟩

end Hexagon.Positive.Plain
