module

public import CriticalNS.Iteration.RateBudget
public import CriticalNS.Iteration.PriorGridInteraction
public import CriticalNS.Iteration.DampedCorrectedStep
public import CriticalNS.Iteration.GridEnergyStep
public import CriticalNS.Iteration.NextTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 单时刻的动量更新。网格前的方程只要求在该时刻成立，零测的例外由时间层处理。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal NNReal

variable {d Q F H C b l a t T : ℝ}

theorem eventual_grid_geometry (d Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      100*(d * gridRadiusUpper Q) ≤ pace.B N n^(2-γ₂/3) ∧
      4*gridRadiusUpper Q ≤ pace.B N n^(9/10-γ₂/3) := by
  have h : ∀ᶠ b : ℝ in atTop,
      100*(d * gridRadiusUpper Q) ≤ b^(2-γ₂/3) ∧
      4*gridRadiusUpper Q ≤ b^(9/10-γ₂/3) :=
    ((tendsto_rpow_atTop (by linarith [γ₂_lt_one_twentieth] : 0 < 2 - γ₂ / 3)).eventually
      (eventually_ge_atTop _)).and
      ((tendsto_rpow_atTop (by linarith [γ₂_lt_one_twentieth] : 0 < 9 / 10 - γ₂ / 3)).eventually
        (eventually_ge_atTop _))
  exact pace.eventually_B h

theorem grid_radius_uniform {N n : ℕ} {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {w : ι → ℝ} (hd : 0 < d) (hw : ∀ k, η (pace.B N n) γ₂ ≤ w k)
    (hs : 100*(d * gridRadiusUpper Q) ≤ pace.B N n^(2-γ₂/3)) (i : GridIndex J)
    (hi : i ∈ selectedOrbits z) :
    pace.L d γ₁ N n * gridRadius Q w (pace.B N n) z i ≤ 1/100 :=
  gridRadius_small (pace.B_ge_one N n) (pace.L_pos hd γ₁ N n)
    (div_le_div_of_nonneg_right (pace.δ_le_start hd γ₁_pos.le N n) (pace.B_pos N n).le)
    γ₂_nonneg hw hs hi

theorem SupportedOptions.nominal_le {k : ℕ}
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    {E : ℝ → ℝ} {v : Velocity} {w : Fin (k+1) → ℝ}
    (hz : SupportedOptions (energyAt E b a) z)
    (hb : 0 < b) (ha : 0 < a) (hw : ∀ i, 0 < w i) (Q : ℝ)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : ∀ t, gap (E t) a (energy v t)) (t : ℝ) :
    (∑ i ∈ openOrbits b z t, Pulse.nominal orbitCount CV (gridRadius Q w b z i)
      (gridAmplitude Q w b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i t)) ≤ 10 := by
  have hn := hz.nominal (s := t / τ b) hb ha hw Q hT hη he (hg _)
  rw [mul_div_cancel₀ _ (τ_pos hb).ne'] at hn
  rw [hn]
  refine (pow_le_pow_left₀ (Energy.target_nonneg _ _ _)
    (Energy.target_le (η_pos hb _) (gapAt_mem ha hg _).2.1 _) 2).trans_eq ?_
  exact Real.sq_sqrt (by norm_num)

theorem eventual_grid_equation (hd : 0 < d) (Q : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {κ ι : Type} {I : Finset κ} {level : κ → Fin n}
      {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
      {u y U : Slice} {V : Velocity} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
      {w : ι → ℝ} {M t ℓ : ℝ} {e G : ℝ → ℝ} {k : Hill.Kernel} {X : GridIndex J → ℝ → Vec},
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let b := pace.B N n
      let D := 1/l
      let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
      let μ := impulseSum (fun j : ↥J => rawCell D b Q M w e G j) z t
      let W := gridWaveInput l Q w b M e G z k X
      let W' := gridWaveRate l Q w b M e G z k X V
      PriorSmallAt pace d Q N n I level r A K ξ → u = V t + v →
      (∀ i, η b γ₂ ≤ w i) → 0 < M → (∀ s, G s ≤ 10) → k.rOut ≤ 1/b^4 →
      ∀ hℓ : η b γ₂ ≤ ℓ, ℓ ≤ 2*η b γ₂ →
      GridSeparated l b z X t →
      (∀ p ∈ copies (openOrbits b z t), ∀ j ∈ I,
        l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j)) →
      (∀ i ∈ openOrbits b z t,
        dist (gridCenter D Q w b M e G z i t) (X i t) ≤ ℓ + separation b) →
      (∀ j : ↥J, LipschitzWith (C / τ b ^ 2).toNNReal
        (cellAmp Q w (τ b) M e G j (kind (z j).1))) →
      (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q w b z i)
        (gridAmplitude Q w b M e G z i t)) ≤ 10 →
      SmoothSlice (V t) → divergenceX (V t) = 0 →
      (∀ x, ‖V t x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ x, ‖spatialGradient D (V t) x‖ ≤ H * b^((7/5:ℝ))) →
      (∀ x, ‖y x‖ ≤ 1) → (∀ x, ‖spatialGradient D y x‖ ≤ 1) →
      CorrectedStep D (√b)⁻¹
        (div_pos ((η_pos (pace.B_pos N n) γ₂).trans_le hℓ) (one_div_pos.mpr (pace.L_pos hd γ₁ N n)))
        u y U μ ((switchForceBase C+1)*m N n ^ 2) ((switchStressBase C+1)*m N n ^ 4*η b γ₂) →
      ∃ R, StepEquation D (√b)⁻¹ (u+y+projectVelocity W t) (U+projectVelocity W' t) R ∧
        residualBudget (pace.B N (n+1)) (a*η b γ₁) (b • R) ≤ ENNReal.ofReal (pace.ρ N (n+1)) := by
  filter_upwards [eventual_grid_geometry (pace := pace) d Q, eventual_gridMixStress (pace := pace) hd Q hF hH,
    pace.eventual_grid_price_restore hd Q hC] with N hgeo hmix hres
  intro n κ ι I level A r K ξ Y u y U V J z w M t ℓ e G k X l a b D v μ W W'
    ho he hw hM hG hk hℓ hℓ' hsep hxy hmove hL hn hu hu₀ h₀ h₁ hy₀ hy₁ hstep
  have hb := pace.B_pos N n
  have hb' := pace.B_ge_one N n
  have hl := pace.L_pos hd γ₁ N n
  have hw' (i) := (η_pos hb γ₂).trans_le (hw i)
  have hk' := kernel_radius_le_one hb' hk
  obtain ⟨hs,hgap⟩ := hgeo n
  have hr := grid_radius_uniform (pace := pace) (z := z) hd hw hs
  have hs' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pace.δ_le_start hd γ₁_pos.le N n) (gridRadiusUpper_pos Q).le) (by norm_num : (0:ℝ) ≤ 100)).trans hs
  have hp (i) (hi : i ∈ selectedOrbits z) :
      l * gridRadius Q w b z i * k.rOut < 1/2 :=
    (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb hw' Q hi)).le hk').trans_lt
      ((hr i hi).trans_lt (by norm_num))
  have hproj : projectVelocity W t = gridWave l Q w b M e G z k X t :=
    gridWaveInput_project hb hl hw' hp
  rw [he,hproj]
  rw [he] at hstep
  dsimp only [D,μ] at hstep hmove h₁ hy₁ ⊢
  simp only [one_div] at hstep hmove h₁ hy₁ ⊢
  obtain ⟨_,hy,hU,H₀,hEq,hprice⟩ := hstep
  have hm := hmix n (e := e) ho hw' hM hG hk'
    (fun i hi => hr i (mem_openOrbits.mp (activeOrbits_subset hi)).1)
    hsep hxy hu hu₀ h₀ h₁ hy hy₀ hy₁
  obtain ⟨R,hR,hp⟩ := gridWave_step (a := a) hb' hl (le_refl l) hw hk hs' hgap hℓ
    (div_pos ((η_pos hb γ₂).trans_le hℓ) (inv_pos.mpr hl)) hM hG hC hL hmove hn
    hu (ho.smooth hd Y) hy hU hEq hprice hm
  refine ⟨R,hR,?_⟩
  have hh := hres n 10 ℓ _ _ 1 (η b γ₂) R le_rfl hℓ' le_rfl le_rfl le_rfl le_rfl hp
  rw [pace.δ_succ] at hh
  exact hh

end CriticalNS.Scheme
