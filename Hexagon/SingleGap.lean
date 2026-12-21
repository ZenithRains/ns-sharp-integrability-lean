module

public import Hexagon.SingleEquation
public import Hexagon.GridEnergyStep
public import Hexagon.GridLaplace
public import Hexagon.DampedSingleInput
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 全环面单步的动能间隙与 Laplacian 预算，在所选时间窗的端点也适用。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal NNReal

variable {d Q F H R C P b l a c t T r₀ θ : ℝ} {n k : ℕ}
    {E : ℝ → ℝ} {v Z : Velocity} {u y : Slice} {G : ℝ → Residual}
    {K : Hill.Kernel} {w : Fin (k+1) → ℝ}

theorem single_gap_at
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    {X : GridIndex (timeCells (T/spacing b a)) → ℝ → Vec}
    (hz : SupportedOptions (energyAt E b a) z)
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b*l = a) (hl' : l ≤ d/b) (hK : K.rOut ≤ 1/b^4)
    (hw : ∀ i, η b γ₂ ≤ w i)
    (hs : 100*(d*(radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ₂/3))
    (hgap : 4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ₂/3))
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : ∀ r, gap (E r) a (energy v r))
    (hu : u = rescaledVelocity b l v t)
    (hsu : SmoothSlice u) (heu : (∫ x, u x ∂dx) = 0) (hdu : divergenceX u = 0)
    (hsy : SmoothSlice y) (hey : (∫ x, y x ∂dx) = 0) (hdy : divergenceX y = 0)
    (hy₀ : energyTime E b a t ≤ 2*η b γ₁ → y = 0)
    (hC : 2*|energyPair l u y| + physicalEnergy l⁻¹ y ≤ C)
    (hsep : GridSeparated l b z X t)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤
      l*separation b/2 → ‖(u+y) x‖ ≤ F * b^((19/20:ℝ)) + H * b^(-(1/10:ℝ)) + R)
    (hbudget : C + 2*(singleEnergyConstant Q d F H R * b^(-(11/20:ℝ))) ≤ η b γ₁ / 10) :
    let M := singleWaveInput l Q w b (η b γ₁) (energyAt E b a) (gapAt E v b a) z K X
    gap (E (timeUnit b l*t)) (a*η b γ₁)
      (∫ x, ‖(Scale.U b l • (u+y+projectVelocity M t)) x‖^2 ∂dx) := by
  subst a
  intro M
  have hb' := zero_lt_one.trans_le hb
  have ha := mul_pos hb' hl
  have hw' (i) := (η_pos hb' γ₂).trans_le (hw i)
  have hp (i) (hi : i ∈ selectedOrbits z) : l * singleRadius Q w b z i * K.rOut < 1/2 :=
    (mul_le_of_le_one_right (mul_pos hl (singleRadius_pos hb' hw' Q hi)).le
      (kernel_radius_le_one hb hK)).trans_lt
      ((singleRadius_small hb hl hl' (by norm_num [γ₂] : 0 ≤ γ₂) hw hs hi).trans_lt (by norm_num))
  have ht := mul_div_cancel₀ t (τ_pos hb').ne'
  have ht' : spacing b (b*l) * (t / τ b) = timeUnit b l*t := by
    rw [← time_spacing hb' hl,mul_comm _ (timeUnit b l),mul_assoc,ht]
  have hu' : u = rescaledVelocity b l v (τ b*(t/τ b)) := by rw [ht,hu]
  have ho := gridPhysicalEnergy_old hb' hl hu'
  have hn := hz.nominal hb' ha hw' Q hT hη he (hg (spacing b (b*l)*(t/τ b)))
  have hm := η_pos hb' γ₁
  have hmean : (∫ x, (u+y) x ∂dx) = 0 := by
    simp only [Pi.add_apply,integral_add hsu.integrable hsy.integrable,heu,hey,zero_add]
  have hv := singleWave_energy_rate (e := energyAt E b (b*l)) (G := gapAt E v b (b*l))
    hb hl hl' hK (by norm_num [γ₂] : 0 ≤ γ₂) hw hs hgap hm (fun x => (gapAt_mem ha hg x).2.1)
    hsep (hsu.add hsy) hmean (gridSolenoidal_add hsu hsy hdu hdy)
    hF hH hR hf (by norm_num [γ₂])
  dsimp only at hv
  rw [← ht] at hv
  rw [hn] at hv
  rw [← ht']
  unfold M projectVelocity
  rw [singleWaveInput_project hb' hl hw' hp]
  rw [ht] at hv
  refine energy_gap_physical hb' hl hm hη (hg _) ho ?_ hsu hsy
    (singleWave_smooth hb' hl hw' (fun i hi => hp i (mem_openOrbits.mp hi).1)) hC hv hbudget
  intro hlow
  have hx : energyAt E b (b*l) (t/τ b) ≤ 2*η b γ₁ :=
    (div_le_iff₀ ha).mpr (by linarith)
  have hu₀ := gridPhysicalEnergy_zero hl hsu (ho.symm.trans (by
    rw [(hg _).1 (hlow.trans (by nlinarith)),zero_div]))
  have hw₀ := singleWave_low (l := l) (K := K) (X := X) hb' hw' hm
    (show energyAt E b (b*l) (t/τ b) ≤ 6*η b γ₁ by linarith) hn
  rw [ht] at hw₀
  rw [energyTime_eq E hb' ha] at hy₀
  rw [hw₀,hu₀,hy₀ hx,add_zero,add_zero]

theorem eventual_single_laplace (Q : ℝ) (hP : 0 ≤ P) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1+P*m N n^j+2*singleLaplaceCost Q)*B N n ≤ B N (n+1) := by
  filter_upwards [eventually_ge_atTop 2,
    absorb_ratios γ₁_lt_γ₂ (1+P+2*singleLaplaceCost Q) j] with N hN hh
  intro n
  have h := hh n
  rw [Real.rpow_natCast] at h
  have hc := singleLaplaceCost_pos Q
  have hx : 1 ≤ m N n ^ j := one_le_pow₀ (adv_m_ge_one hN n)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (B_pos N n).le)
    (absorb_laplacian (by positivity) h)
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx)]

theorem eventual_single_gap {A : ℝ≥0}
    (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) (Q : ℝ)
    (hE : LipschitzWith A E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hF : 0 ≤ F) (hP : 0 ≤ P) (j : ℕ) (hR : 0 ≤ R) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      ∀ {t r₀ : ℝ} {W H₀ : Velocity} {V y : Slice} {G : ℝ → Residual}
      {w : Fin (k+1) → ℝ} {k₀ : Hill.Kernel},
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let b := B N n
      let D := 1/l
      let J := timeCells (T/spacing b a)
      let q := η b γ₁
      let u := rescaledVelocity b l W t
      ∀ {z : ↥J → OptionSpace (Fin (k+1))} {X : GridIndex J → ℝ → Vec},
      let M := singleWaveInput l Q w b q (energyAt E b a) (gapAt E W b a) z k₀ X
      Input E a W H₀ →
      PhysicalBounds E b a r₀ W H₀ G →
      SupportedOptions (energyAt E b a) z →
      SmoothSlice y → (∫ x, y x ∂dx) = 0 → divergenceX y = 0 →
      (energyTime E b a t ≤ 2*q → y = 0) →
      OldSeparatedAt d c C N n z X t u V →
      (∀ i, η b γ₂ ≤ w i) → k₀.rOut ≤ 1/b^4 →
      GridSeparated l b z X t →
      (∀ x, ‖V x‖ ≤ F * b^((19/20:ℝ))) → (∀ x, ‖y x‖ ≤ 1) →
      physicalL1 D (physicalLaplace D y) ≤ P*m N n^j*√b →
      2*|energyPair l u y| + physicalEnergy l⁻¹ y ≤ R * b^(-θ) →
      let u' := u + y + projectVelocity M t
      √b * physicalL1 D (physicalLaplace D u') ≤ B N (n+1) ∧
      gap (E (timeUnit b l * t)) (a*q) (∫ x, ‖(U b l • u') x‖^2 ∂dx) := by
  filter_upwards [eventual_single_geometry d Q,
    eventual_single_gap_budget Q hd.le hF (oldCoreCost_pos hc hC).le zero_le_one hR hθ,
    eventual_single_laplace Q hP j, eventually_η_small γ₁_pos,
    eventually_scaled_lip hE hd γ₁_pos.le (by norm_num [γ₁])] with N hgeo hbudget hLap hη he
  intro n k t r₀ W H₀ V y G w k₀ l a b D J q u z X M
    h g hz hsy hey hdy hy₀ hold hw hk hsep hV hy h₁ h₂
  have hb := B_pos N n
  have hb' := B_ge_one N n
  have hl := L_pos hd γ₁ N n
  have ha := δ_pos hd γ₁ N n
  have heq := B_mul_L d γ₁ N n
  have hl' : l ≤ d/b := div_le_div_of_nonneg_right (δ_le_start hd γ₁_pos.le N n) hb.le
  have hw' (i) := (η_pos hb γ₂).trans_le (hw i)
  have hk' := kernel_radius_le_one hb' hk
  obtain ⟨hs,hgap⟩ := hgeo n
  have hr := single_radius_uniform (z := z) hd hw hs
  have hsu : SmoothSlice u := (h.trace.rescale hb hl).smooth t
  constructor
  · have hp (i) (hi : i ∈ selectedOrbits z) : l * singleRadius Q w b z i * k₀.rOut < 1/2 :=
      (mul_le_of_le_one_right (mul_pos hl (singleRadius_pos hb hw' Q hi)).le hk').trans_lt
        ((hr i hi).trans_lt (by norm_num))
    have hproj : projectVelocity M t =
        singleWave l Q w b q (energyAt E b a) (gapAt E W b a) z k₀ X t :=
      singleWaveInput_project hb hl hw' hp
    rw [hproj]
    have h₀ : physicalL1 D (physicalLaplace D u) ≤ √b := by
      rw [physicalL1_laplace (one_div_pos.mpr hl)]
      exact rescaledVelocity_laplace hb hl (h.trace.smooth _) (g.laplace _)
    refine (laplace_restore_sum (one_div_pos.mpr hl) hb hsu hsy
      (singleWave_smooth hb hl hw' (fun i hi => hp i (mem_openOrbits.mp hi).1)) h₀ h₁ ?_).trans
        (hLap n)
    rw [physicalL1_boxVolume (one_div_pos.mpr hl),one_div,inv_inv,mul_assoc]
    exact (singleWave_derivatives (X := X) (t := t) (z := z) (e := energyAt E b a) hb hl hw'
      hk' (fun i hi => hr i (selected_of_active hi)) (η_pos hb γ₁)
        (fun s => (gapAt_mem ha g.energy_gap s).2.1)).2
  · have he' (s t : ℝ) :=
      (he n s t).trans (mul_le_mul_of_nonneg_right (small_sqrt (hη n)) (abs_nonneg _))
    refine single_gap_at hz hb' hl heq hl' hk hw hs hgap hT (hη n) he' g.energy_gap rfl
      hsu (h.rescaled_mean b l t) (h.rescaled_div b l t) hsy hey hdy hy₀ h₂
      hsep hF (oldCoreCost_pos hc hC).le zero_le_one ?_ (hbudget n)
    obtain ⟨κ,I,level,r,A,K,ξ,Y,ho,hsplit,hxy⟩ := hold
    rw [hsplit]
    exact ho.open_core hd hxy hV hy

end Hexagon.Positive.Plain
