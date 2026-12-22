module

public import CriticalNS.Iteration.RateBudget
public import CriticalNS.Iteration.GridStepEquation
public import CriticalNS.Iteration.GridLaplace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pointwise-in-time inductive bounds for kinetic energy and Laplacian L¹ mass,
evaluated at grid coordinate `t / τ` for arbitrary real times `t`. -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {d Q F H R C b l a c t T r₀ θ : ℝ} {n k : ℕ}
    {E : ℝ → ℝ} {W Y Z H₀ v : Velocity} {u y : Slice} {G : ℝ → Residual}
    {K : Hill.Kernel} {w : Fin (k+1) → ℝ}

theorem gridEnergyConstant_nonneg (Q : ℝ) (hd : 0 ≤ d)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R) : 0 ≤ gridEnergyConstant Q d F H R := by
  have hc := crossValueCost_pos
  have hp : 0 ≤ periodicEnergyCost greenCost := by
    have h := greenCost_nonneg 0
    unfold periodicEnergyCost
    positivity
  have hs := smoothingEnergyCost_nonneg
  have hm := gridMass_pos
  have hr := gridRadiusUpper_pos Q
  have he := gridEnergy_pos Q
  unfold gridEnergyConstant familyConstant
  positivity

theorem eventual_gap_budget (Q : ℝ) (hd : 0 ≤ d) (hF : 0 ≤ F)
    (hC : 0 ≤ C) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * pace.B N n^(-θ) + 2*(gridEnergyConstant Q d F (priorCoreCost Q) 1 *
        pace.B N n^(-(11/20:ℝ))) ≤ η (pace.B N n) γ₁ / 10 := by
  have hc := gridEnergyConstant_nonneg Q hd hF (priorCoreCost_pos Q).le zero_le_one
  simpa using eventual_grid_energy_budget (pace := pace) hC hc hθ
    (by linarith [γ₁_lt_one_fifteenth] : γ₁ < 11 / 20) 0 0

theorem SupportedOptions.gap_at
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    {X : GridIndex (timeCells (T/spacing b a)) → ℝ → Vec}
    (hz : SupportedOptions (energyAt E b a) z)
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b*l = a) (hl' : l ≤ d/b) (hK : K.rOut ≤ 1/b^4)
    (hw : ∀ i, η b γ₂ ≤ w i)
    (hs : 100*(d*gridRadiusUpper Q) ≤ b^(2-γ₂/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(9/10-γ₂/3))
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : ∀ r, gap (E r) a (energy v r))
    (hu : u = rescaledVelocity b l v t)
    (hsu : SmoothSlice u) (heu : Equivariant u) (hdu : divergenceX u = 0)
    (hsy : SmoothSlice y) (hey : Equivariant y) (hdy : divergenceX y = 0)
    (hy₀ : energyTime E b a t ≤ 2*η b γ₁ → y = 0)
    (hC : 2*|energyPair l u y| + physicalEnergy l⁻¹ y ≤ C)
    (hsep : GridSeparated l b z X t)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤
      l*separation b/2 → ‖(u+y) x‖ ≤ F * b^((19/20:ℝ)) + H * b^(-(1/10:ℝ)) + R)
    (hbudget : C + 2*(gridEnergyConstant Q d F H R * b^(-(11/20:ℝ))) ≤ η b γ₁ / 10) :
    let M := gridWaveInput l Q w b (η b γ₁) (energyAt E b a) (gapAt E v b a) z K X
    gap (E (timeUnit b l*t)) (a*η b γ₁)
      (∫ x, ‖(Scale.U b l • (u+y+projectVelocity M t)) x‖^2 ∂dx) := by
  subst a
  intro M
  have hb₀ := zero_lt_one.trans_le hb
  have hw₀ (i) := (η_pos hb₀ γ₂).trans_le (hw i)
  have hp (i) (hi : i ∈ selectedOrbits z) : l * gridRadius Q w b z i * K.rOut < 1/2 :=
    (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb₀ hw₀ Q hi)).le
      (kernel_radius_le_one hb hK)).trans_lt
      ((gridRadius_small hb hl hl' γ₂_nonneg hw hs hi).trans_lt (by norm_num))
  rw [energyTime_eq E hb₀ (mul_pos hb₀ hl)] at hy₀
  have ht := mul_div_cancel₀ t (τ_pos hb₀).ne'
  have ht' : spacing b (b*l) * (t / τ b) = timeUnit b l*t := by
    rw [← time_spacing hb₀ hl,mul_comm _ (timeUnit b l),mul_assoc,ht]
  have hu' : u = rescaledVelocity b l v (τ b*(t/τ b)) := by rw [ht,hu]
  have h := hz.gap_step hb hl hl' hK hw hs hgap hT hη he hg hu' hsu heu hdu hsy hey hdy
    hy₀ hC (X := X) (by rwa [ht]) hF hH hR (by rwa [ht]) hbudget
  dsimp only at h
  rw [ht',ht] at h
  unfold M projectVelocity
  rw [gridWaveInput_project hb₀ hl hw₀ hp]
  exact h

theorem eventual_grid_gap {P : ℝ} {A : ℝ≥0}
    (hd : 0 < d) (Q : ℝ) (hE : LipschitzWith A E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hF : 0 ≤ F) (hP : 0 ≤ P) (j : ℕ) (hj : (j : ℝ) ≤ 18) (hC : 0 ≤ C) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ {κ : Type} {I : Finset κ} {level : κ → Fin n}
      {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
      {c t r₀ : ℝ} {W H Z H₀ : Velocity} {V : Slice} {G : ℝ → Residual}
      {w : Fin (k+1) → ℝ} {k₀ : Hill.Kernel},
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let b := pace.B N n
      let D := 1/l
      let J := timeCells (T/spacing b a)
      let q := η b γ₁
      let v := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (Y i)
      let u := rescaledVelocity b l (projectVelocity W) t
      let y := projectVelocity Z t
      ∀ {z : ↥J → OptionSpace (Fin (k+1))} {X : GridIndex J → ℝ → Vec},
      let M := gridWaveInput l Q w b q (energyAt E b a) (gapAt E (projectVelocity W) b a) z k₀ X
      LocatedInput n E c a W H →
      PhysicalBounds E b a r₀ (projectVelocity W) (projectVelocity H) G →
      SupportedOptions (energyAt E b a) z →
      LayerTrace n E c b a D 17 (2*q) Z H₀ →
      PriorSmallAt pace d Q N n I level r A K ξ → u = V + v →
      (∀ i, η b γ₂ ≤ w i) → k₀.rOut ≤ 1/b^4 →
      GridSeparated l b z X t →
      (∀ p ∈ copies (openOrbits b z t), ∀ i ∈ I,
        l * separation b ≤ flatDist (gridCopyPos l X t p) (Y i)) →
      (∀ x, ‖V x‖ ≤ F * b^((19/20:ℝ))) → (∀ x, ‖y x‖ ≤ 1) →
      physicalL1 D (physicalLaplace D y) ≤ P*m N n^j*√b →
      2*|energyPair l u y| + physicalEnergy l⁻¹ y ≤ C * b^(-θ) →
      let u' := u + y + projectVelocity M t
      √b * physicalL1 D (physicalLaplace D u') ≤ pace.B N (n+1) ∧
      gap (E (timeUnit b l * t)) (a*q) (∫ x, ‖(U b l • u') x‖^2 ∂dx) := by
  filter_upwards [eventual_grid_geometry (pace := pace) d Q, eventual_gap_budget (pace := pace) Q hd.le hF hC hθ,
    pace.eventual_laplace_factor Q hP j hj, pace.eventually_η_small γ₁_pos,
    pace.eventually_scaled_lip hE hd γ₁_pos.le (by linarith [γ₁_lt_one_fifteenth])] with N hgeo hbudget hLap hη he
  intro n k κ I level A r K ξ Y c t r₀ W H Z H₀ V G w k₀ l a b D J q v u y z X M
    h g hz hZ ho hsplit hw hk hsep hxy hV hy h₁ h₂
  let ctx : Pace.StepContext pace d γ₁ γ₂ N n := ⟨hd⟩
  have hl' : l ≤ d/b := div_le_div_of_nonneg_right (pace.δ_le_start hd γ₁_pos.le N n) ctx.b_pos.le
  have hw' (i) := ctx.q₂_pos.trans_le (hw i)
  have hk' := kernel_radius_le_one ctx.b_ge_one hk
  obtain ⟨hs,hgap⟩ := hgeo n
  have hr := grid_radius_uniform (pace := pace) (z := z) hd hw hs
  have hsy : SmoothSlice y := smooth_leray (hZ.trace.smooth t)
  constructor
  · have hp (i) (hi : i ∈ selectedOrbits z) : l * gridRadius Q w b z i * k₀.rOut < 1/2 :=
      (mul_le_of_le_one_right (mul_pos ctx.l_pos (gridRadius_pos ctx.b_pos hw' Q hi)).le hk').trans_lt
        ((hr i hi).trans_lt (by norm_num))
    have hproj : projectVelocity M t =
        gridWave l Q w b q (energyAt E b a) (gapAt E (projectVelocity W) b a) z k₀ X t :=
      gridWaveInput_project ctx.b_pos ctx.l_pos hw' hp
    rw [hproj]
    exact (h.grid_laplace (t := t) (e := energyAt E b a) (Z := X) g ctx.b_pos ctx.l_pos hw' hk' hr
      ctx.q₁_pos (fun s => (gapAt_mem ctx.a_pos g.energy_gap s).2.1) hsy h₁).trans (hLap n)
  · have he' (s t : ℝ) :=
      (he n s t).trans (mul_le_mul_of_nonneg_right (small_sqrt (hη n)) (abs_nonneg _))
    have hsu : SmoothSlice u := (h.trace.leray.rescale ctx.b_pos ctx.l_pos).smooth t
    have heu : Equivariant u := equivariant_scale
      (equivariant_leray (h.trace.smooth _) (h.equiv _)) _
    have hdu : divergenceX u = 0 := by
      unfold u
      rw [rescale_project h.trace.smooth]
      exact divergenceX_leray ((h.trace.rescale ctx.b_pos ctx.l_pos).smooth t)
    have hey : Equivariant y := equivariant_leray (hZ.trace.smooth _) (hZ.localAt t).2.1
    have hdy : divergenceX y = 0 := divergenceX_leray (hZ.trace.smooth _)
    have hy₀ : energyTime E b a t ≤ 2*q → y = 0 := fun ht => by
      unfold y projectVelocity
      rw [(hZ.localAt t).1 ht,leray_null]
    refine hz.gap_at ctx.b_ge_one ctx.l_pos ctx.b_mul_l hl' hk hw hs hgap hT (hη n) he' g.energy_gap rfl
      hsu heu hdu hsy hey hdy hy₀ h₂ hsep hF (priorCoreCost_pos Q).le zero_le_one ?_ (hbudget n)
    rw [hsplit]
    exact ho.open_core hd hxy hV hy

end CriticalNS.Scheme
