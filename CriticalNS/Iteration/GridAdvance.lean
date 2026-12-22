module

public import CriticalNS.Iteration.GlobalTraces
public import CriticalNS.Iteration.GridViscosity
public import CriticalNS.Iteration.MovingLayers
public import CriticalNS.Iteration.PriorAnchors
public import CriticalNS.Iteration.ProjectedPairs
public import CriticalNS.Iteration.ResidualScales
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Regimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Damped Increment Grids, Step Equations, Pointwise Energy Gaps, and Grid Advancement

Monograph chapter `CriticalNS.Iteration.GridAdvance` consolidating 12 topological layer sections.
-/

public section
noncomputable section

open CriticalNS.Fourier MeasureTheory Filter Set
open scoped Real Topology NNReal FourierTransform

namespace CriticalNS.Scheme

open Damped Chart Pulse Scale Radial Rotations Hill Directions ChoiceSpace

/-!
## Increment Formed by Realized Pulses and Local Corrections

Interpolation exponents for gradients are preserved termwise and merged at the end via p ≤ 3/2. Both L² and pointwise bounds
for the restored velocity use only Q, free of constants or polynomials from the prior velocity.
-/

section

open scoped ENNReal

variable {b l Q A M p : ℝ} {w : SavedWave} {z : Slice}

namespace SavedWave

@[expose] def slopeMax (Q : ℝ) := max (48*gridGradientCost Q) (slopeCost Q)

theorem Valid.increment_top (h : w.Valid Q b l) (hb : 1 ≤ b) (hl : 0 < l)
    (hz : ∀ x, ‖z x‖ ≤ 1) (t : ℝ) (x : Torus) :
    ‖(U b l • (z+w.wave Q b l t)) x‖ ≤ (1+peakCost Q) * (b^2/l) := by
  apply restored_velocity_top (zero_lt_one.trans_le hb) hl
  rw [Pi.add_apply, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hz x).trans (by scale_rpow_le hb))
    (h.top (zero_lt_one.trans_le hb) hl t x).1)

end SavedWave

open SavedWave

@[expose] def incrementCost (Q A : ℝ) :=
  max (max (1+48*√(energyCost Q)) (1+peakCost Q)) (max 1 A + slopeMax Q)

private theorem incrementCost_pos (Q A : ℝ) : 0 < incrementCost Q A :=
  (add_pos zero_lt_one (peakCost_pos Q)).trans_le ((le_max_right _ _).trans (le_max_left _ _))

theorem SavedWave.Valid.increment (h : w.Valid Q b l) (hb : 1 ≤ b) (hl : 0 < l)
    (hM : 1 ≤ M) {Z W : Velocity} (htrace : GlobalTrace (Z+w.wave Q b l) W)
    (h₀ : ∀ t, SmoothSlice (Z t))
    (he : ∀ t, physicalEnergy l⁻¹ (Z t) ≤ 1)
    (h₁ : ∀ t, (∫ x, ‖spatialGradient l⁻¹ (Z t) x‖ ∂boxVolume l) ≤ A * M^14 * √b)
    (h₂ : ∀ t x, ‖Z t x‖ + ‖spatialGradient l⁻¹ (Z t) x‖ ≤ 1) :
    IncrementBounds (incrementCost Q A) b l M (restoreVelocity b l (Z+w.wave Q b l)) := by
  have hb₀ := zero_lt_one.trans_le hb
  have hM₀ := zero_lt_one.trans_le hM
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
    ((integral_nonneg fun _ => norm_nonneg _).trans (h₁ 0)) (Real.sqrt_pos.mpr hb₀)) (by positivity)
  refine ⟨⟨_, trace_restored htrace hb₀ hl⟩, ?_, ?_, ?_⟩
  · intro t
    let s := (timeUnit b l)⁻¹ * t
    have hw := h.smooth hb₀ hl s
    have hu := lp_add_real ((h₀ s).smul (U b l)).continuous (hw.smul (U b l)).continuous
      (by norm_num : (1 : ℝ) ≤ 2) dx
    rw [ENNReal.ofReal_ofNat, restored_two hb₀ hl (h₀ s), restored_two hb₀ hl hw] at hu
    change (eLpNorm (U b l • (Z s + w.wave Q b l s)) 2 dx).toReal ≤ _
    calc (eLpNorm (U b l • (Z s + w.wave Q b l s)) 2 dx).toReal
        ≤ √(physicalEnergy l⁻¹ (Z s)) * √(b * l) + √(physicalEnergy l⁻¹ (w.wave Q b l s)) * √(b * l) := by
          simpa only [smul_add] using hu
      _ ≤ (1 + 48 * √(energyCost Q)) * √(b * l) := by
          rw [add_mul]
          have hse : √(physicalEnergy l⁻¹ (Z s)) ≤ 1 := (Real.sqrt_le_sqrt (he s)).trans_eq Real.sqrt_one
          have hwe := h.energy_bound hb₀ hl s
          gcongr
      _ ≤ incrementCost Q A * √(b * l) := by
          have : 1 + 48 * √(energyCost Q) ≤ incrementCost Q A := (le_max_left _ _).trans (le_max_left _ _)
          gcongr
  · intro t x
    let s := (timeUnit b l)⁻¹ * t
    have htop := h.increment_top hb hl (z := Z s)
      (fun y => (le_add_of_nonneg_right (norm_nonneg _)).trans (h₂ s y)) s x
    have hle : 1 + peakCost Q ≤ incrementCost Q A := (le_max_right _ _).trans (le_max_left _ _)
    exact htop.trans (by gcongr)
  · intro p hp hp' t
    let s := (timeUnit b l)⁻¹ * t
    have hp₀ := zero_lt_one.trans_le hp
    have hw := h.smooth hb₀ hl s
    have hcorr : (eLpNorm (spatialGradient l⁻¹ (Z s)) (ENNReal.ofReal p) (boxVolume l)).toReal ≤
        (A * M ^ 14) ^ (1 / p) * b ^ (1 / (2 * p)) := by
      have hh := normalized_interpolation (continuous_spatialGradient _ (h₀ s)) hb₀ hp
        (by positivity : 0 ≤ A * M ^ 14) zero_le_one (by simpa only [Real.sqrt_eq_rpow] using h₁ s)
        (show ∀ x, ‖spatialGradient l⁻¹ (Z s) x‖ ≤ 1 * b ^ (0 : ℝ) from
          fun x => by simpa using (le_add_of_nonneg_left (norm_nonneg _)).trans (h₂ s x))
      refine hh.trans_eq ?_
      rw [Real.one_rpow, mul_one, zero_mul, add_zero, div_mul_eq_div_div, ← div_eq_mul_one_div]
    have hwave : (eLpNorm (spatialGradient l⁻¹ (w.wave Q b l s)) (ENNReal.ofReal p) (boxVolume l)).toReal ≤
        ((48 * gridGradientCost Q) ^ (1 / p) * (slopeCost Q) ^ (1 - 1 / p)) * b ^ (5 / 2 - 3 / p) := by
      have hh := normalized_interpolation (continuous_spatialGradient _ hw) hb₀ hp
        (mul_nonneg (by norm_num) (gridGradientCost_pos Q).le) (slopeCost_pos Q).le
        (h.derivatives hb₀ hl s).1 fun x => (h.top hb₀ hl s x).2
      exact hh.trans_eq (by rw [show -(1 / 2 : ℝ) * (1 / p) + 5 / 2 * (1 - 1 / p) = 5 / 2 - 3 / p by ring])
    have hsplit : (eLpNorm (spatialGradient 1 (U b l • (Z s + w.wave Q b l s))) (ENNReal.ofReal p) dx).toReal ≤
        ((A * M ^ 14) ^ (1 / p) * b ^ (1 / 2 + 1 / (2 * p)) +
          ((48 * gridGradientCost Q) ^ (1 / p) * (slopeCost Q) ^ (1 - 1 / p)) * b ^ (3 - 3 / p)) *
          l ^ (3 / p - 2) :=
      (restored_gradient_split hb₀ hl hp (h₀ s) hw hcorr hwave).trans_eq
        (by rw [show (1 : ℝ) / 2 + (5 / 2 - 3 / p) = 3 - 3 / p by ring])
    have hm : 1 ≤ M ^ 14 := one_le_pow₀ hM
    have h1p : 1 / p ≤ 1 := (div_le_one hp₀).mpr hp
    have h1p' : 0 ≤ 1 - 1 / p := sub_nonneg.mpr h1p
    have hsm : 0 < slopeMax Q := (slopeCost_pos Q).trans_le (le_max_right _ _)
    have hAM : (A * M ^ 14) ^ (1 / p) ≤ max 1 A * M ^ 14 := by
      have hge1 : 1 ≤ max 1 A * M ^ 14 := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hm
      calc (A * M ^ 14) ^ (1 / p)
          ≤ (max 1 A * M ^ 14) ^ (1 / p) := by gcongr; exact le_max_right 1 A
        _ ≤ (max 1 A * M ^ 14) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 h1p
        _ = max 1 A * M ^ 14 := Real.rpow_one _
    have hsl : (48 * gridGradientCost Q) ^ (1 / p) * (slopeCost Q) ^ (1 - 1 / p) ≤ slopeMax Q * M ^ 14 := by
      have hgc := gridGradientCost_pos Q; have hsc := slopeCost_pos Q
      calc (48 * gridGradientCost Q) ^ (1 / p) * (slopeCost Q) ^ (1 - 1 / p)
          ≤ (slopeMax Q) ^ (1 / p) * (slopeMax Q) ^ (1 - 1 / p) := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _
        _ = slopeMax Q := by rw [← Real.rpow_add hsm, add_sub_cancel, Real.rpow_one]
        _ ≤ slopeMax Q * M ^ 14 := le_mul_of_one_le_right hsm.le hm
    have hb1 : b ^ (1 / 2 + 1 / (2 * p)) ≤ b := by
      have : 1 / 2 + 1 / (2 * p) ≤ 1 := by field_simp; linarith
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb this
    have hb2 : b ^ (3 - 3 / p) ≤ b := by
      have : 3 - 3 / p ≤ 1 := by field_simp; linarith
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb this
    have hsum : (A * M ^ 14) ^ (1 / p) * b ^ (1 / 2 + 1 / (2 * p)) +
        ((48 * gridGradientCost Q) ^ (1 / p) * (slopeCost Q) ^ (1 - 1 / p)) * b ^ (3 - 3 / p) ≤
        incrementCost Q A * M ^ 14 * b := by
      have := gridGradientCost_pos Q; have := slopeCost_pos Q
      calc _ ≤ (max 1 A * M ^ 14) * b + (slopeMax Q * M ^ 14) * b := by gcongr
        _ = (max 1 A + slopeMax Q) * M ^ 14 * b := by ring
        _ ≤ incrementCost Q A * M ^ 14 * b := by
            have : max 1 A + slopeMax Q ≤ incrementCost Q A := le_max_right _ _
            gcongr
    rw [← mul_assoc]
    exact hsplit.trans (by gcongr)

end

/-!
## Increment for Double Time Corrections and Realized Grid Waves

Inputs consist of the constructed correction, two time primitives, and the single saved pulse.
Increment constants are independent of iteration step, band depth, time window, sampling outcome, and interpolation exponent.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open scoped ENNReal

variable {E : ℝ → ℝ} {Q T U c p κ : ℝ}

@[expose] def gridGradientPrice (d U : ℝ) (hκ : κ < 1/4) :=
  gradientMain (depthCost d γ₁ γ₂) (oneScale (timeInputCost U 2) hκ) + 1

@[expose] def gridIncrementCost (Q d U : ℝ) (hκ : κ < 1/4) := incrementCost Q (gridGradientPrice d U hκ)

theorem gridIncrementCost_pos (Q d U : ℝ) (hκ : κ < 1/4) : 0 < gridIncrementCost Q d U hκ :=
  incrementCost_pos _ _

theorem eventual_grid_increment (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T/spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let y := M.localInput (totalVelocity D V)
        ∀ {Q : ℝ} {w : SavedWave} {W W' y' : Velocity},
          w.Valid Q b l → projectVelocity W = w.wave Q b l →
          GlobalTrace W W' → GlobalTrace y y' →
          IncrementBounds (gridIncrementCost Q d U hκ) b l (m N n)
            (restoreVelocity b l (projectVelocity y + projectVelocity W)) := by
  have hC := mul_nonneg (projectedEnergyScale_nonneg T (1 + supEnergy E) hU p hκ) (sq_nonneg (sqrtBandFactor 0))
  filter_upwards [eventual_projected_top (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventual_projected_derivatives (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ zero_lt_one,
    eventual_projected_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventually_polynomial_decay (pace := pace) squareMassDecay_pos hC zero_lt_one 108,
    eventually_ge_atTop (2 : ℕ)] with N htop hder henergy hsmallE hN
  intro n k α β d b a l D hD ℓ P₀ Q₀ R M hℓ hℓ' hwin ρ J v F G V X Y Z y Q w W W' y' hw hproj hW hy
  have ht := htop n k α β hℓ hℓ' hwin Z
  have hg := hder n k α β hℓ hℓ' hwin Z
  have he := henergy n k α β hℓ hℓ' hwin Z
  have htrace : GlobalTrace (projectVelocity y + w.wave Q b l) (projectVelocity y' + projectVelocity W') := by
    rw [← hproj]; exact hy.leray.add hW.leray
  rw [hproj]
  refine hw.increment (pace.B_ge_one N n) (pace.L_pos (start_pos hE) γ₁ N n) (adv_m_ge_one hN n)
    htrace hy.leray.smooth
    (fun t => by rw [← one_div]; exact (he t).1.trans (by simpa using (hsmallE n).le))
    (fun t => by
      have h₁ : (∫ x, ‖spatialGradient D (projectVelocity y t) x‖ ∂boxVolume D⁻¹) ≤
          gridGradientPrice d U hκ * m N n ^ 14 * √b := (hg t).1
      rw [show D = l⁻¹ from one_div _, inv_inv] at h₁
      exact h₁)
    (fun t x => by rw [← one_div]; exact (ht t x x).2.2)

/-!
## Grid Step Equation

Single-time momentum update. The pre-grid equation is required only at the given instant, with null exceptions handled by the time layer.
-/

variable {d Q F H C b l a t T : ℝ}

private theorem eventual_grid_geometry (d Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      100*(d * gridRadiusUpper Q) ≤ pace.B N n^(2-γ₂/3) ∧
      4*gridRadiusUpper Q ≤ pace.B N n^(1-separationExp-γ₂/3) :=
  pace.eventually_B <|
    ((tendsto_rpow_atTop (by linarith [γ₂_lt_quarter] : 0 < 2 - γ₂ / 3)).eventually
      (eventually_ge_atTop _)).and
      ((tendsto_rpow_atTop (by simpa only [coreGapExp] using coreGapExp_pos)).eventually
        (eventually_ge_atTop _))

private theorem grid_radius_uniform {N n : ℕ} {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {w : ι → ℝ} (hd : 0 < d) (hw : ∀ k, η (pace.B N n) γ₂ ≤ w k)
    (hs : 100*(d * gridRadiusUpper Q) ≤ pace.B N n^(2-γ₂/3)) (i : GridIndex J)
    (hi : i ∈ selectedOrbits z) :
    pace.L d γ₁ N n * gridRadius Q w (pace.B N n) z i ≤ 1/100 :=
  gridRadius_small (pace.B_ge_one N n) (pace.L_pos hd γ₁ N n)
    (div_le_div_of_nonneg_right (pace.δ_le_start hd γ₁_pos.le N n) (pace.B_pos N n).le)
    γ₂_nonneg hw hs hi

private theorem SupportedOptions.nominal_le {k : ℕ}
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
  exact (pow_le_pow_left₀ (Energy.target_nonneg _ _ _)
    (Energy.target_le (η_pos hb _) (gapAt_mem ha hg _).2.1 _) 2).trans_eq (Real.sq_sqrt (by norm_num))

end

/-!
## Grid Step Gap

Pointwise-in-time inductive bounds for kinetic energy and Laplacian L¹ mass,
evaluated at grid coordinate `t / τ` for arbitrary real times `t`.
-/

section

open scoped ENNReal

variable {d Q F H R C b l a c t T r₀ θ : ℝ} {n k : ℕ}
    {E : ℝ → ℝ} {W Y Z H₀ v : Velocity} {u y : Slice} {G : ℝ → Residual}
    {K : Hill.Kernel} {w : Fin (k+1) → ℝ}

private theorem gridEnergyConstant_nonneg (Q : ℝ) (hd : 0 ≤ d)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R) : 0 ≤ gridEnergyConstant Q d F H R := by
  have : 0 ≤ periodicEnergyCost greenCost := by unfold periodicEnergyCost; positivity
  have := smoothingEnergyCost_nonneg
  unfold gridEnergyConstant familyConstant; positivity

variable [CriticalNS.Scale.Exponents]

private theorem SupportedOptions.gap_at
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    {X : GridIndex (timeCells (T/spacing b a)) → ℝ → Vec}
    (hz : SupportedOptions (energyAt E b a) z)
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b*l = a) (hl' : l ≤ d/b) (hK : K.rOut ≤ 1/b^4)
    (hw : ∀ i, η b γ₂ ≤ w i)
    (hs : 100*(d*gridRadiusUpper Q) ≤ b^(2-γ₂/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(1-separationExp-γ₂/3))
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
      l*separation b/2 → ‖(u+y) x‖ ≤ F * b^driftVelExp + H * b^smallCoreExp + R)
    (hbudget : C + 2*(gridEnergyConstant Q d F H R * b^(-driftEnergyDecay)) ≤ η b γ₁ / 10) :
    let M := gridWaveInput l Q w b (η b γ₁) (energyAt E b a) (gapAt E v b a) z K X
    gap (E (timeUnit b l*t)) (a*η b γ₁)
      (∫ x, ‖(Scale.U b l • (u+y+projectVelocity M t)) x‖^2 ∂dx) := by
  subst a; intro M
  have hb₀ := zero_lt_one.trans_le hb
  have hw₀ (i) := (η_pos hb₀ γ₂).trans_le (hw i)
  have hp (i) (hi : i ∈ selectedOrbits z) : l * gridRadius Q w b z i * K.rOut < 1 / 2 :=
    (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb₀ hw₀ Q hi)).le (kernel_radius_le_one hb hK)).trans_lt
      ((gridRadius_small hb hl hl' γ₂_nonneg hw hs hi).trans_lt (by norm_num))
  rw [energyTime_eq E hb₀ (mul_pos hb₀ hl)] at hy₀
  have ht := mul_div_cancel₀ t (τ_pos hb₀).ne'
  have ht' : spacing b (b * l) * (t / τ b) = timeUnit b l * t := by
    rw [← time_spacing hb₀ hl, mul_comm _ (timeUnit b l), mul_assoc, ht]
  have h := hz.gap_step hb hl hl' hK hw hs hgap hT hη he hg (by rw [ht, hu]) hsu heu hdu hsy hey hdy
    hy₀ hC (X := X) (by rwa [ht]) hF hH hR (by rwa [ht]) hbudget
  dsimp only at h; rw [ht', ht] at h
  unfold M projectVelocity; rwa [gridWaveInput_project hb₀ hl hw₀ hp]

end

/-!
## Grid Advance

Inductive grid advancement step. Each time slice may witness separation against its own
finite set of prior Hill vortex cores without splicing index sets across window transitions.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)
variable {F : ℝ}

theorem eventual_grid_drift (hF : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      4*τ (pace.B N n)/3*(F * pace.B N n^driftVelExp) ≤ separation (pace.B N n) := by
  filter_upwards [drift_small (pace := pace) (by positivity : 0 ≤ 4 * F / 3) 0] with N h n
  refine (le_of_eq ?_).trans (h n).le
  rw [Real.rpow_zero]; ring

end

/-!
## Grid Correction Trace

Realized primitive and derivative of the band-limited time correction. The derivative on the interval is extended by zero for the full-time update.
-/

section

open scoped ENNReal

variable {N n k : ℕ} {E : ℝ → ℝ} {c T κ D α β ρ₀ P Q J U : ℝ}
    {hD : 0 < D} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D (wavelength D k) → Velocity}

variable [CriticalNS.Scale.Exponents] (pace : Pace)

private theorem correction_trace (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hwin : let b := pace.B N n
      let a := pace.δ (1+supEnergy E) γ₁ N n
      let u := gridEnd b (T/spacing b a)
      Icc (-u) u ⊆ Icc α β) (hab : α ≤ β)
    (h : TimeCorrection hD k (pace.B N n) ρ₀ P Q J α β v F G V X Y)
    (hX : ∀ i, BoundedPartialsOn (X i) α β)
    (he : ∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl D (V i t))) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
    let z := totalVelocity D V
    let z' := totalVelocity D X
    LayerTrace n E c b a (1/pace.L d γ₁ N n) 17 (2*η b γ₁)
      (M.localInput z) (extendZero α β (M.slope z z')) := by
  intro d b a M z z'
  obtain ⟨h₀, h₁⟩ := extendedRadius_step (pace := pace) hE hc hsmall γ₁_pos.le N n
  rw [step_domain (pace := pace)]
  exact localInput_trace (D := b / a) (n := n) M (pace.B_pos N n) (pace.δ_pos (start_pos hE) γ₁ N n)
    (η_pos (pace.B_pos N n) γ₁) (fun t => h₀.trans_le (h₁ t).1)
    (fun t => (h₁ t).2.1.trans (h₁ t).2.2.le) hbound hwin hab (h.trace_total hX)
    fun t ht => equivariant_sum (he t ht)

end

/-!
## Grid Wave Layer

Orbits generated by the center equation simultaneously provide full-time derivatives and support for the current step, together with the prior-wave data needed at subsequent steps.
-/

section

variable [CriticalNS.Scale.Exponents]

private theorem grid_drift_speed {b F : ℝ} (hb : 1 ≤ b) (h : 4 * τ b/3 * F ≤ separation b) :
    F ≤ b^(3/2:ℝ) := by
  have hb₀ := zero_lt_one.trans_le hb
  have hs : separation b ≤ 1 := by unfold separation; scale_rpow_le hb
  have hh : τ b * F ≤ 1 := by linarith
  rwa [τ_rpow hb₀, Real.rpow_neg hb₀.le, ← div_eq_inv_mul, div_le_iff₀ (by positivity), one_mul] at hh

end

/-!
## Prior Separation

Restrict orbit avoidance to those prior pulses that genuinely participate in far-field estimates at each instant.
-/

section

variable [CriticalNS.Scale.Exponents]

namespace Prior

private theorem Motion.clear_active {pace : Pace} {n N : ℕ} {Q d g t ℓ M : ℝ} {J : Finset ℤ}
    {ι : Type} {z : ↥J → OptionSpace ι} {e G : ℝ → ℝ} {u : ι → ℝ} {V : Velocity}
    {w : Fin n → SavedWave} {X : GridIndex J → ℝ → Vec}
    (h : Motion pace w d g N Q u M e G z V ℓ X)
    (hd : 0 < d) {p : GridCopy J} (hp : p ∈ copies (openOrbits (pace.B N n) z t))
    {j : Copy w} (hj : j ∈ active pace w Q d g N t) :
    pace.L d g N n * separation (pace.B N n) ≤
      flatDist (gridCopyPos (pace.L d g N n) X t p) (currentCenter pace w d g N t j) := by
  obtain ⟨_, _, _, hc⟩ := h
  obtain ⟨hi, ht⟩ := mem_openOrbits.mp (copies_mem.mp hp)
  obtain ⟨hrep, hwin⟩ := active_mem (pace := pace) hj
  have ha : repOf j ∈ all w := mem_all.mpr hrep
  have ho : t ∈ tickWindow (space pace d g N n j.1) j.2.1.1.val :=
    (priorWindow_iff (j := j.2.1) (pace.B_pos N j.1) (pace.B_pos N n)
      (pace.L_pos hd g N j.1) (pace.L_pos hd g N n)).mpr hwin
  obtain ⟨hmem, hI⟩ := mem_meetings (pace := pace) (N := N) (d := d) (g := g) ha ht ho
  exact hc.2.2 p.1 hi (repOf j) hmem t hI p.2 j.2.2

end Prior

end

/-!
## Prior Correction

Rescale prior-generation corrections back to current units: velocity scales by α, and first spatial derivatives scale by α/Λ.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open scoped ContDiff ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {Z : Velocity} {D : ℝ} {j : ℕ}

structure GoodCorrection (D : ℝ) (Z : Velocity) : Prop where
  smooth : ∀ t, SmoothSlice (Z t)
  continuous : ∀ x, Continuous (fun t => Z t x)
  equivariant : ∀ t, Equivariant (Z t)
  div : ∀ t, divergenceX (Z t) = 0
  top : ∀ t x, ‖Z t x‖ ≤ 1
  grad : ∀ t x, ‖spatialGradient D (Z t) x‖ ≤ 1

@[expose] def pullOld (d g : ℝ) (N n j : ℕ) :=
  pullVelocity (ratio pace d g N n j) (factor pace d g N n j)

theorem rescale_restore (d g : ℝ) (N n j : ℕ) (Z : Velocity) :
    rescaledVelocity (pace.B N n) (pace.L d g N n)
      (restoreVelocity (pace.B N j) (pace.L d g N j) Z) = pullOld pace d g N n j Z := by
  funext t
  simp only [rescaledVelocity, restoreVelocity, pullOld, pullVelocity, ratio, clockRatio,
    factor, div_eq_mul_inv, smul_smul]
  rw [mul_comm _ (U (pace.B N j) _), ← mul_assoc, mul_comm _ (timeUnit (pace.B N n) _)]

private theorem GoodCorrection.pull_ratio {pace : Pace} (h : GoodCorrection (1/pace.L d g N j) Z)
    (hd : 0 < d) (hg : 0 ≤ g) (hj : j ≤ n) (t : ℝ) (x : Torus) :
    ‖pullOld pace d g N n j Z t x‖ ≤ pace.B N j / pace.B N n ∧
    ‖spatialGradient (1/pace.L d g N n) (pullOld pace d g N n j Z t) x‖ ≤ pace.B N j / pace.B N n := by
  have hjL := pace.L_pos hd g N j; have hnL := pace.L_pos hd g N n
  have ha : 0 < factor pace d g N n j := div_pos (U_pos (pace.B_pos N j) hjL) (U_pos (pace.B_pos N n) hnL)
  have hgrad : spatialGradient (1 / pace.L d g N n) (pullOld pace d g N n j Z t) x =
      (factor pace d g N n j / (pace.L d g N j / pace.L d g N n)) •
        spatialGradient (1 / pace.L d g N j) (Z (ratio pace d g N n j * t)) x := by
    rw [pullOld, pullVelocity, spatialGradient_smul (h.smooth _)]
    simp only [spatialGradient, one_div, inv_inv, smul_smul]; congr 1; field_simp
  have h₀' := pace.earlier_jet (N := N) hd hg hj 0
  have h₁' := pace.earlier_jet (N := N) hd hg hj 1
  refine ⟨?_, ?_⟩
  · rw [pullOld, pullVelocity, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_of_le_one_right ha.le (h.top _ x)).trans
      (by simpa only [factor, pow_zero, div_one] using h₀'.2.1.trans h₀'.2.2)
  · rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha (div_pos hjL hnL))]
    exact (mul_le_of_le_one_right (by positivity) (h.grad _ x)).trans
      (by simpa only [factor, pow_one] using h₁'.2.1.trans h₁'.2.2)

end Prior

end

/-!
## Grid Corrected Advance

Single-step update combining the time correction and new wave. Fix the selection and two error sources first, then supply the centers and time correction.
-/

section

open scoped ENNReal

variable {p κ ρ₀ c C T F H : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}
variable [CriticalNS.Scale.Exponents] (pace : Pace)

/-- Eight-part single-step output bundle produced by combining the localized time correction
`(y, y')` and the new octahedral vortex wave `(M₀, M₁)` at generation `(N, n)`. -/
abbrev GridCorrectedOutput (E : ℝ → ℝ) (c : ℝ) (N n : ℕ)
    (W Y y y' M₀ M₁ : Velocity) (wave : SavedWave) : Prop :=
  let d := 1 + supEnergy E; let b := pace.B N n; let a := pace.δ d γ₁ N n
  let l := pace.L d γ₁ N n; let D := 1 / l; let q := η b γ₁
  let I' := rescaledVelocity b l W + y + M₀; let J' := rescaledSlope b l Y + y' + M₁
  let W' := restoreVelocity b l I'; let Y' := restoreSlope b l J'
  let G' := restoreResidual b l (traceResidual D (√b)⁻¹ I' J')
  LocatedInput (n + 1) E c (pace.δ d γ₁ N (n + 1)) W' Y' ∧
    PhysicalBounds E (pace.B N (n + 1)) (pace.δ d γ₁ N (n + 1)) (pace.ρ N (n + 1))
      (projectVelocity W') (projectVelocity Y') G' ∧
    projectVelocity W' =
      projectVelocity W + restoreVelocity b l (projectVelocity y + projectVelocity M₀) ∧
    wave.Valid 2 b l ∧ projectVelocity M₀ = wave.wave 2 b l ∧
    LayerTrace n E c b a D 10 (6 * q) M₀ M₁ ∧
    LayerTrace n E c b a D 17 (2 * q) y y' ∧
    Prior.GoodCorrection D (projectVelocity y)

/-- Per-base-index `N` inductive grid-advancement statement combining the localized time
correction and octahedral vortex grid wave across all generations `n`. -/
abbrev GridCorrectedAt (E : ℝ → ℝ) (c T C F H p κ ρ₀ : ℝ)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hκ : κ < 1 / 4) (N : ℕ) : Prop :=
  ∀ n k j : ℕ, ∀ d₀ α β : ℝ,
    let d := 1 + supEnergy E; let b := pace.B N n; let a := pace.δ d γ₁ N n
    let l := pace.L d γ₁ N n; let D := 1 / l
    let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
    let ℓ := wavelength D k; let I := timeCells (T / spacing b a)
    let U := amplitudePrice C; let q := η b γ₁; let P := pace.cellPrice d N n
    let P₀ := gridTopInput pace T d U p hκ N n k; let Q₀ := gridMassInput pace d U hκ N n
    let R₀ := pace.ρ N n + P + rawBudget U
    let J := errorConstant R₀ 0 0
      (longConstant b (gridSelection pace T d γ₁ N n ℓ) (2 * orbitBudget U) p hκ none ρ₀)
    let M := moving_cut_step (pace := pace) hE hc hsmall N n α β; let w := gridBand d₀ j
    η b γ₂ ≤ ℓ → ℓ < 2 * η b γ₂ → 0 < d₀ → η b γ₂ ≤ wavelength d₀ j → α ≤ β →
    Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β →
    ∀ {W Y V : Velocity} {A F' : ℝ → Residual} {z : ↥I → OptionSpace (Fin (j + 1))}
      {X : GridIndex I → ℝ → Vec} {K₀ : Hill.Kernel} {old : Fin n → SavedWave},
      let v := rescaledVelocity b l (projectVelocity W); let F₀ := rescaledResidual b l A
      let e := energyAt E b a; let g := gapAt E (projectVelocity W) b a
      let μ := impulseSum (fun i : ↥I => rawCell D b 2 q w e g i) z
      let M₀ := gridWaveInput l 2 w b q e g z K₀ X; let M₁ := gridWaveRate l 2 w b q e g z K₀ X V
      let wave : SavedWave := ⟨I, j, w, z, q, e, g, K₀, X⟩
      LocatedInput n E c a W Y →
      PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) A →
      (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
      SupportedOptions e z →
      (∀ i, D * flatDist (anchor (z i).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i)) 7) →
      (∀ᵐ t, EquivariantResidual (F' t)) →
      (∀ᵐ t, forceNorm (F₀ t - F' t) ≤ ENNReal.ofReal P) →
      (∀ᵐ t, stressNorm D (F₀ t - F' t) ≤ ENNReal.ofReal (P * ℓ)) →
      K₀.rOut ≤ 1 / b ^ 4 → (∀ g y, K₀.normed volume (rotate g y) = K₀.normed volume y) →
      (∀ t, SmoothSlice (V t) ∧ divergenceX (V t) = 0) → (∀ t, Equivariant (V t)) →
      (∀ t x, ‖V t x‖ ≤ F * b ^ driftVelExp) →
      (∀ t x, ‖spatialGradient D (V t) x‖ ≤ H * b ^ driftGradExp) →
      Prior.Valid pace old 2 d γ₁ N →
      (∀ t, v t = V t + Prior.smallField pace old 2 d γ₁ N t) →
      Prior.Motion pace old d γ₁ N 2 w q e g z V ℓ X →
      ∀ {R S B₀ : Bands D ℓ → Velocity}
        (Z : TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F' μ R S B₀),
        (∀ i, BoundedPartialsOn (S i) α β) →
        (∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl D (R i t))) →
        (∀ t, EquivariantResidual (Z.residual t)) →
        let u := totalVelocity D R; let u' := totalVelocity D S
        let y := M.localInput u; let y' := extendZero α β (M.slope u u')
        GridCorrectedOutput pace E c N n W Y y y' M₀ M₁ wave

theorem eventual_grid_corrected (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, GridCorrectedAt pace E c T C F H p κ ρ₀ hE hc hsmall hκ N := by
  have hd := start_pos hE
  have hU := amplitudePrice_nonneg hC
  have hlapP : 0 ≤ laplaceMain (oneScale (timeInputCost (amplitudePrice C) 2) hκ) + 1 := by
    have := massJetBase_nonneg; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have := γ₁_pos.trans γ₁_lt_γ₂
    have : 0 ≤ oneScale (timeInputCost (amplitudePrice C) 2) hκ :=
      mul_nonneg (oneFactor_nonneg hκ) (timeInputCost_nonneg hU zero_le_two)
    unfold laplaceMain; positivity
  have haux := ((eventual_grid_geometry (pace := pace) (1 + supEnergy E) 2).and
    ((eventual_gridMixStress (pace := pace) hd 2 hF hH).and
      ((pace.eventual_grid_price_restore hd 2 hU).and
        ((eventual_grid_energy_budget (pace := pace) zero_le_one
          (gridEnergyConstant_nonneg 2 hd.le hF (priorCoreCost_pos 2).le zero_le_one)
          γ₁_lt_forceDecay γ₁_lt_driftEnergyDecay 0 0).and
          ((pace.eventual_laplace_factor 2 hlapP 9 (by norm_num)).and
            ((eventual_grid_drift (pace := pace) hF).and
              ((travelBudget_eventual (pace := pace) hE.nonneg K hc hd 2).and
                ((pace.eventually_η_small γ₁_pos).and
                  (pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_seventh]))))))))))
  filter_upwards [haux,
    eventual_corrected_step (pace := pace) hE hK hc hsmall hT hbound hC hp hκ₀ hκ hρ,
    eventual_projected_top (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventual_projected_derivatives (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ zero_lt_one,
    eventual_correction_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ hρ
      forceDecay_lt_stressDecay zero_lt_one]
    with N ⟨hgeo, hmix, hres, hbudget, hLap, hdrift, htrav, hη, he⟩ hcorrect htop hlap hcost
  intro n k j d₀ α β d b a l D hD ℓ I U q P P₀ Q₀ R₀ J M w hℓ hℓ' hd₀ hw hab hwin
    W Y V A F' z X K₀ old v F₀ e g μ M₀ M₁ wave h hphys hpeak hz hbase heF hf hs hk hrot
    hV heV h₀ h₁ hold hsplit hmotion R S B₀ Z hS heR heZ u u' y y'
  have hb1 := pace.B_ge_one N n; have hb₀ := pace.B_pos N n
  have hl₀ := pace.L_pos hd γ₁ N n; have ha₀ := pace.δ_pos hd γ₁ N n
  have hq₁ := η_pos hb₀ γ₁; have hq₂ := η_pos hb₀ γ₂
  obtain ⟨hgs, hgap⟩ := hgeo n
  have hw' := gridBand_lower hd₀ (γ := γ₂) (b := b) hw
  have hw₀ (i) := hq₂.trans_le (hw' i)
  have hk1 := kernel_radius_le_one hb1 hk
  have hr := grid_radius_uniform (pace := pace) (Q := 2) (z := z) hd hw' hgs
  have hg (s) : g s ≤ 10 := (gapAt_mem ha₀ hphys.energy_gap s).2.1
  have he₀ (s t : ℝ) := (he n s t).trans (mul_le_mul_of_nonneg_right (small_sqrt (hη n)) (abs_nonneg _))
  have hg₀ := h.gap_rate hphys hb₀ hl₀ (pace.B_mul_L d γ₁ N n) hC (hη n) (pace.ρ_pos N n).le
    (pace.ρ_le_one N n) hK.continuous (he n) hpeak
  have hgs' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pace.δ_le_start hd γ₁_pos.le N n) (gridRadiusUpper_pos 2).le) (by norm_num : (0 : ℝ) ≤ 100)).trans hgs
  -- 1. Wave layer validity, `LayerTrace`, projection identity, and displacement bound
  have hamp := gridAmplitude_uniform hb₀ ha₀ hw₀ (hη n) hphys.energy_gap (he n) hg₀ 2 z
  have hA (i : GridIndex I) : ContinuousOn (gridAmplitude 2 w b q e g z i) (gridWindow b i) :=
    (hamp i).continuous.continuousOn
  have hmove := fun t i hi => hmotion.displacement (t := t) hA h₀ (i := i) hi
  have ⟨y₀, hy₀', hx, _⟩ := hmotion
  have hvalid : wave.Valid 2 b l := SavedWave.valid_of_motion (w := wave) hb₀ hw₀ hq₁ hg hk1 hrot hr
    (fun i _ => (hamp i).continuous) (fun i hi => (hx i hi).2)
    fun t x => (h₀ t x).trans (grid_drift_speed hb1 (hdrift n))
  have hM : LayerTrace n E c b a D 10 (6 * q) M₀ M₁ := by
    refine ⟨gridWaveInput_trace hb₀ hl₀ hw₀ (fun i hi => hvalid.support hb₀ hl₀ hi)
      heV (fun i hi => (hx i hi).2) (fun i hi => ⟨_, hvalid.speed i hi⟩) (fun i _ => ⟨_, hamp i⟩), fun t => ?_⟩
    have hlow := fun hh => hz.low_amplitude hb₀ ha₀ hw₀ hbound (hη n) he₀ hphys.energy_gap (t := t) hh 2
    have hX (i) (hi : i ∈ selectedOrbits z) :
        X i (gridStart b i) = gridCenter D 2 w b q e g z i (gridStart b i) + y₀ i ∧
        CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude 2 w b q e g z i) (gridDir z i) (X i) := by
      simpa only [D, one_div, inv_inv] using hx i hi
    have hh := grid_input_local hE.nonneg hK hc hb1 ha₀ hD (htrav n).1 hw' hg hA hlow hbase
      ((htrav n).2 t) hk1 hrot hℓ'.le hy₀' (by positivity) (hdrift n) hX (fun _ _ s _ => h₀ s _)
    simpa only [M₀, D, one_div, inv_inv] using hh
  have hproj : projectVelocity M₀ = wave.wave 2 b l :=
    funext fun _ => gridWaveInput_project hb₀ hl₀ hw₀ fun _ hi => hvalid.support hb₀ hl₀ hi
  -- 2. Time-correction `LayerTrace` and `GoodCorrection`
  have hZ := correction_trace (pace := pace) hE hc hsmall hbound hwin hab Z hS heR
  have ht := htop n k α β hℓ hℓ'.le hwin Z
  have hΔ := hlap n k α β hℓ hℓ'.le hwin Z
  have henergy := hcost n k α β hℓ hℓ'.le hwin h hphys Z
  have hstep := hcorrect n k j d₀ α β hℓ hℓ' hd₀ hab h hphys hpeak hz hbase heF hf hs Z hS heR heZ
  have hy₀ (t x) : ‖projectVelocity y t x‖ ≤ 1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (ht t x x).2.2
  have hy₁ (t x) : ‖spatialGradient D (projectVelocity y t) x‖ ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (ht t x x).2.2
  have hgood : Prior.GoodCorrection D (projectVelocity y) := by
    have hc : ∀ {W₀ : Velocity}, Continuous (fun p : ℝ × Torus => leray (W₀ p.1) p.2) →
        ∀ x, Continuous (fun t => projectVelocity W₀ t x) :=
      fun hW x => hW.comp (continuous_id.prodMk (continuous_const (y := x)))
    exact ⟨hZ.trace.leray.smooth, hc hZ.trace.leray.continuous,
      fun t => equivariant_leray (hZ.trace.smooth t) (hZ.localAt t).2.1,
      fun t => divergenceX_leray (hZ.trace.smooth t), hy₀, hy₁⟩
  -- 3. Inductive advancement via `LocatedInput.next_bounds`
  have hclear (t) : ∀ p ∈ copies (openOrbits b z t), ∀ i ∈ Prior.narrow pace old 2 d γ₁ N t,
      l * separation b ≤ flatDist (gridCopyPos l X t p) (Prior.currentCenter pace old d γ₁ N t i) :=
    fun _ hp _ hi => hmotion.clear_active hd hp (Finset.mem_filter.mp hi).1
  have hbud : 1 * b ^ (-forceDecay) +
      2 * (gridEnergyConstant 2 d F (priorCoreCost 2) 1 * b ^ (-driftEnergyDecay)) ≤ η b γ₁ / 10 := by
    simpa using hbudget n
  obtain ⟨h', g', hp'⟩ : LocatedInput (n + 1) E c (pace.δ d γ₁ N (n + 1))
      (restoreVelocity b l (rescaledVelocity b l W + y + M₀))
      (restoreSlope b l (rescaledSlope b l Y + y' + M₁)) ∧
      PhysicalBounds E (pace.B N (n + 1)) (pace.δ d γ₁ N (n + 1)) (pace.ρ N (n + 1))
        (projectVelocity (restoreVelocity b l (rescaledVelocity b l W + y + M₀)))
        (projectVelocity (restoreSlope b l (rescaledSlope b l Y + y' + M₁)))
        (restoreResidual b l (traceResidual D (√b)⁻¹ (rescaledVelocity b l W + y + M₀)
          (rescaledSlope b l Y + y' + M₁))) ∧
      projectVelocity (restoreVelocity b l (rescaledVelocity b l W + y + M₀)) =
        projectVelocity W + restoreVelocity b l (projectVelocity y + projectVelocity M₀) := by
    rw [pace.δ_succ]
    refine h.next_bounds hb₀ hl₀ (pace.B_mul_L d γ₁ N n) hc.le hq₁
      (mul_le_of_le_one_right zero_le_two (η_le_one hb1 γ₁_pos.le))
      (by positivity) hbound hwin hZ hM ?_ ?_
    · filter_upwards [hstep, ae_restrict_mem measurableSet_Icc] with t hcor htm
      have hcor' : CorrectedStep D (√b)⁻¹ (div_pos (hq₂.trans_le hℓ) hD)
          (v t) (projectVelocity y t) (rescaledSlope b l (projectVelocity Y) t + projectVelocity y' t) (μ t)
          ((switchForceBase U + 1) * m N n ^ shellExp) ((switchStressBase U + 1) * m N n ^ 4 * η b γ₂) := by
        have : projectVelocity y' t = M.projectedSlope u u' t := by
          rw [projectVelocity, show y' t = extendZero α β (M.slope u u') t from rfl, extendZero_on htm]; rfl
        rwa [this]
      have hm := hmix n (e := e) (hold.small hd t) hw₀ hq₁ hg hk1
        (fun i hi => hr i (mem_openOrbits.mp (activeOrbits_subset hi)).1)
        (hmotion.separated t) (hclear t) (hV t).1 (hV t).2
        (by simpa only [D, one_div] using h₀ t) (by simpa only [D, one_div] using h₁ t)
        hcor'.2.1 (hy₀ t) (by simpa only [D, one_div] using hy₁ t)
      rw [show rescaledVelocity b l (projectVelocity W) t = V t + Prior.smallField pace old 2 d γ₁ N t from hsplit t,
        congrFun hproj t]
      rw [hsplit t] at hcor'
      simp only [D, μ, one_div] at hcor' ⊢
      obtain ⟨_, hyS, hUS, H₀, hEq, hprice⟩ := hcor'
      obtain ⟨R₁, hR₁, hpR₁⟩ := gridWave_step (a := a) hb1 hl₀ (le_refl l) hw' hk hgs' hgap
        hℓ (div_pos (hq₂.trans_le hℓ) (inv_pos.mpr hl₀)) hq₁ hg hU
        (fun i => cellAmp_uniform hw₀ hb₀ ha₀ (hη n) hphys.energy_gap (he n) hg₀ 2 i (kind (z i).1))
        (fun i hi => by
          have := (hmove t i hi).trans (add_le_add_right (hdrift n) ℓ)
          simpa only [D, one_div] using this)
        (hz.nominal_le hb₀ ha₀ hw₀ 2 hbound (hη n) he₀ hphys.energy_gap t)
        (hV t).1 ((hold.small hd t).smooth hd _) hyS hUS hEq hprice hm
      exact ⟨R₁, hR₁, pace.δ_succ d γ₁ N n ▸
        hres n 10 ℓ _ _ 1 (η b γ₂) R₁ le_rfl hℓ'.le le_rfl le_rfl le_rfl le_rfl hpR₁⟩
    · intro t _
      refine ⟨?_, ?_⟩
      · rw [congrFun hproj t]
        exact (h.grid_laplace (t := t) (e := e) (Z := X) hphys hb₀ hl₀ hw₀ hk1 hr hq₁ hg
          (smooth_leray (hZ.trace.smooth t)) (hΔ t).2).trans (hLap n)
      · have hdu : divergenceX (v t) = 0 := by
          rw [show v = rescaledVelocity b l (projectVelocity W) from rfl, rescale_project h.trace.smooth]
          exact divergenceX_leray ((h.trace.rescale hb₀ hl₀).smooth t)
        refine hz.gap_at hb1 hl₀ (pace.B_mul_L d γ₁ N n)
          (div_le_div_of_nonneg_right (pace.δ_le_start hd γ₁_pos.le N n) hb₀.le)
          hk hw' hgs hgap hbound (hη n) he₀ hphys.energy_gap rfl
          ((h.trace.leray.rescale hb₀ hl₀).smooth t)
          (equivariant_scale (equivariant_leray (h.trace.smooth _) (h.equiv _)) _) hdu
          (smooth_leray (hZ.trace.smooth t)) (equivariant_leray (hZ.trace.smooth _) (hZ.localAt t).2.1)
          (divergenceX_leray (hZ.trace.smooth _))
          (fun ht0 => by rw [projectVelocity, show y t = 0 from (hZ.localAt t).1 ht0, leray_null])
          (henergy t) (hmotion.separated t) hF (priorCoreCost_pos 2).le zero_le_one
          (by rw [show rescaledVelocity b l (projectVelocity W) t = V t + Prior.smallField pace old 2 d γ₁ N t from hsplit t]
              exact (hold.small hd t).open_core hd (hclear t) (h₀ t) (hy₀ t)) hbud
  exact ⟨h', g', hp', hvalid, hproj, hM, hZ, hgood⟩

end

/-!
## Grid Peak Step

Physical peak at positive-energy times. The one-step conclusion requires only E(t) to reach the current energy scale δ, after which δ converges to zero.
-/

section

open scoped ENNReal

variable {d b l a C Q T t : ℝ} {N n : ℕ} {E : ℝ → ℝ} {u v : Velocity}
    {K : Hill.Kernel} {k : ℕ} {w : Fin (k+1) → ℝ}

variable [CriticalNS.Scale.Exponents] (pace : Pace)

/-! Above the given step energy threshold, the increment at every such time attains the prescribed height on a full core. -/
@[expose] def StepPeak (d : ℝ) (N n : ℕ) (E : ℝ → ℝ) (w : Velocity) : Prop :=
  ∀ t, pace.δ d γ₁ N n ≤ E t → ∃ y : Torus, ∀ x, flatDist x y ≤ pace.coreRadius d γ₁ N n →
    coreFactor * pace.peakLevel d γ₁ N n ≤ ‖w t x‖

theorem eventual_grid_peak (hd : 0 < d) (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ {u v : Velocity} {K : Hill.Kernel} {w : Fin (k+1) → ℝ},
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let J := timeCells (T/spacing b a)
      ∀ {z : ↥J → OptionSpace (Fin (k+1))} {X : GridIndex J → ℝ → Vec},
      let wave : SavedWave := ⟨J,k,w,z,η b γ₁,energyAt E b a,gapAt E v b a,K,X⟩
      (∀ t, gap (E t) a (energy v t)) → K.rOut ≤ 1/b^4 → wave.Valid Q b l →
      (∀ t, GridSeparated l b z X t) → Prior.GoodCorrection (1/l) u →
      StepPeak pace d N n E (restoreVelocity b l (u + wave.wave Q b l)) := by
  filter_upwards [core_parameters (pace := pace) hd γ₁_pos.le (√3 * greenCost 0),
    pace.eventually_η_small γ₁_pos,
    pace.eventually_B (eventually_ge_atTop (2 * (47 * gridOtherCost + 1) / coreFactor))]
    with N h₀ h₁ h₂
  intro n k u v K w b l a J z X wave hg hK hw hsep hu t ht
  obtain ⟨hb4, hl, hc, _⟩ := h₀ n
  have hb1 := pace.B_ge_one N n; have hb₀ := pace.B_pos N n
  have hl₀ := pace.L_pos hd γ₁ N n; have ha := pace.δ_pos hd γ₁ N n
  have hσ := spacing_pos hb₀ ha
  have h4 : (4 : ℝ) ≤ b ^ 4 := hb4.trans (le_self_pow₀ hb1 (by decide : (4 : ℕ) ≠ 0))
  have hk : K.rOut ≤ 1 / 4 := hK.trans (one_div_le_one_div_of_le (by norm_num) h4)
  have hf : √3 * greenCost 0 * (l / b) ^ 3 ≤ 1 / 4 :=
    comparison_small hb1 hl₀ hl (mul_nonneg (Real.sqrt_nonneg _) (greenCost_nonneg _)) hc
  let s := t / spacing b a
  have he : 1 ≤ energyAt E b a s := by
    rw [energyAt, mul_div_cancel₀ _ hσ.ne']; exact (one_le_div ha).mpr ht
  have hj : adjacent s ⊆ J := by
    rw [show J = grid (T / spacing b a) from timeCells_eq _]
    exact grid_covers hσ ((hT t (ha.trans_le ht).ne').trans (by linarith))
  have htime : (timeUnit b l)⁻¹ * t = τ b * s := by
    have := τ_pos hb₀; have := timeUnit_pos hb₀ hl₀
    dsimp only [s, b, l, a]; rw [← pace.B_mul_L d γ₁ N n, ← time_spacing hb₀ hl₀]; field_simp
  obtain ⟨j, _, _, hpeak⟩ := grid_peak_copy hb1 hl₀ hw.bands (fun r => (gapAt_mem ha hg r).2.1)
    hk hw.small hf (h₁ n) he (gapAt_mem ha hg s).1 hj (hsep _) (hu.top (τ b * s)) (h₂ n)
  refine ⟨scaledWrap l (X (j, true) ((timeUnit b l)⁻¹ * t)), fun x hx => ?_⟩
  rw [htime] at hx
  rw [restoreVelocity, pullVelocity, htime]
  exact hpeak x hx

theorem hasPeaks_of_steps {W : ℕ → Velocity} (hd : 0 < d) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖W n t x‖ ≤ C * pace.peakLevel d γ₁ N n)
    (h : ∀ᶠ n in atTop, StepPeak pace d N n E (W n)) (ht : 0 < E t) :
    HasPeaks (pace.B N) (pace.L d γ₁ N) W t := by
  refine pace.hasPeaks_of_core hd γ₁_pos hC hw coreFactor_pos ?_
  filter_upwards [h, (pace.δ_tendsto hd γ₁_pos N).eventually_le_const ht] with n hn hs
  exact hn t hs

end

/-!
## Prior Drift

Rescaling and summation of corrections across generations. Unit bounds are merged first before combining with broad kernels from prior generations into the actual drift of the characteristic flow.
-/

section

open scoped ContDiff ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}
variable [CriticalNS.Scale.Exponents] (pace : Pace)

@[expose] def corrections (Z : Fin n → Velocity) (d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ j : Fin n, pullOld pace d g N n j (Z j) t

private theorem corrections_good (h : ∀ j : Fin n, GoodCorrection (1/pace.L d g N j) (Z j))
    (hd : 0 < d) (hg : 0 ≤ g) :
    GoodCorrection (1/pace.L d g N n) (corrections pace Z d g N) := by
  have hs (t : ℝ) (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
      SmoothSlice (pullOld pace d g N n j (Z j) t) := ((h j).smooth _).smul _
  have hsum {F : Type} [NormedAddCommGroup F] {v : Fin n → F}
      (hv : ∀ j, ‖v j‖ ≤ pace.B N j / pace.B N n) : ‖∑ j, v j‖ ≤ 1 := by
    calc ‖∑ j, v j‖ ≤ ∑ j : Fin n, pace.B N j / pace.B N n :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hv j)
      _ = ∑ i ∈ Finset.range n, pace.B N i / pace.B N n :=
          Fin.sum_univ_eq_sum_range (fun i => pace.B N i / pace.B N n) n
      _ ≤ 1 - pace.B N 0 / pace.B N n := pace.earlier_ratio_precise N n
      _ ≤ 1 := sub_le_self _ (div_pos (pace.B_pos _ _) (pace.B_pos _ _)).le
  refine ⟨fun t => smoothSlice_sum _ (hs t), fun x => ?_, fun t => ?_, fun t => ?_,
    fun t x => by rw [corrections, Finset.sum_apply]; exact hsum fun j => ((h j).pull_ratio hd hg j.isLt.le t x).1,
    fun t x => by
      rw [corrections, spatialGradient_finset (hs t), Finset.sum_apply]
      exact hsum fun j => ((h j).pull_ratio hd hg j.isLt.le t x).2⟩
  · simp only [corrections, Finset.sum_apply, pullOld, pullVelocity, Pi.smul_apply]
    exact continuous_finsetSum _ fun j _ =>
      (((h j).continuous x).comp ((continuous_const (y := ratio pace d g N n j)).mul continuous_id)).const_smul
        (factor pace d g N n j)
  · rw [corrections, equivariant_iff_push]
    intro a; rw [push_sum]
    exact Finset.sum_congr rfl fun j _ => (equivariant_iff_push _).mp (equivariant_scale ((h j).equivariant _) _) a
  · rw [corrections, divergenceX_finset (hs t)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pullOld, pullVelocity, divergenceX_smul ((h j).smooth _), (h j).div]; funext x; simp

@[expose] def drift (w : Fin n → SavedWave) (Z : Fin n → Velocity)
    (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  corrections pace Z d g N t + broadField pace w Q d g N t

theorem drift_good (hw : Valid pace w Q d g N)
    (hz : ∀ j : Fin n, GoodCorrection (1/pace.L d g N j) (Z j))
    (hd : 0 < d) (hg : 0 ≤ g) :
    let v := drift pace w Z Q d g N
    (∀ p, Continuous (fun t => v t p)) ∧ (∀ t, SmoothSlice (v t) ∧ divergenceX (v t) = 0) ∧
    (∀ t, Equivariant (v t)) ∧
    (∀ t x, ‖v t x‖ ≤ (1 + wideValue Q) * pace.B N n^driftVelExp) ∧
    (∀ t x, ‖spatialGradient (1/pace.L d g N n) (v t) x‖ ≤
      (1 + wideGradient Q) * pace.B N n^driftGradExp) := by
  have h := corrections_good (pace := pace) hz hd hg
  refine ⟨fun x => (h.continuous x).add (hw.broad_continuous hd x),
    fun t => ⟨(h.smooth t).add (hw.broad hd t).1, gridSolenoidal_add (h.smooth t) (hw.broad hd t).1 (h.div t) (hw.broad hd t).2.1⟩,
    fun t => gridEquivariant_add (h.equivariant t) (hw.broad_equivariant hd t), ?_, ?_⟩
  · intro t x
    rw [drift, Pi.add_apply, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h.top t x).trans (by scale_rpow_le (pace.B_ge_one N n)))
      ((hw.broad hd t).2.2 x).1)
  · intro t x
    have hga : spatialGradient (1 / pace.L d g N n) (drift pace w Z Q d g N t) x =
        spatialGradient (1 / pace.L d g N n) (corrections pace Z d g N t) x +
        spatialGradient (1 / pace.L d g N n) (broadField pace w Q d g N t) x := by
      ext j; simp only [drift, spatialGradient_apply, partialSlice_add (h.smooth t) (hw.broad hd t).1,
        Pi.add_apply, PiLp.add_apply, smul_add]
    rw [hga, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h.grad t x).trans (by scale_rpow_le (pace.B_ge_one N n)))
      ((hw.broad hd t).2.2 x).2)

end Prior

end

end CriticalNS.Scheme
