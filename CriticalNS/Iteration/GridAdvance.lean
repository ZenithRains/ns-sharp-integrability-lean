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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Damped Increment Grids, Step Equations, Pointwise Energy Gaps, and Grid Advancement

Monograph chapter `CriticalNS.Iteration.GridAdvance` consolidating 12 topological layer sections.
-/

public section
noncomputable section


namespace CriticalNS.Scheme

/-!
## Increment Formed by Realized Pulses and Local Corrections

Interpolation exponents for gradients are preserved termwise and merged at the end via p ≤ 3/2. Both L² and pointwise bounds
for the restored velocity use only Q, free of constants or polynomials from the prior velocity.
-/

section

variable [CriticalNS.Scale.Exponents]
open CriticalNS.Fourier Damped Chart Pulse Scale MeasureTheory
open scoped Real ENNReal

variable {b l Q A M p : ℝ} {w : SavedWave} {z : Slice}

namespace SavedWave

@[expose] def slopeLp (Q p : ℝ) :=
  (48*gridGradientCost Q)^(1/p) * (slopeCost Q)^(1-1/p)

@[expose] def slopeMax (Q : ℝ) := max (48*gridGradientCost Q) (slopeCost Q)

omit [CriticalNS.Scale.Exponents] in
private theorem slopeMax_pos (Q : ℝ) : 0 < slopeMax Q := (slopeCost_pos Q).trans_le (le_max_right _ _)

omit [CriticalNS.Scale.Exponents] in
private theorem slopeLp_le (Q : ℝ) (hp : 1 ≤ p) : slopeLp Q p ≤ slopeMax Q := by
  have hp₀ := zero_lt_one.trans_le hp
  have h₀ : 0 < 48*gridGradientCost Q := mul_pos (by norm_num) (gridGradientCost_pos Q)
  have h₁ : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr hp)
  have h₂ : 48*gridGradientCost Q ≤ slopeMax Q := le_max_left _ _
  have h₃ : slopeCost Q ≤ slopeMax Q := le_max_right _ _
  refine (mul_le_mul (Real.rpow_le_rpow h₀.le h₂ (one_div_pos.mpr hp₀).le)
    (Real.rpow_le_rpow (slopeCost_pos Q).le h₃ h₁)
    (Real.rpow_nonneg (slopeCost_pos Q).le _) (Real.rpow_nonneg (slopeMax_pos Q).le _)).trans_eq ?_
  rw [← Real.rpow_add (slopeMax_pos Q),add_sub_cancel,Real.rpow_one]

omit [CriticalNS.Scale.Exponents] in
private theorem Valid.gradient_lp (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (hp : 1 ≤ p) (t : ℝ) :
    (eLpNorm (spatialGradient l⁻¹ (w.wave Q b l t)) (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      slopeLp Q p * b^(5/2-3/p) := by
  have he : -(1/2:ℝ)*(1/p) + 5/2*(1-1/p) = 5/2-3/p := by ring
  exact (normalized_interpolation (continuous_spatialGradient _ (h.smooth hb hl t)) hb hp
    (mul_nonneg (by norm_num) (gridGradientCost_pos Q).le) (slopeCost_pos Q).le
    (h.derivatives hb hl t).1 (fun x => (h.top hb hl t x).2)).trans_eq (by rw [he]; rfl)

omit [CriticalNS.Scale.Exponents] in
private theorem Valid.increment_two (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l)
    (hz : SmoothSlice z) (he : physicalEnergy l⁻¹ z ≤ 1) (t : ℝ) :
    (eLpNorm (U b l • (z+w.wave Q b l t)) 2 dx).toReal ≤ (1+48*√(energyCost Q)) * √(b*l) := by
  have hw := h.smooth hb hl t
  have hu := lp_add_real (hz.smul (U b l)).continuous (hw.smul (U b l)).continuous
    (show (1:ℝ) ≤ 2 by norm_num) dx
  rw [ENNReal.ofReal_ofNat,restored_two hb hl hz,restored_two hb hl hw] at hu
  rw [smul_add,add_mul]
  exact hu.trans (add_le_add
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt he).trans_eq Real.sqrt_one) (by positivity))
    (mul_le_mul_of_nonneg_right (h.energy_bound hb hl t) (by positivity)))

omit [CriticalNS.Scale.Exponents] in
theorem Valid.increment_top (h : w.Valid Q b l) (hb : 1 ≤ b) (hl : 0 < l)
    (hz : ∀ x, ‖z x‖ ≤ 1) (t : ℝ) (x : Torus) :
    ‖(U b l • (z+w.wave Q b l t)) x‖ ≤ (1+peakCost Q) * (b^2/l) := by
  apply restored_velocity_top (zero_lt_one.trans_le hb) hl
  rw [Pi.add_apply,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hz x).trans (Real.one_le_rpow hb (by norm_num))) (h.top (zero_lt_one.trans_le hb) hl t x).1)

end SavedWave

open SavedWave

omit [CriticalNS.Scale.Exponents] in
private theorem normalized_correction_gradient (hb : 0 < b) (hz : SmoothSlice z)
    (hp : 1 ≤ p) (hA : 0 ≤ A)
    (h₁ : (∫ x, ‖spatialGradient l⁻¹ z x‖ ∂boxVolume l) ≤ A * √b)
    (h₂ : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1) :
    (eLpNorm (spatialGradient l⁻¹ z) (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      A^(1/p) * b^(1/(2*p)) := by
  rw [Real.sqrt_eq_rpow] at h₁
  have hh : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1 * b^(0:ℝ) := by simpa using h₂
  refine (normalized_interpolation (continuous_spatialGradient _ hz) hb hp hA zero_le_one h₁ hh).trans_eq ?_
  rw [Real.one_rpow,mul_one,zero_mul,add_zero,div_mul_eq_div_div,← div_eq_mul_one_div]

omit [CriticalNS.Scale.Exponents] in
private theorem SavedWave.Valid.increment_gradient (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l)
    (hz : SmoothSlice z) (hA : 0 ≤ A)
    (h₁ : (∫ x, ‖spatialGradient l⁻¹ z x‖ ∂boxVolume l) ≤ A * √b)
    (h₂ : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1) (hp : 1 ≤ p) (t : ℝ) :
    (eLpNorm (spatialGradient 1 (U b l • (z+w.wave Q b l t))) (ENNReal.ofReal p) dx).toReal ≤
      (A^(1/p) * b^(1/2+1/(2*p)) + slopeLp Q p * b^(3-3/p)) * l^(3/p-2) := by
  have h₀ := h.smooth hb hl t
  exact (restored_gradient_split hb hl hp hz h₀
    (normalized_correction_gradient hb hz hp hA h₁ h₂) (h.gradient_lp hb hl hp t)).trans_eq
    (by rw [show (1:ℝ)/2+(5/2-3/p) = 3-3/p by ring])

@[expose] def incrementCost (Q A : ℝ) :=
  max (max (1+48*√(energyCost Q)) (1+peakCost Q)) (max 1 A + slopeMax Q)

omit [CriticalNS.Scale.Exponents] in
private theorem incrementCost_pos (Q A : ℝ) : 0 < incrementCost Q A :=
  (add_pos zero_lt_one (peakCost_pos Q)).trans_le ((le_max_right _ _).trans (le_max_left _ _))

omit [CriticalNS.Scale.Exponents] in
private theorem increment_powers (hp : 1 ≤ p) (hp' : p ≤ 3/2) :
    1/2+1/(2*p) ≤ 1 ∧ 3-3/p ≤ 1 := by
  have hp₀ := zero_lt_one.trans_le hp
  constructor <;> field_simp <;> linarith

omit [CriticalNS.Scale.Exponents] in
private theorem increment_unify (hb : 1 ≤ b) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hp : 1 ≤ p) (hp' : p ≤ 3/2) (Q : ℝ) :
    (A*M^14)^(1/p) * b^(1/2+1/(2*p)) + slopeLp Q p * b^(3-3/p) ≤
      incrementCost Q A * M^14 * b := by
  obtain ⟨hc,hw⟩ := increment_powers hp hp'
  have h₀ := zero_lt_one.trans_le hp
  have hm : 1 ≤ M^14 := one_le_pow₀ hM
  have h₁ : (A*M^14)^(1/p) ≤ max 1 A * M^14 := by
    refine (Real.rpow_le_rpow (mul_nonneg hA (zero_le_one.trans hm))
      (mul_le_mul_of_nonneg_right (le_max_right 1 A) (zero_le_one.trans hm))
      (one_div_pos.mpr h₀).le).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hm)
      ((div_le_one h₀).mpr hp)).trans_eq (Real.rpow_one _)
  have h₂ := (slopeLp_le Q hp).trans (le_mul_of_one_le_right (slopeMax_pos Q).le hm)
  have h₃ (a : ℝ) (ha : a ≤ 1) : b^a ≤ b :=
    (Real.rpow_le_rpow_of_exponent_le hb ha).trans_eq (Real.rpow_one _)
  have hb₀ := zero_le_one.trans hb
  have hx := zero_le_one.trans hm
  have ht := zero_le_one.trans (le_max_left (1:ℝ) A)
  refine (add_le_add (mul_le_mul h₁ (h₃ _ hc) (by positivity) (mul_nonneg ht hx))
    (mul_le_mul h₂ (h₃ _ hw) (by positivity) (mul_nonneg (slopeMax_pos Q).le hx))).trans ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hx) hb₀

omit [CriticalNS.Scale.Exponents] in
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
  refine ⟨⟨_,trace_restored htrace hb₀ hl⟩,?_,?_,?_⟩
  · intro t
    let s := (timeUnit b l)⁻¹*t
    exact (h.increment_two hb₀ hl (h₀ s) (he s) s).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · intro t x
    let s := (timeUnit b l)⁻¹*t
    exact (h.increment_top hb hl (z := Z s)
      (fun y => (le_add_of_nonneg_right (norm_nonneg _)).trans (h₂ s y)) s x).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  · intro p hp hp' t
    let s := (timeUnit b l)⁻¹*t
    have hg := h.increment_gradient hb₀ hl (h₀ s) (by positivity : 0 ≤ A * M^14)
      (h₁ s) (fun x => (le_add_of_nonneg_left (norm_nonneg _)).trans (h₂ s x)) hp s
    rw [← mul_assoc]
    exact hg.trans (mul_le_mul_of_nonneg_right (increment_unify hb hM hA hp hp' Q) (by positivity))

end

/-!
## Increment for Double Time Corrections and Realized Grid Waves

Inputs consist of the constructed correction, two time primitives, and the single saved pulse.
Increment constants are independent of iteration step, band depth, time window, sampling outcome, and interpolation exponent.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open CriticalNS.Fourier Damped Chart Pulse Radial Scale MeasureTheory Filter Set
open scoped Real ENNReal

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
  have hC := mul_nonneg (projectedEnergyScale_nonneg T (1+supEnergy E) hU p hκ)
    (sq_nonneg (sqrtBandFactor 0))
  filter_upwards [eventual_projected_top (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventual_projected_derivatives (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ zero_lt_one,
    eventual_projected_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventually_polynomial_decay (pace := pace) squareMassDecay_pos hC zero_lt_one 108,
    eventually_ge_atTop (2:ℕ)] with N htop hder henergy hsmallE hN
  intro n k α β d b a l D hD ℓ P₀ Q₀ R M hℓ hℓ' hwin ρ J v F G V X Y Z y Q w W W' y'
    hw hproj hW hy
  have ht := htop n k α β hℓ hℓ' hwin Z
  have hg := hder n k α β hℓ hℓ' hwin Z
  have he := henergy n k α β hℓ hℓ' hwin Z
  have htrace : GlobalTrace (projectVelocity y + w.wave Q b l) (projectVelocity y' + projectVelocity W') :=
    by rw [← hproj]; exact hy.leray.add hW.leray
  rw [hproj]
  refine hw.increment (pace.B_ge_one N n) (pace.L_pos (start_pos hE) γ₁ N n) (adv_m_ge_one hN n)
    htrace hy.leray.smooth ?_ ?_ ?_
  · intro t
    have hh := hsmallE n
    rw [neg_zero,Real.rpow_zero,mul_one] at hh
    rw [← one_div]
    exact (he t).1.trans hh.le
  · intro t
    have h₁ : (∫ x, ‖spatialGradient D (projectVelocity y t) x‖ ∂boxVolume D⁻¹) ≤
        gridGradientPrice d U hκ * m N n^14 * √b := (hg t).1
    rw [show D = l⁻¹ from one_div _,inv_inv] at h₁
    exact h₁
  intro t x
  rw [← one_div]
  exact (ht t x x).2.2

end

/-!
## Grid Step Equation

Single-time momentum update. The pre-grid equation is required only at the given instant, with null exceptions handled by the time layer.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal NNReal

variable {d Q F H C b l a t T : ℝ}

private theorem eventual_grid_geometry (d Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      100*(d * gridRadiusUpper Q) ≤ pace.B N n^(2-γ₂/3) ∧
      4*gridRadiusUpper Q ≤ pace.B N n^(1-separationExp-γ₂/3) := by
  have h : ∀ᶠ b : ℝ in atTop,
      100*(d * gridRadiusUpper Q) ≤ b^(2-γ₂/3) ∧
      4*gridRadiusUpper Q ≤ b^(1-separationExp-γ₂/3) :=
    ((tendsto_rpow_atTop (by linarith [γ₂_lt_quarter] : 0 < 2 - γ₂ / 3)).eventually
      (eventually_ge_atTop _)).and
      ((tendsto_rpow_atTop (by simpa only [coreGapExp] using coreGapExp_pos)).eventually
        (eventually_ge_atTop _))
  exact pace.eventually_B h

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
  refine (pow_le_pow_left₀ (Energy.target_nonneg _ _ _)
    (Energy.target_le (η_pos hb _) (gapAt_mem ha hg _).2.1 _) 2).trans_eq ?_
  exact Real.sq_sqrt (by norm_num)

private abbrev GridEquationAt (hd : 0 < d) (Q F H C : ℝ) (N n : ℕ) : Prop :=
  ∀ {κ ι : Type} {I : Finset κ} {level : κ → Fin n}
    {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
    {u y U : Slice} {V : Velocity} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {w : ι → ℝ} {M t ℓ : ℝ} {e G : ℝ → ℝ} {k : Hill.Kernel} {X : GridIndex J → ℝ → Vec},
    let l := pace.L d γ₁ N n; let a := pace.δ d γ₁ N n; let b := pace.B N n; let D := 1 / l
    let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
    let μ := impulseSum (fun j : ↥J => rawCell D b Q M w e G j) z t
    let W := gridWaveInput l Q w b M e G z k X; let W' := gridWaveRate l Q w b M e G z k X V
    PriorSmallAt pace d Q N n I level r A K ξ → u = V t + v →
    (∀ i, η b γ₂ ≤ w i) → 0 < M → (∀ s, G s ≤ 10) → k.rOut ≤ 1 / b ^ 4 →
    ∀ hℓ : η b γ₂ ≤ ℓ, ℓ ≤ 2 * η b γ₂ → GridSeparated l b z X t →
    (∀ p ∈ copies (openOrbits b z t), ∀ j ∈ I, l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j)) →
    (∀ i ∈ openOrbits b z t, dist (gridCenter D Q w b M e G z i t) (X i t) ≤ ℓ + separation b) →
    (∀ j : ↥J, LipschitzWith (C / τ b ^ 2).toNNReal (cellAmp Q w (τ b) M e G j (kind (z j).1))) →
    (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q w b z i)
      (gridAmplitude Q w b M e G z i t)) ≤ 10 →
    SmoothSlice (V t) → divergenceX (V t) = 0 →
    (∀ x, ‖V t x‖ ≤ F * b ^ driftVelExp) → (∀ x, ‖spatialGradient D (V t) x‖ ≤ H * b ^ driftGradExp) →
    (∀ x, ‖y x‖ ≤ 1) → (∀ x, ‖spatialGradient D y x‖ ≤ 1) →
    CorrectedStep D (√b)⁻¹
      (div_pos ((η_pos (pace.B_pos N n) γ₂).trans_le hℓ) (one_div_pos.mpr (pace.L_pos hd γ₁ N n)))
      u y U μ ((switchForceBase C + 1) * m N n ^ shellExp) ((switchStressBase C + 1) * m N n ^ 4 * η b γ₂) →
    ∃ R, StepEquation D (√b)⁻¹ (u + y + projectVelocity W t) (U + projectVelocity W' t) R ∧
      residualBudget (pace.B N (n + 1)) (a * η b γ₁) (b • R) ≤ ENNReal.ofReal (pace.ρ N (n + 1))

private theorem grid_equation_step {N n : ℕ} {κ ι : Type} {I : Finset κ} {level : κ → Fin n}
    {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
    {u y U : Slice} {V : Velocity} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {w : ι → ℝ} {M t ℓ : ℝ} {e G : ℝ → ℝ} {k : Hill.Kernel} {X : GridIndex J → ℝ → Vec}
    (ctx : Pace.StepContext pace d γ₁ γ₂ N n) (Q : ℝ) (hC : 0 ≤ C)
    (hs : 100 * (d * gridRadiusUpper Q) ≤ ctx.b ^ (2 - γ₂ / 3))
    (hgap : 4 * gridRadiusUpper Q ≤ ctx.b ^ (1 - separationExp - γ₂ / 3))
    (ho : PriorSmallAt pace d Q N n I level r A K ξ)
    (he : u = V t + ∑ j ∈ I, A j • profile ctx.l (r j) (K j) (ξ j) (Y j))
    (hw : ∀ i, η ctx.b γ₂ ≤ w i) (hM : 0 < M) (hG : ∀ s, G s ≤ 10)
    (hk : k.rOut ≤ 1 / ctx.b ^ 4) (hℓ : η ctx.b γ₂ ≤ ℓ)
    (hmove : ∀ i ∈ openOrbits ctx.b z t,
      dist (gridCenter ctx.D Q w ctx.b M e G z i t) (X i t) ≤ ℓ + separation ctx.b)
    (hL : ∀ j : ↥J, LipschitzWith (C / τ ctx.b ^ 2).toNNReal
      (cellAmp Q w (τ ctx.b) M e G j (kind (z j).1)))
    (hn : (∑ i ∈ openOrbits ctx.b z t, nominal orbitCount CV (gridRadius Q w ctx.b z i)
      (gridAmplitude Q w ctx.b M e G z i t)) ≤ 10)
    (hu : SmoothSlice (V t))
    (hm : StressPrice ctx.l⁻¹
      (gridMixStress ctx.l Q w ctx.b M e G z k X t (V t)
        (∑ j ∈ I, A j • profile ctx.l (r j) (K j) (ξ j) (Y j)) y) (η ctx.b γ₂) 1)
    (hstep : CorrectedStep ctx.D (√ctx.b)⁻¹
      (div_pos (ctx.q₂_pos.trans_le hℓ) (one_div_pos.mpr ctx.l_pos))
      u y U (impulseSum (fun j : ↥J => rawCell ctx.D ctx.b Q M w e G j) z t)
      ((switchForceBase C + 1) * m N n ^ shellExp) ((switchStressBase C + 1) * m N n ^ 4 * η ctx.b γ₂))
    (hres : ∀ R : Residual,
      DualPrice ctx.l⁻¹ R (gridForcePrice Q ctx.l ctx.b ctx.a 10 C
          ((switchForceBase C + 1) * m N n ^ shellExp) 1)
        (gridStressPrice Q ctx.l ctx.b ctx.a 10 C ℓ
          ((switchStressBase C + 1) * m N n ^ 4 * η ctx.b γ₂) (η ctx.b γ₂)) →
      residualBudget (pace.B N (n + 1)) (pace.δ d γ₁ N (n + 1)) (ctx.b • R) ≤
        ENNReal.ofReal (pace.ρ N (n + 1))) :
    ∃ R, StepEquation ctx.D (√ctx.b)⁻¹
        (u + y + projectVelocity (gridWaveInput ctx.l Q w ctx.b M e G z k X) t)
        (U + projectVelocity (gridWaveRate ctx.l Q w ctx.b M e G z k X V) t) R ∧
      residualBudget (pace.B N (n + 1)) (ctx.a * η ctx.b γ₁) (ctx.b • R) ≤
        ENNReal.ofReal (pace.ρ N (n + 1)) := by
  have hw' (i) := ctx.q₂_pos.trans_le (hw i)
  have hr := grid_radius_uniform (pace := pace) (z := z) ctx.hd hw hs
  have hs' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pace.δ_le_start ctx.hd γ₁_pos.le N n) (gridRadiusUpper_pos Q).le) (by norm_num : (0 : ℝ) ≤ 100)).trans hs
  have hp (i) (hi : i ∈ selectedOrbits z) : ctx.l * gridRadius Q w ctx.b z i * k.rOut < 1 / 2 :=
    (mul_le_of_le_one_right (mul_pos ctx.l_pos (gridRadius_pos ctx.b_pos hw' Q hi)).le
      (kernel_radius_le_one ctx.b_ge_one hk)).trans_lt ((hr i hi).trans_lt (by norm_num))
  have hproj : projectVelocity (gridWaveInput ctx.l Q w ctx.b M e G z k X) t =
      gridWave ctx.l Q w ctx.b M e G z k X t := gridWaveInput_project ctx.b_pos ctx.l_pos hw' hp
  rw [he, hproj]
  rw [he] at hstep
  simp only [Pace.StepContext.D, one_div] at hstep hmove ⊢
  obtain ⟨_, hy, hU, H₀, hEq, hprice⟩ := hstep
  obtain ⟨R, hR, hpR⟩ := gridWave_step (a := ctx.a) ctx.b_ge_one ctx.l_pos (le_refl ctx.l) hw hk
    hs' hgap hℓ (div_pos (ctx.q₂_pos.trans_le hℓ) (inv_pos.mpr ctx.l_pos)) hM hG hC hL hmove hn
    hu (ho.smooth ctx.hd Y) hy hU hEq hprice hm
  exact ⟨R, hR, (pace.δ_succ d γ₁ N n ▸ hres R hpR)⟩

private theorem eventual_grid_equation (hd : 0 < d) (Q : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, GridEquationAt pace hd Q F H C N n := by
  filter_upwards [eventual_grid_geometry (pace := pace) d Q, eventual_gridMixStress (pace := pace) hd Q hF hH,
    pace.eventual_grid_price_restore hd Q hC] with N hgeo hmix hres
  intro n κ ι I level A r K ξ Y u y U V J z w M t ℓ e G k X l a b D v μ W W'
    ho he hw hM hG hk hℓ hℓ' hsep hxy hmove hL hn hu hu₀ h₀ h₁ hy₀ hy₁ hstep
  obtain ⟨hs, hgap⟩ := hgeo n
  have hr := grid_radius_uniform (pace := pace) (z := z) hd hw hs
  have hm := hmix n (e := e) ho (fun i => (η_pos (pace.B_pos N n) γ₂).trans_le (hw i)) hM hG
    (kernel_radius_le_one (pace.B_ge_one N n) hk)
    (fun i hi => hr i (mem_openOrbits.mp (activeOrbits_subset hi)).1)
    hsep hxy hu hu₀ (by simpa only [D, one_div] using h₀) (by simpa only [D, one_div] using h₁)
    hstep.2.1 hy₀ (by simpa only [D, one_div] using hy₁)
  exact grid_equation_step pace ⟨hd⟩ Q hC hs hgap ho he hw hM hG hk hℓ hmove hL hn hu hm hstep
    (fun R hp => hres n 10 ℓ _ _ 1 (η b γ₂) R le_rfl hℓ' le_rfl le_rfl le_rfl le_rfl hp)

end

/-!
## Grid Step Gap

Pointwise-in-time inductive bounds for kinetic energy and Laplacian L¹ mass,
evaluated at grid coordinate `t / τ` for arbitrary real times `t`.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {d Q F H R C b l a c t T r₀ θ : ℝ} {n k : ℕ}
    {E : ℝ → ℝ} {W Y Z H₀ v : Velocity} {u y : Slice} {G : ℝ → Residual}
    {K : Hill.Kernel} {w : Fin (k+1) → ℝ}

omit [CriticalNS.Scale.Exponents] in
private theorem gridEnergyConstant_nonneg (Q : ℝ) (hd : 0 ≤ d)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R) : 0 ≤ gridEnergyConstant Q d F H R := by
  have hp : 0 ≤ periodicEnergyCost greenCost := by
    unfold periodicEnergyCost
    positivity
  have hs := smoothingEnergyCost_nonneg
  unfold gridEnergyConstant familyConstant
  positivity

private theorem eventual_gap_budget (Q : ℝ) (hd : 0 ≤ d) (hF : 0 ≤ F)
    (hC : 0 ≤ C) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * pace.B N n^(-θ) + 2*(gridEnergyConstant Q d F (priorCoreCost Q) 1 *
        pace.B N n^(-driftEnergyDecay)) ≤ η (pace.B N n) γ₁ / 10 := by
  have hc := gridEnergyConstant_nonneg Q hd hF (priorCoreCost_pos Q).le zero_le_one
  simpa using eventual_grid_energy_budget (pace := pace) hC hc hθ
    γ₁_lt_driftEnergyDecay 0 0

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

private abbrev GridGapAt (d Q F P C θ T : ℝ) (E : ℝ → ℝ) (j N n k : ℕ) : Prop :=
  ∀ {κ : Type} {I : Finset κ} {level : κ → Fin n}
    {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
    {c t r₀ : ℝ} {W H Z H₀ : Velocity} {V : Slice} {G : ℝ → Residual}
    {w : Fin (k + 1) → ℝ} {k₀ : Hill.Kernel},
    let l := pace.L d γ₁ N n; let a := pace.δ d γ₁ N n; let b := pace.B N n; let D := 1 / l
    let J := timeCells (T / spacing b a); let q := η b γ₁
    let v := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (Y i)
    let u := rescaledVelocity b l (projectVelocity W) t; let y := projectVelocity Z t
    ∀ {z : ↥J → OptionSpace (Fin (k + 1))} {X : GridIndex J → ℝ → Vec},
    let M := gridWaveInput l Q w b q (energyAt E b a) (gapAt E (projectVelocity W) b a) z k₀ X
    LocatedInput n E c a W H → PhysicalBounds E b a r₀ (projectVelocity W) (projectVelocity H) G →
    SupportedOptions (energyAt E b a) z → LayerTrace n E c b a D 17 (2 * q) Z H₀ →
    PriorSmallAt pace d Q N n I level r A K ξ → u = V + v →
    (∀ i, η b γ₂ ≤ w i) → k₀.rOut ≤ 1 / b ^ 4 → GridSeparated l b z X t →
    (∀ p ∈ copies (openOrbits b z t), ∀ i ∈ I, l * separation b ≤ flatDist (gridCopyPos l X t p) (Y i)) →
    (∀ x, ‖V x‖ ≤ F * b ^ driftVelExp) → (∀ x, ‖y x‖ ≤ 1) →
    physicalL1 D (physicalLaplace D y) ≤ P * m N n ^ j * √b →
    2 * |energyPair l u y| + physicalEnergy l⁻¹ y ≤ C * b ^ (-θ) →
    let u' := u + y + projectVelocity M t
    √b * physicalL1 D (physicalLaplace D u') ≤ pace.B N (n + 1) ∧
    gap (E (timeUnit b l * t)) (a * q) (∫ x, ‖(U b l • u') x‖ ^ 2 ∂dx)

private theorem grid_laplace_step {N n k j : ℕ} {P r₀ c t : ℝ}
    {W H : Velocity} {y : Slice} {G : ℝ → Residual} {w : Fin (k + 1) → ℝ} {k₀ : Hill.Kernel}
    {z : ↥(timeCells (T / spacing (pace.B N n) (pace.δ d γ₁ N n))) → OptionSpace (Fin (k + 1))}
    {X : GridIndex (timeCells (T / spacing (pace.B N n) (pace.δ d γ₁ N n))) → ℝ → Vec}
    (hd : 0 < d) (Q : ℝ) (h : LocatedInput n E c (pace.δ d γ₁ N n) W H)
    (g : PhysicalBounds E (pace.B N n) (pace.δ d γ₁ N n) r₀ (projectVelocity W) (projectVelocity H) G)
    (hw : ∀ i, η (pace.B N n) γ₂ ≤ w i) (hk : k₀.rOut ≤ 1 / pace.B N n ^ 4)
    (hs : 100 * (d * gridRadiusUpper Q) ≤ pace.B N n ^ (2 - γ₂ / 3))
    (hsy : SmoothSlice y)
    (h₁ : physicalL1 (1 / pace.L d γ₁ N n) (physicalLaplace (1 / pace.L d γ₁ N n) y) ≤
      P * m N n ^ j * √(pace.B N n))
    (hLap : (1 + P * m N n ^ j + 48 * gridLaplaceCost Q) * pace.B N n ≤ pace.B N (n + 1)) :
    let l := pace.L d γ₁ N n; let a := pace.δ d γ₁ N n; let b := pace.B N n; let q := η b γ₁
    let M := gridWaveInput l Q w b q (energyAt E b a) (gapAt E (projectVelocity W) b a) z k₀ X
    √b * physicalL1 (1 / l) (physicalLaplace (1 / l)
      (rescaledVelocity b l (projectVelocity W) t + y + projectVelocity M t)) ≤ pace.B N (n + 1) := by
  let ctx : Pace.StepContext pace d γ₁ γ₂ N n := ⟨hd⟩
  have hw' (i) := ctx.q₂_pos.trans_le (hw i)
  have hk' := kernel_radius_le_one ctx.b_ge_one hk
  have hr := grid_radius_uniform (pace := pace) (z := z) hd hw hs
  have hp (i) (hi : i ∈ selectedOrbits z) : ctx.l * gridRadius Q w ctx.b z i * k₀.rOut < 1 / 2 :=
    (mul_le_of_le_one_right (mul_pos ctx.l_pos (gridRadius_pos ctx.b_pos hw' Q hi)).le hk').trans_lt
      ((hr i hi).trans_lt (by norm_num))
  have hproj : projectVelocity (gridWaveInput (pace.L d γ₁ N n) Q w (pace.B N n)
      (η (pace.B N n) γ₁) (energyAt E (pace.B N n) (pace.δ d γ₁ N n))
      (gapAt E (projectVelocity W) (pace.B N n) (pace.δ d γ₁ N n)) z k₀ X) t =
      gridWave (pace.L d γ₁ N n) Q w (pace.B N n) (η (pace.B N n) γ₁)
        (energyAt E (pace.B N n) (pace.δ d γ₁ N n))
        (gapAt E (projectVelocity W) (pace.B N n) (pace.δ d γ₁ N n)) z k₀ X t :=
    gridWaveInput_project ctx.b_pos ctx.l_pos hw' hp
  dsimp only
  rw [hproj]
  exact (h.grid_laplace (t := t) (e := energyAt E ctx.b ctx.a) (Z := X) g ctx.b_pos ctx.l_pos hw'
    hk' hr ctx.q₁_pos (fun s => (gapAt_mem ctx.a_pos g.energy_gap s).2.1) hsy h₁).trans hLap

private theorem grid_energy_gap_step {N n k : ℕ} {κ : Type} {I : Finset κ} {level : κ → Fin n}
    {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
    {c t r₀ : ℝ} {W H Z H₀ : Velocity} {V : Slice} {G : ℝ → Residual}
    {w : Fin (k + 1) → ℝ} {k₀ : Hill.Kernel}
    {z : ↥(timeCells (T / spacing (pace.B N n) (pace.δ d γ₁ N n))) → OptionSpace (Fin (k + 1))}
    {X : GridIndex (timeCells (T / spacing (pace.B N n) (pace.δ d γ₁ N n))) → ℝ → Vec}
    (hd : 0 < d) (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1) (hF : 0 ≤ F)
    (hs : 100 * (d * gridRadiusUpper Q) ≤ pace.B N n ^ (2 - γ₂ / 3))
    (hgap : 4 * gridRadiusUpper Q ≤ pace.B N n ^ (1 - separationExp - γ₂ / 3))
    (hη : η (pace.B N n) γ₁ ≤ 1 / 16)
    (he : ∀ s r, |energyAt E (pace.B N n) (pace.δ d γ₁ N n) s -
        energyAt E (pace.B N n) (pace.δ d γ₁ N n) r| ≤ √(η (pace.B N n) γ₁) * |s - r|)
    (hbudget : C * pace.B N n ^ (-θ) + 2 * (gridEnergyConstant Q d F (priorCoreCost Q) 1 *
      pace.B N n ^ (-driftEnergyDecay)) ≤ η (pace.B N n) γ₁ / 10)
    (h : LocatedInput n E c (pace.δ d γ₁ N n) W H)
    (g : PhysicalBounds E (pace.B N n) (pace.δ d γ₁ N n) r₀ (projectVelocity W) (projectVelocity H) G)
    (hz : SupportedOptions (energyAt E (pace.B N n) (pace.δ d γ₁ N n)) z)
    (hZ : LayerTrace n E c (pace.B N n) (pace.δ d γ₁ N n) (1 / pace.L d γ₁ N n) 17
      (2 * η (pace.B N n) γ₁) Z H₀)
    (ho : PriorSmallAt pace d Q N n I level r A K ξ)
    (hsplit : rescaledVelocity (pace.B N n) (pace.L d γ₁ N n) (projectVelocity W) t =
      V + ∑ i ∈ I, A i • profile (pace.L d γ₁ N n) (r i) (K i) (ξ i) (Y i))
    (hw : ∀ i, η (pace.B N n) γ₂ ≤ w i) (hk : k₀.rOut ≤ 1 / pace.B N n ^ 4)
    (hsep : GridSeparated (pace.L d γ₁ N n) (pace.B N n) z X t)
    (hxy : ∀ p ∈ copies (openOrbits (pace.B N n) z t), ∀ i ∈ I,
      pace.L d γ₁ N n * separation (pace.B N n) ≤ flatDist (gridCopyPos (pace.L d γ₁ N n) X t p) (Y i))
    (hV : ∀ x, ‖V x‖ ≤ F * pace.B N n ^ driftVelExp) (hy : ∀ x, ‖projectVelocity Z t x‖ ≤ 1)
    (h₂ : 2 * |energyPair (pace.L d γ₁ N n)
      (rescaledVelocity (pace.B N n) (pace.L d γ₁ N n) (projectVelocity W) t) (projectVelocity Z t)| +
      physicalEnergy (pace.L d γ₁ N n)⁻¹ (projectVelocity Z t) ≤ C * pace.B N n ^ (-θ)) :
    let l := pace.L d γ₁ N n; let a := pace.δ d γ₁ N n; let b := pace.B N n; let q := η b γ₁
    let M := gridWaveInput l Q w b q (energyAt E b a) (gapAt E (projectVelocity W) b a) z k₀ X
    gap (E (timeUnit b l * t)) (a * q)
      (∫ x, ‖(U b l • (rescaledVelocity b l (projectVelocity W) t + projectVelocity Z t +
        projectVelocity M t)) x‖ ^ 2 ∂dx) := by
  let ctx : Pace.StepContext pace d γ₁ γ₂ N n := ⟨hd⟩
  have hl' : ctx.l ≤ d / ctx.b :=
    div_le_div_of_nonneg_right (pace.δ_le_start hd γ₁_pos.le N n) ctx.b_pos.le
  have he' (s r : ℝ) := (he s r).trans (mul_le_mul_of_nonneg_right (small_sqrt hη) (abs_nonneg _))
  have hdu : divergenceX (rescaledVelocity ctx.b ctx.l (projectVelocity W) t) = 0 := by
    rw [rescale_project h.trace.smooth]
    exact divergenceX_leray ((h.trace.rescale ctx.b_pos ctx.l_pos).smooth t)
  have hy₀ : energyTime E ctx.b ctx.a t ≤ 2 * ctx.q₁ → projectVelocity Z t = 0 := fun ht => by
    unfold projectVelocity; rw [(hZ.localAt t).1 ht, leray_null]
  refine hz.gap_at ctx.b_ge_one ctx.l_pos ctx.b_mul_l hl' hk hw hs hgap hT hη he' g.energy_gap rfl
    ((h.trace.leray.rescale ctx.b_pos ctx.l_pos).smooth t)
    (equivariant_scale (equivariant_leray (h.trace.smooth _) (h.equiv _)) _) hdu
    (smooth_leray (hZ.trace.smooth t)) (equivariant_leray (hZ.trace.smooth _) (hZ.localAt t).2.1)
    (divergenceX_leray (hZ.trace.smooth _)) hy₀ h₂ hsep hF (priorCoreCost_pos Q).le zero_le_one
    ?_ hbudget
  rw [hsplit]
  exact ho.open_core hd hxy hV hy

private theorem eventual_grid_gap {P : ℝ} {A : ℝ≥0}
    (hd : 0 < d) (Q : ℝ) (hE : LipschitzWith A E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hF : 0 ≤ F) (hP : 0 ≤ P) (j : ℕ) (hj : (j : ℝ) ≤ 13) (hC : 0 ≤ C) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, GridGapAt pace d Q F P C θ T E j N n k := by
  filter_upwards [eventual_grid_geometry (pace := pace) d Q, eventual_gap_budget (pace := pace) Q hd.le hF hC hθ,
    pace.eventual_laplace_factor Q hP j hj, pace.eventually_η_small γ₁_pos,
    pace.eventually_scaled_lip hE hd γ₁_pos.le (by linarith [γ₁_lt_one_seventh])] with N hgeo hbudget hLap hη he
  intro n k κ I level A r K ξ Y c t r₀ W H Z H₀ V G w k₀ l a b D J q v u y z X M
    h g hz hZ ho hsplit hw hk hsep hxy hV hy h₁ h₂
  obtain ⟨hs, hgap⟩ := hgeo n
  exact ⟨grid_laplace_step pace hd Q h g hw hk hs (smooth_leray (hZ.trace.smooth t)) h₁ (hLap n),
    grid_energy_gap_step pace hd Q hT hF hs hgap (hη n) (he n) (hbudget n)
      h g hz hZ ho hsplit hw hk hsep hxy hV hy h₂⟩

end

/-!
## Grid Advance

Inductive grid advancement step. Each time slice may witness separation against its own
finite set of prior Hill vortex cores without splicing index sets across window transitions.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {d Q F H P C C₀ T θ : ℝ} {E : ℝ → ℝ}

/-! Time-slice separation between the prior core decomposition and active new grid orbits. -/
@[expose] def PriorSeparatedAt {ι : Type} {J : Finset ℤ} (d Q : ℝ) (N n : ℕ)
    (z : ↥J → OptionSpace ι) (X : GridIndex J → ℝ → Vec) (t : ℝ) (u v : Slice) : Prop :=
  ∃ (κ : Type) (I : Finset κ) (level : κ → Fin n) (r A : κ → ℝ)
      (K : κ → Hill.Kernel) (ξ : κ → Vec) (Y : κ → Torus),
    PriorSmallAt pace d Q N n I level r A K ξ ∧
    u = v + ∑ i ∈ I, A i • profile (pace.L d γ₁ N n) (r i) (K i) (ξ i) (Y i) ∧
    ∀ p ∈ copies (openOrbits (pace.B N n) z t), ∀ i ∈ I,
      pace.L d γ₁ N n * separation (pace.B N n) ≤ flatDist (gridCopyPos (pace.L d γ₁ N n) X t p) (Y i)

theorem eventual_grid_drift (hF : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      4*τ (pace.B N n)/3*(F * pace.B N n^driftVelExp) ≤ separation (pace.B N n) := by
  filter_upwards [drift_small (pace := pace) (by positivity : 0 ≤ 4*F/3) 0] with N h
  intro n
  refine le_trans (le_of_eq ?_) (h n).le
  rw [Real.rpow_zero]
  ring

private abbrev GridAdvanceAt (hd : 0 < d) (Q c C F H P C₀ T θ : ℝ) (E : ℝ → ℝ) (j N n k : ℕ)
    (α β ℓ : ℝ) : Prop :=
  ∀ {W Y Z H₀ V : Velocity} {G : ℝ → Residual} {w : Fin (k + 1) → ℝ} {K : Hill.Kernel},
    let l := pace.L d γ₁ N n; let a := pace.δ d γ₁ N n; let b := pace.B N n; let D := 1 / l
    let J := timeCells (T / spacing b a); let q := η b γ₁
    let e := energyAt E b a; let g := gapAt E (projectVelocity W) b a
    let u := rescaledVelocity b l (projectVelocity W); let u' := rescaledSlope b l (projectVelocity Y)
    let y := projectVelocity Z; let U := amplitudePrice C
    ∀ {z : ↥J → OptionSpace (Fin (k + 1))} {X : GridIndex J → ℝ → Vec},
    let μ := impulseSum (fun i : ↥J => rawCell D b Q q w e g i) z
    let M := gridWaveInput l Q w b q e g z K X; let M' := gridWaveRate l Q w b q e g z K X V
    LocatedInput n E c a W Y →
    PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) G →
    (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
    SupportedOptions e z → (∀ i, η b γ₂ ≤ w i) → K.rOut ≤ 1 / b ^ 4 →
    ∀ hℓ : η b γ₂ ≤ ℓ, ℓ ≤ 2 * η b γ₂ →
    Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β →
    LayerTrace n E c b a D 17 (2 * q) Z H₀ → LayerTrace n E c b a D 10 (6 * q) M M' →
    (∀ t ∈ Icc α β, SmoothSlice (V t) ∧ divergenceX (V t) = 0) →
    (∀ t ∈ Icc α β, ∀ x, ‖V t x‖ ≤ F * b ^ driftVelExp) →
    (∀ t ∈ Icc α β, ∀ x, ‖spatialGradient D (V t) x‖ ≤ H * b ^ driftGradExp) →
    (∀ t ∈ Icc α β, GridSeparated l b z X t) →
    (∀ t ∈ Icc α β, PriorSeparatedAt pace d Q N n z X t (u t) (V t)) →
    (∀ t ∈ Icc α β, ∀ i ∈ openOrbits b z t,
      dist (gridCenter D Q w b q e g z i t) (X i t) ≤ ℓ + 4 * τ b / 3 * (F * b ^ driftVelExp)) →
    (∀ t ∈ Icc α β, ∀ x, ‖y t x‖ + ‖spatialGradient D (y t) x‖ ≤ 1) →
    (∀ t ∈ Icc α β, physicalL1 D (physicalLaplace D (y t)) ≤ P * m N n ^ j * √b) →
    (∀ t ∈ Icc α β, 2 * |energyPair l (u t) (y t)| + physicalEnergy l⁻¹ (y t) ≤ C₀ * b ^ (-θ)) →
    (∀ᵐ t ∂volume.restrict (Icc α β),
      CorrectedStep D (√b)⁻¹
        (div_pos ((η_pos (pace.B_pos N n) γ₂).trans_le hℓ) (one_div_pos.mpr (pace.L_pos hd γ₁ N n)))
        (u t) (y t) (u' t + projectVelocity H₀ t) (μ t)
        ((switchForceBase U + 1) * m N n ^ shellExp) ((switchStressBase U + 1) * m N n ^ 4 * η b γ₂)) →
    let I := rescaledVelocity b l W + Z + M; let J' := rescaledSlope b l Y + H₀ + M'
    let W' := restoreVelocity b l I; let Y' := restoreSlope b l J'
    let G' := restoreResidual b l (traceResidual D (√b)⁻¹ I J')
    LocatedInput (n + 1) E c (pace.δ d γ₁ N (n + 1)) W' Y' ∧
      PhysicalBounds E (pace.B N (n + 1)) (pace.δ d γ₁ N (n + 1)) (pace.ρ N (n + 1))
        (projectVelocity W') (projectVelocity Y') G' ∧
      projectVelocity W' = projectVelocity W + restoreVelocity b l (y + projectVelocity M)

private theorem grid_advance_at {A : ℝ≥0} {c : ℝ} {j N n k : ℕ} {α β ℓ : ℝ}
    (hd : 0 < d) (Q : ℝ) (hE : LipschitzWith A E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (heq : GridEquationAt pace hd Q F H (amplitudePrice C) N n)
    (hgap : GridGapAt pace d Q F P C₀ θ T E j N n k)
    (hdrift : 4 * τ (pace.B N n) / 3 * (F * pace.B N n ^ driftVelExp) ≤ separation (pace.B N n))
    (hη : η (pace.B N n) γ₁ ≤ 1 / 16)
    (he : ∀ s t, |energyAt E (pace.B N n) (pace.δ d γ₁ N n) s -
        energyAt E (pace.B N n) (pace.δ d γ₁ N n) t| ≤ √(η (pace.B N n) γ₁) * |s - t|) :
    GridAdvanceAt pace hd Q c C F H P C₀ T θ E j N n k α β ℓ := by
  intro W Y Z H₀ V G w K l a b D J q e g u u' y U z X μ M M'
    h hphys hpeak hz hw hk hℓ hℓ' hwin hZ hM hV h₀ h₁ hsep ho hmove hy hyLap hyEnergy hstep
  let ctx : Pace.StepContext pace d γ₁ γ₂ N n := ⟨hd⟩
  have hw₀ (i) := ctx.q₂_pos.trans_le (hw i)
  have hg (s) : g s ≤ 10 := (gapAt_mem ctx.a_pos hphys.energy_gap s).2.1
  have he₀ (s t : ℝ) := (he s t).trans (mul_le_mul_of_nonneg_right (small_sqrt hη) (abs_nonneg _))
  have hg₀ := h.gap_rate hphys ctx.b_pos ctx.l_pos ctx.b_mul_l hC hη ctx.ρ_pos.le ctx.ρ_le_one
    hE.continuous he hpeak
  have hy₀ (t) (ht : t ∈ Icc α β) (x) : ‖y t x‖ ≤ 1 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hy t ht x)
  have hy₁ (t) (ht : t ∈ Icc α β) (x) : ‖spatialGradient D (y t) x‖ ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hy t ht x)
  rw [pace.δ_succ]
  refine h.next_bounds ctx.b_pos ctx.l_pos ctx.b_mul_l hc ctx.q₁_pos
    (mul_le_of_le_one_right zero_le_two (η_le_one ctx.b_ge_one γ₁_pos.le))
    (by positivity) hT hwin hZ hM ?_ ?_
  · filter_upwards [hstep, ae_restrict_mem measurableSet_Icc] with t hcorrect ht
    obtain ⟨κ, I, level, r, A, K', ξ, Y', hsmall, hsplit, hxy⟩ := ho t ht
    exact heq (V := V) (e := e) hsmall hsplit hw ctx.q₁_pos hg hk hℓ hℓ'
      (hsep t ht) hxy (fun i hi => (hmove t ht i hi).trans (add_le_add_right hdrift ℓ))
      (fun i => cellAmp_uniform hw₀ ctx.b_pos ctx.a_pos hη hphys.energy_gap he hg₀ Q i (kind (z i).1))
      (hz.nominal_le ctx.b_pos ctx.a_pos hw₀ Q hT hη he₀ hphys.energy_gap t)
      (hV t ht).1 (hV t ht).2 (h₀ t ht) (h₁ t ht) (hy₀ t ht) (hy₁ t ht) hcorrect
  · intro t ht
    obtain ⟨κ, I, level, r, A, K', ξ, Y', hsmall, hsplit, hxy⟩ := ho t ht
    exact hgap h hphys hz hZ hsmall hsplit hw hk (hsep t ht) hxy (h₀ t ht) (hy₀ t ht)
      (hyLap t ht) (hyEnergy t ht)

private theorem eventual_grid_advance {A : ℝ≥0} {c : ℝ}
    (hd : 0 < d) (Q : ℝ) (hE : LipschitzWith A E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hP : 0 ≤ P) (j : ℕ) (hj : (j : ℝ) ≤ 13) (hC₀ : 0 ≤ C₀) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β ℓ : ℝ,
      GridAdvanceAt pace hd Q c C F H P C₀ T θ E j N n k α β ℓ := by
  filter_upwards [eventual_grid_equation (pace := pace) hd Q (amplitudePrice_nonneg hC) hF hH,
    eventual_grid_gap (pace := pace) hd Q hE hT hF hP j hj hC₀ hθ, eventual_grid_drift (pace := pace) hF,
    pace.eventually_η_small γ₁_pos, pace.eventually_scaled_lip hE hd γ₁_pos.le (by linarith [γ₁_lt_one_seventh])]
    with N heq hgap hdrift hη he
  intro n k α β ℓ
  exact grid_advance_at pace hd Q hE hT hc hC (heq n) (hgap n k) (hdrift n) (hη n) (he n)

end

/-!
## Grid Correction Trace

Realized primitive and derivative of the band-limited time correction. The derivative on the interval is extended by zero for the full-time update.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {N n k : ℕ} {E : ℝ → ℝ} {c T κ D α β ρ₀ P Q J U : ℝ}
    {hD : 0 < D} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D (wavelength D k) → Velocity}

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
  have hb := pace.B_pos N n
  have ha := pace.δ_pos (start_pos hE) γ₁ N n
  have hq := η_pos hb γ₁
  obtain ⟨h₀,h₁⟩ := extendedRadius_step (pace := pace) hE hc hsmall γ₁_pos.le N n
  rw [step_domain (pace := pace)]
  exact localInput_trace (D := b/a) (n := n) M hb ha hq (fun t => h₀.trans_le (h₁ t).1)
    (fun t => (h₁ t).2.1.trans (h₁ t).2.2.le) hbound hwin hab (h.trace_total hX)
    (fun t ht => equivariant_sum (he t ht))

omit [CriticalNS.Scale.Exponents] in
private theorem project_extendZero_on {σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}
    (M : MovingCut α β σ R R' χ ψ) (u u' : Velocity) {t : ℝ} (ht : t ∈ Icc α β) :
    projectVelocity (extendZero α β (M.slope u u')) t = M.projectedSlope u u' t := by
  rw [projectVelocity,extendZero_on ht]
  rfl

private theorem correction_laplace_nonneg (hU : 0 ≤ U) (hκ : κ < 1/4) :
    0 ≤ laplaceMain (oneScale (timeInputCost U 2) hκ) + 1 := by
  have hm := massJetBase_nonneg
  have hY : 0 ≤ oneScale (timeInputCost U 2) hκ :=
    mul_nonneg (oneFactor_nonneg hκ) (timeInputCost_nonneg hU zero_le_two)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ := γ₁_pos.trans γ₁_lt_γ₂
  unfold laplaceMain
  positivity

end

/-!
## Grid Wave Layer

Orbits generated by the center equation simultaneously provide full-time derivatives and support for the current step, together with the prior-wave data needed at subsequent steps.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {E : ℝ → ℝ} {K : ℝ≥0} {b c T F C d : ℝ}

private theorem grid_drift_speed (hb : 1 ≤ b) (h : 4 * τ b/3 * F ≤ separation b) :
    F ≤ b^(3/2:ℝ) := by
  have hb₀ := zero_lt_one.trans_le hb
  have hh : τ b * F ≤ 1 := by
    have hs : separation b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb
      (by unfold separationExp; linarith [σ_pos])
    linarith
  rw [τ_rpow hb₀, Real.rpow_neg hb₀.le,← div_eq_inv_mul,div_le_iff₀
    (Real.rpow_pos_of_pos hb₀ _),one_mul] at hh
  exact hh

private abbrev GridLayerAt (E : ℝ → ℝ) (c T d Q C F : ℝ) (N n k : ℕ) : Prop :=
  ∀ {ℓ : ℝ} {W Y V : Velocity} {G : ℝ → Residual}
    {old : Fin n → SavedWave} {w : Fin (k + 1) → ℝ} {K₀ : Hill.Kernel},
    let l := pace.L d γ₁ N n; let a := pace.δ d γ₁ N n; let b := pace.B N n; let D := 1 / l
    let J := timeCells (T / spacing b a); let q := η b γ₁
    let e := energyAt E b a; let g := gapAt E (projectVelocity W) b a
    ∀ {z : ↥J → OptionSpace (Fin (k + 1))} {X : GridIndex J → ℝ → Vec},
    let M := gridWaveInput l Q w b q e g z K₀ X; let M' := gridWaveRate l Q w b q e g z K₀ X V
    let wave : SavedWave := ⟨J, k, w, z, q, e, g, K₀, X⟩
    LocatedInput n E c a W Y →
    PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) G →
    (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
    SupportedOptions e z → (∀ i, η b γ₂ ≤ w i) → K₀.rOut ≤ 1 →
    (∀ g y, K₀.normed volume (rotate g y) = K₀.normed volume y) →
    (∀ i, D * flatDist (anchor (z i).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i)) 7) →
    (∀ t, Equivariant (V t)) → (∀ t x, ‖V t x‖ ≤ F * b ^ driftVelExp) →
    ℓ ≤ 2 * η b γ₂ → Prior.Motion pace old d γ₁ N Q w q e g z V ℓ X →
    LayerTrace n E c b a D 10 (6 * q) M M' ∧ wave.Valid Q b l ∧
    ∀ t, ∀ i ∈ openOrbits b z t,
      dist (gridCenter D Q w b q e g z i t) (X i t) ≤ ℓ + 4 * τ b / 3 * (F * b ^ driftVelExp)

private theorem grid_layer_at {N n k : ℕ} (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1) (hd : 0 < d) (Q : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hgeo : 100 * (d * gridRadiusUpper Q) ≤ pace.B N n ^ (2 - γ₂ / 3))
    (hdrift : 4 * τ (pace.B N n) / 3 * (F * pace.B N n ^ driftVelExp) ≤ separation (pace.B N n))
    (ht : windowRate K (pace.B N n) (pace.δ d γ₁ N n) γ₁ < zeta n / 20 ∧
      ∀ t, 2 * η (pace.B N n) γ₁ ≤ energyTime E (pace.B N n) (pace.δ d γ₁ N n) t →
        travelBudget Q ≤ 117 / 40 * (zeta n * shellRadius E c (pace.B N n) (pace.δ d γ₁ N n) t))
    (hη : η (pace.B N n) γ₁ ≤ 1 / 16)
    (he : ∀ s t, |energyAt E (pace.B N n) (pace.δ d γ₁ N n) s -
        energyAt E (pace.B N n) (pace.δ d γ₁ N n) t| ≤ √(η (pace.B N n) γ₁) * |s - t|) :
    GridLayerAt pace E c T d Q C F N n k := by
  intro ℓ W Y V G old w K₀ l a b D J q e g z X M M' wave
    h hphys hpeak hz hw hk hrot hbase heV hV hℓ hmotion
  let ctx : Pace.StepContext pace d γ₁ γ₂ N n := ⟨hd⟩
  have hw₀ (i) := ctx.q₂_pos.trans_le (hw i)
  have hg (s) : g s ≤ 10 := (gapAt_mem ctx.a_pos hphys.energy_gap s).2.1
  have he₀ (s t : ℝ) := (he s t).trans (mul_le_mul_of_nonneg_right (small_sqrt hη) (abs_nonneg _))
  have hg₀ := h.gap_rate hphys ctx.b_pos ctx.l_pos ctx.b_mul_l hC hη ctx.ρ_pos.le ctx.ρ_le_one
    hK.continuous he hpeak
  have hamp := gridAmplitude_uniform ctx.b_pos ctx.a_pos hw₀ hη hphys.energy_gap he hg₀ Q z
  have hA (i : GridIndex J) : ContinuousOn (gridAmplitude Q w b q e g z i) (gridWindow b i) :=
    (hamp i).continuous.continuousOn
  have hdist := fun t i hi => hmotion.displacement (t := t) hA hV (i := i) hi
  obtain ⟨y, hy, hx, _⟩ := hmotion
  have hvalid : wave.Valid Q b l := SavedWave.valid_of_motion (w := wave) ctx.b_pos hw₀ ctx.q₁_pos
    hg hk hrot (grid_radius_uniform (pace := pace) hd hw hgeo)
    (fun i _ => (hamp i).continuous) (fun i hi => (hx i hi).2)
    (fun t x => (hV t x).trans (grid_drift_speed ctx.b_ge_one hdrift))
  refine ⟨⟨gridWaveInput_trace ctx.b_pos ctx.l_pos hw₀ (fun i hi => hvalid.support ctx.b_pos ctx.l_pos hi)
      heV (fun i hi => (hx i hi).2) (fun i hi => ⟨_, hvalid.speed i hi⟩) (fun i _ => ⟨_, hamp i⟩),
    fun t => ?_⟩, hvalid, hdist⟩
  have hlow := fun hh => hz.low_amplitude ctx.b_pos ctx.a_pos hw₀ hT hη he₀ hphys.energy_gap (t := t) hh Q
  have hX (i) (hi : i ∈ selectedOrbits z) :
      X i (gridStart b i) = gridCenter D Q w b q e g z i (gridStart b i) + y i ∧
      CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q w b q e g z i) (gridDir z i) (X i) := by
    simpa only [D, one_div, inv_inv] using hx i hi
  have hh := grid_input_local hE.nonneg hK hc ctx.b_ge_one ctx.a_pos (one_div_pos.mpr ctx.l_pos)
    ht.1 hw hg hA hlow hbase (ht.2 t) hk hrot hℓ hy (by positivity) hdrift hX (fun _ _ s _ => hV s _)
  simpa only [M, D, one_div, inv_inv, ctx, Pace.StepContext.b, Pace.StepContext.a,
    Pace.StepContext.l, q] using hh

private theorem eventual_grid_layer (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1) (hd : 0 < d) (Q : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, GridLayerAt pace E c T d Q C F N n k := by
  filter_upwards [eventual_grid_geometry (pace := pace) d Q, eventual_grid_drift (pace := pace) hF,
    travelBudget_eventual (pace := pace) hE.nonneg K hc hd Q, pace.eventually_η_small γ₁_pos,
    pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_seventh])]
    with N hgeo hdrift ht hη he
  intro n k
  exact grid_layer_at pace hE hK hc hT hd Q hC hF (hgeo n).1 (hdrift n) (ht n) (hη n) (he n)

end

/-!
## Prior Separation

Restrict orbit avoidance to those prior pulses that genuinely participate in far-field estimates at each instant.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
variable {ι : Type} {z : ↥J → OptionSpace ι} {e G E : ℝ → ℝ}
    {D a c ℓ M : ℝ} {u : ι → ℝ} {V : Velocity} {w : Fin n → SavedWave}

variable {X : GridIndex J → ℝ → Vec}

namespace Prior

private theorem Motion.clear_active {pace : Pace} (h : Motion pace w d g N Q u M e G z V ℓ X)
    (hd : 0 < d) {p : GridCopy J} (hp : p ∈ copies (openOrbits (pace.B N n) z t))
    {j : Copy w} (hj : j ∈ active pace w Q d g N t) :
    pace.L d g N n * separation (pace.B N n) ≤
      flatDist (gridCopyPos (pace.L d g N n) X t p) (currentCenter pace w d g N t j) := by
  obtain ⟨_,_,_,hc⟩ := h
  obtain ⟨hi,ht⟩ := mem_openOrbits.mp (copies_mem.mp hp)
  obtain ⟨hrep,hwin⟩ := active_mem (pace := pace) hj
  have ha : repOf j ∈ all w := mem_all.mpr hrep
  have ho : t ∈ tickWindow (space pace d g N n j.1) j.2.1.1.val :=
    (priorWindow_iff (j := j.2.1) (pace.B_pos N j.1) (pace.B_pos N n)
      (pace.L_pos hd g N j.1) (pace.L_pos hd g N n)).mpr hwin
  obtain ⟨hmem,hI⟩ := mem_meetings (pace := pace) (N := N) (d := d) (g := g) ha ht ho
  exact hc.2.2 p.1 hi (repOf j) hmem t hI p.2 j.2.2

private theorem Motion.prior_separated {pace : Pace} (h : Motion pace w d γ₁ N Q u M e G z V ℓ X)
    (hw : Valid pace w Q d γ₁ N) (hd : 0 < d) {v : Slice}
    (he : v = V t + smallField pace w Q d γ₁ N t) :
    PriorSeparatedAt pace d Q N n z X t v (V t) :=
  ⟨Copy w, narrow pace w Q d γ₁ N t, Sigma.fst, currentRadius pace w Q d γ₁ N,
    currentAmplitude pace w Q d γ₁ N t, currentKernel w, currentAxis w,
    currentCenter pace w d γ₁ N t, hw.small hd t, he,
    fun _ hp _ hi => h.clear_active hd hp (Finset.mem_filter.mp hi).1⟩

end Prior

end

/-!
## Prior Correction

Rescale prior-generation corrections back to current units: velocity scales by α, and first spatial derivatives scale by α/Λ.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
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
  simp only [rescaledVelocity,restoreVelocity,pullOld,pullVelocity,ratio,clockRatio,
    factor,div_eq_mul_inv,smul_smul]
  rw [mul_comm _ (U (pace.B N j) _),← mul_assoc,mul_comm _ (timeUnit (pace.B N n) _)]

private theorem prior_gradient (h : SmoothSlice (Z (ratio pace d g N n j*t))) (hd : 0 < d)
    (x : Torus) :
    spatialGradient (1/pace.L d g N n) (pullOld pace d g N n j Z t) x =
      (factor pace d g N n j / (pace.L d g N j / pace.L d g N n)) •
        spatialGradient (1/pace.L d g N j) (Z (ratio pace d g N n j*t)) x := by
  rw [pullOld,pullVelocity,spatialGradient_smul h]
  simp only [spatialGradient,one_div,inv_inv,smul_smul]
  congr 1
  have hj := pace.L_pos hd g N j
  have hn := pace.L_pos hd g N n
  field_simp

end Prior
namespace Prior
variable {w : Fin n → SavedWave} {Z : Velocity} {D : ℝ} {j : ℕ}

private theorem GoodCorrection.pull_bound {pace : Pace} (h : GoodCorrection (1/pace.L d g N j) Z)
    (hd : 0 < d) (n : ℕ) (t : ℝ) (x : Torus) :
    ‖pullOld pace d g N n j Z t x‖ ≤ factor pace d g N n j ∧
    ‖spatialGradient (1/pace.L d g N n) (pullOld pace d g N n j Z t) x‖ ≤
      factor pace d g N n j / (pace.L d g N j / pace.L d g N n) := by
  have hj := pace.L_pos hd g N j
  have hn := pace.L_pos hd g N n
  have ha : 0 < factor pace d g N n j :=
    div_pos (U_pos (pace.B_pos N j) hj) (U_pos (pace.B_pos N n) hn)
  constructor
  · rw [pullOld,pullVelocity,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (h.top _ x)
  · rw [prior_gradient (pace := pace) (h.smooth _) hd,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos ha (div_pos hj hn))]
    exact mul_le_of_le_one_right (by positivity) (h.grad _ x)

private theorem GoodCorrection.pull_ratio {pace : Pace} (h : GoodCorrection (1/pace.L d g N j) Z)
    (hd : 0 < d) (hg : 0 ≤ g) (hj : j ≤ n) (t : ℝ) (x : Torus) :
    ‖pullOld pace d g N n j Z t x‖ ≤ pace.B N j / pace.B N n ∧
    ‖spatialGradient (1/pace.L d g N n) (pullOld pace d g N n j Z t) x‖ ≤ pace.B N j / pace.B N n := by
  obtain ⟨h₀,h₁⟩ := h.pull_bound hd n t x
  have h₀' := pace.earlier_jet (N := N) hd hg hj 0
  have h₁' := pace.earlier_jet (N := N) hd hg hj 1
  refine ⟨h₀.trans ?_, h₁.trans ?_⟩
  · simpa only [factor,pow_zero,div_one] using h₀'.2.1.trans h₀'.2.2
  · simpa only [factor,pow_one] using h₁'.2.1.trans h₁'.2.2

end Prior

end

/-!
## Grid Corrected Advance

Single-step update combining the time correction and new wave. Fix the selection and two error sources first, then supply the centers and time correction.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {p κ ρ₀ c C T F H : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

private theorem LayerTrace.goodCorrection {n : ℕ} {b a D i q : ℝ} {W Y : Velocity}
    (h : LayerTrace n E c b a D i q W Y)
    (ht : ∀ t x x', ‖projectVelocity W t x‖ + ‖spatialGradient D (projectVelocity W t) x'‖ ≤ 1) :
    Prior.GoodCorrection D (projectVelocity W) := by
  refine ⟨h.trace.leray.smooth,?_,fun t => equivariant_leray (h.trace.smooth t) (h.localAt t).2.1,
    fun t => divergenceX_leray (h.trace.smooth t),?_,?_⟩
  · exact fun x => h.trace.leray.continuous.comp
      (continuous_id.prodMk (continuous_const (y := x)))
  · exact fun t x => (le_add_of_nonneg_right (norm_nonneg _)).trans (ht t x x)
  · exact fun t x => (le_add_of_nonneg_left (norm_nonneg _)).trans (ht t x x)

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

omit [CriticalNS.Scale.Exponents] in
private theorem SavedWave.Valid.project_gridWaveInput {w : SavedWave} {Q b l : ℝ}
    (hv : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (hw : ∀ i, 0 < w.d i) :
    projectVelocity (gridWaveInput l Q w.d b w.m₀ w.e w.G w.z w.K w.path) = w.wave Q b l :=
  funext fun _ => gridWaveInput_project hb hl hw fun _ hi => hv.support hb hl hi

omit [CriticalNS.Scale.Exponents] in
private theorem correctedStep_extendZero {D ν r A S σ α β : ℝ} {R R' : ℝ → ℝ}
    {χ ψ : ℝ → Torus → ℝ} {M : MovingCut α β σ R R' χ ψ}
    {v v' u u' : Velocity} {μ : ℝ → Residual} (hh : 0 < r)
    (hstep : ∀ᵐ t ∂volume.restrict (Icc α β),
      CorrectedStep D ν hh (v t) (M.projected u t) (v' t + M.projectedSlope u u' t) (μ t) A S) :
    ∀ᵐ t ∂volume.restrict (Icc α β),
      CorrectedStep D ν hh (v t) (projectVelocity (M.localInput u) t)
        (v' t + projectVelocity (extendZero α β (M.slope u u')) t) (μ t) A S := by
  filter_upwards [hstep, ae_restrict_mem measurableSet_Icc] with t ht htm
  rw [project_extendZero_on M u u' htm]
  exact ht

theorem eventual_grid_corrected (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, GridCorrectedAt pace E c T C F H p κ ρ₀ hE hc hsmall hκ N := by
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
  obtain ⟨hM, hvalid, hmove⟩ := hlayer n j h hphys hpeak hz hw'
    (kernel_radius_le_one (pace.B_ge_one N n) hk) hrot hbase heV h₀ hℓ'.le hmotion
  have hproj : projectVelocity M₀ = wave.wave 2 b l :=
    hvalid.project_gridWaveInput (pace.B_pos N n) (pace.L_pos hd γ₁ N n) (gridBand_pos hd₀ j)
  have henergy := hcost n k α β hℓ hℓ'.le hwin h hphys Z
  have hZ := correction_trace (pace := pace) hE hc hsmall hbound hwin hab Z hS heR
  have ht := htop n k α β hℓ hℓ'.le hwin Z
  have hΔ := hlap n k α β hℓ hℓ'.le hwin Z
  have hstep := hcorrect n k j d₀ α β hℓ hℓ' hd₀ hab h hphys hpeak hz hbase heF hf hs Z hS heR heZ
  obtain ⟨h', g', hp'⟩ := hnext n j α β ℓ h hphys hpeak hz hw' hk hℓ hℓ'.le
    hwin hZ hM (fun t _ => hV t) (fun t _ => h₀ t) (fun t _ => h₁ t)
    (fun t _ => hmotion.separated t) (fun t _ => hmotion.prior_separated hold hd (hsplit t))
    (fun t _ => hmove t) (fun t _ x => (ht t x x).2.2) (fun t _ => (hΔ t).2) (fun t _ => henergy t)
    (correctedStep_extendZero _ hstep)
  exact ⟨h', g', hp', hvalid, hproj, hM, hZ, hZ.goodCorrection (fun t x x' => (ht t x x').2.2)⟩

end

/-!
## Grid Peak Step

Physical peak at positive-energy times. The one-step conclusion requires only E(t) to reach the current energy scale δ, after which δ converges to zero.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {d b l a C Q T t : ℝ} {N n : ℕ} {E : ℝ → ℝ} {u v : Velocity}
    {K : Hill.Kernel} {k : ℕ} {w : Fin (k+1) → ℝ}

/-! Above the given step energy threshold, the increment at every such time attains the prescribed height on a full core. -/
@[expose] def StepPeak (d : ℝ) (N n : ℕ) (E : ℝ → ℝ) (w : Velocity) : Prop :=
  ∀ t, pace.δ d γ₁ N n ≤ E t → ∃ y : Torus, ∀ x, flatDist x y ≤ pace.coreRadius d γ₁ N n →
    coreFactor * pace.peakLevel d γ₁ N n ≤ ‖w t x‖

omit [CriticalNS.Scale.Exponents] in
private theorem peak_grid_time (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) :
    (timeUnit b l)⁻¹ * t = τ b * (t / spacing b a) := by
  subst a
  rw [← time_spacing hb hl]
  have h := τ_pos hb
  have g := timeUnit_pos hb hl
  field_simp

private theorem restored_grid_peak
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    {X : GridIndex (timeCells (T/spacing b a)) → ℝ → Vec}
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b*l = a) (hw : ∀ i, 0 < w i)
    (hk : K.rOut ≤ 1/4) (hr : ∀ i ∈ selectedOrbits z, l*gridRadius Q w b z i ≤ 1/100)
    (hf : √3 * greenCost 0 * (l/b)^3 ≤ 1/4) (hη : η b γ₁ ≤ 1/16)
    (hsize : 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hg : ∀ s, gap (E s) a (energy v s))
    (hsep : ∀ s, GridSeparated l b z X s) (hu : ∀ s x, ‖u s x‖ ≤ 1)
    (ht : a ≤ E t) :
    let W := gridWave l Q w b (η b γ₁) (energyAt E b a) (gapAt E v b a) z K X
    ∃ j : ↥(timeCells (T/spacing b a)), ∀ x,
      flatDist x (scaledWrap l (X (j,true) ((timeUnit b l)⁻¹*t))) ≤ l/b/4 →
      coreFactor * (b^2/l) ≤ ‖restoreVelocity b l (u + W) t x‖ := by
  have hb₀ := zero_lt_one.trans_le hb
  have ha : 0 < a := heq ▸ mul_pos hb₀ hl
  have hσ := spacing_pos hb₀ ha
  let s := t / spacing b a
  have he : 1 ≤ energyAt E b a s := by
    rw [energyAt,show spacing b a * s = t from mul_div_cancel₀ _ hσ.ne']
    exact (one_le_div ha).mpr ht
  have hj : adjacent s ⊆ timeCells (T/spacing b a) := by
    rw [timeCells_eq]
    exact grid_covers hσ ((hT t (ha.trans_le ht).ne').trans (by linarith))
  obtain ⟨j,_,_,h⟩ := grid_peak_copy hb hl hw (fun s => (gapAt_mem ha hg s).2.1)
    hk hr hf hη he (gapAt_mem ha hg s).1 hj (hsep _) (hu _) hsize
  intro W
  refine ⟨j,fun x hx => ?_⟩
  rw [peak_grid_time hb₀ hl heq] at hx
  rw [restoreVelocity,pullVelocity,peak_grid_time hb₀ hl heq]
  exact h x hx

private theorem eventual_peak_threshold (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      1/b^4 ≤ 1/4 ∧ √3 * greenCost 0 * (l/b)^3 ≤ 1/4 ∧
        η b γ₁ ≤ 1/16 ∧ 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b := by
  have h : ∀ᶠ b : ℝ in atTop, 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b :=
    eventually_ge_atTop _
  filter_upwards [core_parameters (pace := pace) hd γ₁_pos.le (√3 * greenCost 0),
    pace.eventually_η_small γ₁_pos, pace.eventually_B h] with N h₀ h₁ h₂
  intro n b l
  obtain ⟨hb,hl,hc,_⟩ := h₀ n
  have h4 : (4:ℝ) ≤ b^4 := hb.trans
    (le_self_pow₀ (pace.B_ge_one N n) (by decide : (4:ℕ) ≠ 0))
  exact ⟨one_div_le_one_div_of_le (by norm_num) h4,
    comparison_small (pace.B_ge_one N n) (pace.L_pos hd γ₁ N n) hl
      (mul_nonneg (Real.sqrt_nonneg _) (greenCost_nonneg _)) hc,h₁ n,h₂ n⟩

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
  filter_upwards [eventual_peak_threshold (pace := pace) hd] with N hN
  intro n k u v K w b l a J z X wave hg hK hw hsep hu t ht
  obtain ⟨hk,hf,hη,hs⟩ := hN n
  obtain ⟨j,h⟩ := restored_grid_peak (w := w) (Q := Q) (pace.B_ge_one N n)
    (pace.L_pos hd γ₁ N n) (pace.B_mul_L d γ₁ N n) hw.bands (hK.trans hk)
    hw.small hf hη hs hT hg hsep hu.top ht
  exact ⟨_,h⟩

theorem hasPeaks_of_steps {W : ℕ → Velocity} (hd : 0 < d) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖W n t x‖ ≤ C * pace.peakLevel d γ₁ N n)
    (h : ∀ᶠ n in atTop, StepPeak pace d N n E (W n)) (ht : 0 < E t) :
    HasPeaks (pace.B N) (pace.L d γ₁ N) W t := by
  refine pace.hasPeaks_of_core hd γ₁_pos hC hw coreFactor_pos ?_
  filter_upwards [h,(pace.δ_tendsto hd γ₁_pos N).eventually_le_const ht] with n hn hs
  exact hn t hs

end

/-!
## Prior Drift

Rescaling and summation of corrections across generations. Unit bounds are merged first before combining with broad kernels from prior generations into the actual drift of the characteristic flow.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}

@[expose] def corrections (Z : Fin n → Velocity) (d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ j : Fin n, pullOld pace d g N n j (Z j) t

private theorem correction_sum_bound {F : Type*} [NormedAddCommGroup F] {v : Fin n → F}
    (h : ∀ j, ‖v j‖ ≤ pace.B N j / pace.B N n) :
    ‖∑ j, v j‖ ≤ 1 - pace.B N 0 / pace.B N n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => h j)).trans ?_)
  rw [Fin.sum_univ_eq_sum_range (fun i => pace.B N i / pace.B N n)]
  exact pace.earlier_ratio_precise _ _

private theorem corrections_good (h : ∀ j : Fin n, GoodCorrection (1/pace.L d g N j) (Z j))
    (hd : 0 < d) (hg : 0 ≤ g) :
    GoodCorrection (1/pace.L d g N n) (corrections pace Z d g N) := by
  have hs (t : ℝ) (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
      SmoothSlice (pullOld pace d g N n j (Z j) t) :=
    ((h j).smooth _).smul _
  have he : 1 - pace.B N 0 / pace.B N n ≤ 1 := sub_le_self _ (div_pos (pace.B_pos _ _) (pace.B_pos _ _)).le
  constructor
  · exact fun t => smoothSlice_sum _ (hs t)
  · intro x
    simp only [corrections,Finset.sum_apply,pullOld,pullVelocity,Pi.smul_apply]
    exact continuous_finsetSum _ fun j _ =>
      (((h j).continuous x).comp ((continuous_const (y := ratio pace d g N n j)).mul continuous_id)).const_smul
        (factor pace d g N n j)
  · intro t
    rw [corrections,equivariant_iff_push]
    intro a
    rw [push_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (equivariant_iff_push _).mp (equivariant_scale ((h j).equivariant _) _) a
  · intro t
    rw [corrections,divergenceX_finset (hs t)]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [pullOld,pullVelocity,divergenceX_smul ((h j).smooth _),(h j).div]
    funext x
    simp
  · intro t x
    rw [corrections,Finset.sum_apply]
    exact (correction_sum_bound (pace := pace) (fun j => ((h j).pull_ratio hd hg j.isLt.le t x).1)).trans he
  · intro t x
    rw [corrections,spatialGradient_finset (hs t),Finset.sum_apply]
    exact (correction_sum_bound (pace := pace) (fun j => ((h j).pull_ratio hd hg j.isLt.le t x).2)).trans he

end Prior
namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}

@[expose] def drift (w : Fin n → SavedWave) (Z : Fin n → Velocity)
    (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  corrections pace Z d g N t + broadField pace w Q d g N t

omit [CriticalNS.Scale.Exponents] in
private theorem grad_add {v u : Slice} (hv : SmoothSlice v) (hu : SmoothSlice u)
    (D : ℝ) (x : Torus) :
    spatialGradient D (v + u) x = spatialGradient D v x + spatialGradient D u x := by
  ext j
  simp only [spatialGradient_apply,partialSlice_add hv hu,Pi.add_apply,PiLp.add_apply,smul_add]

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
  refine ⟨fun x => (h.continuous x).add (hw.broad_continuous hd x),?_,
    fun t => gridEquivariant_add (h.equivariant t) (hw.broad_equivariant hd t),?_,?_⟩
  · intro t
    obtain ⟨hs,h₀,_⟩ := hw.broad hd t
    exact ⟨(h.smooth t).add hs,gridSolenoidal_add (h.smooth t) hs (h.div t) h₀⟩
  · intro t x
    rw [drift,Pi.add_apply,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h.top t x).trans (Real.one_le_rpow (pace.B_ge_one _ _)
        (by unfold driftVelExp; linarith [quarter_lt_ρ_s])))
      ((hw.broad hd t).2.2 x).1)
  · intro t x
    rw [drift,grad_add (h.smooth t) (hw.broad hd t).1,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h.grad t x).trans (Real.one_le_rpow (pace.B_ge_one _ _)
        (by unfold driftGradExp; linarith [quarter_lt_ρ_s])))
      ((hw.broad hd t).2.2 x).2)

end Prior

end

end CriticalNS.Scheme
