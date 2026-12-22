module

public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Iteration.AdvectionBands
public import CriticalNS.Iteration.DampedTime
public import CriticalNS.Iteration.GridOrbits
public import CriticalNS.Scales.Regimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Advection Scale Factors, Energy Pair Sums, and Active Impulse Bounds

Monograph chapter `CriticalNS.Iteration.AdvectionPrices` consolidating 10 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Set CriticalNS.Fourier
open scoped Real ContDiff NNReal RealInnerProductSpace

namespace CriticalNS.Fourier

/-!
## Advection Factors

Geometric and field constants in the advection term, retaining each power of m and the logarithm induced by the band depth.
-/

open Radial HarmonicMean Scale

variable {D R ℓ : ℝ} {N n : ℕ}

theorem adv_m_ge_one (hN : 2 ≤ N) (n : ℕ) : 1 ≤ m N n := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]

section
variable [CriticalNS.Scale.Exponents]

private theorem inv_zeta_scale (hN : 2 ≤ N) (n : ℕ) : (zeta n)⁻¹ ≤ zetaFactor * m N n ^ 2 := by
  have h := layerFactor_ref_scale hN n
  calc (zeta n)⁻¹ = 4 * layerFactor n 13 17 := by unfold layerFactor; field_simp; ring
    _ ≤ 4 * (refLayerScale * m N n ^ 2) := by gcongr
    _ = zetaFactor * m N n ^ 2 := by unfold refLayerScale zetaFactor; ring

@[expose] def advVelocityBase := innerVelocityFactor jetLeading * zetaFactor^3
@[expose] def advGradientBase := innerGradientFactor jetLeading * zetaFactor^4

private theorem advVelocityBase_nonneg : 0 ≤ advVelocityBase :=
  mul_nonneg (innerVelocityFactor_nonneg jetLeading_nonneg) (by positivity)

private theorem advVelocity_scale (hN : 2 ≤ N) (n : ℕ) :
    advVelocity n ≤ advVelocityBase * m N n ^ 6 := by
  have := innerVelocityFactor_nonneg jetLeading_nonneg
  rw [advVelocity, show advVelocityBase * m N n ^ 6 =
    innerVelocityFactor jetLeading * (zetaFactor * m N n ^ 2) ^ 3 by unfold advVelocityBase; ring]
  gcongr; exact inv_zeta_scale hN n

@[expose] def advOutsideBase (C : ℝ) :=
  (profileL2 weight * √zetaFactor ^ 3 + gradL2 weight * √zetaFactor ^ 5) * √C

private theorem advOutsideBase_nonneg (C : ℝ) : 0 ≤ advOutsideBase C := by
  have := profileL2_nonneg weight; have := gradL2_nonneg weight; unfold advOutsideBase; positivity

private theorem outerOldCost_scale (hN : 2 ≤ N) (n : ℕ) (C : ℝ) :
    outerOldCost n C ≤ advOutsideBase C * m N n ^ 5 := by
  have := profileL2_nonneg weight; have := gradL2_nonneg weight
  have h := inv_zeta_scale hN n
  have hs : (√(zeta n ^ 3))⁻¹ ≤ (√zetaFactor * m N n) ^ 3 := by
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
    rw [inv_pow, Real.sq_sqrt (by positivity), ← inv_pow, pow_right_comm, mul_pow,
      Real.sq_sqrt zetaFactor_pos.le]
    gcongr
  calc outerOldCost n C
      = (profileL2 weight + (zeta n)⁻¹ * gradL2 weight) * (√(zeta n ^ 3))⁻¹ * √C := by
        rw [outerOldCost, outerConstant, div_eq_mul_inv]
    _ ≤ (profileL2 weight * m N n ^ 2 + (zetaFactor * m N n ^ 2) * gradL2 weight) *
        (√zetaFactor * m N n) ^ 3 * √C := by
        gcongr; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (adv_m_ge_one hN n))
    _ = advOutsideBase C * m N n ^ 5 := by
        unfold advOutsideBase
        rw [show √zetaFactor ^ 5 = √zetaFactor ^ 2 * √zetaFactor ^ 3 by ring,
          Real.sq_sqrt zetaFactor_pos.le]
        ring

end

@[expose] def advGlobalBase :=
  4/3 * kernelMoment (greenProfile bandProfile) 0 + greenTaylorCost [] + velocityGradientCost

private theorem advGlobalBase_nonneg : 0 ≤ advGlobalBase := by
  have := kernelMoment_nonneg (greenProfile bandProfile) 0
  have := greenTaylorCost_nonneg []; have := velocityGradientCost_nonneg
  unfold advGlobalBase; positivity

private theorem depth_coeff_nonneg {A : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) : 0 ≤ A :=
  have : 0 < m N n := zero_lt_one.trans_le (adv_m_ge_one hN n)
  nonneg_of_mul_nonneg_left ((zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA) (by positivity)

private theorem localVelocityCost_depth (hD : 0 < D) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) (hℓR : ℓ ≤ R) :
    localVelocityCost D R + velocityGradientCost ≤ advGlobalBase * lerayDepth D ℓ := by
  have hR := hℓ.trans_le hℓR; have hl := lerayDepth_ge_one hℓ hℓD
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : 1 + Real.log (D / R) / Real.log 2 ≤ lerayDepth D ℓ := by unfold lerayDepth; gcongr
  have := kernelMoment_nonneg (greenProfile bandProfile) 0
  have := greenTaylorCost_nonneg []; have := velocityGradientCost_nonneg
  unfold localVelocityCost advGlobalBase; nlinarith

variable [CriticalNS.Scale.Exponents]

@[expose] def activeForceBase := layerForceConstant * refLayerScale
@[expose] def activeStressBase := layerStressConstant * refLayerScale^2
@[expose] def activeCutBase := cost 1 * refLayerScale

theorem activeForceBase_nonneg : 0 ≤ activeForceBase := by
  unfold activeForceBase layerForceConstant; positivity

theorem activeStressBase_nonneg : 0 ≤ activeStressBase := by
  unfold activeStressBase layerStressConstant; positivity

theorem activeForce_scale_sharp (hN : 2 ≤ N) (n : ℕ) :
    layerForceCost n 13 17 ≤ activeForceBase * m N n ^ shellExp := by
  have : 0 ≤ layerForceConstant := by unfold layerForceConstant; positivity
  refine (layerForceCost_le n (by norm_num) (by norm_num) (by norm_num)).trans ?_
  rw [activeForceBase, mul_assoc]; gcongr; exact layerFactor_ref_sharp hN n

theorem activeForce_scale (hN : 2 ≤ N) (n : ℕ) :
    layerForceCost n 13 17 ≤ activeForceBase * m N n ^ 2 := by
  have : 0 ≤ layerForceConstant := by unfold layerForceConstant; positivity
  refine (layerForceCost_le n (by norm_num) (by norm_num) (by norm_num)).trans ?_
  rw [activeForceBase, mul_assoc]; gcongr; exact layerFactor_ref_scale hN n

theorem activeStress_scale (hN : 2 ≤ N) (n : ℕ) :
    layerStressCost n 13 17 ≤ activeStressBase * m N n ^ 4 := by
  have : 0 ≤ layerStressConstant := by unfold layerStressConstant; positivity
  have := (layerFactor_pos n (by norm_num : (13 : ℝ) < 17)).le
  refine (layerStressCost_le n (by norm_num) (by norm_num) (by norm_num)).trans ?_
  rw [show activeStressBase * m N n ^ 4 = layerStressConstant * (refLayerScale * m N n ^ 2) ^ 2 by
    unfold activeStressBase; ring]
  gcongr; exact layerFactor_ref_scale hN n

end CriticalNS.Fourier

namespace CriticalNS.Scheme

open Chart Rotations Damped Pulse Scale Directions ChoiceSpace

/-!
## Grid Orbit Bounds

Main pulses retain exact coefficients for cubed radius, mass, and energy. The uniform upper bound separates the scale rate from the amplitude rate.
-/

section

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {j : ↥J} {γ U : ℝ}

@[expose] def gridRadiusFactor (Q : ℝ) := (amplitudeFactor / travel Q)^(1/3 : ℝ)
@[expose] def gridRadiusLower (Q : ℝ) := min 1 (gridRadiusFactor Q)
@[expose] def gridRadiusUpper (Q : ℝ) := max 1 (gridRadiusFactor Q)

/-- Admissible spatial scale, mollifier radius, band floor, and inter-orbit core separation
for a generation-`b` octahedral vortex grid of box length `l`. -/
structure GridScale [Scale.Exponents] (Q D b l γ : ℝ) (K : Hill.Kernel)
    {ι : Type*} (d : ι → ℝ) : Prop where
  one_le_b : 1 ≤ b
  l_pos : 0 < l
  l_le : l ≤ D / b
  rOut_le : K.rOut ≤ 1 / b ^ 4
  γ_nonneg : 0 ≤ γ
  band_floor : ∀ k, b ^ (-γ) ≤ d k
  radius_small : 100 * (D * gridRadiusUpper Q) ≤ b ^ (2 - γ / 3)
  core_gap : 4 * gridRadiusUpper Q ≤ b ^ (1 - Scale.separationExp - γ / 3)

/-- Solenoidal smooth drift velocity bounded at the broad-vortex scale `b^driftVelExp`
and `b^driftGradExp`. -/
structure DriftBounds [Scale.Exponents] (D b F H : ℝ) (u : Slice) : Prop where
  smooth : SmoothSlice u
  div_zero : divergenceX u = 0
  val_le : ∀ x, ‖u x‖ ≤ F * b ^ Scale.driftVelExp
  grad_le : ∀ x, ‖spatialGradient D u x‖ ≤ H * b ^ Scale.driftGradExp

namespace GridScale

theorem b_pos [Scale.Exponents] {Q D b l γ : ℝ} {K : Hill.Kernel} {ι : Type*} {d : ι → ℝ}
    (h : GridScale Q D b l γ K d) : 0 < b :=
  zero_lt_one.trans_le h.one_le_b

theorem D_pos [Scale.Exponents] {Q D b l γ : ℝ} {K : Hill.Kernel} {ι : Type*} {d : ι → ℝ}
    (h : GridScale Q D b l γ K d) : 0 < D :=
  (mul_pos h.l_pos h.b_pos).trans_le ((le_div_iff₀ h.b_pos).mp h.l_le)

theorem d_pos [Scale.Exponents] {Q D b l γ : ℝ} {K : Hill.Kernel} {ι : Type*} {d : ι → ℝ}
    (h : GridScale Q D b l γ K d) (k : ι) : 0 < d k :=
  (Real.rpow_pos_of_pos h.b_pos _).trans_le (h.band_floor k)

theorem kernel_rOut_le_one [Scale.Exponents] {Q D b l γ : ℝ} {K : Hill.Kernel} {ι : Type*}
    {d : ι → ℝ} (h : GridScale Q D b l γ K d) : K.rOut ≤ 1 :=
  kernel_radius_le_one h.one_le_b h.rOut_le

end GridScale

namespace DriftBounds

theorem mono [Scale.Exponents] {D b F F' H H' : ℝ} {u : Slice}
    (h : DriftBounds D b F H u) (hb : 0 ≤ b) (hF : F ≤ F') (hH : H ≤ H') :
    DriftBounds D b F' H' u where
  smooth := h.smooth
  div_zero := h.div_zero
  val_le x := (h.val_le x).trans (by gcongr)
  grad_le x := (h.grad_le x).trans (by gcongr)

theorem add [Scale.Exponents] {D b F₁ F₂ H₁ H₂ : ℝ} {u₁ u₂ : Slice}
    (h₁ : DriftBounds D b F₁ H₁ u₁) (h₂ : DriftBounds D b F₂ H₂ u₂) :
    DriftBounds D b (F₁ + F₂) (H₁ + H₂) (u₁ + u₂) where
  smooth := h₁.smooth.add h₂.smooth
  div_zero := by
    have hsum : u₁ + u₂ = ∑ k : Fin 2, ![u₁, u₂] k := by simp [Fin.sum_univ_two]
    rw [hsum, divergenceX_finset (fun k _ => by fin_cases k <;> [exact h₁.smooth; exact h₂.smooth])]
    simp [Fin.sum_univ_two, h₁.div_zero, h₂.div_zero]
  val_le x := by
    change ‖u₁ x + u₂ x‖ ≤ _; linarith [norm_add_le (u₁ x) (u₂ x), h₁.val_le x, h₂.val_le x]
  grad_le x := by
    rw [show spatialGradient D (u₁ + u₂) x = spatialGradient D u₁ x + spatialGradient D u₂ x by
      ext j; simp [spatialGradient_apply, partialSlice_add h₁.smooth h₂.smooth, smul_add]]
    linarith [norm_add_le (spatialGradient D u₁ x) (spatialGradient D u₂ x), h₁.grad_le x, h₂.grad_le x]

end DriftBounds
@[expose] def gridHeight (Q : ℝ) := max (travel Q) orbitHeight
@[expose] def gridMass := max amplitudeFactor orbitHeight
@[expose] def gridEnergy (Q : ℝ) := max (amplitudeFactor * travel Q) (orbitHeight ^ 2)
@[expose] def gridDerivative (U : ℝ) := max (amplitudeFactor * primaryPeak) U

private theorem gridRadiusFactor_pos (Q : ℝ) : 0 < gridRadiusFactor Q :=
  Real.rpow_pos_of_pos (div_pos amplitudeFactor_pos (travel_pos Q)) _
theorem gridRadiusLower_pos (Q : ℝ) : 0 < gridRadiusLower Q := lt_min zero_lt_one (gridRadiusFactor_pos _)
theorem gridRadiusUpper_pos (Q : ℝ) : 0 < gridRadiusUpper Q := lt_max_of_lt_left zero_lt_one
theorem gridHeight_pos (Q : ℝ) : 0 < gridHeight Q := lt_max_of_lt_left (travel_pos _)
theorem gridMass_pos : 0 < gridMass := lt_max_of_lt_left amplitudeFactor_pos
theorem gridEnergy_pos (Q : ℝ) : 0 < gridEnergy Q := lt_max_of_lt_left (mul_pos amplitudeFactor_pos (travel_pos _))

private theorem gridRadiusFactor_cube (Q : ℝ) : gridRadiusFactor Q ^ 3 = amplitudeFactor / travel Q := by
  rw [gridRadiusFactor, ← Real.rpow_mul_natCast (div_pos amplitudeFactor_pos (travel_pos Q)).le]; norm_num

private theorem gridRadius_primary_cube (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : (j,false) ∈ selectedOrbits z) :
    (b * gridRadius Q d b z (j,false))^3 = amplitudeFactor / gridLength Q d z j := by
  change (b * primaryRadius _ _ _)^3 = _
  rw [mul_pow,primary_cube amplitudeFactor_pos (τ_pos hb) (gridLength_pos hd Q hi),← τ_sq hb]
  field_simp

private theorem gridLength_le : gridLength Q d z j ≤ travel Q := by
  unfold gridLength
  cases kind (z j).1 with
  | inl _ => exact (travel_pos Q).le
  | inr k => exact mul_le_of_le_one_right (travel_pos Q).le (min_le_right (d k) 1)

theorem gridRadius_lower (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : i ∈ selectedOrbits z) :
    gridRadiusLower Q ≤ b * gridRadius Q d b z i := by
  rcases i with ⟨j, _ | _⟩
  · refine (min_le_right _ _).trans (le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0)
      (mul_pos hb (gridRadius_pos hb hd Q hi)).le ?_)
    rw [gridRadiusFactor_cube, gridRadius_primary_cube hb hd hi]
    have := amplitudeFactor_pos; have := gridLength_pos hd Q hi
    gcongr; exact gridLength_le
  · change gridRadiusLower Q ≤ b * b⁻¹
    rw [mul_inv_cancel₀ hb.ne']; exact min_le_left _ _

theorem gridRadius_upper (hb : 1 ≤ b) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i ≤ gridRadiusUpper Q * b^(-1+γ/3) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  apply (mul_le_mul_iff_right₀ hb').mp
  rw [show b * (gridRadiusUpper Q * b ^ (-1 + γ / 3)) = gridRadiusUpper Q * b ^ (γ / 3) by
    rw [mul_left_comm, mul_comm b, ← Real.rpow_add_one hb'.ne']; ring_nf]
  rcases i with ⟨j, _ | _⟩
  · have hlen : travel Q * b ^ (-γ) ≤ gridLength Q d z j := by
      rcases h : kind (z j).1 with ⟨⟩ | k
      · exact ((mem_selectedOrbits.mp hi).resolve_left (by simp) h).elim
      · rw [gridLength, h]; dsimp [choiceLength, travelLength]; have := travel_pos Q
        gcongr; exact le_min (hd k) (by scale_rpow_le hb)
    have := gridRadiusFactor_pos Q; have := amplitudeFactor_pos; have := travel_pos Q
    refine (le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
      (?_ : (b * gridRadius Q d b z (j, false)) ^ 3 ≤ (gridRadiusFactor Q * b ^ (γ / 3)) ^ 3)).trans
      (by gcongr; exact le_max_right _ _)
    calc (b * gridRadius Q d b z (j, false)) ^ 3
        = amplitudeFactor / gridLength Q d z j := gridRadius_primary_cube hb' hd' hi
      _ ≤ amplitudeFactor / (travel Q * b ^ (-γ)) := by gcongr
      _ = (gridRadiusFactor Q * b ^ (γ / 3)) ^ 3 := by
          rw [mul_pow, gridRadiusFactor_cube, ← Real.rpow_mul_natCast hb'.le,
            show γ / 3 * (↑(3 : ℕ) : ℝ) = γ by push_cast; ring,
            Real.rpow_neg hb'.le, div_mul_eq_div_div, div_inv_eq_mul]
  · change b * b⁻¹ ≤ _; rw [mul_inv_cancel₀ hb'.ne']
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by scale_rpow_le hb)

theorem GridScale.radius_upper [Scale.Exponents] {l : ℝ} {K : Hill.Kernel}
    (hs : GridScale Q D b l γ K d) (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i ≤ gridRadiusUpper Q * b ^ (-1 + γ / 3) :=
  gridRadius_upper hs.one_le_b hs.γ_nonneg hs.band_floor hi

theorem gridAmplitude_height (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    |gridAmplitude Q d b m e G z i t| ≤ gridHeight Q / τ b := by
  have ht := τ_pos hb
  rcases i with ⟨j, _ | _⟩
  · rw [abs_of_nonneg (gridAmplitude_nonneg hb hd _ _ _ _ _ _ _)]
    exact (mul_le_of_le_one_right (div_nonneg (choiceLength_mem Q hd _).1 ht.le)
      (window_le_one _)).trans (by gcongr; exact gridLength_le.trans (le_max_left _ _))
  · exact (cellAmp_size ht hm hd hG Q e j (kind (z j).1) t).2.trans (by gcongr; exact le_max_right _ _)

private theorem gridAmplitude_primary_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : (j,false) ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z (j,false) t * gridRadius Q d b z (j,false)^3 =
      amplitudeFactor * τ b * primaryWindow ((t-midpoint b j)/τ b) :=
  primary_mass amplitudeFactor_pos (τ_pos hb) (gridLength_pos hd Q hi) _

theorem gridAmplitude_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| * gridRadius Q d b z i^3 ≤ gridMass * τ b := by
  have ht := τ_pos hb
  rcases i with ⟨j, _ | _⟩
  · rw [abs_of_nonneg (gridAmplitude_nonneg hb hd _ _ _ _ _ _ _), gridAmplitude_primary_mass hb hd hi]
    have := amplitudeFactor_pos
    exact (mul_le_of_le_one_right (by positivity) (window_le_one _)).trans (by gcongr; exact le_max_left _ _)
  · calc |cellAmp Q d (τ b) m e G j (kind (z j).1) t| * (b⁻¹) ^ 3
        ≤ (orbitHeight / τ b) * τ b ^ 2 := by rw [τ_sq hb]; gcongr; exact (cellAmp_size ht hm hd hG Q e _ _ _).2
      _ = orbitHeight * τ b := by field_simp
      _ ≤ gridMass * τ b := by gcongr; exact le_max_right _ _

theorem gridAmplitude_energy (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z i t ^ 2 * gridRadius Q d b z i^3 ≤ gridEnergy Q := by
  have ht := τ_pos hb
  rcases i with ⟨j, _ | _⟩
  · have hl : 0 ≤ gridLength Q d z j := (choiceLength_mem Q hd _).1
    have := amplitudeFactor_pos; have := travel_pos Q
    calc gridAmplitude Q d b m e G z (j, false) t ^ 2 * gridRadius Q d b z (j, false) ^ 3
        = amplitudeFactor * gridLength Q d z j * primaryWindow ((t - midpoint b j) / τ b) ^ 2 := by
          rw [sq, mul_assoc, gridAmplitude_primary_mass hb hd hi]
          change (gridLength Q d z j / τ b * primaryWindow _) * _ = _; field_simp
      _ ≤ amplitudeFactor * travel Q * 1 ^ 2 := by
          gcongr; exact gridLength_le; exact window_nonneg _; exact window_le_one _
      _ ≤ gridEnergy Q := by rw [one_pow, mul_one]; exact le_max_left _ _
  · calc cellAmp Q d (τ b) m e G j (kind (z j).1) t ^ 2 * (b⁻¹) ^ 3
        = |cellAmp Q d (τ b) m e G j (kind (z j).1) t| ^ 2 * τ b ^ 2 := by rw [τ_sq hb, sq_abs]
      _ ≤ (orbitHeight / τ b) ^ 2 * τ b ^ 2 := by gcongr; exact (cellAmp_size ht hm hd hG Q e _ _ _).2
      _ = orbitHeight ^ 2 := by field_simp
      _ ≤ gridEnergy Q := le_max_right _ _

theorem gridBand_lower {d₀ : ℝ} {k : ℕ} (h₀ : 0 < d₀) (h : b^(-γ) ≤ wavelength d₀ k)
    (a : Fin (k+1)) : b^(-γ) ≤ gridBand d₀ k a :=
  h.trans ((wavelength_strictAnti h₀).antitone (Nat.le_of_lt_succ a.isLt))

theorem gridAmplitude_height_rpow (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    |gridAmplitude Q d b m e G z i t| ≤ gridHeight Q * b^(3/2 : ℝ) :=
  (gridAmplitude_height hb hd hm hG).trans_eq (by rw [τ_rpow hb, Real.rpow_neg hb.le, div_inv_eq_mul])

theorem gridCenter_lip (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) {l M : ℝ} {V : Velocity} {X : ℝ → Vec}
    (hX : CenterMotion l (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) X)
    (hV : ∀ t ∈ gridWindow b i, ‖V t (scaledWrap l (X t))‖ ≤ M) :
    LipschitzOnWith (gridHeight Q * b^(3/2 : ℝ) + M).toNNReal X (gridWindow b i) :=
  hX.lipschitzOnWith (M := M) (U := gridHeight Q * b ^ (3 / 2 : ℝ))
    (fun _ _ => by rw [gridDir_norm, mul_one]; exact gridAmplitude_height_rpow hb hd hm hG) hV

/-!
## Grid Wave

Perturbations with a fixed full-window indexing and their finite representation at each instant. Nominal energy is summed directly over the actually selected orbits still within the full window.
-/

variable {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

/-! Realized velocity of all selected pulses at the current unit time t; centers are in physical coordinates and l is the reciprocal period. -/
@[expose] def gridWave (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (t : ℝ) : Slice :=
  ∑ i ∈ selectedOrbits z, pulseOrbit (periodVelocity (l*gridRadius Q d b z i) K)
    (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t)

private theorem sum_openOrbits {F : Type*} [AddCommMonoid F] (hb : 0 < b)
    {f : GridIndex J → F} (hf : ∀ i, gridAmplitude Q d b m e G z i t = 0 → f i = 0) :
    (∑ i ∈ openOrbits b z t, f i) = ∑ j : ↥J, (f (j,false) + f (j,true)) := by
  rw [Finset.sum_subset (Finset.subset_univ (openOrbits b z t))
    (fun i _ hi => hf i (gridAmplitude_off hb hi)),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (Fintype.sum_bool _).trans (add_comm _ _)

private theorem gridWave_open (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ i ∈ openOrbits b z t, pulseOrbit (periodVelocity (l*gridRadius Q d b z i) K)
        (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t) :=
  (Finset.sum_subset (fun _ h => (mem_openOrbits.mp h).1) fun i _ hi => by
    funext x; simp [pulseOrbit, gridAmplitude_off hb hi]).symm

theorem gridWave_copies (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ p ∈ copies (openOrbits b z t), gridAmplitude Q d b m e G z p.1 t •
        profile l (gridRadius Q d b z p.1) K (rotate p.2 (gridDir z p.1))
          (act p.2 (scaledWrap l (X p.1 t))) := by
  rw [gridWave_open hb]
  exact orbit_sum_profiles _ _ _ (fun i => gridAmplitude Q d b m e G z i t) _ _
    (fun i => scaledWrap l (X i t))

theorem gridWave_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hs : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    SmoothSlice (gridWave l Q d b m e G z K X t) := by
  rw [gridWave_copies hb]
  exact smoothSlice_sum _ fun p hp =>
    (smooth_profile hl (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
      (hs _ (copies_mem.mp hp)) _ _).smul _

theorem openOrbits_nominal [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] (hb : 0 < b) (ha : 0 < a) (hd : ∀ k, 0 < d k)
    (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hs : η b γ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    {v : ℝ} (hg : gap (E (spacing b a * s)) a v)
    (hG : G s = (E (spacing b a * s)-v)/a)
    {μ : ↥(timeCells (T/spacing b a)) → Measure (Primary ι)}
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace ι}
    (hblank : ∀ j : ↥(timeCells (T/spacing b a)),
      ¬activeCell (energyAt E b a) j → μ j = Measure.dirac blank)
    (hz : ∀ j, z j ∈ (optionLaw (μ j)).support) :
    (∑ i ∈ openOrbits b z (τ b * s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b (η b γ) (energyAt E b a) G z i (τ b * s))) =
    Energy.target (η b γ) (energyAt E b a s) (G s) ^ 2 := by
  rw [sum_openOrbits (Q := Q) (d := d) (m := η b γ) (e := energyAt E b a) (G := G) hb
    (by intro i hi; simp [hi, nominal])]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (grid_nominal hb ha hd Q hT hs he hg hG hblank hz)
  rw [gridAmplitude_primary hb]; rfl

theorem gridAmplitude_of_zero_nominal (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) = 0) (i : GridIndex J) :
    gridAmplitude Q d b m e G z i t = 0 := by
  by_cases hi : i ∈ openOrbits b z t
  · have hpos (j : GridIndex J) (hj : j ∈ openOrbits b z t) :
        0 < (orbitCount : ℝ) * CV * gridRadius Q d b z j ^ 3 := by
      have : (0 : ℝ) < orbitCount := by exact_mod_cast orbitCount_pos
      have := gridRadius_pos hb hd Q (mem_openOrbits.mp hj).1; positivity
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (hpos j hj).le (sq_nonneg _))).mp hn i hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hpos i hi).ne')
  · exact gridAmplitude_off hb hi

theorem gridWave_low (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (he : e s ≤ 6*m)
    (hn : (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) = Energy.target m (e s) (G s)^2) :
    gridWave l Q d b m e G z K X (τ b*s) = 0 := by
  rw [Energy.target_zero hm he, sq, zero_mul] at hn
  funext x; simp [gridWave, Finset.sum_apply, pulseOrbit, gridAmplitude_of_zero_nominal hb hd hn]

end

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Advection Prices

Two prices for advection and energy, keeping pre-projection (P, Q) and post-projection (P', Q') separate.
In particular, the layer-width loss of the outer stress acts only on Q, while that of the long-wave part acts only on P.
-/

open Scale

variable {Q : ℝ} {N : ℕ}

section
variable [CriticalNS.Scale.Exponents]

@[expose] def advInnerBase (C : ℝ) :=
  max (2 * (innerOldCost C * advVelocityBase))
    (max (innerOldCost C * advGradientBase) (velocityGradientCost * advVelocityBase))

@[expose] def advOuterBase :=
  max (2 * (2 + activeStressBase))
    (2 + activeForceBase + 2 * (1 + activeForceBase) * activeCutBase)

@[expose] def advLargeBase := max (2 * activeStressBase) activeForceBase

theorem advInnerBase_nonneg (C : ℝ) : 0 ≤ advInnerBase C :=
  le_max_of_le_left (by have := innerOldCost_nonneg C; have := advVelocityBase_nonneg; positivity)
private theorem advOuterBase_nonneg : 0 ≤ advOuterBase :=
  le_max_of_le_left (by have := activeStressBase_nonneg; positivity)
private theorem advLargeBase_nonneg : 0 ≤ advLargeBase := le_max_of_le_right activeForceBase_nonneg

theorem advInnerCost_scale (hN : 2 ≤ N) (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) :
    advInnerCost n C Q ≤ advInnerBase C * m N n ^ 8 * Q := by
  have hv : advVelocity n ≤ advVelocityBase * m N n ^ 8 :=
    (advVelocity_scale hN n).trans (by
      have := advVelocityBase_nonneg; gcongr; exact adv_m_ge_one hN n; norm_num)
  have hg : advGradient n ≤ advGradientBase * m N n ^ 8 := by
    have := innerGradientFactor_nonneg jetLeading_nonneg
    rw [advGradient, show advGradientBase * m N n ^ 8 =
      innerGradientFactor jetLeading * (zetaFactor * m N n ^ 2) ^ 4 by unfold advGradientBase; ring]
    gcongr; exact inv_zeta_scale hN n
  have := innerOldCost_nonneg C; have := velocityGradientCost_nonneg
  have hm8 : 0 ≤ m N n ^ 8 := by positivity
  unfold advInnerCost advInnerBase
  rw [max_mul_of_nonneg _ _ hm8, max_mul_of_nonneg _ _ hm8,
    max_mul_of_nonneg _ _ hQ, max_mul_of_nonneg _ _ hQ]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · exact (by gcongr : _ ≤ 2 * (innerOldCost C * (advVelocityBase * m N n ^ 8) * Q)).trans_eq (by ring)
  · exact (by gcongr : _ ≤ innerOldCost C * (advGradientBase * m N n ^ 8) * Q).trans_eq (by ring)
  · exact (by gcongr : _ ≤ velocityGradientCost * (advVelocityBase * m N n ^ 8) * Q).trans_eq (by ring)

end

end CriticalNS.Fourier

namespace CriticalNS.Scheme

open Chart Rotations Damped Pulse Scale Directions ChoiceSpace Hill

/-!
## Grid Impulse Sum

Expand point forces of realized cells to their rotated copies across the full window. Since the nonnegative amplitude has zero derivative at zero, the half-open time window can be dropped in this identity.
-/

section

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

abbrev GridCopy (J : Finset ℤ) := GridIndex J × Gamma

@[expose] def gridCopyDir (z : ↥J → OptionSpace ι) (p : GridCopy J) :=
  rotate p.2 (gridDir z p.1)

@[expose] def gridCopyPos (l : ℝ) (X : GridIndex J → ℝ → Vec) (t : ℝ) (p : GridCopy J) :=
  act p.2 (scaledWrap l (X p.1 t))

def gridRawPulse (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) : ℝ → RawForce :=
  pointImpulse (gridStart b i) (gridStop b i) D (gridRadius Q d b z i)
    (gridBase z i) (gridDir z i) (gridPath Q d b m e G z i) (gridAmplitude Q d b m e G z i)

@[expose] def gridPointSource (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (p : GridCopy J) : RawForce :=
  (2*π*(gridRadius Q d b z p.1)^3 * deriv (gridAmplitude Q d b m e G z p.1) t) •
    forceAt (gridCopyPos D⁻¹ (gridCenter D Q d b m e G z) t p) (gridCopyDir z p)

theorem gridCopyDir_norm (z : ↥J → OptionSpace ι) (p : GridCopy J) :
    ‖gridCopyDir z p‖ = 1 := ((rotate _).norm_map _).trans (gridDir_norm z p.1)

theorem gridAmplitude_deriv_zero (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (h : gridAmplitude Q d b m e G z i t = 0) :
    deriv (gridAmplitude Q d b m e G z i) t = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s =>
    h.le.trans (gridAmplitude_nonneg hb hd _ _ _ _ _ i s))

theorem impulseSum_copies (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t =
      ∑ p ∈ copies (openOrbits b z t), projectForce (gridPointSource D Q d b m e G z t p) := by
  rw [← rawImpulse_project]
  suffices hraw : rawImpulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t =
      ∑ p ∈ copies (openOrbits b z t), gridPointSource D Q d b m e G z t p by
    rw [hraw]; ext φ; rw [projectForce_apply, LinearMap.sum_apply, LinearMap.sum_apply]; rfl
  rw [rawImpulseSum, copies, Finset.sum_product]
  trans ∑ i ∈ openOrbits b z t, rawOrbit (gridRawPulse D Q d b m e G z i t)
  · rw [sum_openOrbits (Q := Q) (d := d) (m := m) (e := e) (G := G) hb]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hprim : gridRawPulse D Q d b m e G z (j, false) t =
          rawPrimary (gridStart b (j, false)) (gridStop b (j, false)) (midpoint b j)
            D amplitudeFactor Q (τ b) d (z j).1 t := by
        rcases ho : (z j).1 with ⟨⟩ | ⟨⟨k, dir⟩, p⟩
        · have ha : gridAmplitude Q d b m e G z (j, false) = 0 :=
            gridAmplitude_not_selected (by simp [mem_selectedOrbits, ho, kind, ChoiceSpace.value])
          change gridRawPulse _ _ _ _ _ _ _ _ _ _ = 0; simp [gridRawPulse, pointImpulse, ha]
        · simp only [gridRawPulse, gridBase, gridDir, gridPrimaryDir, gridLength, gridAmplitude,
            gridRadius, gridPath, ho]; rfl
      rw [hprim]; ext f
      simp only [rawCell, rawOption, rawOrbit_apply, LinearMap.add_apply, Finset.sum_add_distrib]; rfl
    · intro i hi; ext f
      simp [rawOrbit_apply, gridRawPulse, pointImpulse, gridAmplitude_deriv_zero hb hd hi]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
    rw [gridRawPulse, rawPush_pointImpulse, gridPointSource, gridCopyPos, gridCenter_wrapped hD, act_add]
    by_cases ht : t ∈ Ioc (gridStart b i) (gridStop b i)
    · rw [pointImpulse, ite_eq_left ht, scaledWrap_rotate]; rfl
    · simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      simp [pointImpulse, gridAmplitude_deriv_zero hb hd (gridAmplitude_outside hb (ht.imp_right le_of_lt))]

theorem gridPointSource_apply (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (p : GridCopy J) (f : Slice) :
    gridPointSource D Q d b m e G z t p f =
      2*π*(gridRadius Q d b z p.1)^3 * deriv (gridAmplitude Q d b m e G z p.1) t *
        ⟪gridCopyDir z p, f (gridCopyPos D⁻¹ (gridCenter D Q d b m e G z) t p)⟫ := rfl

end

/-!
## Grid Wave Energy

Cross-energies and compensating cores on the realized grid. The prior field and correction are used only on the support of unprojected new inputs.
-/

section

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

variable {u : Slice} {F H R : ℝ}

/-! Separation of all copies in the window at the current time; X uses current physical coordinates. -/
section
variable [CriticalNS.Scale.Exponents]

@[expose] def GridSeparated (l b : ℝ) (z : ↥J → OptionSpace ι) (X : GridIndex J → ℝ → Vec) (t : ℝ) :=
  ∀ p ∈ copies (openOrbits b z t), ∀ q ∈ copies (openOrbits b z t), q ≠ p →
    l * separation b ≤ flatDist (act p.2 (scaledWrap l (X p.1 t)))
      (act q.2 (scaledWrap l (X q.1 t)))

theorem gridSeparated_of_placement {κ : Type*} {W : GridIndex J → Finset κ}
    {α β : GridIndex J → κ → ℝ} {Y : κ → ℝ → Torus} {r : ℝ}
    (h : FamilyApart (selectedOrbits z) W (gridWindow b) α β (l * separation b) r
      (fun i t => scaledWrap l (X i t)) Y) (t : ℝ) : GridSeparated l b z X t :=
  copies_of_placement (U := selectedOrbits z) (J := W) (T := gridWindow b)
    (Y := fun i t => scaledWrap l (X i t)) (Z := Y)
    (a := α) (e := β) (d := l * separation b) (d' := r) h fun _ hi => mem_openOrbits.mp hi

end

theorem gridRadius_small (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3)) (hi : i ∈ selectedOrbits z) :
    l*gridRadius Q d b z i ≤ 1/100 :=
  have hb' := zero_lt_one.trans_le hb
  small_profile_of_radius hl (gridRadius_pos hb' (fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)) Q hi)
    hb' hl' (gridRadius_upper hb hg hd hi) hs

section
variable [CriticalNS.Scale.Exponents]

theorem gridRadius_core (hb : 1 ≤ b) (hK : K.rOut ≤ 1) (hg : 0 ≤ γ)
    (hd : ∀ k, b^(-γ) ≤ d k) (hgap : 4*gridRadiusUpper Q ≤ b^(1-separationExp-γ/3))
    (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i * (1+K.rOut) ≤ separation b/2 :=
  have hb' := zero_lt_one.trans_le hb
  core_gap_of_radius hb' (gridRadius_pos hb' (fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)) Q hi)
    hK (gridRadius_upper hb hg hd hi) hgap

theorem GridScale.radius_small_le (hs : GridScale Q D b l γ K d) (hi : i ∈ selectedOrbits z) :
    l * gridRadius Q d b z i ≤ 1 / 100 :=
  gridRadius_small hs.one_le_b hs.l_pos hs.l_le hs.γ_nonneg hs.band_floor hs.radius_small hi

theorem GridScale.radius_core_le (hs : GridScale Q D b l γ K d) (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i * (1 + K.rOut) ≤ separation b / 2 :=
  gridRadius_core hs.one_le_b hs.kernel_rOut_le_one hs.γ_nonneg hs.band_floor hs.core_gap hi

theorem GridScale.profile_support_lt (hs : GridScale Q D b l γ K d) (hi : i ∈ selectedOrbits z) :
    l * gridRadius Q d b z i * K.rOut < 1 / 2 :=
  (mul_le_of_le_one_right (mul_pos hs.l_pos (gridRadius_pos hs.b_pos hs.d_pos Q hi)).le
    hs.kernel_rOut_le_one).trans_lt ((hs.radius_small_le hi).trans_lt (by norm_num))

theorem GridScale.gridWave_smooth (hs : GridScale Q D b l γ K d) :
    SmoothSlice (gridWave l Q d b m e G z K X t) :=
  Scheme.gridWave_smooth hs.b_pos hs.l_pos hs.d_pos fun _ hi =>
    hs.profile_support_lt (mem_openOrbits.mp hi).1

end

@[expose] def gridEnergyConstant (Q D F H R : ℝ) :=
  familyConstant 96 gridMass F H R (gridRadiusUpper Q) D (gridEnergy Q)

variable [CriticalNS.Scale.Exponents]

theorem GridScale.gridWave_energy_rate (hs : GridScale Q D b l γ K d)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hu : SmoothSlice u) (he : Equivariant u) (hud : divergenceX u = 0)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤
      l*separation b/2 → ‖u x‖ ≤ F * b^driftVelExp + H * b^smallCoreExp + R)
    (hγ : driftEnergyDecay ≤ 6-γ) :
    let w := gridWave l Q d b m e G z K X t
    |energyPair l u w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - ∑ i ∈ openOrbits b z t, nominal orbitCount CV
        (gridRadius Q d b z i) (gridAmplitude Q d b m e G z i t)| ≤
      gridEnergyConstant Q D F H R * b^(-driftEnergyDecay) := by
  dsimp only; rw [gridWave_open hs.b_pos]
  have hn : (openOrbits b z t).card * 24 ≤ 96 := by
    simpa [copies_card] using copies_count (openOrbits_card hs.b_pos z t)
  have hD := hs.D_pos; have hb := hs.b_pos
  refine (orbit_family_energy (A := fun i => gridAmplitude Q d b m e G z i t)
    (X := fun i => scaledWrap l (X i t)) hs.l_pos hs.one_le_b hs.l_le hs.rOut_le
    (fun _ hi => gridRadius_pos hb hs.d_pos Q (mem_openOrbits.mp hi).1)
    (fun _ hi => hs.radius_upper (mem_openOrbits.mp hi).1)
    (fun _ hi => hs.radius_small_le (mem_openOrbits.mp hi).1)
    (fun _ hi => hs.radius_core_le (mem_openOrbits.mp hi).1) (fun i _ => gridDir_norm z i)
    (fun _ hi => gridAmplitude_mass hb hs.d_pos hm hG (mem_openOrbits.mp hi).1)
    (fun _ hi => gridAmplitude_energy hb hs.d_pos hm hG (mem_openOrbits.mp hi).1)
    hsep hu he hud fun i hi x hx => hf i hi x <| by
      nlinarith [hs.radius_core_le (mem_openOrbits.mp hi).1, hs.l_pos]).trans
    ((familyEnergyCost_le (F := F) hs.one_le_b gridMass_pos.le hH hR (gridEnergy_pos Q).le
      (mul_pos hD (gridRadiusUpper_pos Q)).le hγ ((openOrbits b z t).card * 24)).trans ?_)
  have : 0 ≤ periodicEnergyCost greenCost := by unfold periodicEnergyCost; positivity
  have := smoothingEnergyCost_nonneg; have := gridMass_pos
  have := gridRadiusUpper_pos Q; have := gridEnergy_pos Q
  unfold gridEnergyConstant familyConstant; gcongr

theorem gridWave_energy_rate (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(1-separationExp-γ/3))
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hu : SmoothSlice u) (he : Equivariant u) (hud : divergenceX u = 0)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤
      l*separation b/2 → ‖u x‖ ≤ F * b^driftVelExp + H * b^smallCoreExp + R)
    (hγ : driftEnergyDecay ≤ 6-γ) :
    let w := gridWave l Q d b m e G z K X t
    |energyPair l u w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - ∑ i ∈ openOrbits b z t, nominal orbitCount CV
        (gridRadius Q d b z i) (gridAmplitude Q d b m e G z i t)| ≤
      gridEnergyConstant Q D F H R * b^(-driftEnergyDecay) :=
  GridScale.gridWave_energy_rate ⟨hb, hl, hl', hK, hg, hd, hs, hgap⟩
    hm hG hsep hu he hud hF hH hR hf hγ

end

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Advection Scale

Substitute realized cutoff costs. The short-wave price retains m^8 in the inner ball and m^15 in the outer region,
while the global long-wave estimate loses only m^14. All exponents are relative to the input coefficients.
-/

variable [CriticalNS.Scale.Exponents]
open Scale

variable {D R ℓ A C P Q : ℝ} {N n : ℕ}

@[expose] def advOuterScale (A C : ℝ) :=
  (2 * (loczMassBase * A * refLayerScale^3) + advOuterBase) * advOutsideBase C

@[expose] def advLargeScale (A : ℝ) :=
  advGlobalBase * A * (2 * (loczPeakBase * A * refLayerScale^3) + advLargeBase)

@[expose] def energyShortScale (A C : ℝ) :=
  innerOldCost C * advVelocityBase + (loczMassBase * A * refLayerScale^3 + 1) * advOutsideBase C

@[expose] def energyLongScale (A : ℝ) :=
  advGlobalBase * A * (loczPeakBase * A * refLayerScale^3 + 1)

theorem advOuterScale_nonneg (hA : 0 ≤ A) (C : ℝ) : 0 ≤ advOuterScale A C := by
  have := advOuterBase_nonneg; have := advOutsideBase_nonneg C; unfold advOuterScale; positivity
theorem advLargeScale_nonneg (hA : 0 ≤ A) : 0 ≤ advLargeScale A := by
  have := advLargeBase_nonneg; have := advGlobalBase_nonneg; unfold advLargeScale; positivity
theorem energyShortScale_nonneg (hA : 0 ≤ A) (C : ℝ) : 0 ≤ energyShortScale A C := by
  have := innerOldCost_nonneg C; have := advOutsideBase_nonneg C; have := advVelocityBase_nonneg
  unfold energyShortScale; positivity
theorem energyLongScale_nonneg (hA : 0 ≤ A) : 0 ≤ energyLongScale A := by
  have := advGlobalBase_nonneg; unfold energyLongScale; positivity

theorem advOuterCost_scale (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (C P : ℝ) (hQ : 0 ≤ Q) :
    advOuterCost n C Q (loczMassCost D ℓ P Q (layerCutCost n 13 17)) ≤
      advOuterScale A C * m N n ^ 15 * max Q (π*4/3*P) := by
  have hm := adv_m_ge_one hN n; have hA₀ := depth_coeff_nonneg hN hℓ hℓD hA
  have h1 : (1 : ℝ) ≤ m N n ^ 2 := one_le_pow₀ hm; have h4 : (1 : ℝ) ≤ m N n ^ 4 := one_le_pow₀ hm
  have hq := loczMassCost_nonneg D ℓ P hQ (layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17))
  have he := loczMassCost_scale hN hℓ hℓD hA P hQ
  have ho := outerOldCost_scale hN n C; have ho₀ := outerOldCost_nonneg n C
  have hM : Q ≤ max Q (π * 4 / 3 * P) := le_max_left _ _
  have := advOuterBase_nonneg; have := advOutsideBase_nonneg C
  have := activeForceBase_nonneg; have := activeStressBase_nonneg
  have houter {X a c : ℝ} (ha : a ≤ 2) (hX : X = a * loczMassCost D ℓ P Q (layerCutCost n 13 17) + c * Q)
      (hc : c ≤ advOuterBase * m N n ^ 4) :
      X * outerOldCost n C ≤ advOuterScale A C * m N n ^ 15 * max Q (π * 4 / 3 * P) := by
    rw [hX]
    exact (mul_le_mul (by gcongr; exact hc.trans (by gcongr; norm_num) :
      _ ≤ 2 * (loczMassBase * A * refLayerScale ^ 3 * m N n ^ 10 * max Q (π * 4 / 3 * P)) +
        advOuterBase * m N n ^ 10 * max Q (π * 4 / 3 * P)) ho ho₀ (by positivity)).trans_eq
      (by unfold advOuterScale; ring)
  unfold advOuterCost
  refine max_le
    (houter (a := 2) (c := 2 * (2 + layerStressCost n 13 17)) le_rfl (by ring) ?_)
    (houter (a := 1) (c := 2 + layerForceCost n 13 17 +
      2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1) (by norm_num) (by ring) ?_)
  · have := activeStress_scale hN n
    have : 2 * (2 + activeStressBase) ≤ advOuterBase := le_max_left _ _
    nlinarith
  · have hf := activeForce_scale hN n
    have hcut : layerCutCost n 3 7 1 ≤ activeCutBase * m N n ^ 2 := by
      rw [layerCutCost, pow_one, show layerFactor n 3 7 = layerFactor n 13 17 by norm_num [layerFactor],
        activeCutBase, mul_assoc]; gcongr; exact layerFactor_ref_scale hN n
    have := layerCutCost_nonneg n (by norm_num : (3 : ℝ) < 7) 1
    have hprod : (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 ≤
        (1 + activeForceBase) * activeCutBase * m N n ^ 4 :=
      (by gcongr : _ ≤ (m N n ^ 2 + activeForceBase * m N n ^ 2) * (activeCutBase * m N n ^ 2)).trans_eq (by ring)
    have hf4 : layerForceCost n 13 17 ≤ activeForceBase * m N n ^ 4 := hf.trans (by gcongr; norm_num)
    have : 2 + activeForceBase + 2 * (1 + activeForceBase) * activeCutBase ≤ advOuterBase := le_max_right _ _
    nlinarith

theorem energyShortCost_scale (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (C P : ℝ) (hQ : 0 ≤ Q) :
    energyShortCost n C Q (loczMassCost D ℓ P Q (layerCutCost n 13 17)) ≤
      energyShortScale A C * m N n ^ 15 * max Q (π*4/3*P) := by
  have hm := adv_m_ge_one hN n; have hA₀ := depth_coeff_nonneg hN hℓ hℓD hA
  have hq := loczMassCost_nonneg D ℓ P hQ (layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17))
  have he := loczMassCost_scale hN hℓ hℓD hA P hQ
  have hv := advVelocity_scale hN n; have ho := outerOldCost_scale hN n C
  have := outerOldCost_nonneg n C; have hM : Q ≤ max Q (π * 4 / 3 * P) := le_max_left _ _
  have := innerOldCost_nonneg C; have := advVelocityBase_nonneg; have := advOutsideBase_nonneg C
  calc energyShortCost n C Q (loczMassCost D ℓ P Q (layerCutCost n 13 17))
      ≤ innerOldCost C * (advVelocityBase * m N n ^ 15) * max Q (π * 4 / 3 * P) +
          (loczMassBase * A * refLayerScale ^ 3 * m N n ^ 10 * max Q (π * 4 / 3 * P) +
            m N n ^ 10 * max Q (π * 4 / 3 * P)) * (advOutsideBase C * m N n ^ 5) := by
        unfold energyShortCost; gcongr
        · exact hv.trans (by gcongr; norm_num)
        · exact hM.trans (le_mul_of_one_le_left (hQ.trans hM) (one_le_pow₀ hm))
    _ = energyShortScale A C * m N n ^ 15 * max Q (π * 4 / 3 * P) := by unfold energyShortScale; ring

theorem energyLongCost_scale (hN : 2 ≤ N) (hR : 0 < R) (hRD : R ≤ D)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    energyLongCost D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      energyLongScale A * m N n ^ 14 * P := by
  have hm := adv_m_ge_one hN n; have hℓD := hℓR.trans hRD; have hA₀ := depth_coeff_nonneg hN hℓ hℓD hA
  have hp := loczPeakCost_nonneg hℓ hℓD hP (layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17))
  have he := loczPeakCost_scale hN hℓ hℓD hA hP
  have hv := (le_add_of_nonneg_right velocityGradientCost_nonneg).trans
    (localVelocityCost_depth (hR.trans_le hRD) hℓ hℓD hℓR)
  have := advGlobalBase_nonneg; have := localVelocityCost_nonneg hR hRD
  calc energyLongCost D R P (loczPeakCost D ℓ P (layerCutCost n 13 17))
      ≤ (advGlobalBase * (A * m N n ^ 4)) *
          (loczPeakBase * A * refLayerScale ^ 3 * m N n ^ 10 * P + m N n ^ 10 * P) := by
        unfold energyLongCost; gcongr
        · exact hv.trans (by gcongr)
        · exact le_mul_of_one_le_left hP (one_le_pow₀ hm)
    _ = energyLongScale A * m N n ^ 14 * P := by unfold energyLongScale; ring

end CriticalNS.Fourier

namespace CriticalNS.Scheme

/-!
## Grid Active

At any fixed time, at most two types of pulses are nonzero; when the main pulse is nonzero, the full windows of all other cells exclude that time. Time regularity and placement still use the full window.
-/

open Chart Rotations Damped Pulse Scale Directions ChoiceSpace Hill

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {U : ℝ}

@[expose] def activeOrbits (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) :=
  open Classical in
  (openOrbits b z t).filter fun i => gridAmplitude Q d b m e G z i t ≠ 0

theorem mem_activeOrbits :
    i ∈ activeOrbits Q d b m e G z t ↔
      i ∈ openOrbits b z t ∧ gridAmplitude Q d b m e G z i t ≠ 0 := by
  simp only [activeOrbits,Finset.mem_filter]

private theorem gridPrimary_open (hb : 0 < b) {j : ↥J}
    (hj : gridAmplitude Q d b m e G z (j, false) t ≠ 0) :
    openOrbits b z t = {(j, false), (j, true)} := by
  have hτ := τ_pos hb
  have hmem : (j, false) ∈ openOrbits b z t := by_contra fun hn => hj (gridAmplitude_off hb hn)
  have hcenter : |t / τ b - (j.val : ℝ)| ≤ 1 / 4 := le_of_not_ge fun ha => hj <| by
    rw [← mul_div_cancel₀ t hτ.ne', gridAmplitude_primary hb, primaryWindow_zero ha]; exact mul_zero _
  refine Finset.Subset.antisymm (fun ⟨k, b'⟩ hi => ?_)
    (Finset.insert_subset_iff.mpr ⟨hmem, Finset.singleton_subset_iff.mpr
      (mem_openOrbits.mpr ⟨mem_selectedOrbits.mpr (.inl rfl), (mem_openOrbits.mp hmem).2⟩)⟩)
  have hw := (mem_openOrbits.mp hi).2
  rw [← mul_div_cancel₀ t hτ.ne', gridWindow_iff hb] at hw
  have hkj : k = j := Subtype.ext (same_cell hw hcenter)
  cases b' <;> simp [hkj]

theorem activeOrbits_subset :
    activeOrbits Q d b m e G z t ⊆ openOrbits b z t :=
  fun _ hi => (mem_activeOrbits.mp hi).1

private theorem activeOrbits_card (hb : 0 < b) :
    (activeOrbits Q d b m e G z t).card ≤ 2 := by
  by_cases h : ∃ j : ↥J, gridAmplitude Q d b m e G z (j, false) t ≠ 0
  · obtain ⟨j, hj⟩ := h
    exact (Finset.card_le_card activeOrbits_subset).trans (by rw [gridPrimary_open hb hj]; simp)
  push Not at h
  have hc : ∀ i ∈ activeOrbits Q d b m e G z t, i.2 = true := fun ⟨j, b'⟩ hi => by
    cases b'; exact ((mem_activeOrbits.mp hi).2 (h j)).elim; rfl
  refine (Finset.card_le_card_of_injOn (t := adjacent (t / τ b)) (fun i : GridIndex J => i.1.val)
    (fun i hi => ?_) fun i hi j hj he => Prod.ext (Subtype.ext he) ((hc i hi).trans (hc j hj).symm)).trans_eq
    (adjacent_card _)
  have hw := (mem_openOrbits.mp (mem_activeOrbits.mp hi).1).2
  rw [← mul_div_cancel₀ t (τ_pos hb).ne', gridWindow_iff hb] at hw
  exact mem_adjacent (by dsimp; linarith)

theorem activeCopies_card (hb : 0 < b) :
    (copies (activeOrbits Q d b m e G z t)).card ≤ 48 := by
  rw [copies_card]; exact Nat.mul_le_mul_right 24 (activeOrbits_card hb)

theorem sum_activeCopies {M : Type*} [AddCommMonoid M] {f : GridCopy J → M}
    (hf : ∀ p ∈ copies (openOrbits b z t), gridAmplitude Q d b m e G z p.1 t = 0 → f p = 0) :
    (∑ p ∈ copies (activeOrbits Q d b m e G z t), f p) =
      ∑ p ∈ copies (openOrbits b z t), f p :=
  Finset.sum_subset (fun _ hp => copies_mem.mpr (activeOrbits_subset (copies_mem.mp hp)))
    fun p hp hp' => hf p hp (by_contra fun hn =>
      hp' (copies_mem.mpr (mem_activeOrbits.mpr ⟨copies_mem.mp hp, hn⟩)))

theorem gridWave_active (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ p ∈ copies (activeOrbits Q d b m e G z t), gridAmplitude Q d b m e G z p.1 t •
        profile l (gridRadius Q d b z p.1) K (gridCopyDir z p) (gridCopyPos l X t p) := by
  rw [gridWave_copies hb]; exact (sum_activeCopies fun p _ h => by rw [h, zero_smul]).symm

theorem gridDerivative_sum (hb : 0 < b) (hd : ∀ k, 0 < d k) (hU : 0 ≤ U)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (t : ℝ) :
    (∑ i ∈ openOrbits b z t, |deriv (gridAmplitude Q d b m e G z i) t| *
        gridRadius Q d b z i ^ 3) ≤ U + gridDerivative U := by
  have ht := τ_pos hb
  have hcomp (j : ↥J) : |deriv (gridAmplitude Q d b m e G z (j, true)) t| *
      gridRadius Q d b z (j, true) ^ 3 ≤ U := by
    rw [mul_comm, ← Real.norm_eq_abs]; change (b⁻¹) ^ 3 * ‖deriv _ t‖ ≤ U
    exact (by gcongr; exact norm_deriv_le_of_lipschitz (hL j) :
      _ ≤ (b⁻¹) ^ 3 * ((U / τ b ^ 2).toNNReal : ℝ)).trans_eq (radius_rate_eq ht (τ_sq hb) hU)
  by_cases h : ∃ j : ↥J, gridAmplitude Q d b m e G z (j, false) t ≠ 0
  · obtain ⟨j, hj⟩ := h
    have hj' := gridPrimary_open hb hj
    rw [hj', Finset.sum_pair (by simp), add_comm]
    refine add_le_add (hcomp j) ?_
    rw [mul_comm, show gridRadius Q d b z (j, false) ^ 3 *
        |deriv (gridAmplitude Q d b m e G z (j, false)) t| = _ from
        primary_rate amplitudeFactor_pos ht
          (gridLength_pos hd Q (mem_openOrbits.mp (by rw [hj']; simp)).1) (midpoint b j) t]
    have := amplitudeFactor_pos
    exact (by gcongr; exact primaryPeak_bound _ : _ ≤ amplitudeFactor * primaryPeak).trans (le_max_left _ _)
  · push Not at h
    rw [← Finset.sum_subset activeOrbits_subset fun i hi hi' => by
      rw [gridAmplitude_deriv_zero hb hd (by_contra fun hn => hi' (mem_activeOrbits.mpr ⟨hi, hn⟩)),
        abs_zero, zero_mul]]
    have hcard := activeOrbits_card (Q := Q) (d := d) (m := m) (e := e) (G := G) (z := z) (t := t) hb
    calc _ ≤ (activeOrbits Q d b m e G z t).card • U := Finset.sum_le_card_nsmul _ _ U fun
          | (j, false), hi => ((mem_activeOrbits.mp hi).2 (h j)).elim
          | (j, true), _ => hcomp j
      _ ≤ (2 : ℝ) * U := by rw [nsmul_eq_mul]; gcongr; exact_mod_cast hcard
      _ ≤ U + gridDerivative U := by linarith [show U ≤ gridDerivative U from le_max_right _ _]

end CriticalNS.Scheme

namespace CriticalNS.Fourier

open Scale Radial

/-!
## Advection Floor

Control both logarithms by a common lower bound h, so scale substitution in the prices does not require the minimal wavelength ℓ to be smaller than the active radius R.
-/

section

open Bogovskii

variable {D h R ℓ P A : ℝ} {N n : ℕ}

theorem lerayDepth_antitone (hD : 0 < D) (hh : 0 < h) (hr : h ≤ R) :
    lerayDepth D R ≤ lerayDepth D h := by
  have := hh.trans_le hr; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold lerayDepth; gcongr

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

theorem advLargeCost_floor (hN : 2 ≤ N) (hh : 0 < h) (hℓ : h ≤ ℓ) (hD : ℓ ≤ D)
    (hr : h ≤ R) (hA : lerayDepth D h ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    advLargeCost n D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      advLargeScale A * m N n ^ 14 * P := by
  have hm := adv_m_ge_one hN n; have hhD := hℓ.trans hD; have hD' := hh.trans_le hhD
  have hA₀ := depth_coeff_nonneg hN hh hhD hA
  have hK := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)
  have hj := loczPeakCost_nonneg (hh.trans_le hℓ) hD hP hK
  have hJ : loczPeakCost D ℓ P (layerCutCost n 13 17) ≤
      loczPeakBase * A * refLayerScale ^ 3 * m N n ^ 10 * P :=
    (show loczPeakCost D ℓ P (layerCutCost n 13 17) ≤ loczPeakCost D h P (layerCutCost n 13 17) by
      have := rawJetMax_nonneg hK curlTopFactor_nonneg; unfold loczPeakCost
      gcongr; exact rawPeakCost_antitone hD' hh hℓ).trans (loczPeakCost_scale hN hh hhD hA hP)
  have := advGlobalBase_nonneg; have := advLargeBase_nonneg
  have hv : localVelocityCost D R + velocityGradientCost ≤ advGlobalBase * (A * m N n ^ 4) :=
    (localVelocityCost_depth hD' hh hhD hr).trans (by gcongr)
  have hfin {U V : ℝ} (hU : U ≤ advGlobalBase * (A * m N n ^ 4)) (hV₀ : 0 ≤ V)
      (hV : V ≤ 2 * (loczPeakBase * A * refLayerScale ^ 3 * m N n ^ 10 * P) + advLargeBase * m N n ^ 10 * P) :
      U * V ≤ advLargeScale A * m N n ^ 14 * P :=
    (mul_le_mul hU hV hV₀ (by positivity)).trans_eq (by unfold advLargeScale; ring)
  have := (activeStress_pos n).le; have := (activeForce_pos n).le
  unfold advLargeCost
  refine max_le ?_ (hfin hv (by positivity) ?_)
  · rw [show 2 * localVelocityCost D R * (loczPeakCost D ℓ P (layerCutCost n 13 17) + layerStressCost n 13 17 * P) =
        localVelocityCost D R * (2 * loczPeakCost D ℓ P (layerCutCost n 13 17) + 2 * layerStressCost n 13 17 * P) by ring]
    refine hfin ((le_add_of_nonneg_right velocityGradientCost_nonneg).trans hv) (by positivity) ?_
    have hstress : 2 * layerStressCost n 13 17 ≤ advLargeBase * m N n ^ 10 :=
      (mul_le_mul_of_nonneg_left (activeStress_scale hN n) zero_le_two).trans (by
        rw [← mul_assoc]; have := activeStressBase_nonneg; gcongr; exact le_max_left _ _; norm_num)
    gcongr
  · have hf := activeForce_scale hN n; have := activeForceBase_nonneg
    gcongr
    · linarith
    · exact hf.trans (by gcongr; exact le_max_right _ _; norm_num)

theorem lerayDepth_eta {d g q : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hm : 1 ≤ m N n) :
    lerayDepth (1/pace.L d g N n) (η (pace.B N n) q) ≤ depthCost d g q * m N n ^ 4 := by
  have h1 : (1 : ℝ) ≤ m N n ^ 4 := one_le_pow₀ hm
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he : Real.log ((1 / pace.L d g N n) / η (pace.B N n) q) ≤
      Real.log ((1 / Scale.L d g N n) / η (Scale.B N n) q) := by
    gcongr
    · exact pace.L_ge hd hg N n
    · exact Real.rpow_le_rpow_of_nonpos (pace.B_pos N n) (pace.B_le N n) (neg_nonpos.mpr hq)
  rw [depth_log hd] at he
  have hp : Scale.P (m N n) - Scale.P N ≤ m N n ^ 4 := (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  unfold depthCost lerayDepth
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  gcongr
  nlinarith [neg_le_abs (Real.log d), abs_nonneg (Real.log d)]

end

/-!
## Energy Pair Sum

Energy pairings before and after realized localization. New errors are controlled by the velocity difference, applying weighted two-tier prices across the entire band family.
-/

section

variable [CriticalNS.Scale.Exponents]
open UnitAddTorus Rotations Chart Filter
open scoped FourierTransform Topology ComplexConjugate

open Damped
variable {b D R C P Q P' Q' ℓ : ℝ} {n : ℕ} {v : Slice}

theorem AdvectionBase.pair_sum (V : AdvectionBase n D R b C v)
    (hb : 0 < b) (hR : 0 < R) (hr : R ≤ D/40)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : 0 ≤ P') (hq' : 0 ≤ Q')
    {Z W : Bands D ℓ → Slice}
    (hz : ∀ w : Bands D ℓ, VelocityBounds D (wavelength D w) b P Q (Z w))
    (hw : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P' Q' (W w))
    (he : ∀ w, W w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (Z w))) :
    |∫ x, ⟪v x,(∑ i, W i) x⟫ ∂boxVolume D⁻¹| ≤
      |∫ x, ⟪v x,(∑ i, Z i) x⟫ ∂boxVolume D⁻¹| +
        pairPrice b R (energyShortCost n C Q Q') (energyLongCost D R P P') := by
  have hD : 0 < D := by linarith
  have hp₀ := energyLongCost_nonneg hR (by linarith : R ≤ D) hp hp'
  have hq₀ := energyShortCost_nonneg n C hq hq'
  refine (locen D V.smooth (fun i => (hz i).smooth) (fun i => (hw i).smooth)).trans ?_
  gcongr
  refine (Finset.sum_le_sum fun (i : Bands D ℓ) _ => ?_).trans (sum_pairProfile hb hR hD hq₀ hp₀)
  have hd := wavelength_pos hD i
  have hzi := band_unprojected hD hd hb hp hq (hz i)
  have hwi := LocalizedBounds.mono (hw i) (lt_min hd hR) le_rfl
    (show Q' * localMass b R (wavelength D i) ≤ Q' * bandMass b (wavelength D i) by
      gcongr; exact min_le_left _ _)
  unfold pairProfile
  refine le_min ((V.energy_short_exact hR hr hzi hwi (he i)).trans (mul_le_mul_of_nonneg_left ?_ hq₀)) ?_
  · calc advLocal b R (wavelength D i)
        ≤ (√b)⁻¹ * (√b * wavelength D i) / R := by unfold advLocal; gcongr; exact bandMass_le hb hd
      _ = wavelength D i / R := by field_simp
  · rw [← advection_large hb hd]
    exact V.energy_long_exact hD hR hzi (hw i)

end

end CriticalNS.Fourier

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Scheme.gridRadiusLower Q > 0`. -/
@[positivity CriticalNS.Scheme.gridRadiusLower _]
meta def evalSchemeGridRadiusLower : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scheme.gridRadiusLower $Q) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Scheme.gridRadiusLower_pos $Q))
  | _, _, _ => throwError "not Scheme.gridRadiusLower"

/-- `positivity` extension: `Scheme.gridRadiusUpper Q > 0`. -/
@[positivity CriticalNS.Scheme.gridRadiusUpper _]
meta def evalSchemeGridRadiusUpper : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scheme.gridRadiusUpper $Q) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Scheme.gridRadiusUpper_pos $Q))
  | _, _, _ => throwError "not Scheme.gridRadiusUpper"

/-- `positivity` extension: `Scheme.gridHeight Q > 0`. -/
@[positivity CriticalNS.Scheme.gridHeight _]
meta def evalSchemeGridHeight : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scheme.gridHeight $Q) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Scheme.gridHeight_pos $Q))
  | _, _, _ => throwError "not Scheme.gridHeight"

/-- `positivity` extension: `Scheme.gridMass > 0`. -/
@[positivity CriticalNS.Scheme.gridMass]
meta def evalSchemeGridMass : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scheme.gridMass) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Scheme.gridMass_pos))
  | _, _, _ => throwError "not Scheme.gridMass"

/-- `positivity` extension: `Scheme.gridEnergy Q > 0`. -/
@[positivity CriticalNS.Scheme.gridEnergy _]
meta def evalSchemeGridEnergy : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Scheme.gridEnergy $Q) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Scheme.gridEnergy_pos $Q))
  | _, _, _ => throwError "not Scheme.gridEnergy"

end Mathlib.Meta.Positivity
