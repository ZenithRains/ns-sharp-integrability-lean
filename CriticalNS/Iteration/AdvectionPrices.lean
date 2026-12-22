module

public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Iteration.AdvectionBands
public import CriticalNS.Iteration.DampedTime
public import CriticalNS.Iteration.GridOrbits
public import CriticalNS.Scales.Regimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Advection Scale Factors, Energy Pair Sums, and Active Impulse Bounds

Monograph chapter `CriticalNS.Iteration.AdvectionPrices` consolidating 10 topological layer sections.
-/

public section
noncomputable section

namespace CriticalNS.Fourier

/-!
## Advection Factors

Geometric and field constants in the advection term, retaining each power of m and the logarithm induced by the band depth.
-/

open Radial HarmonicMean Scale
open scoped Real

variable {D R ℓ : ℝ} {N n : ℕ}

theorem adv_m_ge_one (hN : 2 ≤ N) (n : ℕ) : 1 ≤ m N n := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg n)

variable [CriticalNS.Scale.Exponents]

private theorem inv_zeta_scale (hN : 2 ≤ N) (n : ℕ) : (zeta n)⁻¹ ≤ zetaFactor * m N n ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (layerFactor_ref_scale hN n) (by norm_num : (0 : ℝ) ≤ 4)
  rw [layerFactor, show (17 : ℝ) - 13 = 4 by norm_num, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by norm_num), one_mul] at h
  exact h.trans_eq (by unfold refLayerScale zetaFactor; ring)

@[expose] def advVelocityBase := innerVelocityFactor jetLeading * zetaFactor^3
@[expose] def advGradientBase := innerGradientFactor jetLeading * zetaFactor^4

private theorem advVelocityBase_nonneg : 0 ≤ advVelocityBase := by
  have hi := innerVelocityFactor_nonneg jetLeading_nonneg
  unfold advVelocityBase
  positivity

private theorem advVelocity_scale (hN : 2 ≤ N) (n : ℕ) :
    advVelocity n ≤ advVelocityBase * m N n ^ 6 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (zeta_pos n).le)
    (inv_zeta_scale hN n) 3) (innerVelocityFactor_nonneg jetLeading_nonneg)).trans_eq ?_
  unfold advVelocityBase
  ring

private theorem advGradient_scale (hN : 2 ≤ N) (n : ℕ) :
    advGradient n ≤ advGradientBase * m N n ^ 8 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (zeta_pos n).le)
    (inv_zeta_scale hN n) 4) (innerGradientFactor_nonneg jetLeading_nonneg)).trans_eq ?_
  unfold advGradientBase
  ring

@[expose] def advOutsideBase (C : ℝ) :=
  (profileL2 weight * √zetaFactor ^ 3 + gradL2 weight * √zetaFactor ^ 5) * √C

private theorem advOutsideBase_nonneg (C : ℝ) : 0 ≤ advOutsideBase C := by
  have ha := profileL2_nonneg weight
  have hb := gradL2_nonneg weight
  unfold advOutsideBase
  positivity

private theorem outerConstant_scale (hN : 2 ≤ N) (n : ℕ) :
    outerConstant n ≤ profileL2 weight * √zetaFactor ^ 3 * m N n ^ 3 +
      gradL2 weight * √zetaFactor ^ 5 * m N n ^ 5 := by
  have hm := m_nonneg N n
  have hz := zeta_pos n
  have hzf := zetaFactor_pos
  have hc := profileL2_nonneg weight
  have hh := gradL2_nonneg weight
  have h := inv_zeta_scale hN n
  have hs : (√((zeta n)^3))⁻¹ ≤ (√zetaFactor * m N n)^3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [inv_pow,Real.sq_sqrt (by positivity),← inv_pow,pow_right_comm,
      mul_pow,Real.sq_sqrt hzf.le]
    exact pow_le_pow_left₀ (by positivity) h 3
  rw [outerConstant,div_eq_mul_inv]
  refine (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hh)) hs
    (by positivity) (by positivity)).trans_eq ?_
  have he : √zetaFactor ^ 5 = zetaFactor * √zetaFactor ^ 3 := by
    rw [show (5:ℕ) = 2 + 3 by decide,pow_add,Real.sq_sqrt hzf.le]
  rw [he]
  ring

private theorem outerOldCost_scale (hN : 2 ≤ N) (n : ℕ) (C : ℝ) :
    outerOldCost n C ≤ advOutsideBase C * m N n ^ 5 := by
  have hzf := zetaFactor_pos
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (adv_m_ge_one hN n) (by decide : 3 ≤ 5))
    (mul_nonneg (profileL2_nonneg weight) (by positivity : 0 ≤ √zetaFactor ^ 3))
  refine (mul_le_mul_of_nonneg_right ((outerConstant_scale hN n).trans
    (add_le_add h le_rfl)) (Real.sqrt_nonneg C)).trans_eq ?_
  unfold advOutsideBase
  ring

@[expose] def advGlobalBase :=
  4/3 * kernelMoment (greenProfile bandProfile) 0 + greenTaylorCost [] + velocityGradientCost

omit [CriticalNS.Scale.Exponents] in
private theorem advGlobalBase_nonneg : 0 ≤ advGlobalBase :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (kernelMoment_nonneg _ _))
    (greenTaylorCost_nonneg _)) velocityGradientCost_nonneg

omit [CriticalNS.Scale.Exponents] in
private theorem localVelocityCost_depth (hR : 0 < R) (hRD : R ≤ D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) :
    localVelocityCost D R + velocityGradientCost ≤ advGlobalBase * lerayDepth D ℓ := by
  have hD := hR.trans_le hRD
  have hl := lerayDepth_ge_one hℓ (hℓR.trans hRD)
  have he := Real.log_le_log (div_pos hD hR) (div_le_div_of_nonneg_left hD.le hℓ hℓR)
  have hd : lerayDepth D R ≤ lerayDepth D ℓ :=
    add_le_add_right (div_le_div_of_nonneg_right he (Real.log_nonneg (by norm_num))) _
  rw [advGlobalBase,add_mul,add_mul]
  exact add_le_add (add_le_add
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) (kernelMoment_nonneg _ _)) hl)
    (mul_le_mul_of_nonneg_left hd (greenTaylorCost_nonneg _)))
    (le_mul_of_one_le_right velocityGradientCost_nonneg hl)

@[expose] def activeForceBase := layerForceConstant * refLayerScale
@[expose] def activeStressBase := layerStressConstant * refLayerScale^2
@[expose] def activeCutBase := cost 1 * refLayerScale

theorem activeForceBase_nonneg : 0 ≤ activeForceBase := by
  unfold activeForceBase layerForceConstant
  positivity

theorem activeStressBase_nonneg : 0 ≤ activeStressBase := by
  unfold activeStressBase layerStressConstant
  positivity

theorem activeForce_scale_sharp (hN : 2 ≤ N) (n : ℕ) :
    layerForceCost n 13 17 ≤ activeForceBase * m N n ^ shellExp := by
  have hc : 0 ≤ layerForceConstant := by unfold layerForceConstant; positivity
  refine (layerForceCost_le n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
    (by norm_num)).trans ?_
  rw [activeForceBase,mul_assoc]
  exact mul_le_mul_of_nonneg_left (layerFactor_ref_sharp hN n) hc

theorem activeForce_scale (hN : 2 ≤ N) (n : ℕ) :
    layerForceCost n 13 17 ≤ activeForceBase * m N n ^ 2 := by
  have hc : 0 ≤ layerForceConstant := by unfold layerForceConstant; positivity
  refine (layerForceCost_le n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
    (by norm_num)).trans ?_
  rw [activeForceBase,mul_assoc]
  exact mul_le_mul_of_nonneg_left (layerFactor_ref_scale hN n) hc

theorem activeStress_scale (hN : 2 ≤ N) (n : ℕ) :
    layerStressCost n 13 17 ≤ activeStressBase * m N n ^ 4 := by
  have hc : 0 ≤ layerStressConstant := by unfold layerStressConstant; positivity
  refine (layerStressCost_le n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
    (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 2) hc).trans_eq ?_
  unfold activeStressBase
  ring

private theorem activeCut_scale (hN : 2 ≤ N) (n : ℕ) :
    layerCutCost n 3 7 1 ≤ activeCutBase * m N n ^ 2 := by
  have he : layerFactor n 3 7 = layerFactor n 13 17 := by norm_num [layerFactor]
  rw [layerCutCost,pow_one,he,activeCutBase,mul_assoc]
  exact mul_le_mul_of_nonneg_left (layerFactor_ref_scale hN n) (cost_nonneg _)

end CriticalNS.Fourier

namespace CriticalNS.Scheme

/-!
## Grid Orbit Bounds

Main pulses retain exact coefficients for cubed radius, mass, and energy. The uniform upper bound separates the scale rate from the amplitude rate.
-/

section

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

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
  val_le x := (h.val_le x).trans (mul_le_mul_of_nonneg_right hF (Real.rpow_nonneg hb _))
  grad_le x := (h.grad_le x).trans (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hb _))

theorem add [Scale.Exponents] {D b F₁ F₂ H₁ H₂ : ℝ} {u₁ u₂ : Slice}
    (h₁ : DriftBounds D b F₁ H₁ u₁) (h₂ : DriftBounds D b F₂ H₂ u₂) :
    DriftBounds D b (F₁ + F₂) (H₁ + H₂) (u₁ + u₂) where
  smooth := h₁.smooth.add h₂.smooth
  div_zero := by
    have hsum : u₁ + u₂ = ∑ k : Fin 2, ![u₁, u₂] k := by
      simp [Fin.sum_univ_two]
    rw [hsum, divergenceX_finset (fun k _ => by fin_cases k <;> [exact h₁.smooth; exact h₂.smooth]),
      Fin.sum_univ_two]
    simp [h₁.div_zero, h₂.div_zero]
  val_le x := by
    calc ‖(u₁ + u₂) x‖ ≤ ‖u₁ x‖ + ‖u₂ x‖ := norm_add_le _ _
      _ ≤ F₁ * b ^ Scale.driftVelExp + F₂ * b ^ Scale.driftVelExp :=
        add_le_add (h₁.val_le x) (h₂.val_le x)
      _ = (F₁ + F₂) * b ^ Scale.driftVelExp := by ring
  grad_le x := by
    have hg : spatialGradient D (u₁ + u₂) x =
        spatialGradient D u₁ x + spatialGradient D u₂ x := by
      ext j
      simp only [spatialGradient_apply, partialSlice_add h₁.smooth h₂.smooth,
        Pi.add_apply, PiLp.add_apply, smul_add]
    calc ‖spatialGradient D (u₁ + u₂) x‖
        ≤ ‖spatialGradient D u₁ x‖ + ‖spatialGradient D u₂ x‖ := by rw [hg]; exact norm_add_le _ _
      _ ≤ H₁ * b ^ Scale.driftGradExp + H₂ * b ^ Scale.driftGradExp :=
        add_le_add (h₁.grad_le x) (h₂.grad_le x)
      _ = (H₁ + H₂) * b ^ Scale.driftGradExp := by ring

end DriftBounds
@[expose] def gridHeight (Q : ℝ) := max (travel Q) orbitHeight
@[expose] def gridMass := max amplitudeFactor orbitHeight
@[expose] def gridEnergy (Q : ℝ) := max (amplitudeFactor * travel Q) (orbitHeight ^ 2)
@[expose] def gridDerivative (U : ℝ) := max (amplitudeFactor * primaryPeak) U

private theorem gridRadiusFactor_pos (Q : ℝ) : 0 < gridRadiusFactor Q :=
  Real.rpow_pos_of_pos (div_pos amplitudeFactor_pos (travel_pos Q)) _

theorem gridRadiusLower_pos (Q : ℝ) : 0 < gridRadiusLower Q :=
  lt_min zero_lt_one (gridRadiusFactor_pos _)

theorem gridRadiusUpper_pos (Q : ℝ) : 0 < gridRadiusUpper Q :=
  lt_max_of_lt_left zero_lt_one

theorem gridHeight_pos (Q : ℝ) : 0 < gridHeight Q := lt_max_of_lt_left (travel_pos _)

theorem gridMass_pos : 0 < gridMass := lt_max_of_lt_left amplitudeFactor_pos

theorem gridEnergy_pos (Q : ℝ) : 0 < gridEnergy Q :=
  lt_max_of_lt_left (mul_pos amplitudeFactor_pos (travel_pos _))

private theorem gridRadiusFactor_cube (Q : ℝ) :
    gridRadiusFactor Q ^ 3 = amplitudeFactor / travel Q := by
  rw [gridRadiusFactor,← Real.rpow_mul_natCast (div_pos amplitudeFactor_pos (travel_pos Q)).le]
  norm_num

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
  rcases i with ⟨j,_|_⟩
  · refine (min_le_right _ _).trans ?_
    apply (pow_le_pow_iff_left₀ (gridRadiusFactor_pos Q).le
      (mul_pos hb (gridRadius_pos hb hd Q hi)).le (by decide : 3 ≠ 0)).mp
    rw [gridRadiusFactor_cube,gridRadius_primary_cube hb hd hi]
    apply div_le_div_of_nonneg_left amplitudeFactor_pos.le (gridLength_pos hd Q hi)
    exact gridLength_le
  · change gridRadiusLower Q ≤ b * b⁻¹
    rw [mul_inv_cancel₀ hb.ne']
    exact min_le_left _ _

theorem gridRadius_upper (hb : 1 ≤ b) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i ≤ gridRadiusUpper Q * b^(-1+γ/3) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hγ : b^(-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (neg_nonpos.mpr hg)
  apply (mul_le_mul_iff_right₀ hb').mp
  rw [show b * (gridRadiusUpper Q * b^(-1+γ/3)) = gridRadiusUpper Q * b^(γ/3) by
    rw [mul_left_comm,mul_comm b,← Real.rpow_add_one hb'.ne']
    ring_nf]
  rcases i with ⟨j,_|_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hb' _).le)
    apply (pow_le_pow_iff_left₀ (mul_pos hb' (gridRadius_pos hb' hd' Q hi)).le
      (mul_pos (gridRadiusFactor_pos Q) (Real.rpow_pos_of_pos hb' _)).le (by decide : 3 ≠ 0)).mp
    have hlen : travel Q * b^(-γ) ≤ gridLength Q d z j := by
      have hn : kind (z j).1 ≠ Sum.inl () := (mem_selectedOrbits.mp hi).resolve_left (by simp)
      unfold gridLength
      cases h : kind (z j).1 with
      | inl a => exact (hn h).elim
      | inr k => exact mul_le_mul_of_nonneg_left (le_min (hd k) hγ) (travel_pos _).le
    rw [gridRadius_primary_cube hb' hd' hi,mul_pow,gridRadiusFactor_cube,
      ← Real.rpow_mul_natCast hb'.le,show γ/3*(↑(3:ℕ):ℝ) = γ by push_cast; ring]
    refine (div_le_div_of_nonneg_left amplitudeFactor_pos.le
      (mul_pos (travel_pos _) (Real.rpow_pos_of_pos hb' _)) hlen).trans_eq ?_
    rw [Real.rpow_neg hb'.le,div_mul_eq_div_div,div_inv_eq_mul]
  · change b * b⁻¹ ≤ _
    rw [mul_inv_cancel₀ hb'.ne']
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow hb (by positivity))

theorem GridScale.radius_upper [Scale.Exponents] {l : ℝ} {K : Hill.Kernel}
    (hs : GridScale Q D b l γ K d) (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i ≤ gridRadiusUpper Q * b ^ (-1 + γ / 3) :=
  gridRadius_upper hs.one_le_b hs.γ_nonneg hs.band_floor hi

theorem gridAmplitude_height (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    |gridAmplitude Q d b m e G z i t| ≤ gridHeight Q / τ b := by
  have ht := τ_pos hb
  rcases i with ⟨j,_|_⟩
  · rw [abs_of_nonneg (gridAmplitude_nonneg hb hd _ _ _ _ _ _ _)]
    have hl : 0 ≤ gridLength Q d z j := (choiceLength_mem Q hd _).1
    change gridLength Q d z j / τ b * primaryWindow _ ≤ _
    exact (mul_le_of_le_one_right (div_nonneg hl ht.le) (window_le_one _)).trans
      (div_le_div_of_nonneg_right (gridLength_le.trans (le_max_left _ _)) ht.le)
  · exact (cellAmp_size ht hm hd hG Q e j (kind (z j).1) t).2.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)

private theorem gridAmplitude_primary_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : (j,false) ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z (j,false) t * gridRadius Q d b z (j,false)^3 =
      amplitudeFactor * τ b * primaryWindow ((t-midpoint b j)/τ b) :=
  primary_mass amplitudeFactor_pos (τ_pos hb) (gridLength_pos hd Q hi) _

private theorem gridAmplitude_primary_energy (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : (j,false) ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z (j,false) t ^ 2 * gridRadius Q d b z (j,false)^3 =
      amplitudeFactor * gridLength Q d z j * primaryWindow ((t-midpoint b j)/τ b)^2 := by
  rw [sq,mul_assoc,gridAmplitude_primary_mass hb hd hi]
  change (gridLength Q d z j / τ b * primaryWindow _) * _ = _
  have ht := τ_pos hb
  field_simp

theorem gridAmplitude_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| * gridRadius Q d b z i^3 ≤ gridMass * τ b := by
  have ht := τ_pos hb
  rcases i with ⟨j,_|_⟩
  · rw [abs_of_nonneg (gridAmplitude_nonneg hb hd _ _ _ _ _ _ _),
      gridAmplitude_primary_mass hb hd hi]
    exact (mul_le_of_le_one_right (mul_pos amplitudeFactor_pos ht).le (window_le_one _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  · change |cellAmp _ _ _ _ _ _ _ _ _| * (b⁻¹)^3 ≤ _
    rw [τ_sq hb]
    refine (mul_le_mul_of_nonneg_right (cellAmp_size ht hm hd hG Q e _ _ _).2
      (sq_nonneg _)).trans ?_
    rw [show orbitHeight / τ b * τ b ^ 2 = orbitHeight * τ b by field_simp]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le

theorem gridAmplitude_energy (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z i t ^ 2 * gridRadius Q d b z i^3 ≤ gridEnergy Q := by
  have ht := τ_pos hb
  rcases i with ⟨j,_|_⟩
  · rw [gridAmplitude_primary_energy hb hd hi]
    have hl : 0 ≤ gridLength Q d z j := (choiceLength_mem Q hd _).1
    exact (mul_le_of_le_one_right (mul_nonneg amplitudeFactor_pos.le hl)
      (pow_le_one₀ (window_nonneg _) (window_le_one _))).trans
        ((mul_le_mul_of_nonneg_left gridLength_le amplitudeFactor_pos.le).trans (le_max_left _ _))
  · change cellAmp _ _ _ _ _ _ _ _ _ ^ 2 * (b⁻¹)^3 ≤ _
    rw [τ_sq hb,← sq_abs]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (cellAmp_size ht hm hd hG Q e _ _ _).2 2)
      (sq_nonneg _)).trans ?_
    rw [← mul_pow,div_mul_cancel₀ _ ht.ne']
    exact le_max_right _ _

private theorem gridAmplitude_derivative_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (hi : i ∈ selectedOrbits z) :
    |deriv (gridAmplitude Q d b m e G z i) t| * gridRadius Q d b z i^3 ≤
      gridDerivative U := by
  have ht := τ_pos hb
  rcases i with ⟨j,_|_⟩
  · rw [mul_comm,show gridRadius Q d b z (j,false) ^ 3 *
        |deriv (gridAmplitude Q d b m e G z (j,false)) t| = _ from
        primary_rate amplitudeFactor_pos ht (gridLength_pos hd Q hi) (midpoint b j) t]
    exact (mul_le_mul_of_nonneg_left (primaryPeak_bound _) amplitudeFactor_pos.le).trans
      (le_max_left _ _)
  · have h : |deriv (gridAmplitude Q d b m e G z (j,true)) t| ≤
        ((U / τ b ^ 2).toNNReal : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz (hL j)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (inv_pos.mpr hb).le _)).trans
      ((radius_rate_eq ht (τ_sq hb) hU).trans_le (le_max_right _ _))

theorem gridBand_lower {d₀ : ℝ} {k : ℕ} (h₀ : 0 < d₀) (h : b^(-γ) ≤ wavelength d₀ k)
    (a : Fin (k+1)) : b^(-γ) ≤ gridBand d₀ k a :=
  h.trans ((wavelength_strictAnti h₀).antitone (Nat.le_of_lt_succ a.isLt))

theorem gridAmplitude_height_rpow (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    |gridAmplitude Q d b m e G z i t| ≤ gridHeight Q * b^(3/2 : ℝ) := by
  refine (gridAmplitude_height hb hd hm hG).trans_eq ?_
  rw [τ_rpow hb,Real.rpow_neg hb.le,div_inv_eq_mul]

theorem gridCenter_lip (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) {l M : ℝ} {V : Velocity} {X : ℝ → Vec}
    (hX : CenterMotion l (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) X)
    (hV : ∀ t ∈ gridWindow b i, ‖V t (scaledWrap l (X t))‖ ≤ M) :
    LipschitzOnWith (gridHeight Q * b^(3/2 : ℝ) + M).toNNReal X (gridWindow b i) := by
  refine hX.lipschitzOnWith (M := M) (U := gridHeight Q * b^(3/2 : ℝ)) ?_ hV
  intro u _
  rw [gridDir_norm,mul_one]
  exact gridAmplitude_height_rpow hb hd hm hG

end

/-!
## Grid Wave

Perturbations with a fixed full-window indexing and their finite representation at each instant. Nominal energy is summed directly over the actually selected orbits still within the full window.
-/

section

variable [CriticalNS.Scale.Exponents]
open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

/-! Realized velocity of all selected pulses at the current unit time t; centers are in physical coordinates and l is the reciprocal period. -/
@[expose] def gridWave (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (t : ℝ) : Slice :=
  ∑ i ∈ selectedOrbits z, pulseOrbit (periodVelocity (l*gridRadius Q d b z i) K)
    (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t)

omit [CriticalNS.Scale.Exponents] in
private theorem sum_openOrbits {F : Type*} [AddCommMonoid F] (hb : 0 < b)
    {f : GridIndex J → F} (hf : ∀ i, gridAmplitude Q d b m e G z i t = 0 → f i = 0) :
    (∑ i ∈ openOrbits b z t, f i) = ∑ j : ↥J, (f (j,false) + f (j,true)) := by
  rw [Finset.sum_subset (Finset.subset_univ (openOrbits b z t))
    (fun i _ hi => hf i (gridAmplitude_off hb hi)),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (Fintype.sum_bool _).trans (add_comm _ _)

omit [CriticalNS.Scale.Exponents] in
private theorem gridWave_open (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ i ∈ openOrbits b z t, pulseOrbit (periodVelocity (l*gridRadius Q d b z i) K)
        (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t) := by
  refine (Finset.sum_subset (fun _ h => (mem_openOrbits.mp h).1) ?_).symm
  intro i _ hi
  funext x
  simp [pulseOrbit,gridAmplitude_off hb hi]

omit [CriticalNS.Scale.Exponents] in
theorem gridWave_copies (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ p ∈ copies (openOrbits b z t), gridAmplitude Q d b m e G z p.1 t •
        profile l (gridRadius Q d b z p.1) K (rotate p.2 (gridDir z p.1))
          (act p.2 (scaledWrap l (X p.1 t))) := by
  rw [gridWave_open hb]
  exact orbit_sum_profiles _ _ _ (fun i => gridAmplitude Q d b m e G z i t) _ _
    (fun i => scaledWrap l (X i t))

omit [CriticalNS.Scale.Exponents] in
theorem gridWave_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hs : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    SmoothSlice (gridWave l Q d b m e G z K X t) := by
  rw [gridWave_copies hb]
  refine smoothSlice_sum _ (fun p hp => ?_)
  have hi := copies_mem.mp hp
  exact (smooth_profile hl (gridRadius_pos hb hd Q (mem_openOrbits.mp hi).1)
    (hs _ hi) _ _).smul _

omit [CriticalNS.Scale.Exponents] in
private theorem openOrbits_nominal_sum (hb : 0 < b) :
    (∑ i ∈ openOrbits b z (τ b * s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b (η b γ) (energyAt E b a) G z i (τ b * s))) =
    ∑ j : ↥J, (primaryNominal Q d b s j (kind (z j).1) +
      compensationNominal Q d b a γ E G s j (kind (z j).1)) := by
  rw [sum_openOrbits (Q := Q) (d := d) (m := η b γ) (e := energyAt E b a) (G := G) hb
    (by intro i hi; simp [hi,nominal])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gridAmplitude_primary hb]
  rfl

omit [CriticalNS.Scale.Exponents] in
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
    Energy.target (η b γ) (energyAt E b a s) (G s) ^ 2 :=
  (openOrbits_nominal_sum hb).trans (grid_nominal hb ha hd Q hT hs he hg hG hblank hz)

omit [CriticalNS.Scale.Exponents] in
theorem gridAmplitude_of_zero_nominal (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) = 0) (i : GridIndex J) :
    gridAmplitude Q d b m e G z i t = 0 := by
  by_cases hi : i ∈ openOrbits b z t
  · have hpos (j : GridIndex J) (hj : j ∈ openOrbits b z t) :
        0 < (orbitCount : ℝ) * CV * gridRadius Q d b z j ^ 3 :=
      mul_pos (mul_pos (by exact_mod_cast orbitCount_pos) CV_pos)
        (pow_pos (gridRadius_pos hb hd Q (mem_openOrbits.mp hj).1) _)
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (hpos j hj).le (sq_nonneg _))).mp hn i hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hpos i hi).ne')
  · exact gridAmplitude_off hb hi

omit [CriticalNS.Scale.Exponents] in
private theorem gridWave_of_zero (ha : ∀ i, gridAmplitude Q d b m e G z i t = 0) :
    gridWave l Q d b m e G z K X t = 0 := by
  funext x
  simp [gridWave,Finset.sum_apply,pulseOrbit,ha]

omit [CriticalNS.Scale.Exponents] in
theorem gridWave_low (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (he : e s ≤ 6*m)
    (hn : (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) = Energy.target m (e s) (G s)^2) :
    gridWave l Q d b m e G z K X (τ b*s) = 0 := by
  rw [Energy.target_zero hm he, sq,zero_mul] at hn
  exact gridWave_of_zero (gridAmplitude_of_zero_nominal hb hd hn)

end

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Advection Prices

Two prices for advection and energy, keeping pre-projection (P, Q) and post-projection (P', Q') separate.
In particular, the layer-width loss of the outer stress acts only on Q, while that of the long-wave part acts only on P.
-/

variable [CriticalNS.Scale.Exponents]
open Scale
open scoped Real

variable {D R ℓ C P Q P' Q' : ℝ} {N n : ℕ}

@[expose] def advInnerBase (C : ℝ) :=
  max (2 * (innerOldCost C * advVelocityBase))
    (max (innerOldCost C * advGradientBase) (velocityGradientCost * advVelocityBase))

@[expose] def advOuterBase :=
  max (2 * (2 + activeStressBase))
    (2 + activeForceBase + 2 * (1 + activeForceBase) * activeCutBase)

@[expose] def advLargeBase := max (2 * activeStressBase) activeForceBase

theorem advInnerBase_nonneg (C : ℝ) : 0 ≤ advInnerBase C :=
  le_max_of_le_left (mul_nonneg (by norm_num)
    (mul_nonneg (innerOldCost_nonneg C) advVelocityBase_nonneg))

private theorem advOuterBase_nonneg : 0 ≤ advOuterBase :=
  le_max_of_le_left (mul_nonneg (by norm_num) (add_nonneg (by norm_num) activeStressBase_nonneg))

private theorem advLargeBase_nonneg : 0 ≤ advLargeBase :=
  le_max_of_le_right activeForceBase_nonneg

theorem advInnerCost_scale (hN : 2 ≤ N) (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) :
    advInnerCost n C Q ≤ advInnerBase C * m N n ^ 8 * Q := by
  have hv := (advVelocity_scale hN n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (adv_m_ge_one hN n) (by decide : 6 ≤ 8)) advVelocityBase_nonneg)
  have hg := advGradient_scale hN n
  have ho := innerOldCost_nonneg C
  have hd := velocityGradientCost_nonneg
  have hm : 0 ≤ m N n ^ 8 := by positivity
  rw [advInnerCost,advInnerBase,max_mul_of_nonneg _ _ hm,max_mul_of_nonneg _ _ hm,
    max_mul_of_nonneg _ _ hQ,max_mul_of_nonneg _ _ hQ]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv ho) hQ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg ho) hQ).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hd) hQ).trans_eq (by ring)

private theorem energyShortCost_terms (hN : 2 ≤ N) (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    energyShortCost n C Q Q' ≤ innerOldCost C * (advVelocityBase * m N n ^ 6) * Q +
      (Q'+Q) * (advOutsideBase C * m N n ^ 5) :=
  add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (advVelocity_scale hN n) (innerOldCost_nonneg C)) hQ)
    (mul_le_mul_of_nonneg_left (outerOldCost_scale hN n C) (add_nonneg hQ' hQ))

omit [CriticalNS.Scale.Exponents] in
private theorem energyLongCost_terms (hR : 0 < R) (hRD : R ≤ D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    energyLongCost D R P P' ≤ advGlobalBase * lerayDepth D ℓ * (P'+P) :=
  mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right velocityGradientCost_nonneg).trans
    (localVelocityCost_depth hR hRD hℓ hℓR)) (add_nonneg hP' hP)

private theorem activeOuter_stress (hN : 2 ≤ N) (n : ℕ) :
    2 * (2 + layerStressCost n 13 17) ≤ advOuterBase * m N n ^ 4 := by
  have hm : 1 ≤ m N n ^ 4 := one_le_pow₀ (adv_m_ge_one hN n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hm))
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) hm) (activeStress_scale hN n))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

private theorem activeOuter_force (hN : 2 ≤ N) (n : ℕ) :
    2 + layerForceCost n 13 17 + 2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 ≤
      advOuterBase * m N n ^ 4 := by
  have hm : 1 ≤ m N n ^ 2 := one_le_pow₀ (adv_m_ge_one hN n)
  have he : 1 ≤ m N n ^ 4 := one_le_pow₀ (adv_m_ge_one hN n)
  have hf := activeForce_scale hN n
  have hf' := hf.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (adv_m_ge_one hN n) (by decide : 2 ≤ 4)) activeForceBase_nonneg)
  have hc := activeCut_scale hN n
  have hz := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  have ha := activeForceBase_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans he))
  refine (add_le_add (add_le_add (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) he) hf')
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hm hf) (by norm_num : (0:ℝ) ≤ 2))
      hc hz (by positivity))).trans_eq ?_
  ring

private theorem advOuterCost_terms (hN : 2 ≤ N) (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    advOuterCost n C Q Q' ≤ (2*Q' + advOuterBase * m N n ^ 4 * Q) *
      (advOutsideBase C * m N n ^ 5) := by
  have hm := m_nonneg N n
  have hb := advOuterBase_nonneg
  have ho := outerOldCost_nonneg n C
  have ho' := outerOldCost_scale hN n C
  have hp : 0 ≤ 2*Q' + advOuterBase * m N n ^ 4 * Q := by positivity
  apply max_le
  · refine mul_le_mul ?_ ho' ho hp
    rw [mul_add,← mul_assoc _ (2+_)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (activeOuter_stress hN n) hQ)
  · refine mul_le_mul ?_ ho' ho hp
    refine le_trans ?_ (add_le_add (le_mul_of_one_le_left hQ' (by norm_num : (1:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_right (activeOuter_force hN n) hQ))
    exact le_of_eq (by ring)

private theorem advLargeCost_terms (hN : 2 ≤ N) (n : ℕ) (hR : 0 < R) (hRD : R ≤ D)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    advLargeCost n D R P P' ≤
      advGlobalBase * lerayDepth D ℓ * (2*P' + advLargeBase * m N n ^ 4 * P) := by
  have hf := activeForce_pos n
  have hs := activeStress_pos n
  have hv := localVelocityCost_depth hR hRD hℓ hℓR
  have hv' := (le_add_of_nonneg_right velocityGradientCost_nonneg).trans hv
  have hp := (localVelocityCost_nonneg hR hRD).trans hv'
  have hh : 0 ≤ m N n ^ 4 := by positivity
  apply max_le
  · rw [mul_comm (2:ℝ),mul_assoc]
    refine mul_le_mul hv' ?_ (by positivity) hp
    rw [mul_add,← mul_assoc _ (layerStressCost _ _ _)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hP)
    rw [advLargeBase,max_mul_of_nonneg _ _ hh,mul_assoc]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left (activeStress_scale hN n) (by norm_num))
  · refine mul_le_mul hv ?_ (by positivity) hp
    refine add_le_add (le_mul_of_one_le_left hP' (by norm_num))
      (mul_le_mul_of_nonneg_right ?_ hP)
    exact (activeForce_scale hN n).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (adv_m_ge_one hN n) (by decide : 2 ≤ 4)) activeForceBase_nonneg).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hh))

end CriticalNS.Fourier

namespace CriticalNS.Scheme

/-!
## Grid Impulse Sum

Expand point forces of realized cells to their rotated copies across the full window. Since the nonnegative amplitude has zero derivative at zero, the half-open time window can be dropped in this identity.
-/

section

variable [CriticalNS.Scale.Exponents]
open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

open scoped RealInnerProductSpace

abbrev GridCopy (J : Finset ℤ) := GridIndex J × Gamma

@[expose] def gridCopyDir (z : ↥J → OptionSpace ι) (p : GridCopy J) :=
  rotate p.2 (gridDir z p.1)

@[expose] def gridCopyPos (l : ℝ) (X : GridIndex J → ℝ → Vec) (t : ℝ) (p : GridCopy J) :=
  act p.2 (scaledWrap l (X p.1 t))

@[expose] def gridRawPulse (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) : ℝ → RawForce :=
  pointImpulse (gridStart b i) (gridStop b i) D (gridRadius Q d b z i)
    (gridBase z i) (gridDir z i) (gridPath Q d b m e G z i) (gridAmplitude Q d b m e G z i)

@[expose] def gridPointSource (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (p : GridCopy J) : RawForce :=
  (2*π*(gridRadius Q d b z p.1)^3 * deriv (gridAmplitude Q d b m e G z p.1) t) •
    forceAt (gridCopyPos D⁻¹ (gridCenter D Q d b m e G z) t p) (gridCopyDir z p)

omit [CriticalNS.Scale.Exponents] in
theorem gridCopyDir_norm (z : ↥J → OptionSpace ι) (p : GridCopy J) :
    ‖gridCopyDir z p‖ = 1 := ((rotate _).norm_map _).trans (gridDir_norm z p.1)

omit [CriticalNS.Scale.Exponents] in
theorem gridAmplitude_deriv_zero (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (h : gridAmplitude Q d b m e G z i t = 0) :
    deriv (gridAmplitude Q d b m e G z i) t = 0 := by
  have hmin : IsLocalMin (gridAmplitude Q d b m e G z i) t :=
    Filter.Eventually.of_forall fun s => h.le.trans (gridAmplitude_nonneg hb hd _ _ _ _ _ i s)
  exact hmin.deriv_eq_zero

omit [CriticalNS.Scale.Exponents] in
private theorem gridRawPulse_zero (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (h : gridAmplitude Q d b m e G z i t = 0) :
    gridRawPulse D Q d b m e G z i t = 0 := by
  simp [gridRawPulse,pointImpulse,gridAmplitude_deriv_zero hb hd h]

omit [CriticalNS.Scale.Exponents] in
private theorem gridRawPulse_primary (j : ↥J) :
    gridRawPulse D Q d b m e G z (j,false) t =
    rawPrimary (gridStart b (j,false)) (gridStop b (j,false)) (midpoint b j)
      D amplitudeFactor Q (τ b) d (z j).1 t := by
  rcases ho : (z j).1 with ⟨⟩ | ⟨⟨k,dir⟩,p⟩
  · have hi : (j,false) ∉ selectedOrbits z := by simp [mem_selectedOrbits,ho,kind,ChoiceSpace.value]
    have ha : gridAmplitude Q d b m e G z (j,false) = 0 := gridAmplitude_not_selected hi
    change gridRawPulse _ _ _ _ _ _ _ _ _ _ = 0
    simp [gridRawPulse,pointImpulse,ha]
  · simp only [gridRawPulse,gridBase,gridDir,gridPrimaryDir,gridLength,gridAmplitude,
      gridRadius,gridPath,ho]
    rfl

omit [CriticalNS.Scale.Exponents] in
private theorem rawCell_gridRawPulse (j : ↥J) :
    rawCell D b Q m d e G j (z j) t =
      rawOrbit (gridRawPulse D Q d b m e G z (j,false) t) +
      rawOrbit (gridRawPulse D Q d b m e G z (j,true) t) := by
  rw [gridRawPulse_primary]
  ext f
  rw [rawCell,rawOption,rawOrbit_apply,LinearMap.add_apply,rawOrbit_apply,rawOrbit_apply]
  simp only [LinearMap.add_apply,Finset.sum_add_distrib]
  rfl

omit [CriticalNS.Scale.Exponents] in
private theorem rawImpulseSum_openOrbits (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    rawImpulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t =
      ∑ i ∈ openOrbits b z t, rawOrbit (gridRawPulse D Q d b m e G z i t) := by
  rw [rawImpulseSum,sum_openOrbits (Q := Q) (d := d) (m := m) (e := e) (G := G) hb]
  · exact Finset.sum_congr rfl fun j _ => rawCell_gridRawPulse j
  · intro i hi
    rw [gridRawPulse_zero hb hd hi]
    ext f
    simp [rawOrbit_apply]

omit [CriticalNS.Scale.Exponents] in
private theorem rawPush_gridRawPulse (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (p : GridCopy J) :
    rawPush p.2 (gridRawPulse D Q d b m e G z p.1 t) =
      gridPointSource D Q d b m e G z t p := by
  rw [gridRawPulse,rawPush_pointImpulse,gridPointSource,gridCopyPos,
    gridCenter_wrapped hD,act_add]
  by_cases ht : t ∈ Ioc (gridStart b p.1) (gridStop b p.1)
  · rw [pointImpulse,ite_eq_left ht,scaledWrap_rotate]
    rfl
  · simp only [mem_Ioc,not_and_or,not_lt,not_le] at ht
    have ha : deriv (gridAmplitude Q d b m e G z p.1) t = 0 :=
      gridAmplitude_deriv_zero hb hd (gridAmplitude_outside hb (ht.imp_right le_of_lt))
    simp [pointImpulse,ha]

omit [CriticalNS.Scale.Exponents] in
private theorem rawImpulseSum_copies (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    rawImpulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t =
      ∑ p ∈ copies (openOrbits b z t), gridPointSource D Q d b m e G z t p := by
  rw [rawImpulseSum_openOrbits hb hd,copies,Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun g _ => rawPush_gridRawPulse hD hb hd (i,g)

omit [CriticalNS.Scale.Exponents] in
theorem impulseSum_copies (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t =
      ∑ p ∈ copies (openOrbits b z t), projectForce (gridPointSource D Q d b m e G z t p) := by
  rw [← rawImpulse_project,rawImpulseSum_copies hD hb hd]
  ext φ
  rw [projectForce_apply,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

omit [CriticalNS.Scale.Exponents] in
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

variable [CriticalNS.Scale.Exponents]
open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {u : Slice} {F H R C : ℝ}

/-! Separation of all copies in the window at the current time; X uses current physical coordinates. -/
@[expose] def GridSeparated (l b : ℝ) (z : ↥J → OptionSpace ι) (X : GridIndex J → ℝ → Vec) (t : ℝ) :=
  ∀ p ∈ copies (openOrbits b z t), ∀ q ∈ copies (openOrbits b z t), q ≠ p →
    l * separation b ≤ flatDist (act p.2 (scaledWrap l (X p.1 t)))
      (act q.2 (scaledWrap l (X q.1 t)))

theorem gridSeparated_of_placement {κ : Type*} {W : GridIndex J → Finset κ}
    {α β : GridIndex J → κ → ℝ} {Y : κ → ℝ → Torus} {r : ℝ}
    (h : FamilyApart (selectedOrbits z) W (gridWindow b) α β (l * separation b) r
      (fun i t => scaledWrap l (X i t)) Y) (t : ℝ) : GridSeparated l b z X t :=
  by
    unfold GridSeparated
    have hh (i : GridIndex J) (hi : i ∈ openOrbits b z t) :
        i ∈ selectedOrbits z ∧ t ∈ gridWindow b i := mem_openOrbits.mp hi
    have hp := copies_of_placement (U := selectedOrbits z) (J := W) (T := gridWindow b)
      (Y := fun i t => scaledWrap l (X i t)) (Z := Y)
      (a := α) (e := β) (d := l * separation b) (d' := r) h hh
    exact fun p hp' q hq hn => hp p hp' q hq hn

omit [CriticalNS.Scale.Exponents] in
theorem gridRadius_small (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3)) (hi : i ∈ selectedOrbits z) :
    l*gridRadius Q d b z i ≤ 1/100 := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  exact small_profile_of_radius hl (gridRadius_pos hb' hd' Q hi) hb' hl'
    (gridRadius_upper hb hg hd hi) hs

theorem gridRadius_core (hb : 1 ≤ b) (hK : K.rOut ≤ 1) (hg : 0 ≤ γ)
    (hd : ∀ k, b^(-γ) ≤ d k) (hgap : 4*gridRadiusUpper Q ≤ b^(1-separationExp-γ/3))
    (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i * (1+K.rOut) ≤ separation b/2 := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  exact core_gap_of_radius hb' (gridRadius_pos hb' hd' Q hi) hK
    (gridRadius_upper hb hg hd hi) hgap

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

private theorem GridScale.gridWave_energy (hs : GridScale Q D b l γ K d)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hu : SmoothSlice u) (he : Equivariant u) (hud : divergenceX u = 0)
    (hF : ∀ i ∈ openOrbits b z t, ∀ x,
      flatDist x (scaledWrap l (X i t)) < l*gridRadius Q d b z i*(1+K.rOut) → ‖u x‖ ≤ F) :
    let w := gridWave l Q d b m e G z K X t
    |energyPair l u w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - ∑ i ∈ openOrbits b z t, nominal orbitCount CV
        (gridRadius Q d b z i) (gridAmplitude Q d b m e G z i t)| ≤
      familyEnergyCost ((openOrbits b z t).card*24) b gridMass F
        (selfEnergyCost b γ (gridRadiusUpper Q) D (gridEnergy Q)) := by
  dsimp only
  rw [gridWave_open hs.b_pos]
  exact orbit_family_energy (A := fun i => gridAmplitude Q d b m e G z i t)
    (X := fun i => scaledWrap l (X i t)) hs.l_pos hs.one_le_b hs.l_le hs.rOut_le
    (fun _ hi => gridRadius_pos hs.b_pos hs.d_pos Q (mem_openOrbits.mp hi).1)
    (fun _ hi => hs.radius_upper (mem_openOrbits.mp hi).1)
    (fun _ hi => hs.radius_small_le (mem_openOrbits.mp hi).1)
    (fun _ hi => hs.radius_core_le (mem_openOrbits.mp hi).1)
    (fun i _ => gridDir_norm z i)
    (fun _ hi => gridAmplitude_mass hs.b_pos hs.d_pos hm hG (mem_openOrbits.mp hi).1)
    (fun _ hi => gridAmplitude_energy hs.b_pos hs.d_pos hm hG (mem_openOrbits.mp hi).1)
    hsep hu he hud hF

@[expose] def gridEnergyConstant (Q D F H R : ℝ) :=
  familyConstant 96 gridMass F H R (gridRadiusUpper Q) D (gridEnergy Q)

omit [CriticalNS.Scale.Exponents] in
private theorem gridEnergyConstant_bound (hD : 0 ≤ D) (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    {n : ℕ} (hn : n ≤ 96) (Q : ℝ) :
    familyConstant n gridMass F H R (gridRadiusUpper Q) D (gridEnergy Q) ≤
      gridEnergyConstant Q D F H R := by
  have hp : 0 ≤ periodicEnergyCost greenCost := by
    unfold periodicEnergyCost
    positivity
  have hs := smoothingEnergyCost_nonneg
  have hm := gridMass_pos
  have hr := gridRadiusUpper_pos Q
  have he := gridEnergy_pos Q
  unfold gridEnergyConstant familyConstant
  gcongr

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
  have hn := copies_count (openOrbits_card hs.b_pos z t)
  rw [copies_card] at hn
  have h' := familyEnergyCost_le (F := F) hs.one_le_b gridMass_pos.le hH hR (gridEnergy_pos Q).le
    (mul_pos hs.D_pos (gridRadiusUpper_pos Q)).le hγ ((openOrbits b z t).card*24)
  refine (hs.gridWave_energy hm hG hsep hu he hud ?_).trans
    (h'.trans (mul_le_mul_of_nonneg_right (gridEnergyConstant_bound hs.D_pos.le hF hH hR hn Q)
      (Real.rpow_pos_of_pos hs.b_pos _).le))
  intro i hi x hx
  apply hf i hi x
  linarith [mul_le_mul_of_nonneg_left (hs.radius_core_le (mem_openOrbits.mp hi).1) hs.l_pos.le]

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
open scoped Real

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
  have h₂ := advOuterBase_nonneg
  have h₃ := advOutsideBase_nonneg C
  unfold advOuterScale
  positivity

theorem advLargeScale_nonneg (hA : 0 ≤ A) : 0 ≤ advLargeScale A := by
  have h₂ := advLargeBase_nonneg
  have h₃ := advGlobalBase_nonneg
  unfold advLargeScale
  positivity

theorem energyShortScale_nonneg (hA : 0 ≤ A) (C : ℝ) : 0 ≤ energyShortScale A C := by
  have h₂ := innerOldCost_nonneg C
  have h₃ := advOutsideBase_nonneg C
  have h₄ := advVelocityBase_nonneg
  unfold energyShortScale
  positivity

theorem energyLongScale_nonneg (hA : 0 ≤ A) : 0 ≤ energyLongScale A := by
  have h₂ := advGlobalBase_nonneg
  unfold energyLongScale
  positivity

theorem advOuterCost_scale (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (C P : ℝ) (hQ : 0 ≤ Q) :
    advOuterCost n C Q (loczMassCost D ℓ P Q (layerCutCost n 13 17)) ≤
      advOuterScale A C * m N n ^ 15 * max Q (π*4/3*P) := by
  have hm := adv_m_ge_one hN n
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hq := loczMassCost_nonneg D ℓ P hQ hK
  have he := loczMassCost_scale hN hℓ hℓD hA P hQ
  have hf := pow_le_pow_right₀ hm (by decide : 4 ≤ 10)
  have hc := advOuterBase_nonneg
  have ho := advOutsideBase_nonneg C
  have hm₀ := m_nonneg N n
  refine (advOuterCost_terms hN n C hQ hq).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul (mul_le_mul_of_nonneg_left hf hc) (le_max_left Q (π*4/3*P))
        hQ (by positivity))) (by positivity : 0 ≤ advOutsideBase C * m N n ^ 5)).trans_eq ?_
  unfold advOuterScale
  ring

theorem energyShortCost_scale (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (C P : ℝ) (hQ : 0 ≤ Q) :
    energyShortCost n C Q (loczMassCost D ℓ P Q (layerCutCost n 13 17)) ≤
      energyShortScale A C * m N n ^ 15 * max Q (π*4/3*P) := by
  have hm := adv_m_ge_one hN n
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hq := loczMassCost_nonneg D ℓ P hQ hK
  have he := loczMassCost_scale hN hℓ hℓD hA P hQ
  have hi := innerOldCost_nonneg C
  have hv := advVelocityBase_nonneg
  have ho := advOutsideBase_nonneg C
  have hm₀ := m_nonneg N n
  have hM : Q ≤ max Q (π*4/3*P) := le_max_left _ _
  have hQ' := hM.trans (le_mul_of_one_le_left (hQ.trans hM) (one_le_pow₀ hm (n := 10)))
  refine (energyShortCost_terms hN n C hQ hq).trans ?_
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 6 ≤ 15)) hv) hi)
      hM hQ (by positivity)) (mul_le_mul_of_nonneg_right (add_le_add he hQ')
        (by positivity : 0 ≤ advOutsideBase C * m N n ^ 5))).trans_eq ?_
  unfold energyShortScale
  ring

private theorem advLargeCost_scale (hN : 2 ≤ N) (hR : 0 < R) (hRD : R ≤ D)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    advLargeCost n D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      advLargeScale A * m N n ^ 14 * P := by
  have hm := adv_m_ge_one hN n
  have hℓD := hℓR.trans hRD
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hp := loczPeakCost_nonneg hℓ hℓD hP hK
  have he := loczPeakCost_scale hN hℓ hℓD hA hP
  have hf := pow_le_pow_right₀ hm (by decide : 4 ≤ 10)
  have hc := advLargeBase_nonneg
  have ho := advGlobalBase_nonneg
  have ha := (zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA
  refine (advLargeCost_terms hN n hR hRD hℓ hℓR hP hp).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA ho)
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hc) hP))
    (by positivity) (mul_nonneg ho ha)).trans_eq ?_
  unfold advLargeScale
  ring

theorem energyLongCost_scale (hN : 2 ≤ N) (hR : 0 < R) (hRD : R ≤ D)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    energyLongCost D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      energyLongScale A * m N n ^ 14 * P := by
  have hm := adv_m_ge_one hN n
  have hℓD := hℓR.trans hRD
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hp := loczPeakCost_nonneg hℓ hℓD hP hK
  have he := loczPeakCost_scale hN hℓ hℓD hA hP
  have ho := advGlobalBase_nonneg
  have ha := (zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA
  refine (energyLongCost_terms hR hRD hℓ hℓR hP hp).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA ho)
    (add_le_add he (le_mul_of_one_le_left hP (one_le_pow₀ hm (n := 10))))
    (add_nonneg hp hP) (mul_nonneg ho ha)).trans_eq ?_
  unfold energyLongScale
  ring

end CriticalNS.Fourier

namespace CriticalNS.Scheme

/-!
## Grid Active

At any fixed time, at most two types of pulses are nonzero; when the main pulse is nonzero, the full windows of all other cells exclude that time. Time regularity and placement still use the full window.
-/

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {U P C : ℝ}

@[expose] def activeOrbits (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) :=
  open Classical in
  (openOrbits b z t).filter fun i => gridAmplitude Q d b m e G z i t ≠ 0

theorem mem_activeOrbits :
    i ∈ activeOrbits Q d b m e G z t ↔
      i ∈ openOrbits b z t ∧ gridAmplitude Q d b m e G z i t ≠ 0 := by
  simp only [activeOrbits,Finset.mem_filter]

private theorem gridPrimary_exclusive (hb : 0 < b) {j : ↥J}
    (h : gridAmplitude Q d b m e G z (j,false) t ≠ 0) {k : GridIndex J}
    (hk : k ∈ openOrbits b z t) : k.1 = j := by
  have hτ := τ_pos hb
  have hj : |t/τ b - (j.val:ℝ)| ≤ 1/4 := by
    apply le_of_not_ge
    intro ha
    apply h
    rw [← mul_div_cancel₀ t hτ.ne',gridAmplitude_primary hb,primaryWindow_zero ha]
    exact mul_zero _
  have hw := (mem_openOrbits.mp hk).2
  rw [← mul_div_cancel₀ t hτ.ne',gridWindow_iff hb] at hw
  exact Subtype.ext (same_cell hw hj)

private theorem gridPrimary_open (hb : 0 < b) {j : ↥J}
    (hj : gridAmplitude Q d b m e G z (j,false) t ≠ 0) :
    openOrbits b z t = {(j,false),(j,true)} := by
  have hmem : (j,false) ∈ openOrbits b z t :=
    by_contra fun hn => hj (gridAmplitude_off hb hn)
  have hs : (j,true) ∈ openOrbits b z t :=
    mem_openOrbits.mpr ⟨mem_selectedOrbits.mpr (.inl rfl),(mem_openOrbits.mp hmem).2⟩
  apply Finset.Subset.antisymm
  · intro i hi
    have hx := gridPrimary_exclusive hb hj hi
    rcases i with ⟨k,_|_⟩ <;> simp [show k = j from hx]
  · exact Finset.insert_subset_iff.mpr ⟨hmem,Finset.singleton_subset_iff.mpr hs⟩

theorem activeOrbits_subset :
    activeOrbits Q d b m e G z t ⊆ openOrbits b z t :=
  fun _ hi => (mem_activeOrbits.mp hi).1

private theorem sum_activeOrbits {M : Type*} [AddCommMonoid M] {f : GridIndex J → M}
    (hf : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t = 0 → f i = 0) :
    (∑ i ∈ activeOrbits Q d b m e G z t, f i) = ∑ i ∈ openOrbits b z t, f i := by
  refine Finset.sum_subset activeOrbits_subset fun i hi hi' => ?_
  exact hf i hi (by_contra fun hn => hi' (mem_activeOrbits.mpr ⟨hi,hn⟩))

private theorem activeOrbits_card (hb : 0 < b) :
    (activeOrbits Q d b m e G z t).card ≤ 2 := by
  by_cases h : ∃ j : ↥J, gridAmplitude Q d b m e G z (j,false) t ≠ 0
  · obtain ⟨j,hj⟩ := h
    refine (Finset.card_le_card activeOrbits_subset).trans ?_
    rw [gridPrimary_open hb hj]
    simp
  push Not at h
  have hc (i : GridIndex J) (hi : i ∈ activeOrbits Q d b m e G z t) : i.2 = true := by
    rcases i with ⟨j,_|_⟩
    · exact ((mem_activeOrbits.mp hi).2 (h j)).elim
    · rfl
  refine (Finset.card_le_card_of_injOn (t := adjacent (t/τ b)) (fun i : GridIndex J => i.1.val)
    ?_ ?_).trans_eq (adjacent_card _)
  · intro i hi
    have hw := (mem_openOrbits.mp (mem_activeOrbits.mp hi).1).2
    rw [← mul_div_cancel₀ t (τ_pos hb).ne',gridWindow_iff hb] at hw
    exact mem_adjacent (by dsimp; linarith)
  · intro i hi j hj he
    exact Prod.ext (Subtype.ext he) ((hc i hi).trans (hc j hj).symm)

theorem activeCopies_card (hb : 0 < b) :
    (copies (activeOrbits Q d b m e G z t)).card ≤ 48 := by
  rw [copies_card]
  exact Nat.mul_le_mul_right 24 (activeOrbits_card hb)

private theorem grid_supported_sum (hb : 0 < b) (hC : 0 ≤ C)
    {f : GridIndex J → ℝ}
    (hf : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t = 0 → f i = 0)
    (hp : ∀ j : ↥J, (j,false) ∈ openOrbits b z t → f (j,false) ≤ P)
    (hc : ∀ j : ↥J, (j,true) ∈ openOrbits b z t → f (j,true) ≤ C) :
    (∑ i ∈ openOrbits b z t, f i) ≤ C + max P C := by
  by_cases h : ∃ j : ↥J, gridAmplitude Q d b m e G z (j,false) t ≠ 0
  · obtain ⟨j,hj⟩ := h
    have hj' := gridPrimary_open hb hj
    rw [hj',Finset.sum_pair (by simp),add_comm]
    exact add_le_add (hc j (by rw [hj']; simp)) ((hp j (by rw [hj']; simp)).trans (le_max_left _ _))
  rw [← sum_activeOrbits hf]
  push Not at h
  have hcard := activeOrbits_card (Q := Q) (d := d) (m := m) (e := e) (G := G) (z := z) (t := t) hb
  refine (Finset.sum_le_card_nsmul _ _ C ?_).trans ?_
  · rintro ⟨j,_|_⟩ hi
    · exact ((mem_activeOrbits.mp hi).2 (h j)).elim
    · exact hc _ (mem_activeOrbits.mp hi).1
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC).trans (by
      push_cast
      linarith [le_max_right P C])

theorem sum_activeCopies {M : Type*} [AddCommMonoid M] {f : GridCopy J → M}
    (hf : ∀ p ∈ copies (openOrbits b z t), gridAmplitude Q d b m e G z p.1 t = 0 → f p = 0) :
    (∑ p ∈ copies (activeOrbits Q d b m e G z t), f p) =
      ∑ p ∈ copies (openOrbits b z t), f p := by
  refine Finset.sum_subset (fun _ hp => copies_mem.mpr (activeOrbits_subset (copies_mem.mp hp)))
    fun p hp hp' => ?_
  exact hf p hp (by_contra fun hn =>
    hp' (copies_mem.mpr (mem_activeOrbits.mpr ⟨copies_mem.mp hp,hn⟩)))

theorem gridWave_active (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ p ∈ copies (activeOrbits Q d b m e G z t), gridAmplitude Q d b m e G z p.1 t •
        profile l (gridRadius Q d b z p.1) K (gridCopyDir z p) (gridCopyPos l X t p) := by
  rw [gridWave_copies hb]
  exact (sum_activeCopies (fun p _ h => by rw [h,zero_smul])).symm

theorem gridDerivative_sum (hb : 0 < b) (hd : ∀ k, 0 < d k) (hU : 0 ≤ U)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (t : ℝ) :
    (∑ i ∈ openOrbits b z t, |deriv (gridAmplitude Q d b m e G z i) t| *
        gridRadius Q d b z i ^ 3) ≤ U + gridDerivative U := by
  have ht := τ_pos hb
  rw [show U + gridDerivative U = U + max (gridDerivative U) U by
    rw [max_eq_left (show U ≤ gridDerivative U from le_max_right _ _)]]
  refine grid_supported_sum (Q := Q) (d := d) (m := m) (e := e) (G := G) hb hU ?_ ?_ ?_
  · intro i _ hi
    rw [gridAmplitude_deriv_zero hb hd hi,abs_zero,zero_mul]
  · exact fun j hj => gridAmplitude_derivative_mass hb hd hU hL (mem_openOrbits.mp hj).1
  · intro j _
    have h : |deriv (gridAmplitude Q d b m e G z (j,true)) t| ≤
        ((U / τ b ^ 2).toNNReal : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz (hL j)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (inv_pos.mpr hb).le _)).trans_eq
      (radius_rate_eq ht (τ_sq hb) hU)

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Advection Floor

Control both logarithms by a common lower bound h, so scale substitution in the prices does not require the minimal wavelength ℓ to be smaller than the active radius R.
-/

section

open Scale Bogovskii Radial
open scoped Real

variable {D h R ℓ P A : ℝ} {N n : ℕ}

theorem lerayDepth_antitone (hD : 0 < D) (hh : 0 < h) (hr : h ≤ R) :
    lerayDepth D R ≤ lerayDepth D h :=
  add_le_add le_rfl (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hD (hh.trans_le hr)) (div_le_div_of_nonneg_left hD.le hh hr))
    (Real.log_nonneg (by norm_num)))

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

omit [CriticalNS.Scale.Exponents] in
private theorem localVelocityCost_antitone (hD : 0 < D) (hh : 0 < h) (hr : h ≤ R) :
    localVelocityCost D R ≤ localVelocityCost D h :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (lerayDepth_antitone hD hh hr)
    (greenTaylorCost_nonneg []))

omit [CriticalNS.Scale.Exponents] in
private theorem loczPeakCost_antitone {K : ℕ → ℝ} (hD : 0 < D) (hh : 0 < h) (hℓ : h ≤ ℓ)
    (hP : 0 ≤ P) (hK : ∀ k, 0 ≤ K k) : loczPeakCost D ℓ P K ≤ loczPeakCost D h P K :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rawPeakCost_antitone hD hh hℓ)
    (rawJetMax_nonneg hK curlTopFactor_nonneg)) hP

theorem advLargeCost_floor (hN : 2 ≤ N) (hh : 0 < h) (hℓ : h ≤ ℓ) (hD : ℓ ≤ D)
    (hr : h ≤ R) (hA : lerayDepth D h ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    advLargeCost n D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      advLargeScale A * m N n ^ 14 * P := by
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hD' := (hh.trans_le hℓ).trans_le hD
  have hV := localVelocityCost_antitone hD' hh hr
  have hv := localVelocityCost_nonneg hh (hℓ.trans hD)
  have hJ := loczPeakCost_antitone hD' hh hℓ hP hK
  have hj := loczPeakCost_nonneg (hh.trans_le hℓ) hD hP hK
  refine le_trans ?_ (advLargeCost_scale hN hh (hℓ.trans hD) hh le_rfl hA hP)
  exact max_le_max
    (mul_le_mul (mul_le_mul_of_nonneg_left hV zero_le_two) (add_le_add hJ le_rfl)
      (add_nonneg hj (mul_nonneg (activeStress_pos n).le hP)) (mul_nonneg zero_le_two hv))
    (mul_le_mul (add_le_add hV le_rfl) (add_le_add hJ le_rfl)
      (add_nonneg hj (mul_nonneg (activeForce_pos n).le hP))
      (add_nonneg hv velocityGradientCost_nonneg))

theorem lerayDepth_eta {d g q : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hm : 1 ≤ m N n) :
    lerayDepth (1/pace.L d g N n) (η (pace.B N n) q) ≤ depthCost d g q * m N n ^ 4 := by
  have hp : Scale.P (m N n) - Scale.P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have h1 : (1:ℝ) ≤ m N n ^ 4 := one_le_pow₀ hm
  have hz : -Real.log d ≤ |Real.log d| * m N n ^ 4 :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := Real.log_le_log (div_pos (one_div_pos.mpr (pace.L_pos hd g N n))
    (η_pos (pace.B_pos N n) q)) (div_le_div₀ (one_div_pos.mpr (Scale.L_pos hd g N n)).le
      (one_div_le_one_div_of_le (Scale.L_pos hd g N n) (pace.L_ge hd hg N n))
      (η_pos (Scale.B_pos N n) q)
      (Real.rpow_le_rpow_of_nonpos (pace.B_pos N n) (pace.B_le N n) (neg_nonpos.mpr hq)))
  rw [depth_log hd] at he
  rw [depthCost, add_mul, one_mul, div_mul_eq_mul_div, lerayDepth]
  refine add_le_add h1 ?_
  rw [div_le_div_iff_of_pos_right h2]
  linarith [mul_le_mul_of_nonneg_left hp hg,
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1+q)]

end

/-!
## Energy Pair Sum

Energy pairings before and after realized localization. New errors are controlled by the velocity difference, applying weighted two-tier prices across the entire band family.
-/

section

variable [CriticalNS.Scale.Exponents]
open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

open Scale Damped Radial
variable {b d D R C P Q P' Q' ℓ : ℝ} {n : ℕ} {v z w : Slice}

private theorem AdvectionBase.pair_profile (V : AdvectionBase n D R b C v)
    (hb : 0 < b) (hR : 0 < R) (hr : R ≤ D/40) (hd : 0 < d)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hq' : 0 ≤ Q')
    (Z : VelocityBounds D d b P Q z) (W : LocalizedBand D R b d P' Q' w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    mixMass D univ v (w-z) ≤ pairProfile b R
      (energyShortCost n C Q Q') (energyLongCost D R P P') d := by
  have hD : 0 < D := by linarith
  have hz := band_unprojected hD hd hb hp hq Z
  have hw := LocalizedBounds.mono W (lt_min hd hR) le_rfl
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hq')
  have hf : advLocal b R d ≤ d/R := by
    have h := Real.sqrt_pos.mpr hb
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bandMass_le hb hd) (inv_pos.mpr h).le)
      hR.le).trans_eq (by field_simp)
  refine le_min ((V.energy_short_exact hR hr hz hw he).trans
    (mul_le_mul_of_nonneg_left hf (energyShortCost_nonneg n C hq hq'))) ?_
  rw [← advection_large hb hd]
  exact V.energy_long_exact hD hR hz W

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
  refine (locen D V.smooth (fun i => (hz i).smooth) (fun i => (hw i).smooth)).trans
    (add_le_add le_rfl ?_)
  exact (Finset.sum_le_sum fun (i : Bands D ℓ) _ => V.pair_profile hb hR hr (wavelength_pos hD i)
    hp hq hq' (hz i) (hw i) (he i)).trans (sum_pairProfile hb hR hD hq₀ hp₀)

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
