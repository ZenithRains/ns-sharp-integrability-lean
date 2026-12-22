module

public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Iteration.EnergySwitches
public import CriticalNS.Iteration.InnerAdvection
public import CriticalNS.Iteration.PulseFamilies
public import CriticalNS.Scales.Exponents
public import CriticalNS.Vortex.OrbitGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized Budgets, Orbit Pulse Families, and Dyadic Advection Sums

Monograph chapter `CriticalNS.Iteration.AdvectionBands` consolidating 12 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory CriticalNS.Fourier Set CriticalNS.HarmonicMean Filter
open scoped Real Topology NNReal RealInnerProductSpace

namespace CriticalNS.Fourier

/-!
## Localized Budget

Logarithms and inverse layer widths are accounted for separately. The inverse relative width of layers 13 through 17 is exactly 20(n+1)(n+2).
-/

open Scale Bogovskii Radial

variable {D ℓ i j P Q : ℝ} {N n : ℕ}

section
variable [CriticalNS.Scale.Exponents]

theorem layerFactor_ref_sharp (hN : 2 ≤ N) (n : ℕ) :
    layerFactor n 13 17 ≤ refLayerScale * m N n ^ shellExp := by
  have hn2 : (n + 2 : ℝ) ≤ m N n := by unfold m; linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  calc layerFactor n 13 17 = 1 / 4 * (zeta n)⁻¹ := by rw [layerFactor, mul_inv]; norm_num
    _ ≤ 1 / 4 * (zetaFactor * (n + 2 : ℝ) ^ shellExp) := by gcongr; exact Radial.inv_zeta_rpow n
    _ ≤ 1 / 4 * (zetaFactor * m N n ^ shellExp) := by gcongr
    _ = refLayerScale * m N n ^ shellExp := by unfold zetaFactor refLayerScale; ring

theorem layerFactor_ref_scale (hN : 2 ≤ N) (n : ℕ) :
    layerFactor n 13 17 ≤ refLayerScale * m N n ^ 2 := by
  have hm : (1 : ℝ) ≤ m N n := by
    unfold m; linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN, Nat.cast_nonneg (α := ℝ) n]
  exact (layerFactor_ref_sharp hN n).trans (by
    rw [show m N n ^ 2 = m N n ^ (2 : ℝ) by norm_cast]; gcongr; scale_lp)

end

@[expose] def lerayDepth (D ℓ : ℝ) := 1 + Real.log (D/ℓ) / Real.log 2

theorem lerayDepth_ge_one (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) : 1 ≤ lerayDepth D ℓ :=
  le_add_of_nonneg_right (div_nonneg (Real.log_nonneg ((one_le_div hℓ).mpr hℓD))
    (Real.log_nonneg (by norm_num)))

@[expose] def lerayJetBase (c : ℝ) := lerayBandCost + 2*c*curlBandCost

private theorem lerayJetLog_le {B c : ℝ} (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hB : lerayDepth D ℓ ≤ B) (hc : 0 ≤ c) :
    lerayJetLog D ℓ c ≤ lerayJetBase c * B := by
  have h1 : 1 ≤ B := (lerayDepth_ge_one hℓ hℓD).trans hB
  have := lerayBandCost_nonneg; have := curlBandCost_nonneg
  calc lerayJetLog D ℓ c = lerayDepth D ℓ * lerayBandCost + 2 * c * curlBandCost * 1 := by
        rw [lerayJetLog, lerayDepth]; ring
    _ ≤ B * lerayBandCost + 2 * c * curlBandCost * B := by gcongr
    _ = lerayJetBase c * B := by rw [lerayJetBase]; ring

@[expose] def loczPeakBase := √3 * lerayJetBase (√6) * rawJetMax Radial.cost curlTopFactor

@[expose] def loczMassBase := max 9 (3 * lerayJetBase 3) * rawJetMax Radial.cost curlMassFactor

theorem loczPeakBase_nonneg : 0 ≤ loczPeakBase := by
  have := lerayBandCost_nonneg; have := curlBandCost_nonneg
  have := rawJetMax_nonneg cost_nonneg curlTopFactor_nonneg
  unfold loczPeakBase lerayJetBase; positivity

theorem loczMassBase_nonneg : 0 ≤ loczMassBase :=
  mul_nonneg (le_max_of_le_left (by norm_num)) (rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg)

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

private theorem loczCost_scale_aux {A R B W : ℝ} {C : ℕ → ℝ} (hN : 2 ≤ N)
    (hR0 : 0 ≤ R) (hR : R ≤ B * (A * m N n ^ 4)) (hC : ∀ k, 0 ≤ C k) (hW : 0 ≤ W) :
    R * rawJetMax (layerCutCost n 13 17) C * W ≤
      B * rawJetMax Radial.cost C * A * refLayerScale ^ 3 * m N n ^ 10 * W := by
  have hj : rawJetMax (layerCutCost n 13 17) C ≤
      rawJetMax Radial.cost C * (refLayerScale * m N n ^ 2) ^ 3 := by
    have := layerFactor_ref_scale hN n; have := (layerFactor_pos n (by norm_num : (13 : ℝ) < 17)).le
    have := rawJetMax_nonneg cost_nonneg hC
    exact (rawJetMax_layer n (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17)
      (by norm_num) hC).trans (by gcongr)
  have := rawJetMax_nonneg (layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)) hC
  have := hR0.trans hR
  exact (by gcongr : _ ≤ (B * (A * m N n ^ 4)) *
    (rawJetMax Radial.cost C * (refLayerScale * m N n ^ 2) ^ 3) * W).trans_eq (by ring)

theorem lerayDepth_step {d g q : ℝ} {k : ℕ} (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hm : 1 ≤ m N n) (hlo : η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k) :
    lerayDepth (1/pace.L d g N n) ((1/pace.L d g N n)/2^k) ≤ depthCost d g q * m N n ^ 4 := by
  have hL : 0 < pace.L d g N n := pace.L_pos hd _ _ _
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [lerayDepth, show (1 / pace.L d g N n) / ((1 / pace.L d g N n) / 2 ^ k) = 2 ^ k by field_simp,
    Real.log_pow, mul_div_cancel_right₀ _ h2, add_comm]
  exact pace.depth_le hd hg hq hm hlo

theorem loczPeakCost_scale {A : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    loczPeakCost D ℓ P (layerCutCost n 13 17) ≤ loczPeakBase * A * refLayerScale^3 * m N n ^ 10 * P := by
  have hraw : rawPeakCost D ℓ ≤ √3 * lerayJetBase (√6) * (A * m N n ^ 4) := by
    rw [rawPeakCost, mul_assoc]; have := lerayJetLog_le hℓ hℓD hA (Real.sqrt_nonneg 6); gcongr
  exact loczCost_scale_aux hN (rawPeakCost_nonneg hℓ hℓD) hraw curlTopFactor_nonneg hP

theorem loczMassCost_scale {A : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (P : ℝ) (hQ : 0 ≤ Q) :
    loczMassCost D ℓ P Q (layerCutCost n 13 17) ≤
      loczMassBase * A * refLayerScale^3 * m N n ^ 10 * max Q (π*4/3*P) := by
  have hraw : rawMassCost D ℓ ≤ max 9 (3 * lerayJetBase 3) * (A * m N n ^ 4) := by
    have h1 : 1 ≤ A * m N n ^ 4 := (lerayDepth_ge_one hℓ hℓD).trans hA
    have := lerayJetLog_le hℓ hℓD hA (by norm_num : (0 : ℝ) ≤ 3)
    rw [rawMassCost, max_mul_of_nonneg _ _ (by linarith), mul_assoc]
    exact max_le_max (le_mul_of_one_le_right (by norm_num) h1) (by gcongr)
  exact loczCost_scale_aux hN (rawMassCost_nonneg D ℓ) hraw curlMassFactor_nonneg (le_max_of_le_left hQ)

end CriticalNS.Fourier

namespace CriticalNS.Pulse

/-!
## Pulse Energy Cross

Cross-energies among prior pulses, new pulses, and corrections. Far-field constraints are imposed only on the pre-projected input balls.
The preliminary bound retains the kernel width, the geometric ratio, and the actual pulse count.
-/

open Chart Hill Scale

variable {l r s b d A B P Q S F G M γ C D : ℝ} {K : Hill.Kernel}
  {ξ : Vec} {u v z : Slice} {x y : Torus}

section
variable [CriticalNS.Scale.Exponents]

theorem core_gap_of_radius (hb : 0 < b) (hr : 0 < r) (hK : K.rOut ≤ 1)
    (hr' : r ≤ C*b^(-1+γ/3)) (hg : 4*C ≤ b^(1-separationExp-γ/3)) :
    r*(1+K.rOut) ≤ separation b/2 := by
  have : 4 * r ≤ separation b := calc
    4 * r ≤ 4 * C * b ^ (-1 + γ / 3) := by linarith
    _ ≤ b ^ (1 - separationExp - γ / 3) * b ^ (-1 + γ / 3) := by gcongr
    _ = separation b := by rw [← Real.rpow_add hb, separation]; congr 1; ring
  nlinarith

end

theorem small_profile_of_radius (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hg : 100*(D*C) ≤ b^(2-γ/3)) :
    l*r ≤ 1/100 := by
  have hD : 0 ≤ D / b := hl.le.trans hl'
  have : 100 * (l * r) ≤ 1 := calc
    100 * (l * r) ≤ 100 * (D / b * (C * b ^ (-1 + γ / 3))) := by gcongr
    _ = 100 * (D * C) * (b ^ (-1 + γ / 3) / b) := by ring
    _ ≤ b ^ (2 - γ / 3) * (b ^ (-1 + γ / 3) / b) := by gcongr
    _ = b ^ (0 : ℝ) := by
        rw [div_eq_mul_inv (b ^ _), ← Real.rpow_neg_one b, ← Real.rpow_add hb, ← Real.rpow_add hb]
        congr 1; ring
    _ = 1 := Real.rpow_zero b
  linarith

variable [CriticalNS.Scale.Exponents]

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ}

theorem prior_family_on_core {s B S : κ → ℝ} {K : κ → Hill.Kernel}
    {η : κ → Vec} {Y : κ → Torus}
    (hl : 0 < l) (hb : 0 < b)
    (hs : ∀ j ∈ J, 0 < s j ∧ l*s j ≤ 1/100 ∧ s j ≤ b^(-ρ_s))
    (hK : ∀ j ∈ J, (K j).rOut ≤ 1) (hη : ∀ j ∈ J, ‖η j‖ = 1)
    (hB : ∀ j ∈ J, |B j| * s j ≤ S j * √b)
    (hsep : ∀ j ∈ J, l * separation b ≤ flatDist x (Y j)) {t : Torus}
    (ht : flatDist t x ≤ l * separation b/2) :
    ‖(∑ j ∈ J, B j • profile l (s j) (K j) (η j) (Y j)) t‖ ≤
      2^3 * valueTailCost greenCost * (∑ j ∈ J, S j) * b^smallCoreExp := by
  rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hd := separation_pos hb; have hc := value_cost_pos
  have hsj := (hs j hj).1; have hty := far_of_separated hl (hsep j hj) ht
  have h1 : (separation b / 2) ^ 3 ≤ (s j + flatDist t (Y j) / l) ^ 3 := by gcongr; linarith
  have h2 := (prior_moments hb hsj (hs j hj).2.2 (hB j hj)).1
  have h2_nn : 0 ≤ S j * (√b * b ^ (-(2 * ρ_s))) := (by positivity : 0 ≤ |B j| * s j ^ 3).trans h2
  calc ‖(B j • profile l (s j) (K j) (η j) (Y j)) t‖
      = |B j| * ‖profile l (s j) (K j) (η j) (Y j) t‖ := by simp [norm_smul]
    _ ≤ |B j| * (valueTailCost greenCost * s j ^ 3 / (s j + flatDist t (Y j) / l) ^ 3) := by
        gcongr; exact profile_tail hl hsj (hs j hj).2.1 (hK j hj) (hη j hj) (Y j) t
    _ = valueTailCost greenCost * (|B j| * s j ^ 3) / (s j + flatDist t (Y j) / l) ^ 3 := by ring
    _ ≤ valueTailCost greenCost * (S j * (√b * b ^ (-(2 * ρ_s)))) / (separation b / 2) ^ 3 := by gcongr
    _ = 2 ^ 3 * valueTailCost greenCost * S j * b ^ smallCoreExp := by
        rw [← (prior_core_near hb).1]; ring

@[expose] def selfEnergyCost (b γ C D M : ℝ) :=
  M * (smoothingEnergyCost * b^(-(8:ℝ)) +
    periodicEnergyCost greenCost * ((D*C)^3 * b^(-6+γ)))

@[expose] def familyEnergyCost (n : ℕ) (b P F E : ℝ) :=
  (n:ℝ) * (2*π * (P * τ b) * F +
    (E + ((n-1 : ℕ) : ℝ) * (crossValueCost * P * P * b^(-pairValueDecay))))

@[expose] def familyConstant (n : ℕ) (P F G Q C D M : ℝ) :=
  (n:ℝ) * (2*π * P * (F+G+Q) +
    (M * (smoothingEnergyCost + periodicEnergyCost greenCost * (D*C)^3) +
      ((n-1 : ℕ) : ℝ) * (crossValueCost * P * P)))

theorem familyEnergyCost_le (hb : 1 ≤ b) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hCD : 0 ≤ D*C) (hγ : driftEnergyDecay ≤ 6-γ) (n : ℕ) :
    familyEnergyCost n b P (F * b^driftVelExp + G * b^smallCoreExp + Q)
      (selfEnergyCost b γ C D M) ≤ familyConstant n P F G Q C D M * b^(-driftEnergyDecay) := by
  have hb' : 0 < b := by linarith
  have hp : 0 ≤ periodicEnergyCost greenCost := by unfold periodicEnergyCost; positivity
  have hs := smoothingEnergyCost_nonneg
  have hd : τ b * (F * b ^ driftVelExp) = F * b ^ (-driftEnergyDecay) := by
    rw [mul_left_comm, mul_comm (τ b), (drift_exponents hb').1]
  have hg : τ b * (G * b ^ smallCoreExp) = G * b ^ (-smallPriorVelDecay) := by
    rw [mul_left_comm, mul_comm (τ b), (prior_new_exponents hb').1]
  have hq : τ b * Q = Q * b ^ (-(3 / 2 : ℝ)) := by rw [τ_rpow hb', mul_comm]
  rw [familyEnergyCost, selfEnergyCost, familyConstant]
  simp only [mul_add, add_mul, mul_assoc, hd, hg, hq]
  gcongr <;> first | scale_lp | linarith

/-! No global tail logarithm is introduced; the prior field is used only on the support ball of each new input. -/

end CriticalNS.Pulse

namespace CriticalNS.Fourier

/-!
## Advection Base

Prior-field data and the two classes of active bands for the localized advection term. Local masses preserve the B^(-1/2) factor from energy,
whereas global masses and gradients consume only the B^(1/2) factor supplied by the Laplacian mass.
-/

open Chart Radial Damped Scale CriticalNS.Scheme

variable {D R B C d P Q : ℝ} {n : ℕ} {u v z : Slice}

@[expose] def innerOldCost (C : ℝ) := √(π * 4/3 * C)
section
variable [CriticalNS.Scale.Exponents]

@[expose] def outerOldCost (n : ℕ) (C : ℝ) := outerConstant n * √C

end

theorem innerOldCost_nonneg (C : ℝ) : 0 ≤ innerOldCost C := Real.sqrt_nonneg _

section
variable [CriticalNS.Scale.Exponents]

theorem outerOldCost_nonneg (n : ℕ) (C : ℝ) : 0 ≤ outerOldCost n C :=
  mul_nonneg (outerConstant_nonneg n) (Real.sqrt_nonneg _)

structure AdvectionBase (n : ℕ) (D R B C : ℝ) (v : Slice) : Prop where
  smooth : SmoothSlice v
  mean : (∫ x, v x ∂dx) = 0
  div : divergenceX v = 0
  mass : physicalL1 D v ≤ localVelocityCost D R * √B * R^2
  slope : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ velocityGradientCost * √B * R
  inner : localBoxMass D (R/D) v ≤ innerOldCost C * (√B)⁻¹ * R^2
  outer : ∀ x, layer n R 2 ≤ D * flatDist x 0 →
    ‖v x‖ + R * ‖spatialGradient D v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R

end

theorem band_unprojected (hD : 0 < D) (hd : 0 < d) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : VelocityBounds D d B P Q z) :
    LocalizedBounds D d (P * bandPeak B d) (Q * bandMass B d) z where
  smooth := h.smooth
  mean := h.mean
  solenoidal := h.solenoidal
  value x := (h.value hD hd hB hP x).trans_eq (by rw [bandPeak,div_eq_mul_inv,mul_assoc])
  gradient x := (h.gradient hD hd hB hP x).trans_eq (by rw [bandPeak]; field_simp)
  mass := (le_add_of_nonneg_right (mul_nonneg hd.le (directionalMass_nonneg hD _))).trans
    (h.one_mass hD hd hQ)
  gradientMass := (integral_gradient_le D hD h.smooth).trans
    ((h.gradient_one hD hd hQ).trans_eq (by rw [bandMass]; field_simp))
  laplace := (h.laplace_one hD hd hQ).trans_eq (by rw [bandMass]; field_simp)

variable [CriticalNS.Scale.Exponents]

theorem advectionBase_of_shell (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B)
    {E : ℝ → ℝ} {a c t : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hv : SmoothSlice v) (hvμ : (∫ x, v x ∂dx) = 0) (hv₀ : divergenceX v = 0)
    (hω : ∀ x, beta n * R / D < flatDist x 0 → curlX v x = 0)
    (hΔ : physicalL1 D (physicalLaplace D v) ≤ √B)
    (he : physicalEnergy D v ≤ energyTime E B a t) (hs : R = shellRadius E c B a t) :
    AdvectionBase n D R B (√(supEnergy E) / c) v := by
  have hD : 0 < D := by linarith
  have hS : 0 ≤ √(supEnergy E) / c := by positivity
  have hω' (x : Torus) (hx : layer n R 1 / D < flatDist x 0) : curlX v x = 0 :=
    hω x (lt_of_le_of_lt
      (by rw [← layer_zero]; have := (layer_strict n hR).monotone zero_le_one; gcongr) hx)
  have he' : physicalEnergy D v ≤ (√(supEnergy E) / c) / B * R := by
    rw [energy_radius_eq hE.nonneg hc hb, ← hs] at he
    exact he.trans (by rw [div_div]; gcongr; exact le_supEnergy hE _)
  have hrad : R / D < 1 / 2 := (div_lt_iff₀ hD).mpr (by linarith)
  have h₁ := (layer_bounds n hR hD (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)).2
  obtain ⟨hm, hg⟩ := vlocalone hD hR hrad hv hvμ hv₀ (fun x hx => hω' x (h₁.trans_lt hx)) hΔ
  refine ⟨hv, hvμ, hv₀, hm, hg, ?_, ?_⟩
  · refine (vradius hD hR hrad hv.continuous (by positivity) he').trans_eq ?_
    rw [innerOldCost, ← mul_div_assoc, Real.sqrt_div (by positivity), div_eq_mul_inv]
  · intro x hx
    rw [physicalEnergy_eq hD] at he'
    refine (vouter_energy n hR hr hv hv₀ hω' hx he').trans_eq ?_
    rw [Real.sqrt_div hS]; simp only [outerOldCost, div_eq_mul_inv, mul_assoc]

end CriticalNS.Fourier

namespace CriticalNS.Pulse

/-!
## Orbit Pulse Family

Expand rotated orbits into paired indices, with 24 copies per representative.
Energy, compensating-kernel lower bounds, and separation conditions are determined by the same index set and the geometry at the same instant.
-/

open Chart Hill Scale Rotations Energy

variable {ι κ : Type*} {I : Finset ι} {J : ι → Finset κ}
  {A r : ι → ℝ} {ξ : ι → Vec} {X : ι → Torus} {K : Hill.Kernel} {u v z : Slice}
  {l b d P F G Q M γ C D : ℝ}

@[expose] def copies (I : Finset ι) := I ×ˢ (Finset.univ : Finset Gamma)

theorem copies_mem {p : ι × Gamma} : p ∈ copies I ↔ p.1 ∈ I := by simp [copies]

theorem copies_card (I : Finset ι) : (copies I).card = I.card * 24 := by simp [copies]

theorem copies_of_placement {U : Finset ι} {T : ι → Set ℝ} {a e : ι → κ → ℝ}
    {d' : ℝ} {Y : ι → ℝ → Torus} {Z : κ → ℝ → Torus} {t : ℝ}
    (h : FamilyApart U J T a e d d' Y Z)
    (hI : ∀ i ∈ I, i ∈ U ∧ t ∈ T i) :
    ∀ p ∈ copies I, ∀ q ∈ copies I, q ≠ p →
      d ≤ flatDist (act p.2 (Y p.1 t)) (act q.2 (Y q.1 t)) := by
  rintro ⟨i, g⟩ hi ⟨k, h'⟩ hk hne
  have hi' := copies_mem.mp hi; have hk' := copies_mem.mp hk
  dsimp only at hi' hk' ⊢
  rw [← flatDist_act g⁻¹, act_inv_act, ← act_mul]
  by_cases he : i = k
  · subst k
    simpa only [act_one] using h.1 i (hI i hi').1 t (hI i hi').2 1 _
      (Ne.symm fun e => hne (Prod.ext rfl (inv_mul_eq_one.mp e).symm))
  · simpa only [act_one] using h.2.1 i (hI i hi').1 k (hI k hk').1 he t
      ⟨(hI i hi').2, (hI k hk').2⟩ 1 _

theorem orbit_sum_profiles (I : Finset ι) (l : ℝ) (r A : ι → ℝ) (K : Hill.Kernel)
    (ξ : ι → Vec) (X : ι → Torus) :
    (∑ i ∈ I, pulseOrbit (periodVelocity (l*r i) K) (ξ i) (X i) (A i)) =
    ∑ p ∈ copies I, A p.1 • profile l (r p.1) K (rotate p.2 (ξ p.1)) (act p.2 (X p.1)) := by
  funext t
  simp only [copies, Finset.sum_product, Finset.sum_apply, pulseOrbit, Pi.smul_apply, profile]

theorem orbit_sum_nominal (I : Finset ι) (r A : ι → ℝ) :
    (∑ i ∈ I, nominal orbitCount CV (r i) (A i)) =
      ∑ p ∈ copies I, CV * r p.1 ^ 3 * A p.1 ^ 2 := by
  rw [copies, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nominal, orbitCount]; ring

section
variable [CriticalNS.Scale.Exponents]

theorem orbit_family_energy (hl : 0 < l) (hb : 1 ≤ b) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4)
    (hr : ∀ i ∈ I, 0 < r i) (hr' : ∀ i ∈ I, r i ≤ C*b^(-1+γ/3))
    (hs : ∀ i ∈ I, l*r i ≤ 1/100) (hcore : ∀ i ∈ I, r i * (1+K.rOut) ≤ separation b/2)
    (hξ : ∀ i ∈ I, ‖ξ i‖ = 1) (hA : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (hM : ∀ i ∈ I, A i ^ 2 * r i ^ 3 ≤ M)
    (hsep : ∀ p ∈ copies I, ∀ q ∈ copies I, q ≠ p →
      l * separation b ≤ flatDist (act p.2 (X p.1)) (act q.2 (X q.1)))
    (hu : SmoothSlice u) (he : Equivariant u) (hud : divergenceX u = 0)
    (hF : ∀ i ∈ I, ∀ t, flatDist t (X i) < l*r i*(1+K.rOut) → ‖u t‖ ≤ F) :
    let w := ∑ i ∈ I, pulseOrbit (periodVelocity (l*r i) K) (ξ i) (X i) (A i)
    |energyPair l u w| +
      |(∫ t, ‖w t‖^2 ∂boxVolume l) - ∑ i ∈ I, nominal orbitCount CV (r i) (A i)| ≤
      familyEnergyCost (I.card*24) b P F (selfEnergyCost b γ C D M) := by
  dsimp only; rw [orbit_sum_profiles, orbit_sum_nominal, ← copies_card I]
  have hb' : 0 < b := zero_lt_one.trans_le hb; have hk := kernel_radius_le_one hb hK
  have hd {i : ι} (hi : i ∈ I) : l * r i * (1 + K.rOut) < 1 / 2 := by
    nlinarith [mul_pos hl (hr i hi), hs i hi]
  have hξ' {i : ι} (hi : i ∈ I) (g : Gamma) : ‖rotate g (ξ i)‖ = 1 :=
    ((rotate g).norm_map _).trans (hξ i hi)
  refine energy_cross_uniform (I := copies I)
    (m := fun p => CV * r p.1 ^ 3 * A p.1 ^ 2)
    (U := 2 * π * (P * τ b) * F) (E := selfEnergyCost b γ C D M)
    (D := crossValueCost * P * P * b ^ (-pairValueDecay)) hu
    (fun p hp => (smooth_profile hl (hr p.1 (copies_mem.mp hp))
      (by linarith [hd (copies_mem.mp hp), mul_pos hl (hr p.1 (copies_mem.mp hp))] :
        l * r p.1 * K.rOut < 1 / 2) (rotate p.2 (ξ p.1)) (act p.2 (X p.1))).smul (A p.1)) ?_ ?_ ?_
  · rintro ⟨i, g⟩ hp; have hi := copies_mem.mp hp
    have hFp (t : Torus) (ht : flatDist t (act g (X i)) < l * r i * (1 + K.rOut)) : ‖u t‖ ≤ F := by
      have hx := flatDist_act g⁻¹ t (act g (X i)); rw [act_inv_act] at hx
      have h := hF i hi _ (hx.trans_lt ht); rwa [he, LinearIsometryEquiv.norm_map] at h
    have hF₀ := (norm_nonneg _).trans (hFp (act g (X i))
      (by rw [flatDist_self]; have := hr i hi; have := K.rOut_pos; positivity))
    exact (local_pair_bound hl (hr i hi) (hd hi) (hξ' hi g)
      hu he.integral_eq_zero hud hFp (A i)).trans (by have := hA i hi; gcongr)
  · rintro ⟨i, g⟩ hp; have hi := copies_mem.mp hp
    exact profile_energy_rate hl (hr i hi) hb (hs i hi) hl' (hr' i hi) hK (hξ' hi g) (hM i hi) (act g (X i))
  · rintro ⟨i, g⟩ hp ⟨j, h⟩ hq hqp
    have hi := copies_mem.mp hp; have hj := copies_mem.mp hq
    rw [energyPair_comm]
    exact new_pair_energy hl hb' (hr i hi) (hd hi) (hξ' hi g)
      (hr j hj) (hs j hj) hk (hξ' hj h) (hcore i hi) (hsep _ hp _ hq hqp) (hA i hi) (hA j hj)

end

theorem copies_count (hI : I.card ≤ 4) : (copies I).card ≤ 96 := by rw [copies_card]; omega

end CriticalNS.Pulse

namespace CriticalNS.Fourier

/-!
## Advection Mix

Inner-ball, outer-region, and global products for active bands, keeping the separate derivative losses in R, d, and h.
-/

open Chart Radial Damped Scale

variable {D R B C d h P Q M : ℝ} {n : ℕ} {v w z : Slice}

section
variable [CriticalNS.Scale.Exponents]

@[expose] def advVelocity (n : ℕ) := innerVelocityFactor jetLeading * (zeta n)⁻¹^3
@[expose] def advGradient (n : ℕ) := innerGradientFactor jetLeading * (zeta n)⁻¹^4

private theorem advVelocity_nonneg (n : ℕ) : 0 ≤ advVelocity n := by
  unfold advVelocity; have := innerVelocityFactor_nonneg jetLeading_nonneg; positivity

end

abbrev advLocal (B R d : ℝ) := (√B)⁻¹ * bandMass B d / R
abbrev advDrift (B R d : ℝ) := √B * bandMass B d / R^2
abbrev advShort (B R d : ℝ) := advLocal B R d + advDrift B R d
abbrev advFar (B R d : ℝ) := advLocal B R d * (1+d⁻¹)
abbrev advLong (B R d : ℝ) := √B * R^2 * bandPeak B d

variable [CriticalNS.Scale.Exponents]

private theorem AdvectionBase.inner_exact (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) (hw : SmoothSlice w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    mixMass D (mixInterior n D R) v (w-z) ≤ innerOldCost C * advVelocity n * Q * advLocal B R d ∧
    mixSlope D (mixInterior n D R) v (w-z) ≤
      innerOldCost C * advGradient n * Q * (advLocal B R d / R) +
      velocityGradientCost * advVelocity n * Q * advDrift B R d := by
  have hD : 0 < D := by linarith
  have hZ := Z.mass; have hM := Z.mass_nonneg hD; have hv := advVelocity_nonneg n
  have hg : 0 ≤ advGradient n := by
    unfold advGradient; have := innerGradientFactor_nonneg jetLeading_nonneg; positivity
  have hi (x : Torus) (hx : D * flatDist x 0 ≤ layer n R 8) :
      ‖(w-z) x‖ ≤ advVelocity n * (Q * bandMass B d / R^3) ∧
      ‖spatialGradient D (w-z) x‖ ≤ advGradient n * (Q * bandMass B d / R^3) / R := by
    rw [he, le_div_iff₀' hR]
    have h := innerComponents n hR hr Z.smooth (leray_eq_self Z.mean Z.solenoidal) hx
    exact ⟨h.1.trans (by rw [← advVelocity]; gcongr), h.2.trans (by rw [← advGradient]; gcongr)⟩
  have h := mix_inner n hD hR V.smooth (hw.sub Z.smooth) V.inner V.slope
    (by positivity) (by positivity) (fun x hx => (hi x hx).1) (fun x hx => (hi x hx).2)
  exact ⟨h.1.trans_eq (by unfold advLocal; field_simp),
    h.2.trans_eq (by unfold advLocal advDrift; field_simp)⟩

private theorem AdvectionBase.outer_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D h P (Q * bandMass B d) z) :
    mixMass D (mixExterior n D R) v z ≤ outerOldCost n C * Q * advLocal B R d ∧
    mixSlope D (mixExterior n D R) v z ≤ outerOldCost n C * Q * (advLocal B R d * (R⁻¹ + h⁻¹)) := by
  have ho := outerOldCost_nonneg n C
  have h := mix_outer n hD R V.smooth Z.smooth Z.mass Z.gradientMass
    (by positivity) (by positivity)
    (fun x hx => (le_add_of_nonneg_right (by positivity)).trans (V.outer x hx))
    (fun x hx => (le_div_iff₀' hR).mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans (V.outer x hx)))
  exact ⟨h.1.trans_eq (by unfold advLocal; ring), h.2.trans_eq (by unfold advLocal; ring)⟩

private theorem AdvectionBase.large_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D h (P * bandPeak B d) M z) :
    mixMass D univ v z ≤ localVelocityCost D R * P * advLong B R d ∧
    mixSlope D univ v z ≤
      (localVelocityCost D R / h + velocityGradientCost / R) * P * advLong B R d := by
  have h := mix_large hD V.smooth Z.smooth V.mass V.slope Z.value Z.gradient
  exact ⟨h.1.trans_eq (by unfold advLong; ring), h.2.trans_eq (by unfold advLong; field_simp)⟩

end CriticalNS.Fourier

namespace CriticalNS.Scale

/-!
## Advection Dyadic

Total price of the nonlinear commutator derived from bandwise estimates where the two effective ranges overlap. The cutoff X may be adjusted with the two-sided constants, while inner-ball and outer-region coefficients are kept separate.
-/

open Damped
variable {b d D R I O G X : ℝ}

def switchCost (b R I O G X d : ℝ) :=
  if d ≤ X then I * advShort b R d + O * advFar b R d else G * advLong b R d

private def advSwitch (b R : ℝ) := R / (b*(R+b))^((1:ℝ)/4)

@[expose] def advFactor (b R I O G : ℝ) := 2 * (I + (2*O)*R/(R+b)) + 8/7 * G

@[expose] def advCost (b R I O G : ℝ) :=
  advFactor b R I O G * ((R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)))

theorem advFactor_nonneg (hb : 0 < b) (hr : 0 < R) (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    0 ≤ advFactor b R I O G := by unfold advFactor; positivity

theorem advCost_active {κ : ℝ} (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    advCost b R I O G ≤ (2*(I + 2*O) + 8/7 * G) *
      (((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹) := by
  have hr' := (mul_pos hk hb).trans_le hr
  have hf : advFactor b R I O G ≤ 2 * (I + 2 * O) + 8 / 7 * G := by
    have : 2 * O * R / (R + b) ≤ 2 * O := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    unfold advFactor; linarith
  have := active_crossing_bound hb hk hr
  have := advFactor_nonneg hb hr' hi ho hg
  unfold advCost; gcongr

private theorem sum_wavelength_falling {c M : ℝ} {J : Finset ℕ} (hD : 0 < D)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hJ : ∀ i ∈ J, c * wavelength D i ≤ M) :
    ∑ i ∈ J, c * wavelength D i ≤ 2 / (2 - 1) * M :=
  sum_geometric_falling (by norm_num : (1 : ℝ) < 2)
    (fun i => by have := wavelength_pos hD i; positivity)
    (fun i => by rw [wavelength_succ]; ring) hM hJ

private theorem sum_wavelength_rising {c M : ℝ} {J : Finset ℕ} (hD : 0 < D)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hJ : ∀ i ∈ J, c / wavelength D i ^ 3 ≤ M) :
    ∑ i ∈ J, c / wavelength D i ^ 3 ≤ 8 / (8 - 1) * M :=
  sum_geometric_rising (by norm_num : (1 : ℝ) < 8)
    (fun i => by have := wavelength_pos hD i; positivity)
    (fun i => by have := wavelength_pos hD i; rw [wavelength_succ]; field_simp; ring) hM hJ

private theorem switch_bands {ℓ : ℝ} (hb : 0 < b) (hr : 0 < R) (hD : 0 < D)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    (∑ w : Bands D ℓ, switchCost b R I O G (advSwitch b R) (wavelength D w)) ≤
      advCost b R I O G := by
  let X := advSwitch b R; let A := I * (1 / R + b / R ^ 2) + 2 * O / R
  have hX : 0 < X := by unfold X advSwitch; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  rw [Finset.sum_coe_sort (retained D ℓ) (fun i => switchCost b R I O G X (wavelength D i)),
    ← Finset.sum_filter_add_sum_filter_not (retained D ℓ) (fun i => wavelength D i ≤ X)]
  refine (add_le_add (b := 2 * (A * X)) (d := 8 / 7 * (G * (b⁻¹ * R ^ 2 / X ^ 3))) ?_ ?_).trans_eq ?_
  · refine (Finset.sum_le_sum (g := fun i => A * wavelength D i) fun i h => ?_).trans ?_
    · set d := wavelength D i; have hd : 0 < d := wavelength_pos hD i
      rw [switchCost, ite_eq_left (Finset.mem_filter.mp h).2]
      have hfar : advFar b R d ≤ 2 * d / R := calc
        advFar b R d = d / R * (d * sigma d + sigma d) := by
          have := Real.sqrt_pos.mpr hb; unfold advFar advLocal bandMass; field_simp
        _ ≤ d / R * 2 := by gcongr; linarith [sigma_le_one d, mul_sigma_le_one hd]
        _ = 2 * d / R := by ring
      calc I * advShort b R d + O * advFar b R d
          ≤ I * (d / R + b * d / R ^ 2) + O * (2 * d / R) := by
            have := advection_mass_inner hb hr hd; gcongr
        _ = A * d := by unfold A; ring
    · simpa only [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using
        sum_wavelength_falling (J := (retained D ℓ).filter (fun i => wavelength D i ≤ X)) hD hA
          (by positivity) (fun i h => by have := (Finset.mem_filter.mp h).2; gcongr)
  · refine (Finset.sum_le_sum (g := fun i => G * (b⁻¹ * R ^ 2) / wavelength D i ^ 3) fun i h => by
      rw [switchCost, ite_eq_right (Finset.mem_filter.mp h).2, advLong,
        advection_large hb (wavelength_pos hD i)]; exact le_of_eq (by ring)).trans ?_
    exact (sum_wavelength_rising (c := G * (b⁻¹ * R ^ 2)) (M := G * (b⁻¹ * R ^ 2) / X ^ 3)
        (J := (retained D ℓ).filter (fun i => ¬ wavelength D i ≤ X)) hD (by positivity) (by positivity)
        (fun i h => by have := le_of_not_ge (Finset.mem_filter.mp h).2; gcongr)).trans_eq (by ring)
  · obtain ⟨_, hp, hq, _⟩ := balance_crossing hb hr (d := 1) zero_lt_one
    have hf : A = (I + 2 * O * R / (R + b)) * (1 / R + b / R ^ 2) := by
      have := add_pos hr hb; unfold A; field_simp
    dsimp only at hp hq; unfold X advSwitch advCost advFactor at *
    rw [hf, mul_assoc (I + _), ← hp, hq]; ring

end CriticalNS.Scale

namespace CriticalNS.Fourier

/-!
## Advection Energy Cost

Two independent prices for the energy error, neither incurring the dual cost of the residual norms.
-/

section

section
variable [CriticalNS.Scale.Exponents]

@[expose] def energyShortCost (n : ℕ) (C Q Q' : ℝ) :=
  innerOldCost C * advVelocity n * Q + (Q'+Q) * outerOldCost n C

@[expose] def energyLongCost (D R P P' : ℝ) := localVelocityCost D R * (P'+P)

theorem energyShortCost_nonneg (n : ℕ) (C : ℝ) {Q Q' : ℝ} (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    0 ≤ energyShortCost n C Q Q' := by
  have := innerOldCost_nonneg C; have := advVelocity_nonneg n; have := outerOldCost_nonneg n C
  unfold energyShortCost; positivity

end

theorem energyLongCost_nonneg {D R P P' : ℝ} (hR : 0 < R) (hr : R ≤ D)
    (hP : 0 ≤ P) (hP' : 0 ≤ P') : 0 ≤ energyLongCost D R P P' := by
  have := localVelocityCost_nonneg hR hr; unfold energyLongCost; positivity

end

/-!
## Advection Pair

Band coefficients shared by the two residual norms. Only terms of matching scale are merged, preserving the distinct near- and far-field decays.
-/

section

variable [CriticalNS.Scale.Exponents]
open Chart Radial Damped Scale

variable {D R B C d h P Q P' Q' M : ℝ} {n : ℕ} {v w z : Slice}

@[expose] def advInnerCost (n : ℕ) (C Q : ℝ) :=
  max (2 * (innerOldCost C * advVelocity n * Q))
    (max (innerOldCost C * advGradient n * Q) (velocityGradientCost * advVelocity n * Q))

@[expose] def advOuterCost (n : ℕ) (C Q Q' : ℝ) :=
  max (2 * (Q' + (2 + layerStressCost n 13 17) * Q) * outerOldCost n C)
    ((Q' + (2 + layerForceCost n 13 17) * Q +
      2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 * Q) * outerOldCost n C)

@[expose] def advLargeCost (n : ℕ) (D R P P' : ℝ) :=
  max (2 * localVelocityCost D R * (P' + layerStressCost n 13 17 * P))
    ((localVelocityCost D R + velocityGradientCost) * (P' + layerForceCost n 13 17 * P))

theorem advInnerCost_nonneg (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) : 0 ≤ advInnerCost n C Q := by
  have := innerOldCost_nonneg C; have := advVelocity_nonneg n
  exact le_max_of_le_left (by positivity)

theorem advOuterCost_nonneg (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    0 ≤ advOuterCost n C Q Q' := by
  have := activeStress_pos n; have := outerOldCost_nonneg n C
  exact le_max_of_le_left (by positivity)

theorem advLargeCost_nonneg (n : ℕ) (hR : 0 < R) (hr : R ≤ D) (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    0 ≤ advLargeCost n D R P P' := by
  have := activeStress_pos n; have := localVelocityCost_nonneg hR hr
  exact le_max_of_le_left (by positivity)

end

end CriticalNS.Fourier

namespace CriticalNS.Scale

/-!
## Energy Dyadic

Energy pairings use only the velocity without derivative loss, priced by the weighted geometric mean of the short- and long-band coefficients (both permitted to vanish).
-/

open Real Damped

theorem energy_cost_scaled {b R κ m I G A Z : ℝ} {p q : ℕ}
    (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R) (hm : 0 < m)
    (hi : 0 ≤ I) (hg : 0 ≤ G) (ha : 0 ≤ A) (hz : 0 ≤ Z)
    (hi' : I ≤ A*m^p) (hg' : G ≤ Z*m^q) :
    (I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4) ≤
      (A^3 * Z / κ)^((1:ℝ)/4) * m^(((3:ℝ)*p+q)/4) * (√b)⁻¹ := by
  have hden_le : (b * R) ^ (-(1 : ℝ) / 4) ≤ (b * (κ * b)) ^ (-(1 : ℝ) / 4) :=
    rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have : 0 ≤ b * R := by nlinarith [mul_pos hk hb]
  calc (I ^ 3 * G) ^ ((1 : ℝ) / 4) * (b * R) ^ (-(1 : ℝ) / 4)
      ≤ ((A * m ^ p) ^ 3 * (Z * m ^ q)) ^ ((1 : ℝ) / 4) * (b * (κ * b)) ^ (-(1 : ℝ) / 4) := by gcongr
    _ = (A ^ 3 * Z / κ) ^ ((1 : ℝ) / 4) * m ^ (((3 : ℝ) * p + q) / 4) * (√b)⁻¹ := by
        have hnum : ((A * m ^ p) ^ 3 * (Z * m ^ q)) ^ ((1 : ℝ) / 4) =
            (A ^ 3 * Z) ^ ((1 : ℝ) / 4) * m ^ (((3 : ℝ) * p + q) / 4) := by
          rw [show (A * m ^ p) ^ 3 * (Z * m ^ q) = (A ^ 3 * Z) * m ^ (p * 3 + q) by
              rw [pow_add, pow_mul]; ring,
            mul_rpow (by positivity) (by positivity), ← rpow_natCast m, ← rpow_mul hm.le]
          congr 2; push_cast; ring
        have hden : (b * (κ * b)) ^ (-(1 : ℝ) / 4) = (κ ^ ((1 : ℝ) / 4))⁻¹ * (√b)⁻¹ := by
          rw [show b * (κ * b) = κ * b ^ (2 : ℕ) by ring, neg_div, rpow_neg (by positivity),
            mul_rpow hk.le (by positivity), ← rpow_natCast b, ← rpow_mul hb.le, mul_inv, sqrt_eq_rpow]
          norm_num
        rw [hnum, hden, div_rpow (by positivity) hk.le, div_eq_mul_inv]; ring

@[expose] def pairPrice (b R I G : ℝ) := 22/7 * ((I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4))

@[expose] def pairProfile (b R I G d : ℝ) := min (I * (d/R)) (G * (b⁻¹ * R^2 / d^3))

theorem sum_pairProfile {D ℓ b R I G : ℝ} (hb : 0 < b) (hr : 0 < R)
    (hD : 0 < D) (hi : 0 ≤ I) (hg : 0 ≤ G) :
    (∑ w : Bands D ℓ, pairProfile b R I G (wavelength D w)) ≤ pairPrice b R I G := by
  rw [Finset.sum_coe_sort (retained D ℓ) (fun i => pairProfile b R I G (wavelength D i)),
    pairPrice, show (22 / 7 : ℝ) = 2 / (2 - 1) + 8 / (8 - 1) by norm_num]
  refine sum_two_profiles _ (f := fun i => (I / R) * wavelength D i)
    (g := fun i => G * (b⁻¹ * R ^ 2) / wavelength D i ^ 3)
    (fun _ _ hJ => sum_wavelength_falling hD (by positivity) (by positivity) hJ)
    (fun _ _ hJ => sum_wavelength_rising hD (by positivity) (by positivity) hJ)
    (fun i _ => ⟨(min_le_left _ _).trans_eq (by ring), (min_le_right _ _).trans_eq (by ring)⟩)
    (fun i _ => ?_)
  set d := wavelength D i
  set m := min ((I / R) * d) (G * (b⁻¹ * R ^ 2) / d ^ 3)
  have hd : 0 < d := wavelength_pos hD i
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  have hm4 : m ^ 4 ≤ (I ^ 3 * G) * (b * R)⁻¹ := calc
    m ^ 4 = m ^ 3 * m := by ring
    _ ≤ ((I / R) * d) ^ 3 * (G * (b⁻¹ * R ^ 2) / d ^ 3) := by
        have : m ≤ (I / R) * d := min_le_left _ _; have : m ≤ G * (b⁻¹ * R ^ 2) / d ^ 3 := min_le_right _ _
        gcongr
    _ = (I ^ 3 * G) * (b * R)⁻¹ := by field_simp
  calc m = (m ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by rw [← rpow_natCast, ← rpow_mul hm0]; norm_num
    _ ≤ ((I ^ 3 * G) * (b * R)⁻¹) ^ ((1 : ℝ) / 4) := by gcongr
    _ = (I ^ 3 * G) ^ ((1 : ℝ) / 4) * (b * R) ^ (-(1 : ℝ) / 4) := by
        rw [mul_rpow (by positivity) (by positivity), ← rpow_neg_one (b * R), ← rpow_mul (by positivity)]; norm_num

end CriticalNS.Scale

namespace CriticalNS.Fourier

open Chart Radial Damped Scale Rotations

/-!
## Advection Band

Two advection commutator bounds for each active band, freely interchangeable on the overlap 1 ≤ d ≤ R.
-/

section

variable [CriticalNS.Scale.Exponents]
open scoped ENNReal

variable {D R B C d P Q P' Q' : ℝ} {n : ℕ} {v w z : Slice}

private theorem AdvectionBase.band_switch (V : AdvectionBase n D R B C v)
    (hb : 1 ≤ B) (hx : 2 * √B ≤ R) (hR₀ : 0 < R) (hr : R ≤ D / 40) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hP' : 0 ≤ P') (hQ' : 0 ≤ Q')
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w)
    (hev : Equivariant v) (hez : Equivariant z)
    (he : w = leray (unitLocal (div_pos hR₀ (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let A := advectionCommutator n hR₀ hr V.smooth Z.smooth W.smooth
    let E := switchCost B R (advInnerCost n C Q) (advOuterCost n C Q Q')
      (advLargeCost n D R P P') (advSwitch B R) d
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  intro A E
  have hD : 0 < D := by linarith
  have hb₀ := zero_lt_one.trans_le hb
  have ⟨h₁, h₂, _⟩ := crossing_in_window hb hx; have hR : 1 ≤ R := h₁.trans h₂
  have hZ := band_unprojected hD hd hb₀ hP hQ Z
  have hf := activeForce_pos n; have hs := activeStress_pos n
  dsimp only [E, switchCost]
  split
  next hdr' =>
    have hdr : d ≤ R := hdr'.trans h₂
    have hbm := bandMass_pos hb₀ hd; have ho := outerOldCost_nonneg n C; have hk := advInnerCost_nonneg n C hQ
    have hW : LocalizedBounds D d (P' * bandPeak B d) (Q' * bandMass B d) w := by
      unfold LocalizedBand at W; rw [min_eq_left hdr] at W
      exact W.mono hd le_rfl (by gcongr; exact min_le_left _ _)
    obtain ⟨hi, hi'⟩ := V.inner_exact hR₀ hr hZ W.smooth he
    have houter {P₀ Q₀ : ℝ} {u : Slice} (hQ₀ : 0 ≤ Q₀)
        (U : LocalizedBounds D d P₀ (Q₀ * bandMass B d) u) :
        mixMass D (mixExterior n D R) v u ≤ outerOldCost n C * Q₀ * advFar B R d ∧
        mixSlope D (mixExterior n D R) v u ≤ outerOldCost n C * Q₀ * advFar B R d := by
      obtain ⟨h₁', h₂'⟩ := V.outer_exact hD hR₀ U; have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      have h1d : (1 : ℝ) ≤ 1 + d⁻¹ := by linarith [inv_nonneg.mpr hd.le]
      exact ⟨h₁'.trans (by rw [advFar, ← mul_assoc]; exact le_mul_of_one_le_right (by positivity) h1d),
        h₂'.trans (by rw [advFar]; gcongr)⟩
    obtain ⟨ha, ha'⟩ := houter hQ hZ; obtain ⟨hb₀', hb'⟩ := houter hQ' hW
    constructor
    · refine (advection_small_force n hR₀ hr V.smooth Z.smooth W.smooth V.div
        Z.solenoidal W.solenoidal).trans (ENNReal.ofReal_le_ofReal ?_)
      have hcc := layerCutCost_nonneg n (by norm_num : (3 : ℝ) < 7) 1
      have hcl := div_le_self hcc hR; have hmass := mixMass_nonneg D (mixExterior n D R) v z
      have hi_s : mixSlope D (mixInterior n D R) v (w - z) ≤ advInnerCost n C Q * advShort B R d := by
        have : innerOldCost C * advGradient n * Q ≤ advInnerCost n C Q := (le_max_left _ _).trans (le_max_right _ _)
        have : velocityGradientCost * advVelocity n * Q ≤ advInnerCost n C Q := (le_max_right _ _).trans (le_max_right _ _)
        have : advLocal B R d / R ≤ advLocal B R d := div_le_self (by positivity) hR
        exact hi'.trans ((by gcongr : _ ≤ advInnerCost n C Q * advLocal B R d +
          advInnerCost n C Q * advDrift B R d).trans_eq (by rw [advShort]; ring))
      refine (by gcongr : _ ≤ advInnerCost n C Q * advShort B R d +
          outerOldCost n C * Q' * advFar B R d +
          (2 + layerForceCost n 13 17) * (outerOldCost n C * Q * advFar B R d) +
          2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 *
            (outerOldCost n C * Q * advFar B R d)).trans ?_
      refine (le_of_eq ?_).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))); ring
    · refine (advection_small_stress n hR₀ hr V.smooth Z.smooth W.smooth hev hez).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hi_m : 2 * mixMass D (mixInterior n D R) v (w - z) ≤ advInnerCost n C Q * advShort B R d := by
        have : 2 * (innerOldCost C * advVelocity n * Q) ≤ advInnerCost n C Q := le_max_left _ _
        have : advLocal B R d ≤ advShort B R d := le_add_of_nonneg_right (by positivity)
        exact (by linarith : _ ≤ 2 * (innerOldCost C * advVelocity n * Q) * advLocal B R d).trans (by gcongr)
      refine (by gcongr : _ ≤ advInnerCost n C Q * advShort B R d +
          2 * (outerOldCost n C * Q' * advFar B R d +
            (2 + layerStressCost n 13 17) * (outerOldCost n C * Q * advFar B R d))).trans ?_
      refine (le_of_eq ?_).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))); ring
  next hgt =>
    have hd₁ : 1 ≤ d := h₁.trans (le_of_not_ge hgt); have hbp := bandPeak_pos hb₀ hd
    have hlarge {h P₀ M : ℝ} {u : Slice} (hP₀ : 0 ≤ P₀) (hh₀ : 1 ≤ h)
        (U : LocalizedBounds D h (P₀ * bandPeak B d) M u) :
        mixMass D univ v u ≤ localVelocityCost D R * P₀ * advLong B R d ∧
        mixSlope D univ v u ≤ (localVelocityCost D R + velocityGradientCost) * P₀ * advLong B R d := by
      obtain ⟨h₁', h₂'⟩ := V.large_exact hD hR₀ U
      have := div_le_self (localVelocityCost_nonneg hR₀ (by linarith : R ≤ D)) hh₀
      have := div_le_self velocityGradientCost_nonneg hR
      exact ⟨h₁', h₂'.trans (by gcongr)⟩
    obtain ⟨ha, ha'⟩ := hlarge hP hd₁ hZ; obtain ⟨hb₀', hb'⟩ := hlarge hP' (le_min hd₁ hR) W
    constructor
    · refine (advection_large_force n hR₀ hr V.smooth Z.smooth W.smooth V.div
        Z.solenoidal W.solenoidal).trans (ENNReal.ofReal_le_ofReal ?_)
      refine (by gcongr : _ ≤ (localVelocityCost D R + velocityGradientCost) * P' * advLong B R d +
          layerForceCost n 13 17 * ((localVelocityCost D R + velocityGradientCost) * P * advLong B R d)).trans ?_
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)); ring
    · refine (advection_large_stress n hR₀ hr V.smooth Z.smooth W.smooth hev hez).trans
        (ENNReal.ofReal_le_ofReal ?_)
      refine (by gcongr : _ ≤ 2 * (localVelocityCost D R * P' * advLong B R d +
          layerStressCost n 13 17 * (localVelocityCost D R * P * advLong B R d))).trans ?_
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)); ring

end

/-!
## Advection Energy

Energy errors bypass the residual dual operators. Keep the smaller single-term coefficient,
and provide a price compatible with both residual norms.
-/

section

variable {D R B C d h P Q P' Q' M : ℝ} {n : ℕ} {v w z : Slice}

section
variable [CriticalNS.Scale.Exponents]

theorem AdvectionBase.energy_short_exact (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z)
    (W : LocalizedBounds D h P' (Q' * bandMass B d) w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    mixMass D univ v (w-z) ≤
      (innerOldCost C * advVelocity n * Q + (Q'+Q) * outerOldCost n C) * advLocal B R d := by
  have hD : 0 < D := by linarith
  refine (mixMass_diff D V.smooth Z.smooth W.smooth (measurable_mixInterior n D R)
    (mix_cover n D hR)).trans ?_
  exact (add_le_add (V.inner_exact hR hr Z W.smooth he).1
    (add_le_add (V.outer_exact hD hR W).1 (V.outer_exact hD hR Z).1)).trans_eq (by ring)

theorem AdvectionBase.energy_long_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D d (P * bandPeak B d) Q z)
    (W : LocalizedBounds D h (P' * bandPeak B d) Q' w) :
    mixMass D univ v (w-z) ≤ localVelocityCost D R * (P'+P) * advLong B R d :=
  (mixMass_sub_le D univ V.smooth W.smooth Z.smooth).trans
    ((add_le_add (V.large_exact hD hR W).1 (V.large_exact hD hR Z).1).trans_eq (by ring))

end

theorem locen {ι : Type*} [Fintype ι] (D : ℝ) (hv : SmoothSlice v)
    {Z W : ι → Slice} (hz : ∀ i, SmoothSlice (Z i)) (hw : ∀ i, SmoothSlice (W i)) :
    |∫ x, ⟪v x, (∑ i, W i) x⟫ ∂boxVolume D⁻¹| ≤
      |∫ x, ⟪v x, (∑ i, Z i) x⟫ ∂boxVolume D⁻¹| +
        ∑ i, mixMass D univ v (W i - Z i) := by
  have hi {F : ι → Slice} (h : ∀ i, SmoothSlice (F i)) (i : ι) :
      Integrable (fun x => ⟪v x, F i x⟫) (boxVolume D⁻¹) :=
    (hv.continuous.inner (𝕜 := ℝ) (h i).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he {F : ι → Slice} (h : ∀ i, SmoothSlice (F i)) :
      (∫ x, ⟪v x, (∑ i, F i) x⟫ ∂boxVolume D⁻¹) = ∑ i, ∫ x, ⟪v x, F i x⟫ ∂boxVolume D⁻¹ := by
    simp only [Finset.sum_apply, inner_sum]; exact integral_finsetSum _ (fun i _ => hi h i)
  rw [he hw, he hz]
  have hsub : |(∑ i, ∫ x, ⟪v x, W i x⟫ ∂boxVolume D⁻¹) -
      ∑ i, ∫ x, ⟪v x, Z i x⟫ ∂boxVolume D⁻¹| ≤ ∑ i, mixMass D univ v (W i - Z i) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← integral_sub (hi hw i) (hi hz i), mixMass, Measure.restrict_univ, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (integrable_mixValue D hv ((hw i).sub (hz i)))
      (ae_of_all _ fun x => by rw [← inner_sub_right]; exact norm_inner_le_norm _ _)
  linarith [abs_sub_abs_le_abs_sub (∑ i, ∫ x, ⟪v x, W i x⟫ ∂boxVolume D⁻¹)
    (∑ i, ∫ x, ⟪v x, Z i x⟫ ∂boxVolume D⁻¹)]

end

/-!
## Advection Sum

The advection commutator uses a common cutoff to control both dual norms, summing over wavelengths first before substituting the active radius.
-/

section

variable [CriticalNS.Scale.Exponents]
open UnitAddTorus
open scoped FourierTransform ContDiff ComplexConjugate

open scoped ENNReal
variable {b d D R C P Q P' Q' ℓ : ℝ} {n : ℕ} {v z w : Slice}

theorem AdvectionBase.sum (V : AdvectionBase n D R b C v)
    (hb : 1 ≤ b) (hx : 2*√b ≤ R) (hR : 0 < R) (hr : R ≤ D/40)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : 0 ≤ P') (hq' : 0 ≤ Q')
    {Z W : Bands D ℓ → Slice}
    (hz : ∀ w : Bands D ℓ, VelocityBounds D (wavelength D w) b P Q (Z w))
    (hw : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P' Q' (W w))
    (hev : Equivariant v) (hez : ∀ w, Equivariant (Z w))
    (he : ∀ w, W w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (Z w))) :
    let A := ∑ w, advectionCommutator n hR hr V.smooth (hz w).smooth (hw w).smooth
    let E := advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q')
      (advLargeCost n D R P P')
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  have hD : 0 < D := by linarith
  have hb₀ := zero_lt_one.trans_le hb
  have hi := advInnerCost_nonneg n C hq; have ho := advOuterCost_nonneg n C hq hq'
  have hg := advLargeCost_nonneg n hR (by linarith : R ≤ D) hp hp'
  have hcost := switch_bands (ℓ := ℓ) hb₀ hR hD hi ho hg
  have hn (w : Bands D ℓ) : 0 ≤ switchCost b R (advInnerCost n C Q) (advOuterCost n C Q Q')
      (advLargeCost n D R P P') (advSwitch b R) (wavelength D w) := by
    have hd := wavelength_pos hD w; have := bandMass_pos hb₀ hd; have := bandPeak_pos hb₀ hd
    unfold switchCost; split <;> positivity
  have ht (w : Bands D ℓ) := V.band_switch hb hx hR hr (wavelength_pos hD w)
    hp hq hp' hq' (hz w) (hw w) hev (hez w) (he w)
  exact ⟨dualSize_sum_bound (fun i _ => hn i) (fun i _ => (ht i).1) hcost,
    dualSize_sum_bound (fun i _ => hn i) (fun i _ => (ht i).2) hcost⟩

end

end CriticalNS.Fourier

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Fourier.loczPeakBase ≥ 0`. -/
@[positivity CriticalNS.Fourier.loczPeakBase]
meta def evalFourierLoczPeakBase : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Fourier.loczPeakBase) =>
    assertInstancesCommute; pure (.nonnegative q(CriticalNS.Fourier.loczPeakBase_nonneg))
  | _, _, _ => throwError "not Fourier.loczPeakBase"

/-- `positivity` extension: `Fourier.loczMassBase ≥ 0`. -/
@[positivity CriticalNS.Fourier.loczMassBase]
meta def evalFourierLoczMassBase : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Fourier.loczMassBase) =>
    assertInstancesCommute; pure (.nonnegative q(CriticalNS.Fourier.loczMassBase_nonneg))
  | _, _, _ => throwError "not Fourier.loczMassBase"

end Mathlib.Meta.Positivity
