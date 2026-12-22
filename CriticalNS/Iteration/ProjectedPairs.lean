module

public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Iteration.AdvectionPrices
public import CriticalNS.Iteration.DampedTime
public import CriticalNS.Iteration.DefectBudgets
public import CriticalNS.Iteration.GridViscosity
public import CriticalNS.Iteration.MovingLayers
public import CriticalNS.Iteration.WaveEquations
public import CriticalNS.Scales.Logarithmic
public import CriticalNS.Scales.Regimes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected Band Series, Local Time Derivatives, and Rescaled Energy Pairings

Monograph chapter `CriticalNS.Iteration.ProjectedPairs` consolidating 13 topological layer sections.
-/

public section
noncomputable section

open CriticalNS.Fourier MeasureTheory Set Filter CriticalNS.Scheme
open scoped Real

namespace CriticalNS.Scheme

/-!
## Physical Unit Conversion of Increments

The box measure is l⁻³ dx. Scaling factors for amplitude, measure, and spatial derivatives are tracked separately,
so any power margin of the normalized gradient passes unchanged in front of the length factor.
-/

open Damped Chart Pulse Scale
open scoped ENNReal

variable {b l p A H a h : ℝ} {u v : Slice}

private theorem box_lp_scale {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) (hp : 0 ≤ p)
    (f : Torus → E) : (eLpNorm f (ENNReal.ofReal p) dx).toReal =
      l ^ (3 / p) * (eLpNorm f (ENNReal.ofReal p) (boxVolume l)).toReal := by
  have h₀ := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (l ^ 3)⁻¹)).ne'
  rw [boxVolume, eLpNorm_smul_measure_of_ne_zero h₀, smul_eq_mul, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (by positivity), Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul hl.le]
  push_cast
  rw [show (3 : ℝ) * (1 / p) = 3 / p by ring, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hl _).ne']

theorem restored_two (hb : 0 < b) (hl : 0 < l) (hu : SmoothSlice u) :
    (eLpNorm (U b l • u) 2 dx).toReal = √(physicalEnergy l⁻¹ u) * √(b * l) := by
  have hm : MemLp (U b l • u) 2 dx :=
    (hu.smul _).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [← Real.sqrt_mul (physicalEnergy_nonneg _ _),
    ← (div_eq_iff (mul_pos hb hl).ne').mp (restored_energy_slice hb hl u),
    integral_sq_eq_norm_sq hm, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp]

theorem lp_add_real {E : Type*} [NormedAddCommGroup E] {f g : Torus → E}
    (hf : Continuous f) (hg : Continuous g) (hp : 1 ≤ p) (μ : Measure Torus)
    [IsFiniteMeasure μ] :
    (eLpNorm (f + g) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal + (eLpNorm g (ENNReal.ofReal p) μ).toReal :=
  eLpNorm_toReal_add_le (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (.of_compactSpace _)) (by simpa using ENNReal.ofReal_le_ofReal hp)

theorem normalized_interpolation {E : Type*} [NormedAddCommGroup E] {f : Torus → E}
    (hf : Continuous f) (hb : 0 < b) (hp : 1 ≤ p) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (h₁ : (∫ x, ‖f x‖ ∂boxVolume l) ≤ A * b ^ a) (h₂ : ∀ x, ‖f x‖ ≤ H * b ^ h) :
    (eLpNorm f (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      A ^ (1 / p) * H ^ (1 - 1 / p) * b ^ (a * (1 / p) + h * (1 - 1 / p)) := by
  have hm (q) : MemLp f q (boxVolume l) := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have ha : (eLpNorm f (ENNReal.ofReal 1) (boxVolume l)).toReal ≤ A * b ^ a := by
    rwa [ENNReal.ofReal_one, eLpNorm_one_toReal_eq_integral (memLp_one_iff_integrable.mp (hm 1))]
  refine (lp_interpolate zero_lt_one hp (hm _) (by positivity) (by positivity) ha
    (ae_of_all _ h₂) (hm _)).trans_eq ?_
  rw [Real.mul_rpow hA (by positivity), Real.mul_rpow hH (by positivity)]
  have hpow : (b ^ a) ^ (1 / p) * (b ^ h) ^ (1 - 1 / p) = b ^ (a * (1 / p) + h * (1 - 1 / p)) := by
    rw [← Real.rpow_mul hb.le, ← Real.rpow_mul hb.le, ← Real.rpow_add hb]
  linear_combination (A ^ (1 / p) * H ^ (1 - 1 / p)) * hpow

theorem restored_velocity_top (hb : 0 < b) (hl : 0 < l) {x : Torus}
    (htop : ‖u x‖ ≤ H * b ^ (3 / 2 : ℝ)) : ‖(U b l • u) x‖ ≤ H * (b ^ 2 / l) := by
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (U_pos hb hl).le]
  calc
    U b l * ‖u x‖ ≤ U b l * (H * b ^ (3 / 2 : ℝ)) := by
      have := (U_pos hb hl).le; gcongr
    _ = H * (b ^ 2 / l) := by
      rw [mul_left_comm, ← U_peak hb, τ_rpow hb, Real.rpow_neg hb.le, inv_inv]

theorem restored_gradient_split (hb : 0 < b) (hl : 0 < l) (hp : 1 ≤ p)
    (hu : SmoothSlice u) (hv : SmoothSlice v)
    (h₁ : (eLpNorm (spatialGradient l⁻¹ u) (ENNReal.ofReal p) (boxVolume l)).toReal ≤ A * b ^ a)
    (h₂ : (eLpNorm (spatialGradient l⁻¹ v) (ENNReal.ofReal p) (boxVolume l)).toReal ≤ H * b ^ h) :
    (eLpNorm (spatialGradient 1 (U b l • (u + v))) (ENNReal.ofReal p) dx).toReal ≤
      (A * b ^ (1 / 2 + a) + H * b ^ (1 / 2 + h)) * l ^ (3 / p - 2) := by
  have hgrad : spatialGradient 1 (U b l • (u + v)) =
      (U b l / l) • (spatialGradient l⁻¹ u + spatialGradient l⁻¹ v) := by
    funext x; rw [spatialGradient_smul (hu.add hv)]; apply PiLp.ext; intro i
    simp only [spatialGradient_apply, partialSlice_add hu hv, Pi.smul_apply, PiLp.smul_apply,
      Pi.add_apply, PiLp.add_apply, inv_one, one_smul, inv_inv, smul_add, smul_smul,
      div_mul_cancel₀ _ hl.ne']
  have hsum : (eLpNorm (spatialGradient l⁻¹ u + spatialGradient l⁻¹ v) (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      A * b ^ a + H * b ^ h :=
    (lp_add_real (continuous_spatialGradient l⁻¹ hu) (continuous_spatialGradient l⁻¹ hv)
      hp (boxVolume l)).trans (add_le_add h₁ h₂)
  calc
    (eLpNorm (spatialGradient 1 (U b l • (u + v))) (ENNReal.ofReal p) dx).toReal
      = √b * l ^ (3 / p - 2) *
          (eLpNorm (spatialGradient l⁻¹ u + spatialGradient l⁻¹ v) (ENNReal.ofReal p) (boxVolume l)).toReal := by
        rw [hgrad, eLpNorm_toReal_smul, Real.norm_of_nonneg (div_pos (U_pos hb hl) hl).le,
          box_lp_scale hl (zero_le_one.trans hp), Real.rpow_sub hl, Real.rpow_two, U]
        ring
    _ ≤ √b * l ^ (3 / p - 2) * (A * b ^ a + H * b ^ h) := by gcongr
    _ = (A * b ^ (1 / 2 + a) + H * b ^ (1 / 2 + h)) * l ^ (3 / p - 2) := by
        rw [Real.rpow_add hb, Real.rpow_add hb, Real.sqrt_eq_rpow]; ring

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Filtered Price

Moving localization and the two source classes. Decompose the first via high frequencies of the prior residual and low frequencies of cell errors; apply the cutoff to the second only for full equivariant point sources.
-/

open UnitAddTorus Rotations Chart
open scoped FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

open Damped
open scoped ENNReal
variable {D r R g P S A : ℝ} {F F₀ G : Residual}

theorem DualPrice.low (h : DualPrice D F P S) (hr : 0 < r) :
    DualPrice D (lowResidual hr F) (lowMass * P) (lowMass * S) := by
  have hm := lowMass_pos.le
  refine ⟨?_, ?_, mul_nonneg hm h.force_nonneg, mul_nonneg hm h.stress_nonneg⟩
  · rw [ENNReal.ofReal_mul hm]; exact (lowResidual_force hr F).trans (by gcongr; exact h.force)
  · rw [ENNReal.ofReal_mul hm]; exact (lowResidual_stress hr D F).trans (by gcongr; exact h.stress)

private theorem DualPrice.high_of_force (hD : 0 < D) (hr : 0 < r) (hA : 0 ≤ A)
    (h : forceNorm F ≤ ENNReal.ofReal A) :
    DualPrice D (highResidual hr F) ((1 + lowMass) * A) (lowMoment * r * D * A) := by
  have h₁ : 0 ≤ 1 + lowMass := by linarith [lowMass_pos]
  have h₂ : 0 ≤ lowMoment * r * D := by have := lowMoment_pos; positivity
  refine ⟨?_, ?_, mul_nonneg h₁ hA, mul_nonneg h₂ hA⟩
  · rw [ENNReal.ofReal_mul h₁]; exact (highResidual_force hr F).trans (by gcongr)
  · rw [ENNReal.ofReal_mul h₂]; exact (highResidual_stress hr hD F).trans (by gcongr)

variable [CriticalNS.Scale.Exponents]

theorem DualPrice.prior_gated (n : ℕ) (hR : 0 < R) (hD : R ≤ D / 40)
    (hr : 0 < r) (hA : 0 ≤ A) (hg : |g| ≤ 1) (he : EquivariantResidual F)
    (he₀ : EquivariantResidual F₀) (hfix : gatedLayer n hR hD g F = F)
    (hf : forceNorm F ≤ ENNReal.ofReal A) (hd : DualPrice D (F - F₀) P S) :
    DualPrice D (F - gatedLayer n hR hD g (lowResidual hr F₀))
      (layerForceCost n 13 17 * ((1 + lowMass) * A + lowMass * P))
      (layerStressCost n 13 17 * (lowMoment * r * D * A + lowMass * S)) := by
  have hsplit : F - lowResidual hr F₀ = highResidual hr F + lowResidual hr (F - F₀) := by
    rw [highResidual_eq]; change F - lowResidual hr F₀ = (F - lowResidual hr F) +
      (lowResidual hr F - lowResidual hr F₀); abel
  have h := hsplit ▸ (high_of_force (by linarith) hr hA hf).add (hd.low hr)
  have k := h.gated_le n hR hD (he.sub (he₀.low hr)) hg
  rwa [map_sub, hfix] at k

theorem DualPrice.impulse_gated (n : ℕ) (hR : 0 < R) (hD : R ≤ D / 40)
    (hr : 0 < r) (hA : 0 ≤ A) (hg : |g| ≤ 1) (he : EquivariantResidual G)
    (hfix : gatedLayer n hR hD g G = G) (hf : forceNorm G ≤ ENNReal.ofReal A) :
    DualPrice D (lowResidual hr G - gatedLayer n hR hD g (lowResidual hr G))
      ((1 + layerForceCost n 13 17) * ((1 + lowMass) * A))
      ((1 + layerStressCost n 13 17) * (lowMoment * r * D * A)) := by
  have h := high_of_force (by linarith : 0 < D) hr hA hf
  rw [(filtered_sources (F₀ := G) hr _ hfix hfix).2]
  exact ((h.gated_le n hR hD (he.high hr) hg).sub h).mono
    (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)

end CriticalNS.Fourier

namespace CriticalNS

/-!
## Full-Time Decomposition of the Local Correction

Even without regularity of the potential outside the selection interval, the switch forces every band projection to vanish identically.
Decomposing bandwise via the realized moving operator allows spatial estimates to be applied directly at every instant.
-/

open Damped Chart Radial Pulse Rotations Scale

variable {D R d b ℓ P Q c a q α β T t : ℝ} {n k : ℕ} {E : ℝ → ℝ}

namespace Fourier

private theorem spatialGradient_null (D : ℝ) : spatialGradient D 0 = 0 := by
  have hs : SmoothSlice 0 := fun _ => contDiff_const
  funext x
  simpa only [zero_smul,Pi.zero_apply] using spatialGradient_smul hs D 0 x

theorem LocalizedBounds.zero (hd : 0 < d) (hp : 0 ≤ P) (hq : 0 ≤ Q) (D : ℝ) :
    LocalizedBounds D d P Q 0 := by
  have hs : SmoothSlice 0 := fun _ => contDiff_const
  refine ⟨hs, by simp, by simpa only [leray_null] using divergenceX_leray hs,
    fun _ => by simpa using hp, fun _ => by simpa [spatialGradient_null] using div_nonneg hp hd.le,
    by simpa [physicalL1] using hq, by simpa [spatialGradient_null] using div_nonneg hq hd.le,
    by simpa [physicalLaplace_zero, physicalL1] using div_nonneg hq (sq_nonneg d)⟩

end Fourier

namespace Scale

variable [CriticalNS.Scale.Exponents]

private theorem projected_off (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a * q ≤ 1 + supEnergy E)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (ht : t ∉ Ioo α β) (Z : Velocity) :
    (moving_cut n hE hc hsmall hb ha hq hδ α β).projected Z t = 0 := by
  have hp := extendedRadius_floor hc hb ha hq E t
  have hr := extendedRadius_upper hE hc hsmall hb ha hδ t
  exact (congrArg leray (localInput_quiet _ hq (hp.1.trans_le hp.2) (hr.1.trans hr.2.le) Z
    ((energyTime_external hb ha hT hwin ht).trans_le (by positivity)))).trans leray_null

end Scale

namespace Damped.TimeCorrection

variable [CriticalNS.Scale.Exponents]
variable {ρ J : ℝ} {v : Velocity} {hD : 0 < D} {F G : ℝ → Residual}
  {V X Y : Bands D (wavelength D k) → Velocity}

variable (pace : Pace)

private theorem projected_bands_step {N : ℕ} (h : TimeCorrection hD k (pace.B N n) ρ P Q J α β v F G V X Y)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (heq : D = 1 / pace.L (1 + supEnergy E) γ₁ N n)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : let b := pace.B N n; let a := pace.δ (1 + supEnergy E) γ₁ N n
      let u := gridEnd b (T / spacing b a); Icc (-u) u ⊆ Icc α β)
    (hp : 0 ≤ P) (hh : 0 ≤ Q) (t : ℝ)
    (hℓR : wavelength D k ≤ extendedRadius E c (pace.B N n) (pace.δ (1 + supEnergy E) γ₁ N n)
      (η (pace.B N n) γ₁) t) :
    let b := pace.B N n
    let ℓ := wavelength D k
    let R := extendedRadius E c b (pace.δ (1 + supEnergy E) γ₁ N n) (η b γ₁) t
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q' := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
    let W := fun i => M.projected (fun s => physicalCurl D (V i s)) t
    M.projected (totalVelocity D V) t = ∑ i, W i ∧
      ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) p q' (W i) := by
  intro b ℓ R p q' M W
  have hd := start_pos hE; have hb := pace.B_pos N n; have ha := pace.δ_pos hd γ₁ N n
  have hδ := (pace.δ_succ _ γ₁ N n).symm.trans_le (pace.δ_le_start hd γ₁_pos.le N (n + 1))
  have hD' : D = b / pace.δ (1 + supEnergy E) γ₁ N n := by
    have := pace.L_pos hd γ₁ N n; rw [heq, ← pace.B_mul_L]; dsimp only [b]; field_simp
  have hℓ := wavelength_pos hD k; have hR : 0 < R := hℓ.trans_le hℓR
  have htop := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D / 40 := (htop.1.trans htop.2.le).trans_eq (by rw [hD'])
  by_cases ht : t ∈ Icc α β
  · let U := fun i s => physicalCurl D (V i s)
    have hu (i) := (h.zall i ht).2
    refine ⟨M.projected_sum (Z := U) ht fun i => (hu i).smooth, fun i => ?_⟩
    have he := moving_projected_at n hE hc hsmall hb ha (η_pos hb γ₁) hδ α β
      (Z := U i) (t := t) (hu i).smooth hR hD hD'
    change LocalizedBand _ _ _ _ _ _ (M.projected (U i) t)
    rw [he]
    exact loczd_bands n (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17)
      (by norm_num) hR hr hℓ hℓR hb hp hh hu (gateTime_abs E (pace.B N n) _ _ t) i
  have hz := projected_off n hE hc hsmall hb ha (η_pos hb γ₁) hδ hT hwin
    (fun h' => ht (Ioo_subset_Icc_self h'))
  refine ⟨by rw [hz _, Finset.sum_eq_zero fun i _ => hz _], fun i => ?_⟩
  rw [show W i = 0 from hz _]
  have hK := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)
  have hdi := wavelength_pos hD i
  exact LocalizedBounds.zero (lt_min hdi hR)
    (mul_nonneg (loczPeakCost_nonneg hℓ (wavelength_le hD.le k) hp hK) (bandPeak_pos hb hdi).le)
    (mul_nonneg (loczMassCost_nonneg D ℓ P hh hK) (localMass_pos hb hR hdi).le) D

end Damped.TimeCorrection

end CriticalNS

namespace CriticalNS.Damped

/-!
## Piecewise Geometric Sums for Local Masses

The gradient uses wavelength times σ, whereas the Laplacian uses only σ. Restrict counting intervals to
1 through R and shortest wavelength through 1, respectively; wavelengths ≥ R yield a geometric tail of volume times peak.
-/

open Scale

variable {D ℓ R d b P Q r : ℝ} {J : Finset ℕ}

private theorem subbands_log (hr : 0 < r) (hR : r ≤ R)
    (h : ∀ i ∈ J, r ≤ wavelength D i ∧ wavelength D i ≤ R) :
    (J.card : ℝ) ≤ 1 + Real.log (R / r) / Real.log 2 := by
  refine le_trans ?_ (retained_card_log hr hR)
  norm_cast
  rcases J.eq_empty_or_nonempty with rfl | hj
  · simp
  let a := J.min' hj
  refine Finset.card_le_card_of_injOn (fun i => i - a) ?_ fun i hi j hj heq => by
    have := J.min'_le i hi; have := J.min'_le j hj; dsimp only at heq; omega
  intro i hi
  apply (mem_retained hr).mpr
  refine (h i hi).1.trans ?_
  have hoff : wavelength (wavelength D a) (i - a) = wavelength D i := by
    rw [wavelength, wavelength, wavelength, div_div, ← pow_add, Nat.add_sub_of_le (J.min'_le i hi)]
  rw [← hoff]
  exact div_le_div_of_nonneg_right (h a (J.min'_mem hj)).2 (by positivity)

def clipMass (b R d P Q : ℝ) :=
  min (Q * bandMass b d) (π * 4 / 3 * P * (R ^ 3 * bandPeak b d))

def clipSeries (D ℓ b R P Q : ℝ) (j : ℕ) :=
  ∑ i : Bands D ℓ, clipMass b R (wavelength D i) P Q / (min (wavelength D i) R) ^ j

private theorem clipSeries_nonneg (hD : 0 < D) (hb : 0 < b) (hR : 0 < R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (ℓ : ℝ) (j : ℕ) :
    0 ≤ clipSeries D ℓ b R P Q j :=
  Finset.sum_nonneg fun i _ => div_nonneg
    (le_min (mul_nonneg hq (bandMass_pos hb (wavelength_pos hD i)).le)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (bandPeak_pos hb (wavelength_pos hD i)).le)))
    (pow_nonneg (lt_min (wavelength_pos hD _) hR).le _)

private theorem clipSeries_bound (hD : 0 < D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hp : 0 ≤ P) (Q : ℝ) (j : ℕ) :
    clipSeries D ℓ b R P Q j ≤
      Q * √b * ∑ i ∈ middle D ℓ R, ((wavelength D i) ^ 2 * sigma (wavelength D i) / (wavelength D i) ^ j) +
        (8 / 7 * (π * 4 / 3 * P)) * τ b / R ^ j := by
  have hR := hℓ.trans_le hℓR; have ht := τ_pos hb
  rw [clipSeries, Finset.sum_coe_sort (retained D ℓ)
      (fun i => clipMass b R (wavelength D i) P Q / (min (wavelength D i) R) ^ j),
    split_retained D hℓ hℓR]
  apply add_le_add
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [min_eq_left ((mem_middle hℓ).mp hi).2.le]
    exact (div_le_div_of_nonneg_right (min_le_left _ _)
      (pow_nonneg (wavelength_pos hD i).le j)).trans_eq (by unfold bandMass; ring)
  let C := π * 4 / 3 * P * (R ^ 3 * τ b) / R ^ j
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    ∑ i ∈ retained D R, clipMass b R (wavelength D i) P Q / (min (wavelength D i) R) ^ j
      ≤ ∑ i ∈ retained D R, C * ((wavelength D i) ^ 3)⁻¹ := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [min_eq_right ((mem_retained hR).mp hi)]
        refine (div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg hR.le j)).trans_eq ?_
        unfold C bandPeak; ring
    _ = C * ∑ i ∈ retained D R, ((wavelength D i) ^ 3)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ C * (8 / 7 * (R ^ 3)⁻¹) := by
        have := sum_retained_inv_pow hD hR 2; norm_num at this; gcongr
    _ = (8 / 7 * (π * 4 / 3 * P)) * τ b / R ^ j := by unfold C; field_simp

private theorem clipSeries_one (hD : 0 < D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hR : 1 ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    clipSeries D ℓ b R P Q 1 ≤
      Q * √b * (3 + Real.log R / Real.log 2) + (8 / 7 * (π * 4 / 3 * P)) * τ b / R := by
  have hsum : ∑ i ∈ middle D ℓ R, wavelength D i * sigma (wavelength D i) ≤
      3 + Real.log R / Real.log 2 := by
    let J := middle D ℓ R
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => wavelength D i < 1)]
    have hc : ((J.filter fun i => ¬wavelength D i < 1).card : ℝ) ≤ 1 + Real.log R / Real.log 2 := by
      rw [← div_one R]
      exact subbands_log zero_lt_one hR (D := D) fun i hi =>
        ⟨le_of_not_gt (Finset.mem_filter.mp hi).2, ((mem_middle hℓ).mp (Finset.mem_filter.mp hi).1).2.le⟩
    have hs : (∑ i ∈ J.filter fun i => ¬wavelength D i < 1, wavelength D i * sigma (wavelength D i)) ≤
        (J.filter fun i => ¬wavelength D i < 1).card :=
      (Finset.sum_le_sum fun i _ => mul_sigma_le_one (wavelength_pos hD i)).trans_eq (by simp)
    have hsub : J.filter (fun i => wavelength D i < 1) ⊆ middle D ℓ 1 := fun i hi =>
      let ⟨h1, h2⟩ := Finset.mem_filter.mp hi; (mem_middle hℓ).mpr ⟨((mem_middle hℓ).mp h1).1, h2⟩
    have ht : (∑ i ∈ J.filter (fun i => wavelength D i < 1), wavelength D i * sigma (wavelength D i)) ≤ 2 :=
      (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (wavelength_pos hD i).le (sigma_le_one _)).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (wavelength_pos hD i).le).trans
          ((sum_middle hD hℓ zero_le_one).trans_eq (by norm_num)))
    linarith
  calc
    clipSeries D ℓ b R P Q 1
      ≤ Q * √b * (∑ i ∈ middle D ℓ R, wavelength D i * sigma (wavelength D i)) +
          (8 / 7 * (π * 4 / 3 * P)) * τ b / R := by
        refine (clipSeries_bound hD hℓ hℓR hb hp Q 1).trans_eq ?_
        simp only [pow_one]; congr 2
        exact Finset.sum_congr rfl fun i _ => by have := wavelength_pos hD i; field_simp
    _ ≤ Q * √b * (3 + Real.log R / Real.log 2) + (8 / 7 * (π * 4 / 3 * P)) * τ b / R := by gcongr

private theorem clipSeries_two (hD : 0 < D) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrℓ : r ≤ ℓ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    clipSeries D ℓ b R P Q 2 ≤
      Q * √b * (3 + Real.log (1 / r) / Real.log 2) + (8 / 7 * (π * 4 / 3 * P)) * τ b / R ^ 2 := by
  have hℓ := hr.trans_le hrℓ
  have hsum : ∑ i ∈ middle D ℓ R, sigma (wavelength D i) ≤ 3 + Real.log (1 / r) / Real.log 2 := by
    let J := middle D ℓ R
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => wavelength D i < 1)]
    have hc : ((J.filter fun i => wavelength D i < 1).card : ℝ) ≤ 1 + Real.log (1 / r) / Real.log 2 :=
      subbands_log hr hr₁ fun i hi =>
        ⟨hrℓ.trans ((mem_middle hℓ).mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2.le⟩
    have hs : (∑ i ∈ J.filter fun i => wavelength D i < 1, sigma (wavelength D i)) ≤
        (J.filter fun i => wavelength D i < 1).card :=
      (Finset.sum_le_sum fun i _ => sigma_le_one (wavelength D i)).trans_eq (by simp)
    have hsub : J.filter (fun i => ¬wavelength D i < 1) ⊆ retained D 1 := fun _ hi =>
      (mem_retained zero_lt_one).mpr (le_of_not_gt (Finset.mem_filter.mp hi).2)
    have ht : (∑ i ∈ J.filter fun i => ¬wavelength D i < 1, sigma (wavelength D i)) ≤ 2 :=
      (Finset.sum_le_sum fun i _ => min_le_right (1 : ℝ) (wavelength D i)⁻¹).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (inv_pos.mpr (wavelength_pos hD i)).le).trans
          ((sum_retained_inv hD zero_lt_one).trans_eq (by norm_num)))
    linarith
  calc
    clipSeries D ℓ b R P Q 2
      ≤ Q * √b * (∑ i ∈ middle D ℓ R, sigma (wavelength D i)) +
          (8 / 7 * (π * 4 / 3 * P)) * τ b / R ^ 2 := by
        refine (clipSeries_bound hD hℓ hℓR hb hp Q 2).trans_eq ?_
        congr 2
        exact Finset.sum_congr rfl fun i _ => by have := wavelength_pos hD i; field_simp
    _ ≤ Q * √b * (3 + Real.log (1 / r) / Real.log 2) + (8 / 7 * (π * 4 / 3 * P)) * τ b / R ^ 2 := by
        gcongr

end CriticalNS.Damped

namespace CriticalNS.Scale

/-!
## Two Endpoints of the Correction Velocity and Post-Projection Peaks

The two input coefficients of the realized grid pay degrees 44 and 0, respectively.
Bandwise projection incurs degree 10, while velocity and physical gradient retain their respective final-wavelength powers.
-/

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open Damped Chart Radial

variable {N n k : ℕ} {T d U p κ ℓ b P A X Y : ℝ}

@[expose] def gridTopInput (T d U p : ℝ) (hκ : κ < 1/4) (N n k : ℕ) :=
  let ℓ := wavelength (1/pace.L d γ₁ N n) k
  potentialTop (gridSelection pace T d γ₁ N n ℓ) (2*orbitBudget U) p hκ none
    (pace.ρ N n + pace.cellPrice d N n + rawBudget U)

@[expose] def gridMassInput (d U : ℝ) (hκ : κ < 1/4) (N n : ℕ) :=
  potentialOne (pace.B N n) γ₂ (2*orbitBudget U) hκ
    (pace.ρ N n + pace.cellPrice d N n + rawBudget U)

@[expose] def projectedPeakScale (A X : ℝ) := loczPeakBase*A*refLayerScale^3*X
@[expose] def projectedMassScale (A Y : ℝ) := loczMassBase*A*refLayerScale^3*Y

private theorem topScale_step_nonneg (T d : ℝ) (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1 / 4) :
    0 ≤ topScale T d γ₁ (timeInputCost U 2) p hκ :=
  mul_nonneg (mul_nonneg (topFactor_nonneg p hκ) (timeInputCost_nonneg hU zero_le_two))
    (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)

private theorem projectedPeakScale_nonneg (ha : 0 ≤ A) (hx : 0 ≤ X) : 0 ≤ projectedPeakScale A X := by
  have := loczPeakBase_nonneg; have := refLayerScale_pos; unfold projectedPeakScale; positivity

private theorem projectedMassScale_nonneg (ha : 0 ≤ A) (hy : 0 ≤ Y) : 0 ≤ projectedMassScale A Y := by
  have := loczMassBase_nonneg; have := refLayerScale_pos; unfold projectedMassScale; positivity

private theorem eventual_projected_prices (hT : 0 ≤ T) (hd : 0 < d) (hU : 0 ≤ U)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let b := pace.B N n
      let D := 1 / pace.L d γ₁ N n
      let ℓ := wavelength D k
      let W := timeInputCost U 2
      let A := depthCost d γ₁ γ₂
      let X := topScale T d γ₁ W p hκ
      let Y := gridPairScale T d γ₁ W p hκ
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let K := layerCutCost n 13 17
      η b γ₂ ≤ ℓ →
      0 ≤ P₀ ∧ 0 ≤ Q₀ ∧ P₀ ≤ X * m N n ^ 44 ∧ Q₀ ≤ oneScale W hκ ∧
      max Q₀ (π * 4 / 3 * P₀) ≤ Y * m N n ^ 44 ∧
      loczPeakCost D ℓ P₀ K ≤ projectedPeakScale A X * m N n ^ 54 ∧
      loczMassCost D ℓ P₀ Q₀ K ≤ projectedMassScale A Y * m N n ^ 54 := by
  filter_upwards [eventual_grid_pair (pace := pace) hT hd γ₁_pos.le hU zero_le_two hp hκ₀ hκ 0 0,
    pace.eventually_cellPrice_small d zero_lt_one, eventually_ge_atTop (2 : ℕ)] with N h hc hN
  intro n k b D ℓ W A X Y P₀ Q₀ K hℓ
  have hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
  have h₀ := wavelength_pos hD k; have h₁ := wavelength_le hD.le k
  have hm : pace.ρ N n + pace.cellPrice d N n ≤ 2 := by linarith [pace.ρ_le_one N n, hc n]
  obtain ⟨hp₀, hq₀, hY, hX, hQ, _⟩ := h n ℓ U (pace.ρ N n + pace.cellPrice d N n) none hℓ hU
    (add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n)) (by simp)
    (by simpa only [pow_zero, mul_one] using hm)
  simp only [Nat.max_self, zero_add, pow_zero, mul_one] at hX hY hQ
  have hdepth := lerayDepth_step (pace := pace) hd γ₁_pos.le γ₂_nonneg (adv_m_ge_one hN n) hℓ
  have ha := depthCost_pos d γ₁_pos.le γ₂_nonneg
  have hf := loczPeakBase_nonneg; have hg := loczMassBase_nonneg; have hrs := refLayerScale_pos
  refine ⟨hp₀, hq₀, hX, hQ, hY, ?_, ?_⟩
  · calc
      loczPeakCost D ℓ P₀ K ≤ loczPeakBase * A * refLayerScale ^ 3 * m N n ^ 10 * P₀ :=
        loczPeakCost_scale hN h₀ h₁ hdepth hp₀
      _ ≤ loczPeakBase * A * refLayerScale ^ 3 * m N n ^ 10 * (X * m N n ^ 44) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = projectedPeakScale A X * m N n ^ 54 := by unfold projectedPeakScale; ring
  · calc
      loczMassCost D ℓ P₀ Q₀ K ≤ loczMassBase * A * refLayerScale ^ 3 * m N n ^ 10 * max Q₀ (π * 4 / 3 * P₀) :=
        loczMassCost_scale hN h₀ h₁ hdepth P₀ hq₀
      _ ≤ loczMassBase * A * refLayerScale ^ 3 * m N n ^ 10 * (Y * m N n ^ 44) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
      _ = projectedMassScale A Y * m N n ^ 54 := by unfold projectedMassScale; ring

private theorem projected_peak_power (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ)
    (hp : 0 ≤ P) (hc : P ≤ X) (j : ℕ) :
    P * τ b * (inverseBandFactor 3 * (ℓ ^ j)⁻¹) ≤
      X * inverseBandFactor 3 * b ^ (-(3 / 2 : ℝ) + γ₂ * j) := by
  have hf := inverseBandFactor_pos (by decide : 0 < 3)
  have ht := τ_pos hb
  have hl := (η_pos hb _).trans_le hℓ
  have hX := hp.trans hc
  have hh := inv_le_of_cutoff hb hℓ
  rw [← inv_pow]
  calc
    P * τ b * (inverseBandFactor 3 * ℓ⁻¹ ^ j)
      ≤ X * τ b * (inverseBandFactor 3 * (b ^ γ₂) ^ j) := by gcongr
    _ = X * inverseBandFactor 3 * b ^ (-(3 / 2 : ℝ) + γ₂ * j) := by
      rw [τ_rpow hb, ← Real.rpow_mul_natCast hb.le, Real.rpow_add hb]; ring

end CriticalNS.Scale

namespace CriticalNS

open Damped Chart Radial Rotations Scale

/-!
## Post-Projection Gradient and Laplacian Masses

Each band uses both the input total mass and closed-ball volume times peak. Writing the second-order combination ΔP
directly as a second-order differential operator avoids the logarithmic factor of the Leray projection.
-/

section

open Bogovskii

variable {D R d b ℓ P Q c a q α β T t g : ℝ} {n k : ℕ} {E : ℝ → ℝ}

variable [CriticalNS.Scale.Exponents]

namespace Fourier

def activeJet (n : ℕ) := rawJetMax (layerCutCost n 13 17) curlMassFactor

end Fourier

namespace Damped.TimeCorrection

variable {ρ J : ℝ} {v : Velocity} {hD : 0 < D} {F G : ℝ → Residual}
  {V X Y : Bands D (wavelength D k) → Velocity}

private theorem projected_derivatives (h : TimeCorrection hD k b ρ P Q J α β v F G V X Y)
    (n : ℕ) (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (hδ : a * q ≤ 1 + supEnergy E)
    (heq : D = b / a) (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (hp : 0 ≤ P) (hh : 0 ≤ Q) (t : ℝ) (hℓR : wavelength D k ≤ extendedRadius E c b a q t) :
    let ℓ := wavelength D k
    let R := extendedRadius E c b a q t
    let M := moving_cut n hE hc hsmall hb ha hq hδ α β
    let u := M.projected (totalVelocity D V) t
    (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹) ≤
      rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1 ∧
    physicalL1 D (physicalLaplace D u) ≤ 9 * activeJet n * clipSeries D ℓ b R P Q 2 := by
  intro ℓ R M u
  have hℓ := wavelength_pos hD k; have hR : 0 < R := hℓ.trans_le hℓR
  have hD' := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D / 40 := (hD'.1.trans hD'.2.le).trans_eq (by rw [heq])
  by_cases ht : t ∈ Icc α β
  · have hu : u = gateTime E b a q t • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17)
        (∑ i : Bands D ℓ, physicalCurl D (V i t))) :=
      moving_projected_at n hE hc hsmall hb ha hq hδ α β
        (Z := totalVelocity D V) (t := t) (h.total t ht).smooth hR hD heq
    have hsmall' : R / D < 1 / 2 := (div_lt_iff₀ hD).mpr (by linarith)
    have hχ := layerCut_jet n hR hr (by norm_num : (0 : ℝ) ≤ 13)
      (by norm_num : (13 : ℝ) < 17) (by norm_num)
    have hZ (i) := (h.zall i ht).2
    have hci (i : Bands D ℓ) := hχ.raw_exact hD hR (wavelength_pos hD i) hsmall' hb hp hh (hZ i)
    have hg := gateTime_abs E b a q t
    have hw (i : Bands D ℓ) := (hci i).project_minimum_smul hℓ
      (le_min ((mem_retained hℓ).mp i.property) hℓR) ((min_le_right _ _).trans (by linarith)) hg
    have hs (i) := (hw i).smooth
    rw [hu, projected_active_sum n hD hR hr (fun i => (hZ i).smooth),
      spatialGradient_sum hs, physicalLaplace_sum hs]
    constructor
    · simp only [Finset.sum_apply]
      refine (integral_norm_sum_le (fun i => continuous_spatialGradient D (hs i)) _).trans ?_
      rw [clipSeries, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hw i).gradientMass.trans_eq (by rw [pow_one, activeJet, clipMass]; ring)
    · refine (Fourier.physicalL1_sum_le hD fun i => (smooth_physicalLaplace (hs i) D).integrable).trans ?_
      rw [clipSeries, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [physicalLaplace, laplacianSlice_smul (smooth_leray (hci i).smooth), smul_comm,
        ← physicalLaplace, physicalL1_smul_eq]
      exact ((mul_le_of_le_one_left (physicalL1_nonneg hD _) hg).trans ((hci i).leray_laplace hD)).trans_eq
        (by rw [activeJet, clipMass]; ring)
  have hz : u = 0 := projected_off n hE hc hsmall hb ha hq hδ hT hwin
    (fun h' => ht (Ioo_subset_Icc_self h')) _
  rw [hz, spatialGradient_null, physicalLaplace_zero]
  have h₀ := clipSeries_nonneg hD hb hR hp hh ℓ
  have h₁ : 0 ≤ activeJet n := rawJetMax_nonneg (layerCutCost_nonneg n (by norm_num)) curlMassFactor_nonneg
  have h₂ := rawMassCost_nonneg D ℓ
  simpa [physicalL1] using And.intro (mul_nonneg (mul_nonneg h₂ h₁) (h₀ 1))
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) h₁) (h₀ 2))

end Damped.TimeCorrection

end

/-!
## Full-Time Pointwise Control of the Correction Field and Physical Gradient

Velocity and gradient may be evaluated at two distinct spatial points. Retain the wavelength geometric sum and actual polynomial first,
then compress the sum of the two terms below 1 at the same initial threshold.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

variable {E : ℝ → ℝ} {T d c U p κ : ℝ}

namespace Scale

@[expose] def keepScale (T d U p : ℝ) (hκ : κ < 1 / 4) :=
  projectedPeakScale (depthCost d γ₁ γ₂) (topScale T d γ₁ (timeInputCost U 2) p hκ) * (8 / 7)

theorem eventual_projected_top (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1 + supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1 / pace.L d γ₁ N n
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T / spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let A := keepScale T d U p hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2 * η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let u := M.projected (totalVelocity D V)
        ∀ t x y,
          ‖u t x‖ ≤ A * m N n ^ 54 * b ^ (-peakTopDecay) ∧
          ‖spatialGradient D (u t) y‖ ≤ A * m N n ^ 54 * b ^ (-peakGradDecay) ∧
          ‖u t x‖ + ‖spatialGradient D (u t) y‖ ≤ 1 := by
  have hd := start_pos hE
  have hA : 0 ≤ keepScale T (1 + supEnergy E) U p hκ :=
    mul_nonneg (projectedPeakScale_nonneg (depthCost_pos _ γ₁_pos.le γ₂_nonneg).le
      (topScale_step_nonneg T _ hU p hκ)) (by norm_num)
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc,
    eventually_polynomial_decay (pace := pace) peakTopDecay_pos hA hε 54,
    eventually_polynomial_decay (pace := pace) peakGradDecay_pos hA hε 54] with N hpr hgeo h₁ h₂
  intro n k α β d b a D hD ℓ P₀ Q₀ R M A hℓ hℓ' hwin ρ J v F G V X Y h u t x y
  obtain ⟨hP, hQ, _, _, _, hc₀, _⟩ := hpr n k hℓ
  have hb := pace.B_pos N n
  have hR := (hgeo n).2.2.2.1 ℓ hℓ' t
  obtain ⟨he, hW⟩ := h.projected_bands_step pace hE hc hsmall rfl hbound hwin hP hQ t hR
  have hP' := loczPeakCost_nonneg (wavelength_pos hD k) (wavelength_le hD.le k)
    hP (layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17))
  have hℓpos := (η_pos hb _).trans_le hℓ
  have hinv3 : inverseBandFactor 3 = 8 / 7 := by norm_num [inverseBandFactor]
  have hf : ‖u t x‖ ≤ A * m N n ^ 54 * b ^ (-peakTopDecay) := by
    rw [show u t = ∑ i, M.projected (fun s => physicalCurl D (V i s)) t from he]
    refine ((local_top_sum hD hℓpos hb hR hP' hW x).1.trans (projected_peak_power hb hℓ hP' hc₀ 3)).trans_eq ?_
    rw [show -(3 / 2 : ℝ) + γ₂ * ↑(3 : ℕ) = -peakTopDecay by unfold peakTopDecay; push_cast; ring, hinv3]
    unfold A keepScale; ring
  have hg : ‖spatialGradient D (u t) y‖ ≤ A * m N n ^ 54 * b ^ (-peakGradDecay) := by
    rw [show u t = ∑ i, M.projected (fun s => physicalCurl D (V i s)) t from he]
    have h4 : ‖spatialGradient D (∑ i, M.projected (fun s => physicalCurl D (V i s)) t) y‖ ≤
        loczPeakCost D ℓ P₀ (layerCutCost n 13 17) * τ b * (inverseBandFactor 3 * (ℓ ^ 4)⁻¹) :=
      (mul_le_mul_iff_right₀ hℓpos).mp
        ((local_top_sum hD hℓpos hb hR hP' hW y).2.trans_eq
          (by dsimp only [d, b, a, D, ℓ, P₀]; field_simp))
    refine (h4.trans (projected_peak_power hb hℓ hP' hc₀ 4)).trans_eq ?_
    rw [show -(3 / 2 : ℝ) + γ₂ * ↑(4 : ℕ) = -peakGradDecay by unfold peakGradDecay; push_cast; ring, hinv3]
    unfold A keepScale; ring
  have h₃ := add_lt_add (h₁ n) (h₂ n)
  rw [neg_zero, Real.rpow_zero, mul_one, add_halves] at h₃
  exact ⟨hf, hg, ((add_le_add hf hg).trans_lt h₃).le⟩

end Scale

end

end CriticalNS

namespace CriticalNS.Scale

open Damped Chart Radial

/-!
## Mass Prices for the Two Physical Derivatives

The main gradient term pays 6 powers of the cutoff, 4 of the projection depth, and 4 of the long-wave count.
The main Laplacian term pays 6 powers of the cutoff and 3 of the short-wave count.
Both long-wavelength tails retain an extra inverse radius.
-/

section

open Bogovskii

variable {N n : ℕ} {D ℓ R P Q A X Y : ℝ}

private def volumeTail (X : ℝ) := 8 / 7 * (π * 4 / 3 * X)

variable [CriticalNS.Scale.Exponents]

@[expose] def massJetBase := rawJetMax Radial.cost curlMassFactor * refLayerScale ^ 3

theorem massJetBase_nonneg : 0 ≤ massJetBase :=
  mul_nonneg (rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg) (pow_nonneg refLayerScale_pos.le 3)

@[expose] def gradientMain (A Y : ℝ) := loczMassBase * A * refLayerScale ^ 3 * (Y * (2 + A))
private def gradientTail (A X : ℝ) := loczMassBase * A * refLayerScale ^ 3 * volumeTail X
@[expose] def laplaceMain (Y : ℝ) := 9 * massJetBase * (Y * (3 + γ₂ / Real.log 2))
private def laplaceTail (X : ℝ) := 9 * massJetBase * volumeTail X

variable (pace : Pace)

private theorem projected_derivatives_scale (hN : 2 ≤ N)
    (hR : 1 ≤ R) (hr : R ≤ D) (hℓ : η (pace.B N n) γ₂ ≤ ℓ) (hℓR : ℓ ≤ R)
    (ha : lerayDepth D (η (pace.B N n) γ₂) ≤ A * m N n ^ 4)
    (hA : 0 ≤ A) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : P ≤ X * m N n ^ 44) (hY : Q ≤ Y) :
    let b := pace.B N n
    rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1 ≤
      gradientMain A Y * m N n ^ 14 * √b + gradientTail A X * m N n ^ 54 * τ b / R ∧
    9 * activeJet n * clipSeries D ℓ b R P Q 2 ≤
      laplaceMain Y * m N n ^ 9 * √b + laplaceTail X * m N n ^ 50 * τ b / R ^ 2 := by
  intro b
  have hm := adv_m_ge_one hN n; have hR' := zero_lt_one.trans_le hR; have hD := hR'.trans_le hr
  have hb := pace.B_pos N n; have hmin := η_pos hb γ₂; have hmin₁ := η_le_one (pace.B_ge_one N n) γ₂_nonneg
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have h₀ := clipSeries_nonneg hD hb hR' hp hq ℓ
  have hdepth := (lerayDepth_antitone hD hmin hℓ).trans ha
  have hv : rawMassCost D ℓ * activeJet n ≤ loczMassBase * A * refLayerScale ^ 3 * m N n ^ 10 := by
    simpa only [loczMassCost, mul_zero, max_eq_left zero_le_one, mul_one, activeJet]
      using loczMassCost_scale hN (hmin.trans_le hℓ) (hℓR.trans hr) hdepth 0 zero_le_one
  have hj : activeJet n ≤ massJetBase * m N n ^ 6 := by
    have h := rawJetMax_layer n (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17)
      (by norm_num) curlMassFactor_nonneg
    have hlf := layerFactor_pos n (by norm_num : (13 : ℝ) < 17)
    have hsc := layerFactor_ref_scale hN n
    have hrm := rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg
    calc
      activeJet n = rawJetMax (layerCutCost n 13 17) curlMassFactor := rfl
      _ ≤ rawJetMax Radial.cost curlMassFactor * layerFactor n 13 17 ^ 3 := h
      _ ≤ rawJetMax Radial.cost curlMassFactor * (refLayerScale * m N n ^ 2) ^ 3 := by gcongr
      _ = massJetBase * m N n ^ 6 := by rw [massJetBase]; ring
  have htail : 8 / 7 * (π * 4 / 3 * P) * τ b ≤ volumeTail X * m N n ^ 44 * τ b := by
    have := (τ_pos hb).le
    calc
      8 / 7 * (π * 4 / 3 * P) * τ b ≤ 8 / 7 * (π * 4 / 3 * (X * m N n ^ 44)) * τ b := by gcongr
      _ = volumeTail X * m N n ^ 44 * τ b := by unfold volumeTail; ring
  have hgrad_cnt : 3 + Real.log R / Real.log 2 ≤ (2 + A) * m N n ^ 4 := by
    have h₃ : R ≤ D / η b γ₂ := (le_div_iff₀ hmin).mpr ((mul_le_of_le_one_right hR'.le hmin₁).trans hr)
    have h₄ : Real.log R / Real.log 2 ≤ Real.log (D / η b γ₂) / Real.log 2 := by
      gcongr
    rw [lerayDepth] at ha; rw [add_mul]; linarith only [ha, h₄, one_le_pow₀ hm (n := 4)]
  have hlap_cnt : 3 + Real.log (1 / η b γ₂) / Real.log 2 ≤ (3 + γ₂ / Real.log 2) * m N n ^ 3 := by
    rw [one_div, Real.log_inv, η, Real.log_rpow hb, neg_mul, neg_neg, add_mul, div_mul_eq_mul_div]
    have := pace.log_B_le N n
    have := γ₂_nonneg
    have := one_le_pow₀ hm (n := 3)
    gcongr; linarith
  have hY0 := hq.trans hY
  have h1 : clipSeries D ℓ b R P Q 1 ≤ Y * (2 + A) * m N n ^ 4 * √b + volumeTail X * m N n ^ 44 * τ b / R := by
    have hlr := Real.log_nonneg hR
    calc
      clipSeries D ℓ b R P Q 1
        ≤ Q * √b * (3 + Real.log R / Real.log 2) + 8 / 7 * (π * 4 / 3 * P) * τ b / R :=
          clipSeries_one hD (hmin.trans_le hℓ) hℓR hb hR hp hq
      _ ≤ Y * √b * ((2 + A) * m N n ^ 4) + volumeTail X * m N n ^ 44 * τ b / R := by gcongr
      _ = Y * (2 + A) * m N n ^ 4 * √b + volumeTail X * m N n ^ 44 * τ b / R := by ring
  have h2 : clipSeries D ℓ b R P Q 2 ≤
      Y * (3 + γ₂ / Real.log 2) * m N n ^ 3 * √b + volumeTail X * m N n ^ 44 * τ b / R ^ 2 := by
    have hlr := Real.log_nonneg ((one_le_div hmin).mpr hmin₁)
    calc
      clipSeries D ℓ b R P Q 2
        ≤ Q * √b * (3 + Real.log (1 / η b γ₂) / Real.log 2) + 8 / 7 * (π * 4 / 3 * P) * τ b / R ^ 2 :=
          clipSeries_two hD hℓR hb hmin hmin₁ hℓ hp hq
      _ ≤ Y * √b * ((3 + γ₂ / Real.log 2) * m N n ^ 3) + volumeTail X * m N n ^ 44 * τ b / R ^ 2 := by gcongr
      _ = Y * (3 + γ₂ / Real.log 2) * m N n ^ 3 * √b + volumeTail X * m N n ^ 44 * τ b / R ^ 2 := by ring
  have hg := loczMassBase_nonneg; have hrs := refLayerScale_pos; have hl := massJetBase_nonneg
  constructor
  · calc
      rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1
        ≤ loczMassBase * A * refLayerScale ^ 3 * m N n ^ 10 *
            (Y * (2 + A) * m N n ^ 4 * √b + volumeTail X * m N n ^ 44 * τ b / R) :=
          mul_le_mul hv h1 (h₀ 1) (by positivity)
      _ = gradientMain A Y * m N n ^ 14 * √b + gradientTail A X * m N n ^ 54 * τ b / R := by
          unfold gradientMain gradientTail; ring
  · calc
      9 * activeJet n * clipSeries D ℓ b R P Q 2
        ≤ 9 * (massJetBase * m N n ^ 6) *
            (Y * (3 + γ₂ / Real.log 2) * m N n ^ 3 * √b + volumeTail X * m N n ^ 44 * τ b / R ^ 2) :=
          mul_le_mul (by gcongr) h2 (h₀ 2) (by positivity)
      _ = laplaceMain Y * m N n ^ 9 * √b + laplaceTail X * m N n ^ 50 * τ b / R ^ 2 := by
          unfold laplaceMain laplaceTail; ring

end

/-!
## Derivative Masses on a Realized Step

Any fixed positive margin suffices to absorb the volume term. Holds uniformly for all times in each step
without incurring an extra wavelength count.
-/

section

variable {N n : ℕ} {E : ℝ → ℝ} {d g T U p c κ A C R b x ε : ℝ}

private theorem derivative_absorb {B F : ℝ} {i : ℕ} (hx : 1 ≤ x) (hR : 1 ≤ R)
    (hε : 0 ≤ ε) (hB : B ≤ ε * √b) (hF : F ≤ A * x ^ i * √b + B / R) :
    F ≤ (A + ε) * x ^ i * √b := by
  calc
    F ≤ A * x ^ i * √b + B / R := hF
    _ ≤ A * x ^ i * √b + ε * √b / 1 := by gcongr
    _ ≤ A * x ^ i * √b + ε * x ^ i * √b := by
      have := one_le_pow₀ hx (n := i); rw [div_one]; gcongr; exact le_mul_of_one_le_right hε this
    _ = (A + ε) * x ^ i * √b := by ring

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

theorem step_domain (d g : ℝ) (N n : ℕ) :
    1 / pace.L d g N n = pace.B N n / pace.δ d g N n := by
  rw [Pace.L, one_div, inv_div]

private theorem extendedRadius_box (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (N n : ℕ) (t : ℝ) :
    extendedRadius E c (pace.B N n) (pace.δ (1 + supEnergy E) γ₁ N n) (η (pace.B N n) γ₁) t ≤
      1 / pace.L (1 + supEnergy E) γ₁ N n := by
  obtain ⟨_, h₁⟩ := extendedRadius_step (pace := pace) hE hc hsmall γ₁_pos.le N n
  have hr : extendedRadius E c (pace.B N n) (pace.δ (1 + supEnergy E) γ₁ N n) (η (pace.B N n) γ₁) t ≤
      (1 / pace.L (1 + supEnergy E) γ₁ N n) / 40 :=
    ((h₁ t).2.1.trans (h₁ t).2.2.le).trans_eq (by rw [step_domain (pace := pace)])
  exact hr.trans (div_le_self (one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)).le (by norm_num))

private theorem eventual_tail_sqrt (hC : 0 ≤ C) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ j * τ (pace.B N n) ≤ ε * √(pace.B N n) := by
  filter_upwards [eventually_polynomial_decay (pace := pace) (by norm_num : (0 : ℝ) < 2) hC hε j] with N h
  intro n
  have hb := pace.B_pos N n
  have hh := h n; rw [neg_zero, Real.rpow_zero, mul_one] at hh
  have hpow : τ (pace.B N n) = pace.B N n ^ (-(2 : ℝ)) * √(pace.B N n) := by
    rw [τ_rpow hb, Real.sqrt_eq_rpow, ← Real.rpow_add hb]; norm_num
  rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hh.le (Real.sqrt_nonneg _)

theorem eventual_projected_derivatives (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1 + supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1 / pace.L d γ₁ N n
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T / spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let A := depthCost d γ₁ γ₂
      let Y₀ := oneScale (timeInputCost U 2) hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2 * η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let u := M.projected (totalVelocity D V)
        ∀ t, (∫ x, ‖spatialGradient D (u t) x‖ ∂boxVolume D⁻¹) ≤
            (gradientMain A Y₀ + ε) * m N n ^ 14 * √b ∧
          physicalL1 D (physicalLaplace D (u t)) ≤ (laplaceMain Y₀ + ε) * m N n ^ 9 * √b := by
  let d := 1 + supEnergy E
  let A := depthCost d γ₁ γ₂
  let Z := topScale T d γ₁ (timeInputCost U 2) p hκ
  have hd := start_pos hE; have hA : 0 ≤ A := (depthCost_pos d γ₁_pos.le γ₂_nonneg).le
  have hZ : 0 ≤ Z := topScale_step_nonneg T d hU p hκ
  have hg : 0 ≤ gradientTail A Z := by
    have := loczMassBase_nonneg; have := refLayerScale_pos; unfold gradientTail volumeTail; positivity
  have hl : 0 ≤ laplaceTail Z := by
    have := massJetBase_nonneg; unfold laplaceTail volumeTail; positivity
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc, eventually_ge_atTop (2 : ℕ),
    eventual_tail_sqrt (pace := pace) hg hε 54, eventual_tail_sqrt (pace := pace) hl hε 50]
    with N hpr hgeo hN hg' hl'
  intro n k α β _ b a D hD ℓ P₀ Q₀ R M _ Y₀ hℓ hℓ' hwin ρ J v F G V X Y h u t
  obtain ⟨hP, hQ, hX, hY, _⟩ := hpr n k hℓ
  have hm := adv_m_ge_one hN n; have hb := pace.B_pos N n
  obtain ⟨_, hδ, hR, hℓR, _⟩ := hgeo n
  obtain ⟨h₁, h₂⟩ := h.projected_derivatives n hE hc hsmall hb (pace.δ_pos hd γ₁ N n)
    (η_pos hb γ₁) hδ (step_domain (pace := pace) d γ₁ N n) hbound hwin hP hQ t (hℓR ℓ hℓ' t)
  obtain ⟨h₃, h₄⟩ := projected_derivatives_scale (pace := pace) hN (hR t)
    (extendedRadius_box (pace := pace) hE hc hsmall N n t) hℓ (hℓR ℓ hℓ' t)
    (lerayDepth_eta (pace := pace) hd γ₁_pos.le γ₂_nonneg hm) hA hP hQ hX hY
  exact ⟨derivative_absorb hm (hR t) hε.le (hg' n) (h₁.trans h₃),
    derivative_absorb hm (one_le_pow₀ (hR t)) hε.le (hl' n) (h₂.trans h₄)⟩

end

/-!
## Square Integrals of Realized Local Velocity and Gradient

Bandwise sums of squares are interpolated termwise and then summed over wavelengths. Velocity uses one power of the inverse final wavelength
and gradient uses three, without preserving bandwise support after localization.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

variable {N n k : ℕ} {E : ℝ → ℝ} {d T U c p κ b ℓ D R X P Q : ℝ}

@[expose] def projectedEnergyScale (T d U p : ℝ) (hκ : κ < 1 / 4) :=
  let W := timeInputCost U 2
  let A := depthCost d γ₁ γ₂
  let X := topScale T d γ₁ W p hκ
  let Y := gridPairScale T d γ₁ W p hκ
  projectedPeakScale A X * projectedMassScale A Y

theorem projectedEnergyScale_nonneg (T d : ℝ) (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1 / 4) :
    0 ≤ projectedEnergyScale T d U p hκ :=
  mul_nonneg
    (projectedPeakScale_nonneg (depthCost_pos d γ₁_pos.le γ₂_nonneg).le (topScale_step_nonneg T d hU p hκ))
    (projectedMassScale_nonneg (depthCost_pos d γ₁_pos.le γ₂_nonneg).le
      (gridPairScale_nonneg T d γ₁ (timeInputCost_nonneg hU zero_le_two) p hκ))

theorem eventual_projected_energy (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1 + supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1 / pace.L d γ₁ N n
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T / spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let A := projectedEnergyScale T d U p hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2 * η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let u := M.projected (totalVelocity D V)
        ∀ t, physicalEnergy D (u t) ≤ A * (sqrtBandFactor 0) ^ 2 * m N n ^ 108 * b ^ (-squareMassDecay) ∧
          physicalEnergy D (spatialGradient D (u t)) ≤
            A * (sqrtBandFactor 1) ^ 2 * m N n ^ 108 * b ^ (-gradEnergyDecay) := by
  have hd := start_pos hE
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc] with N hpr hgeo
  intro n k α β d b a D hD ℓ P₀ Q₀ R M A hℓ hℓ' hwin ρ J v F G V X Y h u t
  obtain ⟨hP, hQ, _, _, _, hc₀, hc₁⟩ := hpr n k hℓ
  obtain ⟨_, _, hR, hℓR, _⟩ := hgeo n
  obtain ⟨he, hW⟩ := h.projected_bands_step pace hE hc hsmall rfl hbound hwin hP hQ t (hℓR ℓ hℓ' t)
  have hb := pace.B_pos N n; have hℓpos := (η_pos hb _).trans_le hℓ
  have hK := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)
  have hP' := loczPeakCost_nonneg (wavelength_pos hD k) (wavelength_le hD.le k) hP hK
  have hQ' := loczMassCost_nonneg D ℓ P₀ hQ hK
  have hPQ : loczPeakCost D ℓ P₀ (layerCutCost n 13 17) * loczMassCost D ℓ P₀ Q₀ (layerCutCost n 13 17) ≤
      A * m N n ^ 108 := by
    calc
      _ ≤ (projectedPeakScale (depthCost d γ₁ γ₂) (topScale T d γ₁ (timeInputCost U 2) p hκ) * m N n ^ 54) *
          (projectedMassScale (depthCost d γ₁ γ₂) (gridPairScale T d γ₁ (timeInputCost U 2) p hκ) * m N n ^ 54) :=
        mul_le_mul hc₀ hc₁ hQ' (hP'.trans hc₀)
      _ = A * m N n ^ 108 := by unfold A projectedEnergyScale; dsimp only; ring
  have hinv (j : ℕ) : 1 / (b * ℓ ^ j) ≤ b ^ (-(1 : ℝ) + γ₂ * j) := by
    have hh := inv_le_of_cutoff hb hℓ
    calc
      1 / (b * ℓ ^ j) = b⁻¹ * ℓ⁻¹ ^ j := by rw [one_div, mul_inv, inv_pow]
      _ ≤ b⁻¹ * (b ^ γ₂) ^ j := by gcongr
      _ = b ^ (-(1 : ℝ) + γ₂ * j) := by
        rw [← Real.rpow_neg_one b, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_add hb]
  have h₁ : 1 / (b * ℓ) ≤ b ^ (-squareMassDecay) := by
    have := hinv 1
    rwa [pow_one, show -(1 : ℝ) + γ₂ * ↑(1 : ℕ) = -squareMassDecay by
      unfold squareMassDecay; push_cast; ring] at this
  have h₃ : 1 / (b * ℓ ^ 3) ≤ b ^ (-gradEnergyDecay) := by
    have := hinv 3; rwa [show -(1 : ℝ) + γ₂ * ↑(3 : ℕ) = -gradEnergyDecay by
      unfold gradEnergyDecay; push_cast; ring] at this
  have hA := projectedEnergyScale_nonneg T d hU p hκ
  have hm := m_nonneg N n
  obtain ⟨hf, hg⟩ := local_energy_sum hD hℓpos (pace.B_ge_one N n) (hR t) hP' hQ' hW
  rw [show u t = ∑ i, M.projected (fun s => physicalCurl D (V i s)) t from he]
  exact ⟨(hf.trans (mul_le_mul (mul_le_mul_of_nonneg_right hPQ (sq_nonneg _)) h₁
      (by positivity) (by positivity))).trans_eq (by ring),
    (hg.trans (mul_le_mul (mul_le_mul_of_nonneg_right hPQ (sq_nonneg _)) h₃
      (by positivity) (by positivity))).trans_eq (by ring)⟩

end

end CriticalNS.Scale

namespace CriticalNS

/-!
## Energy Pairing Between Prior Field and Local Correction

In the active regime, take the local mass and far-field harmonic bound of the prior field via a weighted geometric sum of the two routes;
in the quiet region, the inner product vanishes directly. Holds pointwise in time, including at endpoints of the selection interval.
-/

variable [CriticalNS.Scale.Exponents]
open Damped Chart Pulse Radial Scale

variable {n k : ℕ} {b D R ℓ c P Q C : ℝ}

namespace Fourier

private def activePairPrice (n : ℕ) (D ℓ b R C P Q : ℝ) :=
  let K := layerCutCost n 13 17
  pairPrice b R (energyShortCost n C Q (loczMassCost D ℓ P Q K))
    (energyLongCost D R P (loczPeakCost D ℓ P K))

end Fourier

namespace Scheme

variable {l a q r α β T t ρ J : ℝ} {W H : Velocity} {A F G : ℝ → Residual}
  {E : ℝ → ℝ} {V X Y : Bands (1 / l) (wavelength (1 / l) k) → Velocity}

private theorem LocatedInput.projected_pair (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hb : 0 < b) (hl : 0 < l) (heq : b * l = a) (ha : 0 < a)
    (hq : 0 < q) (h₀ : 5 * q ≤ 2) (hδ : a * q ≤ 1 + supEnergy E)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (Z : TimeCorrection (one_div_pos.mpr hl) k b ρ P Q J α β
      (rescaledVelocity b l (projectVelocity W)) F G V X Y)
    (t : ℝ) (hℓR : wavelength (1 / l) k ≤ extendedRadius E c b a q t) :
    let D := 1 / l; let ℓ := wavelength D k; let R := extendedRadius E c b a q t
    let M := moving_cut n hE hc hsmall hb ha hq hδ α β
    let v := rescaledVelocity b l (projectVelocity W) t
    let y := M.projected (totalVelocity D V) t
    energyPair l v y = 0 ∨
      (2 < energyTime E b a t ∧ R = shellRadius E c b a t ∧
        |energyPair l v y| ≤ totalPairPrice D ℓ b ρ P Q +
          activePairPrice n D ℓ b R (√(supEnergy E) / c) P Q) := by
  intro D ℓ R M v y
  rcases le_or_gt (energyTime E b a t) 2 with hq' | hact
  · exact Or.inl (by rw [show v = 0 from h.rescaled_quiet hb hl heq t hq']; simp [energyPair])
  obtain ⟨hg, hs⟩ := active_gate_radius ha hq h₀ hact.le c
  refine Or.inr ⟨hact, hs, ?_⟩
  have ht : t ∈ Icc α β := Ioo_subset_Icc_self <| by
    by_contra ht; linarith [energyTime_external hb ha hT hwin ht]
  have hD := one_div_pos.mpr hl
  have hD' : D = b / a := by rw [← heq]; unfold D; field_simp
  have hℓ := wavelength_pos hD k; have hR : 0 < R := hℓ.trans_le hℓR
  have hu := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D / 40 := (hu.1.trans hu.2.le).trans_eq (by rw [hD'])
  have hbase : AdvectionBase n D R b (√(supEnergy E) / c) v := by
    have hv := h.trace.leray.rescale hb hl; have hw := h.trace.rescale hb hl
    refine advectionBase_of_shell n hR hr hb hE hc (hv.smooth t)
      (by unfold v; rw [rescale_project h.trace.smooth]; exact integral_leray (hw.smooth t))
      (by unfold v; rw [rescale_project h.trace.smooth]; exact divergenceX_leray (hw.smooth t))
      (by unfold R; rw [hs]; exact h.rescaled_curl hb hl heq t)
      (by rw [physicalL1_laplace hD]; exact rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _))
      (g.rescaled_energy hE.nonneg hb hl heq t) hs
  have hw := moving_projected_at n hE hc hsmall hb ha hq hδ α β
    (Z := totalVelocity D V) (t := t) (Z.total t ht).smooth hR hD hD'
  dsimp only at hw; rw [hg, one_smul] at hw
  have hK := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)
  let Wi i := leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (physicalCurl D (V i t)))
  have hW (i : Bands D ℓ) := by
    simpa only [one_smul] using loczd_bands n (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17)
      (by norm_num) hR hr hℓ hℓR hb hP hQ (fun i => (Z.zall i ht).2) (by norm_num : |(1 : ℝ)| ≤ 1) i
  have htot : totalVelocity D V t = ∑ i, physicalCurl D (V i t) := rfl
  have he : y = ∑ i, Wi i := hw.trans (by
    rw [htot]; simpa only [one_smul] using projected_active_sum n hD hR hr (fun i => (Z.zall i ht).2.smooth) 1)
  have hpair := hbase.pair_sum hb hR hr hP hQ
    (loczPeakCost_nonneg hℓ (by linarith) hP hK) (loczMassCost_nonneg D ℓ P hQ hK)
    (fun i => (Z.zall i ht).2) hW (fun _ => rfl)
  rw [show l = D⁻¹ by rw [show D = 1 / l from rfl, one_div, inv_inv], he]
  exact hpair.trans (add_le_add (Z.total t ht).pair le_rfl)

end Scheme

end CriticalNS

namespace CriticalNS.Scale

/-!
## Two Distinct Margins for the Prior-Velocity Pairing

The unlocalized pairing requires only one bandwise sum. For the localized increment, balance near- and far-field costs
in a 3:1 ratio first, preserving a fractional exponent of 1/4.
-/

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open Damped Chart Pulse Radial

variable {N n : ℕ} {b D R ℓ C A P Q X Y c T d U p κ ρ₀ : ℝ} {E : ℝ → ℝ}

def pairScale (A C X Y c : ℝ) :=
  22 / 7 * (((energyShortScale A C * Y) ^ 3 * (energyLongScale A * X) / c) ^ ((1 : ℝ) / 4))

private def originalPairScale (T d U p : ℝ) (hκ : κ < 1 / 4) (ρ : ℝ) :=
  linearFactor (selectionScale T d γ₁) (timeInputCost U 2) p hκ ρ 0 0

private def localPairScale (E : ℝ → ℝ) (c T U p : ℝ) (hκ : κ < 1 / 4) :=
  let d := 1 + supEnergy E; let W := timeInputCost U 2
  pairScale (depthCost d γ₁ γ₂) (√(supEnergy E) / c)
    (topScale T d γ₁ W p hκ) (gridPairScale T d γ₁ W p hκ) (activeSlope E c)

private theorem localPairScale_nonneg (hE : LipEnergy E) (hc : 0 < c) (T : ℝ)
    (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1 / 4) : 0 ≤ localPairScale E c T U p hκ := by
  have hA := (depthCost_pos (1 + supEnergy E) γ₁_pos.le γ₂_nonneg).le
  have hX := topScale_step_nonneg T (1 + supEnergy E) hU p hκ
  have hY := gridPairScale_nonneg T (1 + supEnergy E) γ₁ (timeInputCost_nonneg hU zero_le_two) p hκ
  have hs := energyShortScale_nonneg hA (√(supEnergy E) / c)
  have hl := energyLongScale_nonneg hA; have hsc := activeSlope_pos hE hc
  unfold localPairScale pairScale; positivity

private theorem eventual_pair_margins (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let d := 1 + supEnergy E; let b := pace.B N n; let a := pace.δ d γ₁ N n
      let D := 1 / pace.L d γ₁ N n; let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k; let Q₀ := gridMassInput pace d U hκ N n
      η b γ₂ ≤ ℓ →
      2 * totalPairPrice D ℓ b ρ₀ P₀ Q₀ ≤
        originalPairScale T d U p hκ ρ₀ * m N n ^ 48 * b ^ (-stressDecay) ∧
      (ℓ ≤ 2 * η b γ₂ → ∀ t, 2 ≤ energyTime E b a t →
        activePairPrice n D ℓ b (extendedRadius E c b a (η b γ₁) t) (√(supEnergy E) / c) P₀ Q₀ ≤
          localPairScale E c T U p hκ * m N n ^ ((235 : ℝ) / 4) * b ^ (-(1 / 2 : ℝ))) := by
  let d := 1 + supEnergy E
  have hd := start_pos hE; have hA := (depthCost_pos d γ₁_pos.le γ₂_nonneg).le
  have hW := timeInputCost_nonneg hU zero_le_two
  have hX := topScale_step_nonneg T d hU p hκ; have hY := gridPairScale_nonneg T d γ₁ hW p hκ
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventually_log_selection (pace := pace) hT hd γ₁_pos.le, pace.eventually_cellPrice_small d zero_lt_one,
    eventual_remainder_geometry (pace := pace) hE hc, eventually_ge_atTop (2 : ℕ)]
    with N hpr hlog hcell hgeo hN
  intro n k _ b a D ℓ P₀ Q₀ hℓ
  obtain ⟨hP, hQ, hPX, _, hPY, _⟩ := hpr n k hℓ
  have hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n); have hb := pace.B_pos N n
  have hb1 := pace.B_ge_one N n; have hm := adv_m_ge_one hN n; have hℓ0 := wavelength_pos hD k
  constructor
  · have h₂ := selectionP_bounds hb.le hD hℓ0 (timeCells (T / spacing b a)).card
    let M := pace.ρ N n + pace.cellPrice d N n
    have hM : 0 ≤ M := add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n)
    have hM' : M ≤ 2 := by unfold M; linarith [pace.ρ_le_one N n, hcell n]
    have hB := add_nonneg hM (rawBudget_nonneg hU)
    have h₃ := timeInput_polynomial (i := 0) (j := 0) hm hU hU zero_le_two (by simp)
      (show M ≤ 2 * m N n ^ 0 by simpa only [pow_zero, mul_one] using hM')
    have h₄ := band_count_polynomial (r := 0) (M := 0) (N := 0) hℓ0 h₂.2.2 h₂.1 hm hb1 hρ.le
      (mul_nonneg zero_le_two (orbitBudget_nonneg hU)) hB hW hp hκ₀ hκ le_rfl le_rfl
      (hlog n ℓ hℓ) h₃ (by simp) (by simp) none
    let I := gridSelection pace T d γ₁ N n ℓ
    have hJ := errorConstant_nonneg hB le_rfl (longConstant_nonneg hb1
      (mul_nonneg zero_le_two (orbitBudget_nonneg hU)) hp hκ₀ hκ hρ I none) 0
    rw [totalPairPrice, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (pairPrice_public hb1 hρ.le hP hQ hJ)
      (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₄ (by positivity)
  · intro hℓ' t ht
    obtain ⟨hq, _, _, hℓR, _⟩ := hgeo n
    have hR_le_D := extendedRadius_box (pace := pace) hE hc hsmall N n t
    have hact := activeSlope_pos hE hc
    have hr := (active_radius_step (pace := pace) hE hc N n t ht).trans_eq
      (active_gate_radius (pace.δ_pos hd γ₁ N n) (η_pos hb γ₁) hq ht c).2.symm
    have hR := (mul_pos hact hb).trans_le hr
    have hdepth := lerayDepth_step (pace := pace) hd γ₁_pos.le γ₂_nonneg hm hℓ
    have hK := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)
    have hs := energyShortScale_nonneg hA (√(supEnergy E) / c); have hl := energyLongScale_nonneg hA
    have h₀ : energyShortCost n (√(supEnergy E) / c) Q₀ (loczMassCost D ℓ P₀ Q₀ (layerCutCost n 13 17)) ≤
        energyShortScale (depthCost d γ₁ γ₂) (√(supEnergy E) / c) *
          gridPairScale T d γ₁ (timeInputCost U 2) p hκ * m N n ^ 59 := by
      calc
        _ ≤ energyShortScale (depthCost d γ₁ γ₂) (√(supEnergy E) / c) * m N n ^ 15 * max Q₀ (π * 4 / 3 * P₀) :=
          energyShortCost_scale hN hℓ0 ((hℓR _ hℓ' t).trans hR_le_D) hdepth _ P₀ hQ
        _ ≤ energyShortScale (depthCost d γ₁ γ₂) (√(supEnergy E) / c) * m N n ^ 15 *
            (gridPairScale T d γ₁ (timeInputCost U 2) p hκ * m N n ^ 44) := by gcongr
        _ = _ := by ring
    have h₁ : energyLongCost D (extendedRadius E c b a (η b γ₁) t) P₀
          (loczPeakCost D ℓ P₀ (layerCutCost n 13 17)) ≤
        energyLongScale (depthCost d γ₁ γ₂) * topScale T d γ₁ (timeInputCost U 2) p hκ * m N n ^ 58 := by
      calc
        _ ≤ energyLongScale (depthCost d γ₁ γ₂) * m N n ^ 14 * P₀ :=
          energyLongCost_scale hN hR hR_le_D hℓ0 (hℓR _ hℓ' t) hdepth hP
        _ ≤ energyLongScale (depthCost d γ₁ γ₂) * m N n ^ 14 *
            (topScale T d γ₁ (timeInputCost U 2) p hκ * m N n ^ 44) := by gcongr
        _ = _ := by ring
    have h₂ := energy_cost_scaled (p := 59) (q := 58) hb hact hr (zero_lt_one.trans_le hm)
      (energyShortCost_nonneg n _ hQ (loczMassCost_nonneg D ℓ P₀ hQ hK))
      (energyLongCost_nonneg hR hR_le_D hP (loczPeakCost_nonneg hℓ0 ((hℓR _ hℓ' t).trans hR_le_D) hP hK))
      (mul_nonneg hs hY) (mul_nonneg hl hX) h₀ h₁
    rw [show ((3 : ℝ) * ↑(59 : ℕ) + ↑(58 : ℕ)) / 4 = 235 / 4 by norm_num] at h₂
    refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 22 / 7)).trans_eq ?_
    rw [localPairScale, pairScale, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]; ring

end CriticalNS.Scale

namespace CriticalNS

/-!
## Total Energy Contribution of the Local Correction

Provides uniform pointwise-in-time control of both the prior-velocity pairing and the correction self-energy. Margins may be any positive number,
and exponents may be any real number strictly less than 9/100.
-/

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open Damped Chart Pulse Radial Scale

variable {E : ℝ → ℝ} {T U c p κ ρ₀ θ ε : ℝ}

namespace Scheme

theorem eventual_correction_energy (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (hρ : 0 < ρ₀)
    (hθ : θ < stressDecay) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1 + supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let l := pace.L d γ₁ N n
      let D := 1 / l
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T / spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      η b γ₂ ≤ ℓ → ℓ ≤ 2 * η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {r J : ℝ} {W H : Velocity} {A F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        let v := rescaledVelocity b l (projectVelocity W)
        let u := M.projected (totalVelocity D V)
        LocatedInput n E c a W H →
        PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A →
        TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F G V X Y →
        ∀ t, 2 * |energyPair l (v t) (u t)| + physicalEnergy l⁻¹ (u t) ≤ ε * b ^ (-θ) := by
  let d := 1 + supEnergy E
  have hd := start_pos hE
  have hC : 0 ≤ originalPairScale T d U p hκ ρ₀ :=
    linearFactor_nonneg _ (timeInputCost_nonneg hU zero_le_two) hp hκ₀ hκ hρ.le le_rfl 0
  have hS := mul_nonneg zero_le_two (localPairScale_nonneg hE hc T hU p hκ)
  have hA := mul_nonneg (projectedEnergyScale_nonneg T d hU p hκ) (sq_nonneg (sqrtBandFactor 0))
  have hε' := half_pos hε
  have hθ' : θ < 1 / 2 := hθ.trans stressDecay_lt_half
  have hθ'' : θ < squareMassDecay := hθ.trans stressDecay_lt_squareMassDecay
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc,
    eventual_pair_margins (pace := pace) hE hc hsmall hT hU hp hκ₀ hκ hρ,
    eventual_projected_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventually_polynomial_decay (pace := pace) hθ hC (half_pos hε') 48,
    pace.polynomial_rpow_lt (sub_pos.mpr hθ') hS (235 / 4) (half_pos hε'),
    eventually_polynomial_decay (pace := pace) hθ'' hA hε' 108]
    with N hpr hgeo hpm hnorm h₀ h₁ h₂
  intro n k α β _ b a l D hD ℓ P₀ Q₀ R M hℓ hℓ' hwin r J W H A F G V X Y v u h g Z t
  obtain ⟨hP, hQ, _⟩ := hpr n k hℓ
  obtain ⟨hq, hδ, _, hℓR, _⟩ := hgeo n
  have hb := pace.B_pos N n
  have hpair : 2 * |energyPair l (v t) (u t)| ≤
      originalPairScale T d U p hκ ρ₀ * m N n ^ 48 * b ^ (-stressDecay) +
        2 * localPairScale E c T U p hκ * m N n ^ ((235 : ℝ) / 4) * b ^ (-(1 / 2 : ℝ)) := by
    rcases h.projected_pair g hE hc hsmall hb (pace.L_pos hd γ₁ N n) (pace.B_mul_L d γ₁ N n)
        (pace.δ_pos hd γ₁ N n) (η_pos hb γ₁) hq hδ hbound hwin hP hQ Z t (hℓR ℓ hℓ' t) with
        hzero | ⟨ht, _, hi⟩
    · have := m_nonneg N n; rw [show energyPair l (v t) (u t) = 0 from hzero, abs_zero, mul_zero]
      positivity
    · obtain ⟨ho, ha'⟩ := hpm n k hℓ
      have hact := ha' hℓ' t ht.le
      calc
        2 * |energyPair l (v t) (u t)| ≤ 2 * totalPairPrice D ℓ b ρ₀ P₀ Q₀ +
            2 * activePairPrice n D ℓ b (extendedRadius E c b a (η b γ₁) t) (√(supEnergy E) / c) P₀ Q₀ := by
          linarith
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hact zero_le_two
          linarith
  have h₁' : 2 * localPairScale E c T U p hκ * m N n ^ ((235 : ℝ) / 4) * b ^ (-(1 / 2 : ℝ)) <
      (ε / 2 / 2) * b ^ (-θ) := by
    have hlt := mul_lt_mul_of_pos_right (h₁ n) (Real.rpow_pos_of_pos hb (-θ))
    rwa [mul_assoc _ (b ^ (-(1 / 2 - θ))), ← Real.rpow_add hb,
      show -(1 / 2 - θ) + -θ = -(1 / 2 : ℝ) by ring] at hlt
  have hn := (hnorm n k α β hℓ hℓ' hwin Z t).1
  rw [← one_div l]
  linarith [h₀ n, h₁', h₂ n]

end Scheme

end CriticalNS
