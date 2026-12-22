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

section Shard_DampedIncrementScale

/-!
# Physical Unit Conversion of Increments

The box measure is l⁻³ dx. Scaling factors for amplitude, measure, and spatial derivatives are tracked separately,
so any power margin of the normalized gradient passes unchanged in front of the length factor.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open CriticalNS.Fourier Damped Chart Pulse Scale MeasureTheory
open scoped Real ENNReal

variable {b l p A H a h : ℝ} {u v : Slice}

private theorem box_lp_scale {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) (hp : 0 ≤ p)
    (f : Torus → E) : (eLpNorm f (ENNReal.ofReal p) dx).toReal =
      l^(3/p) * (eLpNorm f (ENNReal.ofReal p) (boxVolume l)).toReal := by
  have h₀ := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (l^3)⁻¹)).ne'
  rw [boxVolume,eLpNorm_smul_measure_of_ne_zero h₀,smul_eq_mul,ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul hl.le]
  push_cast
  rw [show (3:ℝ)*(1/p) = 3/p by ring,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hl _).ne']

private theorem restored_velocity_lp (hb : 0 < b) (hl : 0 < l) (hp : 0 ≤ p) (u : Slice) :
    (eLpNorm (U b l • u) (ENNReal.ofReal p) dx).toReal =
      √b * l^(3/p-1) * (eLpNorm u (ENNReal.ofReal p) (boxVolume l)).toReal := by
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,Real.norm_of_nonneg (U_pos hb hl).le,
    box_lp_scale hl hp,Real.rpow_sub hl,Real.rpow_one,U]
  ring

theorem restored_two (hb : 0 < b) (hl : 0 < l) (hu : SmoothSlice u) :
    (eLpNorm (U b l • u) 2 dx).toReal = √(physicalEnergy l⁻¹ u) * √(b*l) := by
  have hm : MemLp (U b l • u) 2 dx :=
    (hu.smul _).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [← Real.sqrt_mul (physicalEnergy_nonneg _ _),
    ← (div_eq_iff (mul_pos hb hl).ne').mp (restored_energy_slice hb hl u),
    integral_sq_eq_norm_sq hm,Real.sqrt_sq (norm_nonneg _),Lp.norm_toLp]

private theorem restored_gradient (hl : 0 < l) (hu : SmoothSlice u) (c : ℝ) :
    spatialGradient 1 (c • u) = (c/l) • spatialGradient l⁻¹ u := by
  funext x
  rw [spatialGradient_smul hu,Pi.smul_apply,spatialGradient,spatialGradient,
    inv_one,one_smul,inv_inv,smul_smul,div_mul_cancel₀ _ hl.ne']

private theorem restored_gradient_lp (hb : 0 < b) (hl : 0 < l) (hp : 0 ≤ p) (hu : SmoothSlice u) :
    (eLpNorm (spatialGradient 1 (U b l • u)) (ENNReal.ofReal p) dx).toReal =
      √b * l^(3/p-2) * (eLpNorm (spatialGradient l⁻¹ u) (ENNReal.ofReal p) (boxVolume l)).toReal := by
  rw [restored_gradient hl hu,eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,
    Real.norm_of_nonneg (div_pos (U_pos hb hl) hl).le,box_lp_scale hl hp,
    Real.rpow_sub hl,Real.rpow_two,U]
  ring

private theorem gradient_add (hu : SmoothSlice u) (hv : SmoothSlice v) (D : ℝ) :
    spatialGradient D (u+v) = spatialGradient D u + spatialGradient D v := by
  funext x
  apply PiLp.ext
  intro i
  simp only [spatialGradient_apply,partialSlice_add hu hv,PiLp.add_apply,Pi.add_apply,smul_add]

theorem lp_add_real {E : Type*} [NormedAddCommGroup E] {f g : Torus → E}
    (hf : Continuous f) (hg : Continuous g) (hp : 1 ≤ p) (μ : Measure Torus)
    [IsFiniteMeasure μ] :
    (eLpNorm (f + g) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal + (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  have h₁ : MemLp f (ENNReal.ofReal p) μ := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : MemLp g (ENNReal.ofReal p) μ := hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [← ENNReal.toReal_add h₁.eLpNorm_ne_top h₂.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁.eLpNorm_ne_top,h₂.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp))

theorem normalized_interpolation {E : Type*} [NormedAddCommGroup E] {f : Torus → E}
    (hf : Continuous f) (hb : 0 < b) (hp : 1 ≤ p) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (h₁ : (∫ x, ‖f x‖ ∂boxVolume l) ≤ A * b^a) (h₂ : ∀ x, ‖f x‖ ≤ H * b^h) :
    (eLpNorm f (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      A^(1/p) * H^(1-1/p) * b^(a*(1/p)+h*(1-1/p)) := by
  have hm (q) : MemLp f q (boxVolume l) := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have ha : (eLpNorm f (ENNReal.ofReal 1) (boxVolume l)).toReal ≤ A*b^a := by
    rw [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact h₁
  refine (lp_interpolate zero_lt_one hp (hm _) (by positivity) (by positivity) ha
    (ae_of_all _ h₂) (hm _)).trans_eq ?_
  rw [Real.mul_rpow hA (by positivity),Real.mul_rpow hH (by positivity),
    ← Real.rpow_mul hb.le,← Real.rpow_mul hb.le,Real.rpow_add hb]
  ring

theorem restored_velocity_top (hb : 0 < b) (hl : 0 < l) {x : Torus}
    (htop : ‖u x‖ ≤ H * b^(3/2:ℝ)) : ‖(U b l • u) x‖ ≤ H * (b^2/l) := by
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (U_pos hb hl).le]
  refine (mul_le_mul_of_nonneg_left htop (U_pos hb hl).le).trans_eq ?_
  rw [mul_left_comm,← U_peak hb,τ_rpow hb,Real.rpow_neg hb.le,inv_inv]

theorem restored_gradient_split (hb : 0 < b) (hl : 0 < l) (hp : 1 ≤ p)
    (hu : SmoothSlice u) (hv : SmoothSlice v)
    (h₁ : (eLpNorm (spatialGradient l⁻¹ u) (ENNReal.ofReal p) (boxVolume l)).toReal ≤ A * b^a)
    (h₂ : (eLpNorm (spatialGradient l⁻¹ v) (ENNReal.ofReal p) (boxVolume l)).toReal ≤ H * b^h) :
    (eLpNorm (spatialGradient 1 (U b l • (u+v))) (ENNReal.ofReal p) dx).toReal ≤
      (A*b^(1/2+a) + H*b^(1/2+h)) * l^(3/p-2) := by
  rw [restored_gradient_lp hb hl (zero_le_one.trans hp) (hu.add hv),gradient_add hu hv]
  have hs := lp_add_real (continuous_spatialGradient l⁻¹ hu)
    (continuous_spatialGradient l⁻¹ hv) hp (boxVolume l)
  refine (mul_le_mul_of_nonneg_left (hs.trans (add_le_add h₁ h₂)) (by positivity :
    0 ≤ √b*l^(3/p-2))).trans_eq ?_
  rw [Real.rpow_add hb,Real.rpow_add hb,Real.sqrt_eq_rpow]
  ring

end CriticalNS.Scheme

end Shard_DampedIncrementScale

section Shard_FilteredPrice

/-! Moving localization and the two source classes. Decompose the first via high frequencies of the prior residual and low frequencies of cell errors; apply the cutoff to the second only for full equivariant point sources. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open Damped CriticalNS.Scheme
open scoped ENNReal
variable {D r R g P S A : ℝ} {F F₀ G : Residual}

theorem DualPrice.low (h : DualPrice D F P S) (hr : 0 < r) :
    DualPrice D (lowResidual hr F) (lowMass * P) (lowMass * S) := by
  refine ⟨?_,?_,mul_nonneg lowMass_pos.le h.force_nonneg,mul_nonneg lowMass_pos.le h.stress_nonneg⟩
  · rw [ENNReal.ofReal_mul lowMass_pos.le]
    exact (lowResidual_force hr F).trans (mul_le_mul_of_nonneg_left h.force (by positivity))
  rw [ENNReal.ofReal_mul lowMass_pos.le]
  exact (lowResidual_stress hr D F).trans (mul_le_mul_of_nonneg_left h.stress (by positivity))

private theorem DualPrice.high_of_force (hD : 0 < D) (hr : 0 < r) (hA : 0 ≤ A)
    (h : forceNorm F ≤ ENNReal.ofReal A) :
    DualPrice D (highResidual hr F) ((1+lowMass)*A) (lowMoment*r*D*A) := by
  have h₁ := add_pos zero_lt_one lowMass_pos
  have h₂ := mul_pos (mul_pos lowMoment_pos hr) hD
  refine ⟨?_,?_,mul_nonneg h₁.le hA,mul_nonneg h₂.le hA⟩
  · rw [ENNReal.ofReal_mul h₁.le]
    exact (highResidual_force hr F).trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [ENNReal.ofReal_mul h₂.le]
  exact (highResidual_stress hr hD F).trans (mul_le_mul_of_nonneg_left h (by positivity))

private theorem prior_filter_split (hr : 0 < r) (F F₀ : Residual) :
    F - lowResidual hr F₀ = highResidual hr F + lowResidual hr (F - F₀) := by
  rw [highResidual_eq]
  have he : lowResidual hr (F - F₀) = lowResidual hr F - lowResidual hr F₀ := rfl
  rw [he]
  abel

private theorem DualPrice.prior_filtered (hD : 0 < D) (hr : 0 < r) (hA : 0 ≤ A)
    (hf : forceNorm F ≤ ENNReal.ofReal A) (hd : DualPrice D (F-F₀) P S) :
    DualPrice D (F - lowResidual hr F₀)
      ((1+lowMass)*A + lowMass*P) (lowMoment*r*D*A + lowMass*S) := by
  rw [prior_filter_split]
  exact (high_of_force hD hr hA hf).add (hd.low hr)

theorem DualPrice.prior_gated (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hr : 0 < r) (hA : 0 ≤ A) (hg : |g| ≤ 1) (he : EquivariantResidual F)
    (he₀ : EquivariantResidual F₀) (hfix : gatedLayer n hR hD g F = F)
    (hf : forceNorm F ≤ ENNReal.ofReal A) (hd : DualPrice D (F-F₀) P S) :
    DualPrice D (F - gatedLayer n hR hD g (lowResidual hr F₀))
      (layerForceCost n 13 17 * ((1+lowMass)*A + lowMass*P))
      (layerStressCost n 13 17 * (lowMoment*r*D*A + lowMass*S)) := by
  have h := prior_filtered (by linarith : 0 < D) hr hA hf hd
  have k := h.gated_le n hR hD (he.sub (he₀.low hr)) hg
  rwa [map_sub,hfix] at k

theorem DualPrice.impulse_gated (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hr : 0 < r) (hA : 0 ≤ A) (hg : |g| ≤ 1) (he : EquivariantResidual G)
    (hfix : gatedLayer n hR hD g G = G) (hf : forceNorm G ≤ ENNReal.ofReal A) :
    DualPrice D (lowResidual hr G - gatedLayer n hR hD g (lowResidual hr G))
      ((1+layerForceCost n 13 17) * ((1+lowMass)*A))
      ((1+layerStressCost n 13 17) * (lowMoment*r*D*A)) := by
  have h := high_of_force (by linarith : 0 < D) hr hA hf
  have k := h.gated_le n hR hD (he.high hr) hg
  rw [(filtered_sources (F₀ := G) hr _ hfix hfix).2]
  exact (k.sub h).mono (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)


end CriticalNS.Fourier

end Shard_FilteredPrice

section Shard_DampedProjectedBands

/-!
# Full-Time Decomposition of the Local Correction

Even without regularity of the potential outside the selection interval, the switch forces every band projection to vanish identically.
Decomposing bandwise via the realized moving operator allows spatial estimates to be applied directly at every instant.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale CriticalNS.Scheme MeasureTheory Set
open scoped Real

variable {D R d b ℓ P Q c a q α β T t : ℝ} {n k : ℕ} {E : ℝ → ℝ}

namespace Fourier

private theorem spatialGradient_null (D : ℝ) : spatialGradient D 0 = 0 := by
  have hs : SmoothSlice 0 := fun _ => contDiff_const
  funext x
  simpa only [zero_smul,Pi.zero_apply] using spatialGradient_smul hs D 0 x

theorem LocalizedBounds.zero (hd : 0 < d) (hp : 0 ≤ P) (hq : 0 ≤ Q) (D : ℝ) :
    LocalizedBounds D d P Q 0 := by
  have hs : SmoothSlice 0 := fun _ => contDiff_const
  have hz : divergenceX 0 = 0 := by simpa only [leray_null] using divergenceX_leray hs
  refine ⟨hs,by simp,hz,fun _ => by simpa using hp,fun _ => ?_,?_,?_,?_⟩
  · simpa [spatialGradient_null] using div_nonneg hp hd.le
  · simpa [physicalL1] using hq
  · simpa [spatialGradient_null] using div_nonneg hq hd.le
  simpa [physicalLaplace_zero,physicalL1] using div_nonneg hq (sq_nonneg d)

private theorem projected_top {W : Bands D ℓ → Slice} {u : Slice}
    (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 0 < b) (hr : ℓ ≤ R) (hp : 0 ≤ P)
    (he : u = ∑ i, W i)
    (h : ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) P Q (W i)) (x y : Torus) :
    ‖u x‖ ≤ P * τ b * (inverseBandFactor 3 * (ℓ^3)⁻¹) ∧
    ‖spatialGradient D u y‖ ≤ P * τ b * (inverseBandFactor 3 * (ℓ^4)⁻¹) := by
  subst u
  refine ⟨(local_top_sum hD hℓ hb hr hp h x).1,?_⟩
  apply (mul_le_mul_iff_right₀ hℓ).mp
  exact (local_top_sum hD hℓ hb hr hp h y).2.trans_eq (by field_simp)

end Fourier

namespace Scale

private theorem projected_off (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (ht : t ∉ Ioo α β) (Z : Velocity) :
    (moving_cut n hE hc hsmall hb ha hq hδ α β).projected Z t = 0 := by
  have hp := extendedRadius_floor hc hb ha hq E t
  have hr := extendedRadius_upper hE hc hsmall hb ha hδ t
  let M := moving_cut n hE hc hsmall hb ha hq hδ α β
  have hzero := localInput_quiet M hq (hp.1.trans_le hp.2) (hr.1.trans hr.2.le) Z
    ((energyTime_external hb ha hT hwin ht).trans_le (by positivity))
  exact (congrArg leray hzero).trans leray_null

end Scale

namespace Damped.TimeCorrection

variable {ρ J : ℝ} {v : Velocity} {hD : 0 < D} {F G : ℝ → Residual}
  {V X Y : Bands D (wavelength D k) → Velocity}

private theorem projected_bands (h : TimeCorrection hD k b ρ P Q J α β v F G V X Y)
    (n : ℕ) (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E)
    (heq : D = b/a) (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hp : 0 ≤ P) (hh : 0 ≤ Q) (t : ℝ) (hℓR : wavelength D k ≤ extendedRadius E c b a q t) :
    let ℓ := wavelength D k
    let R := extendedRadius E c b a q t
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q' := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let M := moving_cut n hE hc hsmall hb ha hq hδ α β
    let Z := totalVelocity D V
    let W := fun i => M.projected (fun s => physicalCurl D (V i s)) t
    M.projected Z t = ∑ i, W i ∧
      ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) p q' (W i) := by
  intro ℓ R p q' M Z W
  have hℓ := wavelength_pos hD k
  have hR : 0 < R := hℓ.trans_le hℓR
  have hD' := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D/40 := (hD'.1.trans hD'.2.le).trans_eq (by rw [heq])
  by_cases ht : t ∈ Icc α β
  · let U := fun i s => physicalCurl D (V i s)
    have hu (i) := (h.zall i ht).2
    refine ⟨M.projected_sum (Z := U) ht (fun i => (hu i).smooth),?_⟩
    intro i
    have he := moving_projected_at n hE hc hsmall hb ha hq hδ α β
      (Z := U i) (t := t) (hu i).smooth hR hD heq
    change LocalizedBand _ _ _ _ _ _ (M.projected (U i) t)
    rw [he]
    exact loczd_bands n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
      (by norm_num) hR hr hℓ hℓR hb hp hh hu (gateTime_abs E b a q t) i
  have hz := projected_off n hE hc hsmall hb ha hq hδ hT hwin (fun h' => ht (Ioo_subset_Icc_self h'))
  have h₀ (i) : W i = 0 := hz _
  constructor
  · rw [show M.projected Z t = 0 from hz Z,Finset.sum_eq_zero (fun i _ => h₀ i)]
  intro i
  rw [h₀ i]
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hd := wavelength_pos hD i
  exact LocalizedBounds.zero (lt_min hd hR) (mul_nonneg
    (loczPeakCost_nonneg hℓ (wavelength_le hD.le k) hp hK) (bandPeak_pos hb hd).le)
    (mul_nonneg (loczMassCost_nonneg D ℓ P hh hK) (localMass_pos hb hR hd).le) D
private theorem projected_bands_step {N : ℕ} (h : TimeCorrection hD k (pace.B N n) ρ P Q J α β v F G V X Y)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (heq : D = 1/pace.L (1+supEnergy E) γ₁ N n)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : let b := pace.B N n
      let a := pace.δ (1+supEnergy E) γ₁ N n
      let u := gridEnd b (T/spacing b a)
      Icc (-u) u ⊆ Icc α β) (hp : 0 ≤ P) (hh : 0 ≤ Q) (t : ℝ)
    (hℓR : wavelength D k ≤ extendedRadius E c (pace.B N n) (pace.δ (1+supEnergy E) γ₁ N n)
      (η (pace.B N n) γ₁) t) :
    let b := pace.B N n
    let ℓ := wavelength D k
    let R := extendedRadius E c b (pace.δ (1+supEnergy E) γ₁ N n) (η b γ₁) t
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q' := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
    let W := fun i => M.projected (fun s => physicalCurl D (V i s)) t
    M.projected (totalVelocity D V) t = ∑ i, W i ∧
      ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) p q' (W i) := by
  have hd := start_pos hE
  have hb := pace.B_pos N n
  have hl := pace.L_pos hd γ₁ N n
  have ha := pace.δ_pos hd γ₁ N n
  have hδ := (pace.δ_succ _ γ₁ N n).symm.trans_le (pace.δ_le_start hd γ₁_pos.le N (n+1))
  have hD' : D = pace.B N n / pace.δ (1+supEnergy E) γ₁ N n := by
    rw [heq,← pace.B_mul_L]
    field_simp
  exact h.projected_bands n hE hc hsmall hb ha (η_pos hb γ₁) hδ hD' hT hwin hp hh t hℓR

end Damped.TimeCorrection
end CriticalNS

end Shard_DampedProjectedBands

section Shard_DampedLocalSeries

/-!
# Piecewise Geometric Sums for Local Masses

The gradient uses wavelength times σ, whereas the Laplacian uses only σ. Restrict counting intervals to
1 through R and shortest wavelength through 1, respectively; wavelengths ≥ R yield a geometric tail of volume times peak.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Scale Set
open scoped Real

variable {D ℓ R d b P Q r : ℝ} {J : Finset ℕ}

private theorem wavelength_offset {i j : ℕ} (hij : i ≤ j) (D : ℝ) :
    wavelength (wavelength D i) (j-i) = wavelength D j := by
  rw [wavelength,wavelength,wavelength,div_div,← pow_add,Nat.add_sub_of_le hij]

private theorem subbands_log (hr : 0 < r) (hR : r ≤ R)
    (h : ∀ i ∈ J, r ≤ wavelength D i ∧ wavelength D i ≤ R) :
    (J.card : ℝ) ≤ 1 + Real.log (R/r) / Real.log 2 := by
  refine le_trans ?_ (retained_card_log hr hR)
  norm_cast
  rcases J.eq_empty_or_nonempty with he | hj
  · simp [he]
  let a := J.min' hj
  have ha (i) (hi : i ∈ J) : a ≤ i := J.min'_le i hi
  have hb := (h a (J.min'_mem hj)).2
  refine Finset.card_le_card_of_injOn (fun i => i-a) ?_ ?_
  · intro i hi
    apply (mem_retained hr).mpr
    refine (h i hi).1.trans ?_
    rw [← wavelength_offset (ha i hi) D]
    exact div_le_div_of_nonneg_right hb (by positivity)
  intro i hi j hj heq
  have h₁ := ha i hi
  have h₂ := ha j hj
  dsimp only at heq
  omega

private theorem sum_sigma_le (hD : 0 < D) (hr : 0 < r) (hr₁ : r ≤ 1)
    (h : ∀ i ∈ J, r ≤ wavelength D i) :
    ∑ i ∈ J, sigma (wavelength D i) ≤ 3 + Real.log (1/r) / Real.log 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not J (fun i => wavelength D i < 1)]
  let S := J.filter fun i => wavelength D i < 1
  have hc : (S.card : ℝ) ≤ 1 + Real.log (1/r) / Real.log 2 :=
    subbands_log hr hr₁ fun i hi => ⟨h i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.le⟩
  have hs : (∑ i ∈ S, sigma (wavelength D i)) ≤ S.card :=
    (Finset.sum_le_sum (fun i _ => sigma_le_one (wavelength D i))).trans_eq (by simp)
  have ht : (∑ i ∈ J.filter (fun i => ¬wavelength D i < 1), sigma (wavelength D i)) ≤ 2 := by
    have hsub : J.filter (fun i => ¬wavelength D i < 1) ⊆ retained D 1 :=
      fun _ hi => (mem_retained zero_lt_one).mpr (le_of_not_gt (Finset.mem_filter.mp hi).2)
    refine (Finset.sum_le_sum (fun i _ => (min_le_right (1:ℝ) (wavelength D i)⁻¹))).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      (inv_pos.mpr (wavelength_pos hD i)).le)).trans
      ((sum_retained_inv hD zero_lt_one).trans_eq (by norm_num))
  exact (add_le_add (hs.trans hc) ht).trans_eq (by ring)

private theorem sum_mul_sigma_le (hD : 0 < D) (hR : 1 ≤ R) (hr : 0 < r)
    (h : ∀ i ∈ J, r ≤ wavelength D i ∧ wavelength D i ≤ R) :
    ∑ i ∈ J, wavelength D i * sigma (wavelength D i) ≤ 3 + Real.log R / Real.log 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not J (fun i => wavelength D i < 1)]
  let S := J.filter fun i => ¬wavelength D i < 1
  have hc : (S.card : ℝ) ≤ 1 + Real.log R / Real.log 2 := by
    rw [← div_one R]
    exact subbands_log zero_lt_one hR (D := D) fun i hi =>
      ⟨le_of_not_gt (Finset.mem_filter.mp hi).2,(h i (Finset.mem_filter.mp hi).1).2⟩
  have hs : (∑ i ∈ S, wavelength D i * sigma (wavelength D i)) ≤ S.card :=
    (Finset.sum_le_sum (fun i _ => mul_sigma_le_one (wavelength_pos hD i))).trans_eq (by simp)
  have ht : (∑ i ∈ J.filter (fun i => wavelength D i < 1),
      wavelength D i * sigma (wavelength D i)) ≤ 2 := by
    have hsub : J.filter (fun i => wavelength D i < 1) ⊆ middle D r 1 := by
      intro i hi
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      exact (mem_middle hr).mpr ⟨(h i hi).1,hi'⟩
    refine (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (wavelength_pos hD i).le (sigma_le_one _)).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (wavelength_pos hD i).le)).trans
      ((sum_middle hD hr zero_le_one).trans_eq (by norm_num))
  exact (add_le_add ht (hs.trans hc)).trans_eq (by ring)
@[expose] def clipMass (b R d P Q : ℝ) :=
  min (Q * bandMass b d) (π*4/3*P * (R^3 * bandPeak b d))

@[expose] def clipSeries (D ℓ b R P Q : ℝ) (j : ℕ) :=
  ∑ i : Bands D ℓ, clipMass b R (wavelength D i) P Q / (min (wavelength D i) R)^j

private theorem clipMass_nonneg (hb : 0 < b) (hR : 0 < R) (hd : 0 < d) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ clipMass b R d P Q :=
  le_min (mul_nonneg hq (bandMass_pos hb hd).le)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (bandPeak_pos hb hd).le))

private theorem clipSeries_nonneg (hD : 0 < D) (hb : 0 < b) (hR : 0 < R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (ℓ : ℝ) (j : ℕ) :
    0 ≤ clipSeries D ℓ b R P Q j :=
  Finset.sum_nonneg fun i _ => div_nonneg (clipMass_nonneg hb hR (wavelength_pos hD i) hp hq)
    (pow_nonneg (lt_min (wavelength_pos hD _) hR).le _)

private theorem clipSeries_bound (hD : 0 < D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hp : 0 ≤ P) (Q : ℝ) (j : ℕ) :
    clipSeries D ℓ b R P Q j ≤
      Q * √b * ∑ i ∈ middle D ℓ R, ((wavelength D i)^2 * sigma (wavelength D i) / (wavelength D i)^j) +
        (8/7 * (π*4/3*P)) * τ b / R^j := by
  have hR := hℓ.trans_le hℓR
  have ht := τ_pos hb
  rw [clipSeries,Finset.sum_coe_sort (retained D ℓ)
      (fun i => clipMass b R (wavelength D i) P Q / (min (wavelength D i) R)^j),
    split_retained D hℓ hℓR]
  apply add_le_add
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [min_eq_left ((mem_middle hℓ).mp hi).2.le]
    exact (div_le_div_of_nonneg_right (min_le_left _ _)
      (pow_nonneg (wavelength_pos hD i).le j)).trans_eq (by unfold bandMass; ring)
  let C := π*4/3*P * (R^3 * τ b) / R^j
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sum_retained_inv_pow hD hR 2) hC).trans_eq ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [min_eq_right ((mem_retained hR).mp hi)]
    refine (div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg hR.le j)).trans_eq ?_
    unfold C bandPeak
    ring
  unfold C
  norm_num
  field_simp

private theorem clipSeries_one (hD : 0 < D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hR : 1 ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    clipSeries D ℓ b R P Q 1 ≤
      Q * √b * (3 + Real.log R / Real.log 2) + (8/7 * (π*4/3*P)) * τ b / R := by
  have h := sum_mul_sigma_le (J := middle D ℓ R) hD hR hℓ fun i hi =>
    ⟨((mem_middle hℓ).mp hi).1,((mem_middle hℓ).mp hi).2.le⟩
  refine (clipSeries_bound hD hℓ hℓR hb hp Q 1).trans ?_
  simp only [pow_one]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (by positivity)) le_rfl
  exact Finset.sum_congr rfl fun i _ => by have := wavelength_pos hD i; field_simp

private theorem clipSeries_two (hD : 0 < D) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrℓ : r ≤ ℓ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    clipSeries D ℓ b R P Q 2 ≤
      Q * √b * (3 + Real.log (1/r) / Real.log 2) + (8/7 * (π*4/3*P)) * τ b / R^2 := by
  have hℓ := hr.trans_le hrℓ
  have h := sum_sigma_le (J := middle D ℓ R) hD hr hr₁ fun i hi =>
    hrℓ.trans ((mem_middle hℓ).mp hi).1
  refine (clipSeries_bound hD hℓ hℓR hb hp Q 2).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (by positivity)) le_rfl
  exact Finset.sum_congr rfl fun i _ => by have := wavelength_pos hD i; field_simp

end CriticalNS.Damped

end Shard_DampedLocalSeries

section Shard_DampedProjectedScale

/-!
# Two Endpoints of the Correction Velocity and Post-Projection Peaks

The two input coefficients of the realized grid pay degrees 44 and 0, respectively.
Bandwise projection incurs degree 10, while velocity and physical gradient retain their respective final-wavelength powers.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Radial Filter
open scoped Real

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

private theorem projectedPeakScale_nonneg (ha : 0 ≤ A) (hx : 0 ≤ X) : 0 ≤ projectedPeakScale A X := by
  have h := loczPeakBase_nonneg
  have hrs := refLayerScale_pos
  unfold projectedPeakScale
  positivity

private theorem projectedMassScale_nonneg (ha : 0 ≤ A) (hy : 0 ≤ Y) : 0 ≤ projectedMassScale A Y := by
  have h := loczMassBase_nonneg
  have hrs := refLayerScale_pos
  unfold projectedMassScale
  positivity

private theorem eventual_projected_prices (hT : 0 ≤ T) (hd : 0 < d) (hU : 0 ≤ U)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let b := pace.B N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let W := timeInputCost U 2
      let A := depthCost d γ₁ γ₂
      let X := topScale T d γ₁ W p hκ
      let Y := gridPairScale T d γ₁ W p hκ
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let K := layerCutCost n 13 17
      η b γ₂ ≤ ℓ →
      0 ≤ P₀ ∧ 0 ≤ Q₀ ∧ P₀ ≤ X * m N n^44 ∧ Q₀ ≤ oneScale W hκ ∧
      max Q₀ (π*4/3*P₀) ≤ Y * m N n^44 ∧
      loczPeakCost D ℓ P₀ K ≤ projectedPeakScale A X * m N n^54 ∧
      loczMassCost D ℓ P₀ Q₀ K ≤ projectedMassScale A Y * m N n^54 := by
  filter_upwards [eventual_grid_pair (pace := pace) hT hd γ₁_pos.le hU zero_le_two hp hκ₀ hκ 0 0,
    pace.eventually_cellPrice_small d zero_lt_one,eventually_ge_atTop (2:ℕ)] with N h hc hN
  intro n k b D ℓ W A X Y P₀ Q₀ K hℓ
  have hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
  have h₀ := wavelength_pos hD k
  have h₁ := wavelength_le hD.le k
  have hM := add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n)
  have hm : pace.ρ N n + pace.cellPrice d N n ≤ 2 := by linarith [pace.ρ_le_one N n,hc n]
  have hi := h n ℓ U (pace.ρ N n + pace.cellPrice d N n) none hℓ hU hM (by simp)
    (by simpa only [pow_zero,mul_one] using hm)
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have ha := depthCost_pos d γ₁_pos.le hγ
  have hdepth := lerayDepth_step (pace := pace) hd γ₁_pos.le hγ (adv_m_ge_one hN n) hℓ
  obtain ⟨hp₀,hq₀,hY,hX,hQ,_⟩ := hi
  simp only [Nat.max_self, zero_add] at hX hY
  have hf := loczPeakBase_nonneg
  have hg := loczMassBase_nonneg
  have hrs := refLayerScale_pos
  refine ⟨hp₀,hq₀,hX,by simp only [Nat.max_self,pow_zero,mul_one] at hQ; exact hQ,hY,?_,?_⟩
  · refine ((loczPeakCost_scale hN h₀ h₁ hdepth hp₀).trans
      (mul_le_mul_of_nonneg_left hX (by positivity))).trans_eq ?_
    unfold projectedPeakScale X A W
    ring
  refine ((loczMassCost_scale hN h₀ h₁ hdepth P₀ hq₀).trans
    (mul_le_mul_of_nonneg_left hY (by positivity))).trans_eq ?_
  unfold projectedMassScale Y A W
  ring

private theorem projected_peak_power (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ)
    (hp : 0 ≤ P) (hc : P ≤ X) (j : ℕ) :
    P * τ b * (inverseBandFactor 3 * (ℓ^j)⁻¹) ≤
      X * inverseBandFactor 3 * b^(-(3/2:ℝ)+γ₂*j) := by
  have hf := inverseBandFactor_pos (by decide : 0 < 3)
  have ht := τ_pos hb
  have hl := (η_pos hb _).trans_le hℓ
  have hX := hp.trans hc
  have hh := pow_le_pow_left₀ (inv_pos.mpr hl).le (inv_le_of_cutoff hb hℓ) j
  rw [← inv_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hc ht.le)
    (mul_le_mul_of_nonneg_left hh hf.le) (by positivity) (by positivity)).trans_eq ?_
  rw [τ_rpow hb,← Real.rpow_mul_natCast hb.le,Real.rpow_add hb]
  ring

private theorem projected_top_polynomial {D R Q : ℝ} {Z : Bands D ℓ → Slice} {u : Slice}
    (hD : 0 < D) (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ) (hr : ℓ ≤ R) (hp : 0 ≤ P)
    (hc : P ≤ X * m N n ^ 54) (he : u = ∑ i, Z i)
    (h : ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) P Q (Z i)) (x y : Torus) :
    let C := X * (8/7)
    ‖u x‖ ≤ C * m N n ^ 54 * b ^ (-peakTopDecay) ∧
    ‖spatialGradient D u y‖ ≤ C * m N n ^ 54 * b ^ (-peakGradDecay) := by
  obtain ⟨hf, hg⟩ := projected_top hD ((η_pos hb _).trans_le hℓ) hb hr hp he h x y
  constructor
  · refine (hf.trans (projected_peak_power hb hℓ hp hc 3)).trans_eq ?_
    rw [show -(3 / 2 : ℝ) + γ₂ * (↑(3 : ℕ)) = -peakTopDecay by
        unfold peakTopDecay; push_cast; ring,
      show inverseBandFactor 3 = 8 / 7 by norm_num [inverseBandFactor]]
    ring
  refine (hg.trans (projected_peak_power hb hℓ hp hc 4)).trans_eq ?_
  rw [show -(3 / 2 : ℝ) + γ₂ * (↑(4 : ℕ)) = -peakGradDecay by
      unfold peakGradDecay; push_cast; ring,
    show inverseBandFactor 3 = 8 / 7 by norm_num [inverseBandFactor]]
  ring

end CriticalNS.Scale

end Shard_DampedProjectedScale

section Shard_DampedLocalDerivative

/-!
# Post-Projection Gradient and Laplacian Masses

Each band uses both the input total mass and closed-ball volume times peak. Writing the second-order combination ΔP
directly as a second-order differential operator avoids the logarithmic factor of the Leray projection.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Bogovskii Rotations Scale CriticalNS.Scheme MeasureTheory Set
open scoped Real

variable {D R d b ℓ P Q c a q α β T t g : ℝ} {n k : ℕ} {E : ℝ → ℝ}

namespace Fourier

private theorem RawCut.leray_laplace_smul {u : Slice} (h : RawCut D d P Q u)
    (hD : 0 < D) (hg : |g| ≤ 1) :
    physicalL1 D (physicalLaplace D (g • leray u)) ≤ 9 * Q / d^2 := by
  have he : physicalLaplace D (g • leray u) = g • physicalLaplace D (leray u) := by
    rw [physicalLaplace,laplacianSlice_smul (smooth_leray h.smooth),smul_comm,physicalLaplace]
  rw [he,physicalL1_smul_eq]
  exact (mul_le_of_le_one_left (physicalL1_nonneg hD _) hg).trans (h.leray_laplace hD)

@[expose] def activeJet (n : ℕ) := rawJetMax (layerCutCost n 13 17) curlMassFactor

private theorem activeJet_nonneg (n : ℕ) : 0 ≤ activeJet n :=
  rawJetMax_nonneg (layerCutCost_nonneg n (by norm_num)) curlMassFactor_nonneg

private theorem projected_derivatives_exact {Z : Bands D ℓ → Slice} {u : Slice}
    (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hr : R ≤ D/40)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hb : 0 < b) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hg : |g| ≤ 1)
    (hu : u = g • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (∑ i, Z i))) :
    (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹) ≤
      rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1 ∧
    physicalL1 D (physicalLaplace D u) ≤ 9 * activeJet n * clipSeries D ℓ b R P Q 2 := by
  have hRD : R ≤ D := by linarith
  have hsmall : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hχ := layerCut_jet n hR hr (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)
  have hc (i : Bands D ℓ) := hχ.raw_exact hD hR (wavelength_pos hD i) hsmall hb hp hq (h i)
  have hw (i : Bands D ℓ) := (hc i).project_minimum_smul hℓ
    (le_min ((mem_retained hℓ).mp i.property) hℓR) ((min_le_right _ _).trans hRD) hg
  have hs (i) := (hw i).smooth
  rw [hu,projected_active_sum n hD hR hr (fun i => (h i).smooth),
    spatialGradient_sum hs,physicalLaplace_sum hs]
  constructor
  · simp only [Finset.sum_apply]
    refine (integral_norm_sum_le (fun i => continuous_spatialGradient D (hs i)) _).trans ?_
    rw [clipSeries,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (hw i).gradientMass.trans_eq ?_
    rw [pow_one,activeJet,clipMass]
    ring
  refine (physicalL1_sum_le hD (fun i => (smooth_physicalLaplace (hs i) D).integrable)).trans ?_
  rw [clipSeries,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ((hc i).leray_laplace_smul hD hg).trans_eq ?_
  rw [activeJet,clipMass]
  ring

end Fourier

namespace Damped.TimeCorrection

variable {ρ J : ℝ} {v : Velocity} {hD : 0 < D} {F G : ℝ → Residual}
  {V X Y : Bands D (wavelength D k) → Velocity}

private theorem projected_derivatives (h : TimeCorrection hD k b ρ P Q J α β v F G V X Y)
    (n : ℕ) (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E)
    (heq : D = b/a) (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hp : 0 ≤ P) (hh : 0 ≤ Q) (t : ℝ) (hℓR : wavelength D k ≤ extendedRadius E c b a q t) :
    let ℓ := wavelength D k
    let R := extendedRadius E c b a q t
    let M := moving_cut n hE hc hsmall hb ha hq hδ α β
    let u := M.projected (totalVelocity D V) t
    (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹) ≤
      rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1 ∧
    physicalL1 D (physicalLaplace D u) ≤ 9 * activeJet n * clipSeries D ℓ b R P Q 2 := by
  intro ℓ R M u
  have hℓ := wavelength_pos hD k
  have hR : 0 < R := hℓ.trans_le hℓR
  have hD' := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D/40 := (hD'.1.trans hD'.2.le).trans_eq (by rw [heq])
  by_cases ht : t ∈ Icc α β
  · have he := moving_projected_at n hE hc hsmall hb ha hq hδ α β
      (Z := totalVelocity D V) (t := t) (h.total t ht).smooth hR hD heq
    exact projected_derivatives_exact n hD hR hr hℓ hℓR hb hp hh
      (fun i => (h.zall i ht).2) (gateTime_abs E b a q t) he
  have hz : u = 0 := projected_off n hE hc hsmall hb ha hq hδ hT hwin
    (fun h' => ht (Ioo_subset_Icc_self h')) _
  rw [hz,spatialGradient_null,physicalLaplace_zero]
  have h₀ := clipSeries_nonneg hD hb hR hp hh ℓ
  have h₁ := activeJet_nonneg n
  have h₂ := rawMassCost_nonneg D ℓ
  simpa [physicalL1] using And.intro (mul_nonneg (mul_nonneg h₂ h₁) (h₀ 1))
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) h₁) (h₀ 2))

end Damped.TimeCorrection
end CriticalNS

end Shard_DampedLocalDerivative

section Shard_DampedKeep

/-!
# Full-Time Pointwise Control of the Correction Field and Physical Gradient

Velocity and gradient may be evaluated at two distinct spatial points. Retain the wavelength geometric sum and actual polynomial first,
then compress the sum of the two terms below 1 at the same initial threshold.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Radial Rotations Scale MeasureTheory Set Filter
open scoped Real

variable {E : ℝ → ℝ} {T d c U p κ : ℝ}

namespace Scale

@[expose] def keepScale (T d U p : ℝ) (hκ : κ < 1/4) :=
  projectedPeakScale (depthCost d γ₁ γ₂) (topScale T d γ₁ (timeInputCost U 2) p hκ) * (8/7)

private theorem keepScale_nonneg (T d : ℝ) (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1/4) :
    0 ≤ keepScale T d U p hκ := by
  have h₀ := (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have h₁ := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ)
    (timeInputCost_nonneg hU zero_le_two)) (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  exact mul_nonneg (projectedPeakScale_nonneg h₀ h₁) (by norm_num)

theorem eventual_projected_top (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T/spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let A := keepScale T d U p hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let u := M.projected (totalVelocity D V)
        ∀ t x y,
          ‖u t x‖ ≤ A * m N n ^ 54 * b ^ (-peakTopDecay) ∧
          ‖spatialGradient D (u t) y‖ ≤ A * m N n ^ 54 * b ^ (-peakGradDecay) ∧
          ‖u t x‖ + ‖spatialGradient D (u t) y‖ ≤ 1 := by
  have hd := start_pos hE
  have hA := keepScale_nonneg T (1 + supEnergy E) hU p hκ
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc,
    eventually_polynomial_decay (pace := pace) peakTopDecay_pos hA hε 54,
    eventually_polynomial_decay (pace := pace) peakGradDecay_pos hA hε 54] with N hpr hgeo h₁ h₂
  intro n k α β d b a D hD ℓ P₀ Q₀ R M A hℓ hℓ' hwin ρ J v F G V X Y h u t x y
  obtain ⟨hP,hQ,_,_,_,hc₀,_⟩ := hpr n k hℓ
  have hb := pace.B_pos N n
  have hR := (hgeo n).2.2.2.1 ℓ hℓ' t
  obtain ⟨he,hW⟩ := h.projected_bands_step pace hE hc hsmall rfl hbound hwin hP hQ t hR
  have hP' := loczPeakCost_nonneg (wavelength_pos hD k) (wavelength_le hD.le k)
    hP (layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17))
  obtain ⟨hf,hg⟩ := projected_top_polynomial hD hb hℓ hR hP' hc₀ he hW x y
  have h₃ := add_lt_add (h₁ n) (h₂ n)
  rw [neg_zero,Real.rpow_zero,mul_one,add_halves] at h₃
  exact ⟨hf,hg,((add_le_add hf hg).trans_lt h₃).le⟩

end Scale

namespace Damped.TimeCorrection

variable {N n k : ℕ} {ρ J P Q D α β : ℝ} {hD : 0 < D} {v : Velocity}
  {F G : ℝ → Residual} {V X Y : Bands D (wavelength D k) → Velocity}

private theorem projected_structure (h : TimeCorrection hD k (pace.B N n) ρ P Q J α β v F G V X Y)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hwin : let b := pace.B N n
      let a := pace.δ (1+supEnergy E) γ₁ N n
      let u := gridEnd b (T/spacing b a)
      Icc (-u) u ⊆ Icc α β)
    (he : ∀ t ∈ Icc α β, Equivariant (totalVelocity D V t)) (t : ℝ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
    let u := M.projected (totalVelocity D V) t
    SmoothSlice u ∧ Equivariant u ∧ divergenceX u = 0 ∧ (∫ x, u x ∂dx) = 0 ∧
      (energyTime E b a t ≤ 2*η b γ₁ → u = 0) := by
  intro d b a M u
  have hb := pace.B_pos N n
  have ha := pace.δ_pos (start_pos hE) γ₁ N n
  have hq := η_pos hb γ₁
  obtain ⟨h₀,h₁⟩ := extendedRadius_step (pace := pace) hE hc hsmall γ₁_pos.le N n
  obtain ⟨h₂,h₃,h₄⟩ := h₁ t
  have hzero (ht : energyTime E b a t ≤ 2*η b γ₁) : M.localInput (totalVelocity D V) t = 0 :=
    localInput_quiet M hq (h₀.trans_le h₂) (h₃.trans h₄.le) (totalVelocity D V) ht
  have hm : SmoothSlice (M.localInput (totalVelocity D V) t) ∧
      Equivariant (M.localInput (totalVelocity D V) t) := by
    by_cases ht : t ∈ Icc α β
    · exact ⟨M.smooth_input ht (h.total t ht).smooth,localInput_equivariant M ht (he t ht)⟩
    rw [hzero ((energyTime_external hb ha hbound hwin (fun t' => ht (Ioo_subset_Icc_self t'))).trans_le
      (by positivity))]
    exact ⟨fun _ => contDiff_const,equivariant_null⟩
  exact ⟨smooth_leray hm.1,equivariant_leray hm.1 hm.2,divergenceX_leray hm.1,
    integral_leray hm.1,fun ht => (congrArg leray (hzero ht)).trans leray_null⟩

end Damped.TimeCorrection
end CriticalNS

end Shard_DampedKeep

section Shard_DampedDerivativeScale

/-!
# Mass Prices for the Two Physical Derivatives

The main gradient term pays 6 powers of the cutoff, 4 of the projection depth, and 4 of the long-wave count.
The main Laplacian term pays 6 powers of the cutoff and 3 of the short-wave count.
Both long-wavelength tails retain an extra inverse radius.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Radial Bogovskii Filter
open scoped Real

variable {N n : ℕ} {D ℓ R P Q A X Y : ℝ}

@[expose] def massJetBase := rawJetMax Radial.cost curlMassFactor * refLayerScale^3

theorem massJetBase_nonneg : 0 ≤ massJetBase :=
  mul_nonneg (rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg) (pow_nonneg refLayerScale_pos.le 3)

private theorem activeJet_scale (hN : 2 ≤ N) (n : ℕ) :
    activeJet n ≤ massJetBase * m N n^6 := by
  have h := rawJetMax_layer n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
    (by norm_num) curlMassFactor_nonneg
  refine (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 3)
    (rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg))).trans_eq ?_
  rw [massJetBase]
  ring

private theorem activeJet_depth (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hD : ℓ ≤ D)
    (ha : lerayDepth D ℓ ≤ A * m N n ^ 4) :
    rawMassCost D ℓ * activeJet n ≤ loczMassBase * A * refLayerScale^3 * m N n^10 := by
  simpa only [loczMassCost,mul_zero,max_eq_left zero_le_one,mul_one,activeJet]
    using loczMassCost_scale hN hℓ hD ha 0 zero_le_one

private theorem gradient_count (hm : 1 ≤ m N n) (hR : 0 < R) (hr : R ≤ D)
    (ha : lerayDepth D (η (pace.B N n) γ₂) ≤ A * m N n^4) :
    3 + Real.log R / Real.log 2 ≤ (2 + A) * m N n^4 := by
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have h₁ := η_le_one (pace.B_ge_one N n) hγ
  have h₂ := η_pos (pace.B_pos N n) γ₂
  have h₃ : R ≤ D / η (pace.B N n) γ₂ := (le_div_iff₀ h₂).mpr
    ((mul_le_of_le_one_right hR.le h₁).trans hr)
  have h₄ := div_le_div_of_nonneg_right (Real.log_le_log hR h₃)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [lerayDepth] at ha
  rw [add_mul]
  linarith only [ha,h₄,one_le_pow₀ hm (n := 4)]

private theorem laplace_count (hm : 1 ≤ m N n) :
    3 + Real.log (1/η (pace.B N n) γ₂) / Real.log 2 ≤ (3 + γ₂/Real.log 2) * m N n^3 := by
  rw [one_div,Real.log_inv,η,Real.log_rpow (pace.B_pos N n),add_mul]
  refine add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hm)) ?_
  rw [neg_mul,neg_neg,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pace.log_B_le N n) (γ₁_pos.trans γ₁_lt_γ₂).le)
    (Real.log_nonneg (by norm_num))

@[expose] def volumeTail (X : ℝ) := 8/7 * (π*4/3*X)

private theorem volumeTail_nonneg (hx : 0 ≤ X) : 0 ≤ volumeTail X := by unfold volumeTail; positivity

private theorem clipSeries_scale (hm : 1 ≤ m N n)
    (hR : 1 ≤ R) (hr : R ≤ D) (hℓ : η (pace.B N n) γ₂ ≤ ℓ) (hℓR : ℓ ≤ R)
    (ha : lerayDepth D (η (pace.B N n) γ₂) ≤ A * m N n^4)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : P ≤ X*m N n^44) (hY : Q ≤ Y) :
    let b := pace.B N n
    clipSeries D ℓ b R P Q 1 ≤
      Y * (2+A) * m N n^4 * √b + volumeTail X * m N n^44 * τ b / R ∧
    clipSeries D ℓ b R P Q 2 ≤
      Y * (3+γ₂/Real.log 2) * m N n^3 * √b + volumeTail X * m N n^44 * τ b / R^2 := by
  intro b
  have hD := (zero_lt_one.trans_le hR).trans_le hr
  have hb := pace.B_pos N n
  have hmin := η_pos hb γ₂
  have hmin₁ := η_le_one (pace.B_ge_one N n) (γ₁_pos.trans γ₁_lt_γ₂).le
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hy := hq.trans hY
  have ht := τ_pos hb
  have hv : 8/7 * (π*4/3*P) * τ b ≤ volumeTail X * m N n^44 * τ b := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX
      (by positivity : (0:ℝ) ≤ π*4/3)) (by norm_num : (0:ℝ) ≤ 8/7)).trans_eq ?_
    unfold volumeTail
    ring
  have hg := mul_le_mul_of_nonneg_right hY (Real.sqrt_nonneg b)
  constructor
  · have hl := Real.log_nonneg hR
    refine (clipSeries_one hD (hmin.trans_le hℓ) hℓR hb hR hp hq).trans
      (add_le_add ?_ (div_le_div_of_nonneg_right hv (zero_le_one.trans hR)))
    exact (mul_le_mul hg (gradient_count (pace := pace) hm (zero_lt_one.trans_le hR) hr ha)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hl := Real.log_nonneg ((one_le_div hmin).mpr hmin₁)
  refine (clipSeries_two hD hℓR hb hmin hmin₁ hℓ hp hq).trans
    (add_le_add ?_ (div_le_div_of_nonneg_right hv (sq_nonneg _)))
  exact (mul_le_mul hg (laplace_count (pace := pace) hm) (by positivity) (by positivity)).trans_eq (by ring)

@[expose] def gradientMain (A Y : ℝ) := loczMassBase * A * refLayerScale^3 * (Y * (2+A))
@[expose] def gradientTail (A X : ℝ) := loczMassBase * A * refLayerScale^3 * volumeTail X
@[expose] def laplaceMain (Y : ℝ) := 9 * massJetBase * (Y * (3+γ₂/Real.log 2))
@[expose] def laplaceTail (X : ℝ) := 9 * massJetBase * volumeTail X

private theorem projected_derivatives_scale (hN : 2 ≤ N)
    (hR : 1 ≤ R) (hr : R ≤ D) (hℓ : η (pace.B N n) γ₂ ≤ ℓ) (hℓR : ℓ ≤ R)
    (ha : lerayDepth D (η (pace.B N n) γ₂) ≤ A * m N n^4)
    (hA : 0 ≤ A) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : P ≤ X*m N n^44) (hY : Q ≤ Y) :
    let b := pace.B N n
    rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1 ≤
      gradientMain A Y * m N n^14 * √b + gradientTail A X * m N n^54 * τ b / R ∧
    9 * activeJet n * clipSeries D ℓ b R P Q 2 ≤
      laplaceMain Y * m N n^9 * √b + laplaceTail X * m N n^50 * τ b / R^2 := by
  intro b
  have hm := adv_m_ge_one hN n
  have hx := zero_le_one.trans hm
  have hR' := zero_lt_one.trans_le hR
  have hD := hR'.trans_le hr
  have hb := pace.B_pos N n
  have hmin := η_pos hb γ₂
  have h₀ := clipSeries_nonneg hD hb hR' hp hq ℓ
  have hd := (lerayDepth_antitone hD hmin hℓ).trans ha
  have hv := activeJet_depth hN (hmin.trans_le hℓ) (hℓR.trans hr) hd
  have hj := activeJet_scale hN n
  have hg := loczMassBase_nonneg
  have hrs := refLayerScale_pos
  have hl := massJetBase_nonneg
  obtain ⟨h₁,h₂⟩ := clipSeries_scale (pace := pace) hm hR hr hℓ hℓR ha hp hq hX hY
  constructor
  · refine (mul_le_mul hv h₁ (h₀ 1) (by positivity)).trans_eq ?_
    unfold gradientMain gradientTail
    ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 9))
    h₂ (h₀ 2) (by positivity)).trans_eq ?_
  unfold laplaceMain laplaceTail
  ring

end CriticalNS.Scale

end Shard_DampedDerivativeScale

section Shard_DampedDerivativeGrid

/-!
# Derivative Masses on a Realized Step

Any fixed positive margin suffices to absorb the volume term. Holds uniformly for all times in each step
without incurring an extra wavelength count.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Radial MeasureTheory Set Filter
open scoped Real

variable {N n : ℕ} {E : ℝ → ℝ} {d g T U p c κ A C R b x ε : ℝ}

theorem step_domain (d g : ℝ) (N n : ℕ) :
    1/pace.L d g N n = pace.B N n / pace.δ d g N n := by
  rw [Pace.L,one_div,inv_div]

private theorem extendedRadius_box (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (N n : ℕ) (t : ℝ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    let D := 1/pace.L d γ₁ N n
    let R := extendedRadius E c b a (η b γ₁) t
    0 < R ∧ R ≤ D/40 ∧ R ≤ D := by
  intro d b a D R
  obtain ⟨h₀,h₁⟩ := extendedRadius_step (pace := pace) hE hc hsmall γ₁_pos.le N n
  obtain ⟨h₂,h₃,h₄⟩ := h₁ t
  have hr : R ≤ D/40 := (h₃.trans h₄.le).trans_eq (by rw [show D = b/a from step_domain (pace := pace) d _ _ _])
  exact ⟨h₀.trans_le h₂,hr,hr.trans (div_le_self (one_div_pos.mpr
    (pace.L_pos (start_pos hE) γ₁ N n)).le (by norm_num))⟩

private theorem eventual_tail_sqrt (hC : 0 ≤ C) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n^j * τ (pace.B N n) ≤ ε * √(pace.B N n) := by
  filter_upwards [eventually_polynomial_decay (pace := pace) (by norm_num : (0:ℝ) < 2) hC hε j] with N h
  intro n
  have hb := pace.B_pos N n
  have hh := h n
  rw [neg_zero,Real.rpow_zero,mul_one] at hh
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh.le (Real.sqrt_nonneg _))
  rw [mul_assoc _ (pace.B N n ^ (-(2:ℝ))),Real.sqrt_eq_rpow,← Real.rpow_add hb,τ_rpow hb]
  norm_num

private theorem derivative_absorb {B F : ℝ} {i : ℕ} (hx : 1 ≤ x) (hb : 0 < b) (hR : 1 ≤ R)
    (hε : 0 ≤ ε) (hB : B ≤ ε * √b) (hF : F ≤ A*x^i*√b + B/R) :
    F ≤ (A+ε)*x^i*√b := by
  have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε (one_le_pow₀ hx (n := i)))
    (Real.sqrt_nonneg b)
  rw [add_mul,add_mul]
  refine hF.trans (add_le_add le_rfl ?_)
  exact ((div_le_div_of_nonneg_right hB (zero_le_one.trans hR)).trans
    (div_le_self (by positivity) hR)).trans h

theorem eventual_projected_derivatives (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T/spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let A := depthCost d γ₁ γ₂
      let Y₀ := oneScale (timeInputCost U 2) hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let u := M.projected (totalVelocity D V)
        ∀ t, (∫ x, ‖spatialGradient D (u t) x‖ ∂boxVolume D⁻¹) ≤
            (gradientMain A Y₀+ε) * m N n^14 * √b ∧
          physicalL1 D (physicalLaplace D (u t)) ≤ (laplaceMain Y₀+ε) * m N n^9 * √b := by
  let d := 1+supEnergy E
  let A := depthCost d γ₁ γ₂
  let Z := topScale T d γ₁ (timeInputCost U 2) p hκ
  have hd := start_pos hE
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have hA : 0 ≤ A := (depthCost_pos d γ₁_pos.le hγ).le
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ)
    (timeInputCost_nonneg hU zero_le_two)) (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  have hg : 0 ≤ gradientTail A Z :=
    mul_nonneg (mul_nonneg (mul_nonneg loczMassBase_nonneg hA) (pow_nonneg refLayerScale_pos.le 3))
      (volumeTail_nonneg hZ)
  have hl : 0 ≤ laplaceTail Z :=
    mul_nonneg (mul_nonneg (by norm_num) massJetBase_nonneg) (volumeTail_nonneg hZ)
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,eventual_remainder_geometry (pace := pace) hE hc,
    eventually_ge_atTop (2:ℕ),eventual_tail_sqrt (pace := pace) hg hε 54,eventual_tail_sqrt (pace := pace) hl hε 50]
    with N hpr hgeo hN hg' hl'
  intro n k α β _ b a D hD ℓ P₀ Q₀ R M _ Y₀ hℓ hℓ' hwin ρ J v F G V X Y h u t
  obtain ⟨hP,hQ,hX,hY,_⟩ := hpr n k hℓ
  have hm := adv_m_ge_one hN n
  have hb := pace.B_pos N n
  obtain ⟨_,hδ,hR,hℓR,_⟩ := hgeo n
  have hr := (extendedRadius_box (pace := pace) hE hc hsmall N n t).2.2
  have hdepth := lerayDepth_eta (pace := pace) hd γ₁_pos.le hγ hm
  obtain ⟨h₁,h₂⟩ := h.projected_derivatives n hE hc hsmall hb (pace.δ_pos hd γ₁ N n)
    (η_pos hb γ₁) hδ (step_domain (pace := pace) d γ₁ N n) hbound hwin hP hQ t (hℓR ℓ hℓ' t)
  obtain ⟨h₃,h₄⟩ := projected_derivatives_scale (pace := pace) hN (hR t) hr hℓ (hℓR ℓ hℓ' t)
    hdepth hA hP hQ hX hY
  exact ⟨derivative_absorb hm hb (hR t) hε.le (hg' n) (h₁.trans h₃),
    derivative_absorb hm hb (one_le_pow₀ (hR t)) hε.le (hl' n) (h₂.trans h₄)⟩

end CriticalNS.Scale

end Shard_DampedDerivativeGrid

section Shard_DampedProjectedEnergy

/-!
# Square Integrals of Realized Local Velocity and Gradient

Bandwise sums of squares are interpolated termwise and then summed over wavelengths. Velocity uses one power of the inverse final wavelength
and gradient uses three, without preserving bandwise support after localization.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Radial Set Filter
open scoped Real

variable {N n k : ℕ} {E : ℝ → ℝ} {d T U c p κ b ℓ D R X P Q : ℝ}

private theorem inverse_energy_power (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ) (j : ℕ) :
    1/(b*ℓ^j) ≤ b^(-(1:ℝ)+γ₂*j) := by
  have hl := (η_pos hb _).trans_le hℓ
  rw [one_div,mul_inv,← inv_pow]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr hl).le (inv_le_of_cutoff hb hℓ) j) (inv_pos.mpr hb).le).trans_eq ?_
  rw [← Real.rpow_neg_one b,← Real.rpow_mul_natCast hb.le,← Real.rpow_add hb]

private theorem projected_energy_polynomial {W : Bands D ℓ → Slice} {u : Slice}
    (hD : 0 < D) (hb : 1 ≤ b) (hℓ : η b γ₂ ≤ ℓ) (hr : 1 ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hc : P * Q ≤ X * m N n ^ 108) (he : u = ∑ i, W i)
    (h : ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) P Q (W i)) :
    physicalEnergy D u ≤ X * (sqrtBandFactor 0) ^ 2 * m N n ^ 108 * b ^ (-squareMassDecay) ∧
    physicalEnergy D (spatialGradient D u) ≤
      X * (sqrtBandFactor 1) ^ 2 * m N n ^ 108 * b ^ (-gradEnergyDecay) := by
  subst u
  have hb' := zero_lt_one.trans_le hb
  have h₀ := (η_pos hb' _).trans_le hℓ
  have h₁ := inverse_energy_power hb' hℓ 1
  rw [pow_one, show -(1 : ℝ) + γ₂ * ↑(1 : ℕ) = -squareMassDecay by
    unfold squareMassDecay; push_cast; ring] at h₁
  have h₃ := inverse_energy_power hb' hℓ 3
  rw [show -(1 : ℝ) + γ₂ * ↑(3 : ℕ) = -gradEnergyDecay by
    unfold gradEnergyDecay; push_cast; ring] at h₃
  have hx := (mul_nonneg hp hq).trans hc
  obtain ⟨hf,hg⟩ := local_energy_sum hD h₀ hb hr hp hq h
  constructor
  · refine hf.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) h₁
      (by positivity) (mul_nonneg hx (sq_nonneg _))).trans_eq ?_)
    ring
  refine hg.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) h₃
    (by positivity) (mul_nonneg hx (sq_nonneg _))).trans_eq ?_)
  ring

@[expose] def projectedEnergyScale (T d U p : ℝ) (hκ : κ < 1/4) :=
  let W := timeInputCost U 2
  let A := depthCost d γ₁ γ₂
  let X := topScale T d γ₁ W p hκ
  let Y := gridPairScale T d γ₁ W p hκ
  projectedPeakScale A X * projectedMassScale A Y

theorem projectedEnergyScale_nonneg (T d : ℝ) (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1/4) :
    0 ≤ projectedEnergyScale T d U p hκ := by
  have hA := (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have hW := timeInputCost_nonneg hU zero_le_two
  have hX := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ) hW)
    (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  exact mul_nonneg (projectedPeakScale_nonneg hA hX)
    (projectedMassScale_nonneg hA (gridPairScale_nonneg T d γ₁ hW p hκ))

theorem eventual_projected_energy (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T/spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let A := projectedEnergyScale T d U p hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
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
  obtain ⟨hP,hQ,_,_,_,hc₀,hc₁⟩ := hpr n k hℓ
  obtain ⟨_,_,hR,hℓR,_⟩ := hgeo n
  obtain ⟨he,hW⟩ := h.projected_bands_step pace hE hc hsmall rfl hbound hwin hP hQ t (hℓR ℓ hℓ' t)
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hP' := loczPeakCost_nonneg (wavelength_pos hD k) (wavelength_le hD.le k) hP hK
  have hQ' := loczMassCost_nonneg D ℓ P₀ hQ hK
  refine projected_energy_polynomial hD (pace.B_ge_one N n) hℓ (hR t) hP' hQ' ?_ he hW
  refine (mul_le_mul hc₀ hc₁ hQ' (hP'.trans hc₀)).trans_eq ?_
  unfold A projectedEnergyScale
  dsimp only
  ring

end CriticalNS.Scale

end Shard_DampedProjectedEnergy

section Shard_DampedProjectedPair

/-!
# Energy Pairing Between Prior Field and Local Correction

In the active regime, take the local mass and far-field harmonic bound of the prior field via a weighted geometric sum of the two routes;
in the quiet region, the inner product vanishes directly. Holds pointwise in time, including at endpoints of the selection interval.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Pulse Radial Scale MeasureTheory Set
open scoped Real

variable {n k : ℕ} {b D R ℓ c P Q C : ℝ}

namespace Fourier

@[expose] def activePairPrice (n : ℕ) (D ℓ b R C P Q : ℝ) :=
  let K := layerCutCost n 13 17
  let p := loczPeakCost D ℓ P K
  let q := loczMassCost D ℓ P Q K
  pairPrice b R (energyShortCost n C Q q) (energyLongCost D R P p)

private theorem AdvectionBase.total_pair {Z : Bands D ℓ → Slice} {u w : Slice}
    (V : AdvectionBase n D R b C u)
    (hb : 0 < b) (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hw : w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (∑ i, Z i))) :
    |energyPair D⁻¹ u w| ≤ |energyPair D⁻¹ u (∑ i, Z i)| + activePairPrice n D ℓ b R C P Q := by
  have hD : 0 < D := by linarith
  have hℓD : ℓ ≤ D := by linarith
  let K := layerCutCost n 13 17
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  let W i := leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (Z i))
  have hu (i : Bands D ℓ) : LocalizedBand D R b (wavelength D i)
      (loczPeakCost D ℓ P K) (loczMassCost D ℓ P Q K) (W i) := by
    simpa only [one_smul] using loczd_bands n (by norm_num : (0:ℝ) ≤ 13)
      (by norm_num : (13:ℝ) < 17) (by norm_num) hR hr hℓ hℓR hb hp hq h
      (by norm_num : |(1:ℝ)| ≤ 1) i
  have he : w = ∑ i, W i := hw.trans (by
    simpa only [one_smul] using projected_active_sum n hD hR hr (fun i => (h i).smooth) 1)
  rw [he]
  exact V.pair_sum hb hR hr hp hq (loczPeakCost_nonneg hℓ hℓD hp hK)
    (loczMassCost_nonneg D ℓ P hq hK) h hu (fun _ => rfl)

end Fourier

namespace Scheme

variable {l a q r α β T t ρ J : ℝ} {W H : Velocity} {A F G : ℝ → Residual}
  {E : ℝ → ℝ} {V X Y : Bands (1/l) (wavelength (1/l) k) → Velocity}

private theorem LocatedInput.advection_base (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hc : 0 < c) (hb : 0 < b) (hl : 0 < l) (heq : b*l = a)
    (hR : 0 < R) (hr : R ≤ (1/l)/40) (hs : R = shellRadius E c b a t) :
    AdvectionBase n (1/l) R b (√(supEnergy E)/c)
      (rescaledVelocity b l (projectVelocity W) t) := by
  have hv := h.trace.leray.rescale hb hl
  have hw := h.trace.rescale hb hl
  refine advectionBase_of_shell n hR hr hb hE hc (hv.smooth t) ?_ ?_ ?_ ?_
    (g.rescaled_energy hE.nonneg hb hl heq t) hs
  · rw [rescale_project h.trace.smooth]
    exact integral_leray (hw.smooth t)
  · rw [rescale_project h.trace.smooth]
    exact divergenceX_leray (hw.smooth t)
  · rw [hs]
    exact h.rescaled_curl hb hl heq t
  rw [physicalL1_laplace (one_div_pos.mpr hl)]
  exact rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _)

private theorem LocatedInput.projected_pair (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (ha : 0 < a)
    (hq : 0 < q) (h₀ : 5*q ≤ 2) (hδ : a*q ≤ 1+supEnergy E)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (Z : TimeCorrection (one_div_pos.mpr hl) k b ρ P Q J α β
      (rescaledVelocity b l (projectVelocity W)) F G V X Y)
    (t : ℝ) (hℓR : wavelength (1/l) k ≤ extendedRadius E c b a q t) :
    let D := 1/l
    let ℓ := wavelength D k
    let R := extendedRadius E c b a q t
    let M := moving_cut n hE hc hsmall hb ha hq hδ α β
    let v := rescaledVelocity b l (projectVelocity W) t
    let y := M.projected (totalVelocity D V) t
    energyPair l v y = 0 ∨
      (2 < energyTime E b a t ∧ R = shellRadius E c b a t ∧
        |energyPair l v y| ≤ totalPairPrice D ℓ b ρ P Q +
          activePairPrice n D ℓ b R (√(supEnergy E)/c) P Q) := by
  intro D ℓ R M v y
  rcases le_or_gt (energyTime E b a t) 2 with hq'|hact
  · left
    have he : v = 0 := h.rescaled_quiet hb hl heq t hq'
    simp [energyPair,he]
  obtain ⟨hg,hs⟩ := active_gate_radius ha hq h₀ hact.le c
  refine Or.inr ⟨hact,hs,?_⟩
  have ht : t ∈ Icc α β := by
    apply Ioo_subset_Icc_self
    by_contra ht
    have hzero := energyTime_external hb ha hT hwin ht
    linarith
  have hD := one_div_pos.mpr hl
  have hD' : D = b/a := by rw [← heq]; unfold D; field_simp
  have hℓ := wavelength_pos hD k
  have hR : 0 < R := hℓ.trans_le hℓR
  have hu := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D/40 := (hu.1.trans hu.2.le).trans_eq (by rw [hD'])
  have hbase := h.advection_base g hE hc hb hl heq hR hr hs
  have hw := moving_projected_at n hE hc hsmall hb ha hq hδ α β
    (Z := totalVelocity D V) (t := t) (Z.total t ht).smooth hR hD hD'
  dsimp only at hw
  rw [hg,one_smul] at hw
  have hp := hbase.total_pair hb hR hr hℓ hℓR hP hQ (fun i => (Z.zall i ht).2) hw
  have hh : |energyPair D⁻¹ v y| ≤ totalPairPrice D ℓ b ρ P Q +
      activePairPrice n D ℓ b R (√(supEnergy E)/c) P Q :=
    hp.trans (add_le_add (Z.total t ht).pair le_rfl)
  rwa [show D⁻¹ = l by rw [show D = 1/l from rfl,one_div,inv_inv]] at hh

end Scheme
end CriticalNS

end Shard_DampedProjectedPair

section Shard_DampedPairScale

/-!
# Two Distinct Margins for the Prior-Velocity Pairing

The unlocalized pairing requires only one bandwise sum. For the localized increment, balance near- and far-field costs
in a 3:1 ratio first, preserving a fractional exponent of 1/4.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Pulse Radial Filter
open scoped Real

variable {N n : ℕ} {b D R ℓ C A P Q X Y c T d U p κ ρ₀ : ℝ}

@[expose] def pairScale (A C X Y c : ℝ) :=
  22/7 * (((energyShortScale A C * Y)^3 * (energyLongScale A * X) / c)^((1:ℝ)/4))

private theorem pairScale_nonneg (ha : 0 ≤ A) (C : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : 0 < c) :
    0 ≤ pairScale A C X Y c := by
  have hs := energyShortScale_nonneg ha C
  have hl := energyLongScale_nonneg ha
  unfold pairScale
  positivity

private theorem active_pair_polynomial (hN : 2 ≤ N) (hb : 0 < b) (hc : 0 < c)
    (hr : c*b ≤ R) (hRD : R ≤ D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (ha : 0 ≤ A) (hA : lerayDepth D ℓ ≤ A * m N n^4)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hX : P ≤ X * m N n^44) (hY : max Q (π*4/3*P) ≤ Y * m N n^44) (C : ℝ) :
    activePairPrice n D ℓ b R C P Q ≤ pairScale A C X Y c * m N n^((235:ℝ)/4) * b^(-(1/2:ℝ)) := by
  have hm := zero_lt_one.trans_le (adv_m_ge_one hN n)
  have hR := (mul_pos hc hb).trans_le hr
  have hd := hℓR.trans hRD
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hi := energyShortCost_nonneg n C hq (loczMassCost_nonneg D ℓ P hq hK)
  have hg := energyLongCost_nonneg hR hRD hp (loczPeakCost_nonneg hℓ hd hp hK)
  have hs := energyShortScale_nonneg ha C
  have hl := energyLongScale_nonneg ha
  have h₀ := (energyShortCost_scale hN hℓ hd hA C P hq).trans
    (mul_le_mul_of_nonneg_left hY (by positivity))
  have h₁ := (energyLongCost_scale hN hR hRD hℓ hℓR hA hp).trans
    (mul_le_mul_of_nonneg_left hX (by positivity))
  have h₂ := energy_cost_scaled (p := 59) (q := 58) hb hc hr hm hi hg
    (mul_nonneg hs hy) (mul_nonneg hl hx) (h₀.trans_eq (by ring)) (h₁.trans_eq (by ring))
  rw [show ((3:ℝ)*↑(59:ℕ)+↑(58:ℕ))/4 = 235/4 by norm_num] at h₂
  refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 22/7)).trans_eq ?_
  rw [pairScale,Real.rpow_neg hb.le,← Real.sqrt_eq_rpow]
  ring

@[expose] def originalPairScale (T d U p : ℝ) (hκ : κ < 1/4) (ρ : ℝ) :=
  linearFactor (selectionScale T d γ₁) (timeInputCost U 2) p hκ ρ 0 0

private theorem originalPairScale_nonneg (T d : ℝ) (hU : 0 ≤ U)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 ≤ ρ₀) :
    0 ≤ originalPairScale T d U p hκ ρ₀ :=
  linearFactor_nonneg _ (timeInputCost_nonneg hU zero_le_two) hp hκ₀ hκ hρ le_rfl 0

private theorem eventual_original_pair (hT : 0 ≤ T) (hd : 0 < d) (hU : 0 ≤ U)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let b := pace.B N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      η b γ₂ ≤ ℓ →
      2 * totalPairPrice D ℓ b ρ₀ P₀ Q₀ ≤
        originalPairScale T d U p hκ ρ₀ * m N n ^ 48 * b ^ (-stressDecay) := by
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventually_log_selection (pace := pace) hT hd γ₁_pos.le,pace.eventually_cellPrice_small d zero_lt_one,
    eventually_ge_atTop (2:ℕ)] with N hpr hlog hc hN
  intro n k b D ℓ P₀ Q₀ hℓ
  have hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
  have hb := pace.B_pos N n
  have hm := adv_m_ge_one hN n
  have h₀ := wavelength_pos hD k
  have h₁ := pace.B_ge_one N n
  have h₂ := selectionP_bounds hb.le hD h₀ (timeCells (T / spacing b (pace.δ d γ₁ N n))).card
  let I := gridSelection pace T d γ₁ N n ℓ
  let M := pace.ρ N n + pace.cellPrice d N n
  have hM : 0 ≤ M := add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n)
  have hM' : M ≤ 2 := by unfold M; linarith [pace.ρ_le_one N n,hc n]
  have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  have hB := add_nonneg hM (rawBudget_nonneg hU)
  have hW := timeInputCost_nonneg hU zero_le_two
  have h₃ := timeInput_polynomial (i := 0) (j := 0) hm hU hU zero_le_two
    (by simp) (show M ≤ 2*m N n^0 by simpa only [pow_zero,mul_one] using hM')
  have h₄ := band_count_polynomial (r := 0) (M := 0) (N := 0)
    h₀ h₂.2.2 h₂.1 hm h₁ hρ.le hA hB hW hp hκ₀ hκ le_rfl le_rfl
    (hlog n ℓ hℓ) h₃ (by simp) (by simp) none
  have hJ := errorConstant_nonneg hB (le_refl 0)
    (longConstant_nonneg h₁ hA hp hκ₀ hκ hρ I none) 0
  obtain ⟨hP,hQ,_⟩ := hpr n k hℓ
  rw [totalPairPrice,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (pairPrice_public h₁ hρ.le hP hQ hJ)
    (Nat.cast_nonneg (Fintype.card (Bands D ℓ)))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₄ (by positivity)
variable {E : ℝ → ℝ}

@[expose] def localPairScale (E : ℝ → ℝ) (c T U p : ℝ) (hκ : κ < 1/4) :=
  let d := 1+supEnergy E
  let W := timeInputCost U 2
  let A := depthCost d γ₁ γ₂
  let C := √(supEnergy E)/c
  let X := topScale T d γ₁ W p hκ
  let Y := gridPairScale T d γ₁ W p hκ
  pairScale A C X Y (activeSlope E c)

private theorem localPairScale_nonneg (hE : LipEnergy E) (hc : 0 < c) (T : ℝ)
    (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1/4) :
    0 ≤ localPairScale E c T U p hκ := by
  let d := 1+supEnergy E
  have hA := (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have hW := timeInputCost_nonneg hU zero_le_two
  have hX := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ) hW)
    (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  exact pairScale_nonneg hA _ hX (gridPairScale_nonneg T d γ₁ hW p hκ) (activeSlope_pos hE hc)

private theorem eventual_active_pair (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let R := extendedRadius E c b a (η b γ₁) t
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → 2 ≤ energyTime E b a t →
      activePairPrice n D ℓ b R (√(supEnergy E)/c) P₀ Q₀ ≤
        localPairScale E c T U p hκ * m N n^((235:ℝ)/4) * b^(-(1/2:ℝ)) := by
  let d := 1+supEnergy E
  have hd := start_pos hE
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have hA := (depthCost_pos d γ₁_pos.le hγ).le
  have hW := timeInputCost_nonneg hU zero_le_two
  have hx := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ) hW)
    (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  have hy := gridPairScale_nonneg T d γ₁ hW p hκ
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc,eventually_ge_atTop (2:ℕ)] with N hpr hgeo hN
  intro n k t _ b a D ℓ R P₀ Q₀ hℓ hℓ' ht
  obtain ⟨hp₀,hq₀,hX,_,hY,_⟩ := hpr n k hℓ
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hl := wavelength_pos (one_div_pos.mpr (pace.L_pos hd γ₁ N n)) k
  obtain ⟨hq,_,_,hℓR,_⟩ := hgeo n
  have hs := (active_gate_radius ha (η_pos hb γ₁) hq ht c).2
  have hr := (active_radius_step (pace := pace) hE hc N n t ht).trans_eq hs.symm
  have hdepth := lerayDepth_step (pace := pace) hd γ₁_pos.le hγ (adv_m_ge_one hN n) hℓ
  exact active_pair_polynomial hN hb (activeSlope_pos hE hc) hr
    (extendedRadius_box (pace := pace) hE hc hsmall N n t).2.2 hl (hℓR _ hℓ' t)
    hA hdepth hp₀ hq₀ hx hy hX hY _

end CriticalNS.Scale

end Shard_DampedPairScale

section Shard_DampedEnergyGrid

/-!
# Total Energy Contribution of the Local Correction

Provides uniform pointwise-in-time control of both the prior-velocity pairing and the correction self-energy. Margins may be any positive number,
and exponents may be any real number strictly less than 9/100.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Pulse Radial Scale MeasureTheory Set Filter
open scoped Real

variable {E : ℝ → ℝ} {T U c p κ ρ₀ θ ε : ℝ}

private theorem Scale.eventually_real_power_decay {C r : ℝ} (hθ : θ < r)
    (hC : 0 ≤ C) (hε : 0 < ε) (j : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ j * pace.B N n^(-r) < ε * pace.B N n^(-θ) := by
  filter_upwards [pace.polynomial_rpow_lt (sub_pos.mpr hθ) hC j hε] with N h
  intro n
  have hb := pace.B_pos N n
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right (h n) (Real.rpow_pos_of_pos hb (-θ)))
  rw [mul_assoc _ (pace.B N n ^ (-(r-θ))),← Real.rpow_add hb,show -(r-θ) + -θ = -r by ring]

namespace Scheme

private theorem eventual_projected_pair (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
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
      let C := originalPairScale T d U p hκ ρ₀
      let S := localPairScale E c T U p hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {r J : ℝ} {W H : Velocity} {A F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        let v := rescaledVelocity b l (projectVelocity W)
        let u := M.projected (totalVelocity D V)
        LocatedInput n E c a W H →
        PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A →
        TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F G V X Y →
        ∀ t, 2 * |energyPair l (v t) (u t)| ≤
          C * m N n ^ 48 * b ^ (-stressDecay) + 2 * S * m N n ^ ((235 : ℝ) / 4) * b ^ (-(1 / 2 : ℝ)) := by
  have hd := start_pos hE
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc,eventual_original_pair (pace := pace) hT hd hU hp hκ₀ hκ hρ,
    eventual_active_pair (pace := pace) hE hc hsmall hT hU hp hκ₀ hκ] with N hpr hgeo h₀ h₁
  intro n k α β d b a l D hD ℓ P₀ Q₀ R M C S hℓ hℓ' hwin r J W H A F G V X Y v u h g Z t
  obtain ⟨hP,hQ,_⟩ := hpr n k hℓ
  obtain ⟨hq,hδ,_,hℓR,_⟩ := hgeo n
  have hb : 0 < b := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hl := pace.L_pos hd γ₁ N n
  have hi := h.projected_pair g hE hc hsmall hb hl (pace.B_mul_L d γ₁ N n) ha (η_pos hb γ₁)
    hq hδ hbound hwin hP hQ Z t (hℓR ℓ hℓ' t)
  rcases hi with hi|⟨ht,_,hi⟩
  · have hC : 0 ≤ C := originalPairScale_nonneg T d hU hp hκ₀ hκ hρ.le
    have hS : 0 ≤ S := localPairScale_nonneg hE hc T hU p hκ
    have hm := m_nonneg N n
    rw [show energyPair l (v t) (u t) = 0 from hi,abs_zero,mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_left hi zero_le_two).trans ?_
  rw [mul_add]
  refine add_le_add (h₀ n k hℓ) ?_
  exact (mul_le_mul_of_nonneg_left (h₁ n k t hℓ hℓ' ht.le) zero_le_two).trans_eq
    (by rw [mul_assoc,mul_assoc,mul_assoc])

theorem eventual_correction_energy (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀)
    (hθ : θ < stressDecay) (hε : 0 < ε) :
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
      ∀ {r J : ℝ} {W H : Velocity} {A F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        let v := rescaledVelocity b l (projectVelocity W)
        let u := M.projected (totalVelocity D V)
        LocatedInput n E c a W H →
        PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A →
        TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F G V X Y →
        ∀ t, 2 * |energyPair l (v t) (u t)| + physicalEnergy l⁻¹ (u t) ≤ ε * b^(-θ) := by
  let d := 1+supEnergy E
  have hC := originalPairScale_nonneg T d hU hp hκ₀ hκ hρ.le
  have hS := mul_nonneg zero_le_two (localPairScale_nonneg hE hc T hU p hκ)
  have hA := mul_nonneg (projectedEnergyScale_nonneg T d hU p hκ) (sq_nonneg (sqrtBandFactor 0))
  have hε' := half_pos hε
  have hθ' : θ < 1 / 2 := hθ.trans stressDecay_lt_half
  have hθ'' : θ < squareMassDecay := hθ.trans stressDecay_lt_squareMassDecay
  filter_upwards [eventual_projected_pair (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ hρ,
    eventual_projected_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventually_polynomial_decay (pace := pace) hθ hC (half_pos hε') 48,
    eventually_real_power_decay (pace := pace) hθ' hS (half_pos hε') (235/4),
    eventually_polynomial_decay (pace := pace) hθ'' hA hε' 108] with N hpair hnorm h₀ h₁ h₂
  intro n k α β _ b a l D hD ℓ P₀ Q₀ R M hℓ hℓ' hwin r J W H A F G V X Y v u h g Z t
  have hh := hpair n k α β hℓ hℓ' hwin h g Z t
  have hn := (hnorm n k α β hℓ hℓ' hwin Z t).1
  have hf := add_lt_add (add_lt_add (h₀ n) (h₁ n)) (h₂ n)
  rw [← add_mul,← add_mul,add_halves,add_halves] at hf
  rw [← one_div l]
  exact ((add_le_add hh hn).trans_lt hf).le

end Scheme
end CriticalNS

end Shard_DampedEnergyGrid
