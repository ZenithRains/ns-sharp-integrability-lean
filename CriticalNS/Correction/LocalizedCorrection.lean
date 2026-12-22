module

public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Correction.DampedPrefixes
public import CriticalNS.Correction.HarmonicAnnuli
public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Correction.CellCorrections

/-!
# Total Damped Energy Prices, Box Masses, Applied Slope Bounds, and Localized Cutoffs

Monograph chapter `CriticalNS.Correction.LocalizedCorrection` consolidating 15 topological layer sections.
-/

public section
noncomputable section

open CriticalNS.Fourier MeasureTheory Filter Set CriticalNS.Scheme
open scoped RealInnerProductSpace Real FourierTransform Topology NNReal ENNReal

namespace CriticalNS.Damped

open Chart

/-!
## Energy of the Correction Velocity and Physical Gradient

Interpolate the gradient and velocity together on a single band first; across bands use the triangle inequality and exact geometric series,
without assuming that transport preserves the original band.
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {L d ℓ B P Q : ℝ} {f : Slice}

@[expose] def physicalEnergy (L : ℝ) (u : Torus → E) := ∫ x, ‖u x‖^2 ∂boxVolume L⁻¹

theorem physicalEnergy_nonneg (L : ℝ) (u : Torus → E) : 0 ≤ physicalEnergy L u :=
  integral_nonneg fun _ => sq_nonneg _

private theorem sqrt_physicalEnergy_eq {u : Torus → E} (hu : Continuous u) (L : ℝ) :
    √(physicalEnergy L u) = (eLpNorm u 2 (boxVolume L⁻¹)).toReal := by
  rw [physicalEnergy, ← eLpNorm_two_toReal_sq_eq_integral
    (hu.memLp_of_hasCompactSupport (.of_compactSpace _)), Real.sqrt_sq ENNReal.toReal_nonneg]

theorem physicalEnergy_sum {ι : Type} [Fintype ι] {U : ι → Torus → E}
    (h : ∀ i, Continuous (U i)) (L : ℝ) :
    √(physicalEnergy L (∑ i, U i)) ≤ ∑ i, √(physicalEnergy L (U i)) := by
  have ht : Continuous (∑ i, U i) :=
    (continuous_finsetSum _ fun i _ => h i).congr fun x => (Finset.sum_apply x _ _).symm
  simp_rw [sqrt_physicalEnergy_eq ht, sqrt_physicalEnergy_eq (h _)]
  exact eLpNorm_toReal_sum_le _ (by norm_num) fun i _ => (h i).memLp_of_hasCompactSupport (.of_compactSpace _)

theorem VelocityBounds.energy (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    physicalEnergy L f + d^2 * physicalEnergy L (spatialGradient L f) ≤
      P * Q * (1/(B*d)) * sigma d := by
  let C := P * Scale.τ B * (d^3)⁻¹
  have hC : 0 ≤ C := by positivity
  have hi : Integrable (fun x => ‖f x‖^2) (boxVolume L⁻¹) :=
    (h.smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun x => ‖spatialGradient L f x‖^2) (boxVolume L⁻¹) :=
    ((continuous_spatialGradient L h.smooth).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (jetMass (d/L) 1 (fun j => partialsSlice j f)) (boxVolume L⁻¹) :=
    (continuous_jetMass h.smooth _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [physicalEnergy, physicalEnergy, ← integral_const_mul, ← integral_add hi (hj.const_mul _)]
  refine (integral_mono (hi.add (hj.const_mul _)) (hk.const_mul C) fun x => ?_).trans ?_
  · have htop : ‖f x‖ + d * ‖spatialGradient L f x‖ ≤ C := h.top_point hL hd hB hP x
    have h1 : ‖f x‖^2 + d^2 * ‖spatialGradient L f x‖^2 ≤ C * (‖f x‖ + d * ‖spatialGradient L f x‖) := by
      nlinarith [norm_nonneg (f x), show 0 ≤ d * ‖spatialGradient L f x‖ by positivity]
    refine h1.trans ?_
    rw [jetMass_physical L hd.le]; gcongr; exact norm_gradient_le_sum _ _ _
  · rw [integral_const_mul, integral_jetMass_one hL hd.le h.smooth]
    calc C * (physicalL1 L f + d * directionalMass L f)
        ≤ C * (Q * (√B * d^2 * sigma d)) := by gcongr; exact h.one_mass hL hd hQ
      _ = P * Q * (1/(B*d)) * sigma d := by have := Real.sqrt_pos.mpr hB; unfold C Scale.τ; field_simp

private theorem sum_energy_bound (hB : 0 < B) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ)
    {C : ℝ} (hC : 0 ≤ C) {U : Bands L ℓ → Torus → E} (hU : ∀ w, Continuous (U w))
    (h : ∀ w, physicalEnergy L (U w) ≤ C * (1/(B*(wavelength L w)^(2*j+1)))) :
    physicalEnergy L (∑ w, U w) ≤ C * (sqrtBandFactor j)^2 * (1/(B*ℓ^(2*j+1))) := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((physicalEnergy_sum hU L).trans <|
    (Finset.sum_le_sum (f := fun w => √(physicalEnergy L (U w)))
      (g := fun w => √C * √(1/(B*(wavelength L w)^(2*j+1)))) fun w _ => by
        rw [← Real.sqrt_mul hC]; gcongr; exact h w).trans_eq (Finset.mul_sum ..).symm) 2
  rw [Real.sq_sqrt (physicalEnergy_nonneg _ _), mul_pow, Real.sq_sqrt hC] at hs
  rw [mul_assoc]
  exact hs.trans (by gcongr; exact sum_sqrt_bands_sq hB hL hℓ j)

theorem spatialGradient_sum {ι : Type} [Fintype ι] {U : ι → Slice}
    (h : ∀ i, SmoothSlice (U i)) (L : ℝ) :
    spatialGradient L (∑ i, U i) = ∑ i, spatialGradient L (U i) := by
  funext x; apply PiLp.ext; intro j
  rw [spatialGradient_apply, partialSlice_sum h, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  exact (map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => Vec) j)
    (fun i => spatialGradient L (U i) x) _).symm

private theorem VelocityBounds.sum_energy (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) {U : Bands L ℓ → Slice}
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) :
    physicalEnergy L (∑ w, U w) ≤ P * Q * (sqrtBandFactor 0)^2 * (1/(B*ℓ)) ∧
    physicalEnergy L (spatialGradient L (∑ w, U w)) ≤ P * Q * (sqrtBandFactor 1)^2 * (1/(B*ℓ^3)) := by
  have ht (w : Bands L ℓ) : physicalEnergy L (U w) +
      (wavelength L w)^2 * physicalEnergy L (spatialGradient L (U w)) ≤
      P * Q * (1/(B*wavelength L w)) :=
    ((h w).energy hL (wavelength_pos hL w) hB hP hQ).trans
      (mul_le_of_le_one_right (by have := wavelength_pos hL w; positivity) (sigma_le_one _))
  rw [spatialGradient_sum fun w => (h w).smooth]
  refine ⟨by
      simpa using sum_energy_bound hB hL hℓ 0 (by positivity) (U := U)
        (fun w => (h w).smooth.continuous) fun w => by
          have := physicalEnergy_nonneg L (spatialGradient L (U w))
          simpa only [mul_zero, zero_add, pow_one] using
            (by nlinarith [ht w, sq_nonneg (wavelength L w)] : physicalEnergy L (U w) ≤ P * Q * (1/(B*wavelength L w))),
    sum_energy_bound hB hL hℓ 1 (by positivity) (fun w => continuous_spatialGradient L (h w).smooth) fun w => by
      have := wavelength_pos hL w
      rw [show P * Q * (1 / (B * wavelength L w ^ (2 * 1 + 1))) =
        P * Q * (1 / (B * wavelength L w)) / wavelength L w ^ 2 by field_simp,
        le_div_iff₀ (by positivity), mul_comm]
      exact (le_add_of_nonneg_left (physicalEnergy_nonneg _ _)).trans (ht w)⟩

theorem physicalEnergy_square (L : ℝ) (f : Slice) :
    tensorMass (boxVolume L⁻¹) (outerTensor f f) = physicalEnergy L f := by
  simp only [tensorMass, physicalEnergy, norm_outerTensor, sq]

theorem physicalEnergy_div (hL : 0 < L) (hf : SmoothSlice f) (hz : divergenceX f = 0) :
    physicalL1 L (physicalDiv L (outerTensor f f)) ≤
      √(physicalEnergy L f) * √(physicalEnergy L (spatialGradient L f)) := by
  have hg := continuous_spatialGradient L hf
  rw [physicalL1_boxVolume hL, physicalDiv_outer hf hf hz,
    sqrt_physicalEnergy_eq hf.continuous, sqrt_physicalEnergy_eq hg]
  exact (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((hf.continuous.norm.mul hg.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall (norm_advection L f f))).trans <|
    integral_norm_mul_le_eLpNorm_two
      (hf.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
      (hg.memLp_of_hasCompactSupport (.of_compactSpace _))

/-! Divergence-freeness reduces the divergence of the quadratic term to a single gradient cost. -/
theorem VelocityBounds.quadratic (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) {U : Bands L ℓ → Slice}
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) :
    let z := ∑ w, U w
    tensorMass (boxVolume L⁻¹) (outerTensor z z) ≤ P * Q * (sqrtBandFactor 0)^2 * (1/(B*ℓ)) ∧
    physicalL1 L (physicalDiv L (outerTensor z z)) ≤
      P * Q * sqrtBandFactor 0 * sqrtBandFactor 1 * (1/(B*ℓ^2)) := by
  obtain ⟨he, hg⟩ := VelocityBounds.sum_energy hL hℓ hB hP hQ h
  have hz : divergenceX (∑ w, U w) = 0 := by
    rw [divergenceX_sum fun w => (h w).smooth]; exact Finset.sum_eq_zero fun w _ => (h w).solenoidal
  refine ⟨(physicalEnergy_square L _).trans_le he,
    (physicalEnergy_div hL (smoothSlice_sum _ fun w _ => (h w).smooth) hz).trans ?_⟩
  have := sqrtBandFactor_pos 0; have := sqrtBandFactor_pos 1
  have hze := physicalEnergy_nonneg L (∑ w, U w)
  have hge := physicalEnergy_nonneg L (spatialGradient L (∑ w, U w))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hze, Real.sq_sqrt hge]
  calc physicalEnergy L (∑ w, U w) * physicalEnergy L (spatialGradient L (∑ w, U w))
      ≤ (P * Q * (sqrtBandFactor 0)^2 * (1/(B*ℓ))) *
          (P * Q * (sqrtBandFactor 1)^2 * (1/(B*ℓ^3))) := by gcongr
    _ = _ := by field_simp

end

/-!
## Full-Band Velocity and Derivative Costs

Combine gradient and velocity in a single bandwise bound first, then apply the minimum wavelength and geometric series.
First- and second-order masses enter only once in the same second-derivative sum, retaining the band count.
-/

section

variable {L ℓ B P Q : ℝ} {U : Bands L ℓ → Slice}

private theorem VelocityBounds.sum_top (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B) (hP : 0 ≤ P)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) (x : Torus) :
    let z := ∑ w, U w
    ‖z x‖ + ℓ * ‖spatialGradient L z x‖ ≤ P * Scale.τ B * (inverseBandFactor 3 * (ℓ^3)⁻¹) := by
  dsimp only
  rw [spatialGradient_sum fun w => (h w).smooth, Finset.sum_apply, Finset.sum_apply]
  refine (by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; gcongr <;> exact norm_sum_le _ _ :
    _ ≤ ∑ w, (‖U w x‖ + ℓ * ‖spatialGradient L (U w) x‖)).trans ?_
  refine (Finset.sum_le_sum fun w _ =>
    le_trans (by gcongr; exact (mem_retained hℓ).mp w.property)
      ((h w).top_point hL (wavelength_pos hL w) hB hP x)).trans ?_
  rw [← Finset.mul_sum]; gcongr; exact sum_inv_bands hL hℓ (by decide)

private theorem VelocityBounds.sum_gradient (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B) (hP : 0 ≤ P)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) (x : Torus) :
    ‖spatialGradient L (∑ w, U w) x‖ ≤ P * Scale.τ B * (inverseBandFactor 4 * (ℓ^4)⁻¹) := by
  rw [spatialGradient_sum fun w => (h w).smooth, Finset.sum_apply]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun w _ =>
    (h w).gradient hL (wavelength_pos hL w) hB hP x).trans ?_
  rw [← Finset.mul_sum]; gcongr; exact sum_inv_bands hL hℓ (by decide)

private theorem VelocityBounds.derivatives_mass (hL : 0 < L) (hQ : 0 ≤ Q)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) :
    let z := ∑ w, U w
    directionalMass L z + physicalL1 L (physicalLaplace L z) ≤
      Fintype.card (Bands L ℓ) * (Q * √B) := by
  have hs (w) := (h w).smooth
  have hd : directionalMass L (∑ w, U w) ≤ ∑ w, directionalMass L (U w) := by
    simp only [directionalMass, physicalDiff, partialSlice_sum hs, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ =>
      Fourier.physicalL1_sum_le hL fun i => (smooth_physicalDiff (hs i) L j).integrable
  have hl : physicalL1 L (physicalLaplace L (∑ w, U w)) ≤ ∑ w, physicalL1 L (physicalLaplace L (U w)) := by
    rw [physicalLaplace_sum hs]
    exact Fourier.physicalL1_sum_le hL fun i => (smooth_physicalLaplace (hs i) L).integrable
  refine (by gcongr : _ + _ ≤ ∑ w, directionalMass L (U w) + ∑ w, physicalL1 L (physicalLaplace L (U w))).trans ?_
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum fun w _ => (h w).derivative_mass hL (wavelength_pos hL w) hQ).trans_eq (by simp)

end

end CriticalNS.Damped

namespace CriticalNS.Fourier

/-!
## Localized Bounds

Bounds required for a single localized band, with physical scale h, peak P, and mass M,
without assuming that localization preserves spectral localization.
-/

open Damped Chart

structure LocalizedBounds (D h P M : ℝ) (u : Slice) : Prop where
  smooth : SmoothSlice u
  mean : (∫ x, u x ∂dx) = 0
  solenoidal : divergenceX u = 0
  value : ∀ x, ‖u x‖ ≤ P
  gradient : ∀ x, ‖spatialGradient D u x‖ ≤ P/h
  mass : physicalL1 D u ≤ M
  gradientMass : (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹) ≤ M/h
  laplace : physicalL1 D (physicalLaplace D u) ≤ M/h^2

variable {D h P M : ℝ} {u : Slice}

theorem LocalizedBounds.mass_nonneg (H : LocalizedBounds D h P M u) (hD : 0 < D) : 0 ≤ M :=
  (physicalL1_nonneg hD _).trans H.mass

theorem LocalizedBounds.mono (H : LocalizedBounds D h P M u) (hh : 0 < h)
    {P' M' : ℝ} (hp : P ≤ P') (hm : M ≤ M') : LocalizedBounds D h P' M' u where
  smooth := H.smooth
  mean := H.mean
  solenoidal := H.solenoidal
  value x := (H.value x).trans hp
  gradient x := (H.gradient x).trans (by gcongr)
  mass := H.mass.trans hm
  gradientMass := H.gradientMass.trans (by gcongr)
  laplace := H.laplace.trans (by gcongr)

theorem LocalizedBounds.smul_scaled (H : LocalizedBounds D h P M u) (a : ℝ) :
    LocalizedBounds D h (|a| * P) (|a| * M) (a • u) where
  smooth := H.smooth.smul _
  mean := by simp only [Pi.smul_apply, integral_smul, H.mean, smul_zero]
  solenoidal := by ext x; simp [divergenceX_smul H.smooth, H.solenoidal]
  value x := by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]; gcongr; exact H.value x
  gradient x := by
    rw [Pulse.spatialGradient_smul H.smooth, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    gcongr; exact H.gradient x
  mass := by
    rw [physicalL1_smul, mul_comm (D^3) |a|, mul_assoc, ← physicalL1]; gcongr; exact H.mass
  gradientMass := by
    simp only [Pulse.spatialGradient_smul H.smooth, norm_smul, Real.norm_eq_abs, integral_const_mul]
    rw [mul_div_assoc]; gcongr; exact H.gradientMass
  laplace := by
    rw [show physicalLaplace D (a • u) = a • physicalLaplace D u by
          rw [physicalLaplace, laplacianSlice_smul H.smooth, smul_comm, physicalLaplace],
      physicalL1_smul, mul_comm (D^3) |a|, mul_assoc, ← physicalL1, mul_div_assoc]
    gcongr; exact H.laplace

theorem LocalizedBounds.smul (H : LocalizedBounds D h P M u) (hD : 0 < D) (hh : 0 < h)
    {a : ℝ} (ha : |a| ≤ 1) : LocalizedBounds D h P M (a • u) :=
  (H.smul_scaled a).mono hh (mul_le_of_le_one_left ((norm_nonneg _).trans (H.value 0)) ha)
    (mul_le_of_le_one_left (H.mass_nonneg hD) ha)

private theorem physicalEnergy_le_peak_mass {E : Type*} [NormedAddCommGroup E] {v : Torus → E}
    (hv : Continuous v) (hp : ∀ x, ‖v x‖ ≤ P) (hm : (∫ x, ‖v x‖ ∂boxVolume D⁻¹) ≤ M) :
    physicalEnergy D v ≤ P * M := by
  have hP : 0 ≤ P := (norm_nonneg _).trans (hp 0)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hv.norm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul P)
    (.of_forall fun x => by dsimp only; rw [sq]; gcongr; exact hp x)).trans ?_
  rw [integral_const_mul]; gcongr

theorem LocalizedBounds.energy (H : LocalizedBounds D h P M u) (hD : 0 < D) :
    physicalEnergy D u ≤ P * M :=
  physicalEnergy_le_peak_mass H.smooth.continuous H.value ((physicalL1_boxVolume hD _).symm.le.trans H.mass)

end CriticalNS.Fourier

namespace CriticalNS.Scheme

/-!
## Radius Mass

Interior-ball mass of the old velocity: retain the true volume of an arbitrary set before substituting the three-dimensional ball volume and instantaneous energy.
-/

open Chart Damped Scale Metric Rotations
variable {D R b a c t : ℝ} {u : Slice} {E : ℝ → ℝ}

theorem box_ball (hD : 0 < D) (hR : 0 ≤ R) (hs : R / D < 1/2) (x : Torus) :
    (boxVolume D⁻¹).real {z | flatDist z x ≤ R / D} = R^3 * (π * 4 / 3) := by
  rw [boxVolume, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
    flatBall_volume_eq x hs, Measure.addHaar_real_closedBall volume _ (by positivity),
    finrank_euclideanSpace_fin, Hill.ball_volume]; field_simp

theorem energy_radius_eq (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (a t : ℝ) :
    energyTime E b a t = √(E (timeUnit b (a/b)*t)) / (c*b) * shellRadius E c b a t := by
  rw [energyTime, shellRadius, div_mul_eq_mul_div, ← mul_assoc,
    mul_comm _ (c * _), mul_assoc, ← sq, Real.sq_sqrt (he _)]
  by_cases ha : a = 0; · simp [ha]
  field_simp

theorem physicalEnergy_eq (hD : 0 < D) (u : Slice) :
    physicalEnergy D u = D^3 * ∫ z, ‖u z‖^2 ∂dx := by
  rw [physicalEnergy, integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv]

theorem vradius {A : ℝ} (hD : 0 < D) (hR : 0 < R) (hs : R/D < 1/2)
    (hu : Continuous u) (hA : 0 ≤ A) (he : physicalEnergy D u ≤ A * R) :
    (∫ z in {z | flatDist z 0 ≤ R/D}, ‖u z‖ ∂boxVolume D⁻¹) ≤ √(π * 4 / 3 * A) * R^2 := by
  let μ := boxVolume D⁻¹; let s := {z : Torus | flatDist z 0 ≤ R / D}
  have hu2 : MemLp u 2 μ := hu.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h1 : (eLpNorm (fun _ : Torus => (1 : ℝ)) 2 (μ.restrict s)).toReal = √(R^3 * (π * 4 / 3)) := by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, eLpNorm_two_toReal_sq_eq_integral (memLp_const 1)]
    simpa [setIntegral_const] using congrArg Real.sqrt (box_ball hD hR.le hs 0)
  have h2 : (eLpNorm u 2 (μ.restrict s)).toReal ≤ √(A * R) :=
    (ENNReal.toReal_mono hu2.eLpNorm_ne_top (eLpNorm_mono_measure u Measure.restrict_le_self)).trans <| by
      rw [← Real.sqrt_sq ENNReal.toReal_nonneg, eLpNorm_two_toReal_sq_eq_integral hu2]; exact Real.sqrt_le_sqrt he
  have hcs := integral_norm_mul_le_eLpNorm_two (memLp_const (1 : ℝ)) (hu2.restrict s)
  simp only [norm_one, one_mul, h1] at hcs
  refine hcs.trans ((by gcongr : _ ≤ √(R^3 * (π * 4 / 3)) * √(A * R)).trans_eq ?_)
  rw [← Real.sqrt_mul (by positivity), show R^3 * (π*4/3) * (A*R) = π*4/3*A*(R^2)^2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg _)]

end CriticalNS.Scheme

namespace CriticalNS.Damped

/-!
## Pointwise-in-Time Estimates for the Temporal Correction

The potential and error on each band may come from an arbitrary construction. The squared sums of velocity and gradient are summed geometrically in wavelength
without assuming orthogonality across evolved bands; pairing bounds use only the Laplacian mass of the old velocity.
-/

variable [CriticalNS.Scale.Exponents]
open Chart
variable {L ℓ B ρ P Q K t : ℝ} {v : Velocity} {V E : Bands L ℓ → Velocity}

@[expose] def squareMass (B ℓ P Q : ℝ) := P * Q * (sqrtBandFactor 0)^2 * (1/(B*ℓ))

@[expose] def squareForce (B ℓ P Q : ℝ) :=
  P * Q * sqrtBandFactor 0 * sqrtBandFactor 1 * (1/(B*ℓ^2))

@[expose] def totalMassPrice (L ℓ B ρ P Q K : ℝ) :=
  squareMass B ℓ P Q + Fintype.card (Bands L ℓ) * bandStressPrice B ρ P Q K

@[expose] def totalForcePrice (L ℓ B ρ P Q K : ℝ) :=
  squareForce B ℓ P Q + Fintype.card (Bands L ℓ) * bandForcePrice B ρ P Q K

@[expose] def totalPairPrice (L ℓ B ρ P Q : ℝ) :=
  Fintype.card (Bands L ℓ) * bandPairPrice B ρ P Q

structure TotalBounds (L ℓ B ρ P Q K : ℝ) (u z : Slice) (R : TensorField) : Prop where
  smooth : SmoothSlice z
  mean : (∫ x, z x ∂dx) = 0
  solenoidal : divergenceX z = 0
  stress : StressPrice L R (totalMassPrice L ℓ B ρ P Q K) (totalForcePrice L ℓ B ρ P Q K)
  pair : |∫ x, ⟪u x,z x⟫ ∂boxVolume L⁻¹| ≤ totalPairPrice L ℓ B ρ P Q
  energy : physicalEnergy L z ≤ squareMass B ℓ P Q
  gradient : physicalEnergy L (spatialGradient L z) ≤
    P * Q * (sqrtBandFactor 1)^2 * (1/(B*ℓ^3))
  top : ∀ x, ‖z x‖ + ℓ * ‖spatialGradient L z x‖ ≤
    P * Scale.τ B * (inverseBandFactor 3 * (ℓ^3)⁻¹)
  slope : ∀ x, ‖spatialGradient L z x‖ ≤ P * Scale.τ B * (inverseBandFactor 4 * (ℓ^4)⁻¹)
  derivative : directionalMass L z + physicalL1 L (physicalLaplace L z) ≤
    Fintype.card (Bands L ℓ) * (Q * √B)

@[expose] def radii (L ℓ B : ℝ) (w : Bands L ℓ) := coarseRadius B (wavelength L w)

structure BandPrices (L ℓ B P Q K : ℝ) (V E : Bands L ℓ → Velocity) (t : ℝ) : Prop where
  potential : ∀ w : Bands L ℓ, PotentialBounds L (wavelength L w) B P Q (V w t)
  smooth : ∀ w, SmoothSlice (E w t)
  error : ∀ w : Bands L ℓ,
    let d := wavelength L w
    sliceNorm L d 1 1 (E w t) ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorDecay)) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 (E w t) ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorForceDecay))

theorem BandPrices.velocity (h : BandPrices L ℓ B P Q K V E t) (hL : 0 < L) (w : Bands L ℓ) :
    VelocityBounds L (wavelength L w) B P Q (physicalCurl L (V w t)) :=
  (h.potential w).curl (wavelength_pos hL w)

theorem BandPrices.total (h : BandPrices L ℓ B P Q K V E t)
    (hL : 0 < L) (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hu : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hdiv : divergenceX (v t) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    TotalBounds L ℓ B ρ P Q K (v t) (totalVelocity L V t)
      (totalStress L (radii L ℓ B) v V E t) := by
  have hb : 0 < B := by linarith
  have hℓ' : 0 < ℓ := (by positivity : 0 < B ^ (-Scale.γ₂)).trans_le hℓ
  have hmem (w : Bands L ℓ) := hℓ.trans ((mem_retained hℓ').mp w.property)
  have hv := h.velocity hL; have hs (w) := (h.potential w).smooth; have ht := smooth_totalVelocity L hs
  obtain ⟨he, hg⟩ := VelocityBounds.sum_energy hL hℓ' hb hP hQ hv
  refine ⟨ht, totalVelocity_mean L hs, totalVelocity_solenoidal L hs, ?_, ?_, he, hg,
    VelocityBounds.sum_top hL hℓ' hb hP hv, VelocityBounds.sum_gradient hL hℓ' hb hP hv,
    VelocityBounds.derivatives_mass hL hQ hv⟩
  · have hq := VelocityBounds.quadratic hL hℓ' hb hP hQ hv
    exact StressPrice.add hL ⟨smooth_outerTensor ht ht, hq.1, hq.2⟩ <| StressPrice.sum hL fun w =>
      (h.potential w).stress hL hB (hmem w) hρ hP hQ hK hu hm hdiv hΔ (h.smooth w) (h.error w).1 (h.error w).2
  · simp only [totalVelocity, Finset.sum_apply, inner_sum]
    rw [integral_finsetSum _ fun w _ =>
      integrable_inner_continuous hu.continuous (smooth_integrable_finite (smooth_physicalCurl (hs w) L))]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun w _ =>
      (h.potential w).energy_pair hL hB (hmem w) hρ hP hQ hu hm hdiv hΔ).trans_eq (by simp [totalPairPrice])

end CriticalNS.Damped

namespace CriticalNS.Fourier

/-!
## Localized Sum

Bandwise estimates and totals for the localized correction. Interpolate on each single band first, retaining actual band weights;
summation requires no orthogonality, and the L² and pointwise bounds carry no extra band-count factor.
-/

open Chart Scale Damped
variable {D ℓ R b d P M : ℝ} {u : Slice} {U : Bands D ℓ → Slice}

abbrev LocalizedBand (D R b d P M : ℝ) (u : Slice) :=
  LocalizedBounds D (min d R) (P * bandPeak b d) (M * localMass b R d) u

theorem local_energy_sum (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 1 ≤ b) (hr : 1 ≤ R)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (h : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P M (U w)) :
    physicalEnergy D (∑ w, U w) ≤ P*M * (sqrtBandFactor 0)^2 * (1/(b*ℓ)) ∧
    physicalEnergy D (spatialGradient D (∑ w, U w)) ≤ P*M * (sqrtBandFactor 1)^2 * (1/(b*ℓ^3)) := by
  have hb' : 0 < b := by linarith
  rw [spatialGradient_sum fun w => (h w).smooth]
  refine ⟨by
      simpa using sum_energy_bound hb' hD hℓ 0 (by positivity) (U := U)
        (fun w => (h w).smooth.continuous) fun w => by
          have := (localMass_energy hb hr (wavelength_pos hD w)).1
          simpa only [mul_zero, zero_add, pow_one] using
            ((h w).energy hD).trans (by rw [mul_mul_mul_comm]; gcongr),
    sum_energy_bound hb' hD hℓ 1 (by positivity) (fun w => continuous_spatialGradient D (h w).smooth) fun w => by
      have := (localMass_energy hb hr (wavelength_pos hD w)).2
      refine ((physicalEnergy_le_peak_mass (continuous_spatialGradient D (h w).smooth)
        (h w).gradient (h w).gradientMass).trans_eq
        (by rw [div_mul_div_comm, ← sq, mul_mul_mul_comm, mul_div_assoc])).trans ?_
      gcongr⟩

theorem local_top_sum (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 0 < b) (hr : ℓ ≤ R)
    (hp : 0 ≤ P) (h : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P M (U w)) (x : Torus) :
    let z := ∑ w, U w
    let T := P * τ b * (inverseBandFactor 3 * (ℓ^3)⁻¹)
    ‖z x‖ ≤ T ∧ ℓ * ‖spatialGradient D z x‖ ≤ T := by
  intro z T
  have H : (∑ w : Bands D ℓ, P * bandPeak b (wavelength D w)) ≤ T := by
    simp only [bandPeak, div_eq_mul_inv, ← mul_assoc, ← Finset.mul_sum]
    unfold T; gcongr; exact sum_inv_bands hD hℓ (by decide)
  unfold z
  rw [spatialGradient_sum fun w => (h w).smooth, Finset.sum_apply, Finset.sum_apply]
  refine ⟨(norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => (h w).value x).trans H),
    (by rw [← Finset.mul_sum]; gcongr; exact norm_sum_le _ _ :
      _ ≤ ∑ w, ℓ * ‖spatialGradient D (U w) x‖).trans ((Finset.sum_le_sum fun w _ => ?_).trans H)⟩
  have hh : ℓ ≤ min (wavelength D w) R := le_min ((mem_retained hℓ).mp w.property) hr
  exact (by gcongr : ℓ * _ ≤ min (wavelength D w) R * _).trans <| by
    rw [mul_comm]; exact (le_div_iff₀ (hℓ.trans_le hh)).mp ((h w).gradient x)

end CriticalNS.Fourier

namespace CriticalNS

/-!
## Physical Masses of Derivatives on a Ball

Here r is the unit-torus radius; setting r = R/D gives ball volume (4π/3) R³.
Local estimates first retain the minimum of global mass and peak-times-volume before passing to a uniform constant.
-/

open Damped Chart Scale
variable {D R d B P Q r s : ℝ} {u v : Slice}

namespace Fourier

@[expose] def localBoxMass (D r : ℝ) (u : Slice) : ℝ :=
  ∫ x in {x | flatDist x 0 ≤ r}, ‖u x‖ ∂boxVolume D⁻¹

theorem localBoxMass_nonneg (D r : ℝ) (u : Slice) : 0 ≤ localBoxMass D r u :=
  integral_nonneg fun _ => norm_nonneg _

theorem localBoxMass_le (hD : 0 < D) (hu : SmoothSlice u) (r : ℝ) :
    localBoxMass D r u ≤ physicalL1 D u := by
  rw [physicalL1_boxVolume hD]
  exact setIntegral_le_integral (smooth_integrable_finite hu).norm (.of_forall fun _ => norm_nonneg _)

theorem localBoxMass_smul (D r c : ℝ) (u : Slice) :
    localBoxMass D r (c • u) = |c| * localBoxMass D r u := by
  simp only [localBoxMass, Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul]

theorem physicalL1_le_localBoxMass (hD : 0 < D) (hu : SmoothSlice u)
    (hv : ∀ x, r < flatDist x 0 → v x = 0) (h : ∀ x, ‖v x‖ ≤ P * ‖u x‖) :
    physicalL1 D v ≤ P * localBoxMass D r u := by
  rw [physicalL1_boxVolume hD, localBoxMass, ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x : Torus | flatDist x 0 ≤ r})
      fun x hx => by rw [hv x (lt_of_not_ge hx), norm_zero]]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((smooth_integrable_finite hu).norm.const_mul P) (.of_forall h)

end Fourier

namespace Damped

private theorem physicalPartial_le_jetMass (D : ℝ) (hd : 0 ≤ d) (u : Slice)
    {k : ℕ} (l : List Axis) (hl : l.length ≤ k) (x : Torus) :
    d^l.length * ‖physicalPartial D l u x‖ ≤
      jetMass (d/D) k (fun i => partialsSlice i u) x := by
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => norm_nonneg _) (mem_words.mpr hl))
  rw [physicalPartial, Pi.smul_apply, div_pow, div_eq_mul_inv, mul_smul, norm_smul (d^l.length),
    Real.norm_of_nonneg (by positivity)]

namespace VelocityBounds

private theorem physicalPartial_point (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (l : List Axis) (hl : l.length ≤ 2) (x : Torus) :
    ‖physicalPartial D l u x‖ ≤ P * bandPeak B d / d^l.length := by
  rw [le_div_iff₀ (by positivity), mul_comm, bandPeak, div_eq_mul_inv, ← mul_assoc]
  exact (physicalPartial_le_jetMass D hd.le u l hl x).trans
    (jetMass_le_top hD hd.le h.smooth (by positivity) h.top x)

theorem localBox_exact (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R/D < 1/2)
    (l : List Axis) (hl : l.length ≤ 2) :
    localBoxMass D (R/D) (physicalPartial D l u) ≤
      min (Q * bandMass B d) (π*4/3*P * (R^3 * bandPeak B d)) / d^l.length := by
  rw [le_div_iff₀ (by positivity)]
  refine le_min ?_ ((le_div_iff₀ (by positivity)).mp <|
    (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
      (.of_forall (h.physicalPartial_point hD hd hB hP l hl))).trans_eq <| by
        rw [setIntegral_const, Scheme.box_ball hD hR.le hs, smul_eq_mul]; ring)
  have hj := h.one
  rw [jetMass_box hD hd.le h.smooth, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hj
  refine (by gcongr; exact localBoxMass_le hD ((smooth_partialsSlice h.smooth l).smul _) _ :
    _ ≤ physicalL1 D (physicalPartial D l u) * d ^ l.length).trans ?_
  rw [mul_comm, physicalL1_boxVolume hD, ← integral_const_mul]
  exact (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((continuous_jetMass h.smooth (d/D) 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall (physicalPartial_le_jetMass D hd.le u l hl))).trans hj

theorem localBox (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R/D < 1/2)
    (l : List Axis) (hl : l.length ≤ 2) :
    localBoxMass D (R/D) (physicalPartial D l u) ≤
      max Q (π*4/3*P) * localMass B R d / d^l.length := by
  refine (h.localBox_exact hD hd hB hP hQ hR hs l hl).trans ?_
  have := (bandMass_pos hB hd).le; have := (bandPeak_pos hB hd).le
  rw [localMass, mul_min_of_nonneg _ _ (le_max_of_le_left hQ)]
  gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]

end VelocityBounds
end Damped

end CriticalNS

namespace CriticalNS.Fourier

/-!
## Raw Cut

Second-order cutoff bounds at physical scale h transferred to projection and amplitude correction;
the second-order input enters only the post-projection first-order bound and the logarithm-free Laplacian bound.
-/

open Damped Chart

structure RawCut (D h P M : ℝ) (u : Slice) : Prop where
  smooth : SmoothSlice u
  point : ∀ l : List Axis, l.length ≤ 2 → ∀ x, ‖physicalPartial D l u x‖ ≤ P / h^l.length
  mass : ∀ l : List Axis, l.length ≤ 2 → physicalL1 D (physicalPartial D l u) ≤ M / h^l.length

@[expose] def rawPeakCost (D h : ℝ) := √3 * lerayJetLog D h (√6)
@[expose] def rawMassCost (D h : ℝ) := max 9 (3 * lerayJetLog D h 3)

variable {D h P M : ℝ} {u : Slice}

theorem rawPeakCost_nonneg (hh : 0 < h) (hhD : h ≤ D) : 0 ≤ rawPeakCost D h := by
  have := lerayJetLog_nonneg hh hhD (Real.sqrt_nonneg 6); unfold rawPeakCost; positivity

theorem rawMassCost_nonneg (D h : ℝ) : 0 ≤ rawMassCost D h :=
  le_trans (by norm_num : (0:ℝ) ≤ 9) (le_max_left _ _)

private theorem RawCut.peak_nonneg (H : RawCut D h P M u) : 0 ≤ P := by
  simpa using (norm_nonneg _).trans (H.point [] (by simp) 0)

theorem RawCut.mass_nonneg (H : RawCut D h P M u) (hD : 0 < D) : 0 ≤ M := by
  simpa using (physicalL1_nonneg hD _).trans (H.mass [] (by simp))

theorem RawCut.leray_point (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D)
    (l : List Axis) (hl : l.length ≤ 1) (x : Torus) :
    ‖physicalPartial D l (leray u) x‖ ≤ lerayJetLog D h (√6) * P / h^l.length :=
  (leray_jet_point (V := P / h^(l.length+1)) (hh.trans_le hhD) H.smooth l (H.point l (by omega))
    (fun i => H.point (i::l) (by simp [hl])) x).trans
    (lerayPrice_le_jetLog hh hhD (Real.sqrt_nonneg _) H.peak_nonneg l.length)

theorem RawCut.leray_laplace (H : RawCut D h P M u) (hD : 0 < D) :
    physicalL1 D (physicalLaplace D (leray u)) ≤ 9 * M / h^2 := by
  rw [mul_div_assoc]
  exact laplace_leray_jet_mass hD H.smooth (fun i j => H.mass [i, j] (by simp))

theorem RawCut.project (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D) :
    LocalizedBounds D h (rawPeakCost D h * P) (rawMassCost D h * M) (leray u) := by
  have hD := hh.trans_le hhD; have hp := H.peak_nonneg; have hm := H.mass_nonneg hD
  have hl := lerayJetLog_nonneg hh hhD (by norm_num : (0 : ℝ) ≤ 3)
  have ht := lerayJetLog_nonneg hh hhD (Real.sqrt_nonneg 6)
  have hmass (l : List Axis) (hln : l.length ≤ 1) :
      physicalL1 D (physicalPartial D l (leray u)) ≤ lerayJetLog D h 3 * M / h ^ l.length :=
    (leray_jet_mass (V := M / h ^ (l.length + 1)) hD H.smooth l (H.mass l (by omega))
      fun i => H.mass (i :: l) (by simp [hln])).trans (lerayPrice_le_jetLog hh hhD (by norm_num) hm l.length)
  refine ⟨smooth_leray H.smooth, integral_leray H.smooth, divergenceX_leray H.smooth,
    fun x => (by simpa using H.leray_point hh hhD [] (by simp) x : ‖leray u x‖ ≤ _).trans <| by
      rw [rawPeakCost, mul_assoc]; exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (by norm_num)),
    fun x => by
      rw [rawPeakCost, mul_assoc, mul_div_assoc]; apply norm_spatialGradient_le_columns; intro i
      simpa only [physicalPartial_singleton, List.length_singleton, pow_one] using H.leray_point hh hhD [i] (by simp) x,
    (by simpa using hmass [] (by simp) : physicalL1 D (leray u) ≤ _).trans <|
      le_trans (by nlinarith : _ ≤ 3 * lerayJetLog D h 3 * M) (by gcongr; exact le_max_right _ _),
    (integral_gradient_le D hD (smooth_leray H.smooth)).trans <| le_trans (by
        apply directionalMass_le_columns; intro i
        simpa only [physicalPartial_singleton, List.length_singleton, pow_one] using hmass [i] (by simp))
      (by rw [← mul_div_assoc, ← mul_assoc]; gcongr; exact le_max_right _ _),
    (H.leray_laplace hD).trans (by gcongr; exact le_max_left _ _)⟩

end CriticalNS.Fourier

namespace CriticalNS.Damped

/-!
## Equations and Bounds for the Temporal Correction

Here F is the source to be cancelled, G is the sum of projected ideal cell impulses, and V, H, E are the bandwise
potential, time-derivative representative, and error. Time derivatives and equations are understood in integrated form on the closed interval,
and pointwise bounds include both endpoints.
-/

variable [CriticalNS.Scale.Exponents]
open Chart
variable {L ℓ B ρ P Q K a b : ℝ} {v : Velocity} {F G : ℝ → Residual} {n : ℕ}
  {V H E : Bands L (wavelength L n) → Velocity}

structure TimeCorrection (hL : 0 < L) (n : ℕ) (B ρ P Q K a b : ℝ)
    (v : Velocity) (F G : ℝ → Residual)
    (V H E : Bands L (wavelength L n) → Velocity) : Prop where
  evolution : ∀ w, BandEvolution L (√B)⁻¹ (radii L (wavelength L n) B w) a b v
    (V w) (H w) (E w) (velocitySource hL F G (wavelength L n) w)
  bands : ∀ t ∈ Icc a b, BandPrices L (wavelength L n) B P Q K V E t
  total : ∀ t ∈ Icc a b, TotalBounds L (wavelength L n) B ρ P Q K (v t) (totalVelocity L V t)
    (totalStress L (radii L (wavelength L n) B) v V E t)
  primitive : ∀ l x, TimePrimitive (fun t => partialsSlice l (totalVelocity L V t) x)
    (fun t => partialsSlice l (totalVelocity L H t) x) a b
  equation :
    let R := totalStress L (radii L (wavelength L n) B) v V E
    let hℓ := div_pos (wavelength_pos hL n) hL
    ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ hR : SmoothTensor (R t), ∀ φ : SpatialTest,
        boxPair L φ (rawMomentum L (√B)⁻¹ (v t) (totalVelocity L V t) (totalVelocity L H t)) =
          -lowResidual hℓ (F t) φ - lowResidual hℓ (G t) φ + stressResidual L hR φ

theorem TimeCorrection.of_prices (hv : TransportOn v a b) (hL : 0 < L) (hB : 1 ≤ B)
    (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n) (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hm : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (he : ∀ w, BandEvolution L (√B)⁻¹ (radii L (wavelength L n) B w) a b v
      (V w) (H w) (E w) (velocitySource hL F G (wavelength L n) w))
    (h : ∀ t ∈ Icc a b, BandPrices L (wavelength L n) B P Q K V E t) :
    TimeCorrection hL n B ρ P Q K a b v F G V H E := by
  obtain ⟨_, hp, hq⟩ := BandEvolution.projected hL hv.smooth hF hG he
  exact ⟨he, h, fun t ht => (h t ht).total hL hB hℓ hρ hP hQ hK
    (hv.smooth t ht) (hm t ht) (hv.div t ht) (hΔ t ht), hp, hq⟩

theorem TimeCorrection.zall {hL : 0 < L} (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (w : Bands L (wavelength L n)) {t : ℝ} (ht : t ∈ Icc a b) :
    let d := wavelength L w
    PotentialBounds L d B P Q (V w t) ∧ VelocityBounds L d B P Q (physicalCurl L (V w t)) :=
  ⟨(h.bands t ht).potential w, (h.bands t ht).velocity hL w⟩

variable {hL : 0 < L}

@[expose] def TimeCorrection.residual (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) (t : ℝ) :
    Residual :=
  if ht : t ∈ Icc a b then stressResidual L (h.total t ht).stress.smooth else 0

theorem TimeCorrection.residual_eq (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) {t : ℝ}
    (ht : t ∈ Icc a b) :
    h.residual t = stressResidual L (h.total t ht).stress.smooth := dite_eq_left ht

theorem TimeCorrection.zeq (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) :
    let hℓ := div_pos (wavelength_pos hL n) hL
    let z := totalVelocity L V
    let X := totalVelocity L H
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ φ : SpatialTest,
      boxPair L φ (rawMomentum L (√B)⁻¹ (v t) (z t) (X t)) =
        -lowResidual hℓ (F t) φ - lowResidual hℓ (G t) φ + h.residual t φ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.equation] with t ht ⟨_, he⟩
  rwa [h.residual_eq ht]

end CriticalNS.Damped

namespace CriticalNS.Fourier

/-!
## Physical Local Jet

Rescale from the unit torus to physical units: the D factors from derivatives cancel against the segment length in the adjoint,
while mass rescaling retains the physical volume D³.
-/

section

open Damped Bogovskii Chart

variable {χ : Torus → ℝ} {u : Slice} {D R : ℝ} {K : ℕ → ℝ}

private theorem cutJetCost_rescale (hD : 0 < D) (hR : 0 < R) (K N : ℕ → ℝ) (t : ℝ) (m k : ℕ) :
    cutJetCost (R/D) K (fun b => N b * (D^b * t)) m k = cutJetCost R K N m k * (D^(k+m) * t) := by
  rw [cutJetCost, cutJetCost, ← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [← e, div_pow, show a + b + m = a + m + b by omega, pow_add D (a + m)]; field_simp

private theorem unitLocalCost_rescale (hD : 0 < D) (hR : 0 < R) (K C N : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    unitLocalCost (R/D) K C (fun b => N b * (D^b * t)) k = unitLocalCost R K C N k * (D^k * t) := by
  rw [unitLocalCost, unitLocalCost, add_mul, cutJetCost_rescale hD hR, Nat.add_zero,
    curlJetCost, curlJetCost, ← leibnizSum_mul]
  congr 1; refine leibnizSum_congr fun a b e => ?_
  rw [cutJetCost_rescale hD hR, ← e, div_pow, pow_add D a, pow_succ]; field_simp

private theorem norm_physicalPartial_eq (hD : 0 < D) (l : List Axis) (v : Slice) (x : Torus) :
    ‖physicalPartial D l v x‖ = (D^l.length)⁻¹ * ‖partialsSlice l v x‖ := by
  rw [physicalPartial, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]

private theorem CutJet.physical_point (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hr' : R/D < 1/2) (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length → ∀ x, ‖physicalPartial D b u x‖ ≤ N b.length)
    (x : Torus) :
    ‖physicalPartial D l (unitLocal (div_pos hR hD) χ u) x‖ ≤ unitLocalCost R K curlTopFactor N l.length := by
  have h := H.point (div_pos hR hD) hr' hu l (fun b => N b * (D^b * 1)) (fun b hb y => by
    have := hN b hb y; rw [norm_physicalPartial_eq hD, inv_mul_le_iff₀ (by positivity)] at this
    rwa [mul_one, mul_comm]) x
  rw [unitLocalCost_rescale hD hR, mul_one, mul_comm] at h
  rwa [norm_physicalPartial_eq hD, inv_mul_le_iff₀ (by positivity)]

private theorem CutJet.physical_mass (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hr' : R/D < 1/2) (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length → localBoxMass D (R/D) (physicalPartial D b u) ≤ N b.length) :
    physicalL1 D (physicalPartial D l (unitLocal (div_pos hR hD) χ u)) ≤
      unitLocalCost R K curlMassFactor N l.length := by
  have h := H.mass (div_pos hR hD) hr' hu l (fun b => N b * (D^b * (D^3)⁻¹)) fun b hb => by
    have hb' := hN b hb
    rw [physicalPartial, localBoxMass_smul, abs_of_pos (by positivity), localBoxMass, boxVolume,
      Measure.restrict_smul, integral_smul_measure, inv_pow, inv_inv, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, mul_left_comm, ← le_div_iff₀' (by positivity), inv_mul_le_iff₀ (by positivity)] at hb'
    exact hb'.trans_eq (by ring)
  rw [unitLocalCost_rescale hD hR, sliceMass] at h
  simp only [physicalL1, norm_physicalPartial_eq hD, integral_const_mul]
  rw [← le_div_iff₀' (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

end

/-!
## Raw Cut Scale

The projection cost may be deferred and uniformized to the lowest wavelength, while the derivative scale keeps each band's own h.
-/

section

variable {D h ℓ P M : ℝ} {u : Slice}

private theorem lerayJetLog_antitone (hD : 0 < D) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (c : ℝ) :
    lerayJetLog D h c ≤ lerayJetLog D ℓ c := by
  have := hℓ.trans_le hℓh; have := lerayBandCost_nonneg
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold lerayJetLog; gcongr

theorem rawPeakCost_antitone (hD : 0 < D) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) :
    rawPeakCost D h ≤ rawPeakCost D ℓ := by
  unfold rawPeakCost; gcongr; exact lerayJetLog_antitone hD hℓ hℓh _

theorem RawCut.project_minimum_smul (H : RawCut D h P M u)
    (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (hhD : h ≤ D) {a : ℝ} (ha : |a| ≤ 1) :
    LocalizedBounds D h (rawPeakCost D ℓ * P) (rawMassCost D ℓ * M) (a • leray u) := by
  have hh := hℓ.trans_le hℓh; have hD := hh.trans_le hhD
  have hp := H.peak_nonneg; have hm := H.mass_nonneg hD
  have hpeak := rawPeakCost_antitone hD hℓ hℓh
  have hlog := lerayJetLog_antitone hD hℓ hℓh 3
  refine ((H.project hh hhD).mono hh (by gcongr) ?_).smul hD hh ha
  unfold rawMassCost; gcongr

end

end CriticalNS.Fourier

namespace CriticalNS.Damped

open Chart

/-!
## From Joint Selection to Temporal Correction

The discrete input Y and distributional input Z arise from the same option family. Time windows may vary by band;
the only parameters entering constants are the variation factor and the two cutoff-error coefficients, both of which vanish when untruncated.
-/

section

variable {o q : ℤ} {L ℓ B A U ρ p c a b M N : ℝ} {v : Velocity}
  {s : ℤ → ℝ} {F G : ℝ → Residual} {n : ℕ}
  {Z : ↥(Finset.Ico o q) → ℝ → Residual} {hc : c < 1/4}

section
variable [CriticalNS.Scale.Exponents]

@[expose] def appliedPotential (hL : 0 < L) (v : Velocity) (a b : ℝ) (s : ℤ → ℝ)
    (Y : Bands L ℓ → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) : Velocity :=
  correctedPotential (wavelength_pos hL w) hL (radii L ℓ B w) v a b s (timeWeights (T w) s)
    (Y w) hZ

@[expose] def appliedSlope (hL : 0 < L) (B : ℝ) (v : Velocity) (a b : ℝ) (s : ℤ → ℝ)
    (Y : Bands L ℓ → ℤ → ℝ → Slice) (Z : ↥(Finset.Ico o q) → ℝ → Residual)
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) : Velocity :=
  correctedSlope (wavelength_pos hL w) hL (√B)⁻¹ (radii L ℓ B w) v a b s (timeWeights (T w) s)
    (Y w) Z

@[expose] def appliedError (hL : 0 < L) (v : Velocity) (a b : ℝ) (s : ℤ → ℝ)
    (Y : Bands L ℓ → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) : Velocity :=
  potentialError (wavelength_pos hL w) hL (√B)⁻¹ (radii L ℓ B w) v a b s (timeWeights (T w) s)
    (Y w) hZ

@[expose] def AppliedBand (hL : 0 < L) (A p : ℝ) (hc : c < 1/4) (v : Velocity) (a b : ℝ)
    (F G : ℝ → Residual) (s : ℤ → ℝ) (Y : Bands L ℓ → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) : Prop :=
  JointBound o q L ℓ B A p hc v a b s w (Y w) ∧
  BandEvolution L (√B)⁻¹ (radii L ℓ B w) a b v
    (appliedPotential hL v a b s Y hZ T w) (appliedSlope hL B v a b s Y Z T w)
    (appliedError hL v a b s Y hZ T w) (velocitySource hL F G ℓ w)

@[expose] def AppliedCorrection (hL : 0 < L) (n : ℕ) (A p : ℝ) (hc : c < 1/4)
    (v : Velocity) (a b : ℝ) (F G : ℝ → Residual) (s : ℤ → ℝ)
    (Y : Bands L (wavelength L n) → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L (wavelength L n) → Option ℝ) (T₀ : Option ℝ) (M N ρ : ℝ) : Prop :=
  let D := selectionP (Finset.Ico o q).card B L (wavelength L n)
  let P := potentialTop D A p hc T₀ U
  let Q := potentialOne B Scale.γ₂ A hc U
  let K := errorConstant U M N (longConstant B D A p hc T₀ ρ)
  TimeCorrection hL n B ρ P Q K a b v F G
    (appliedPotential hL v a b s Y hZ T) (appliedSlope hL B v a b s Y Z T)
    (appliedError hL v a b s Y hZ T)

end

theorem errorConstant_nonneg {D : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M) (hD : 0 ≤ D) (N : ℝ) :
    0 ≤ errorConstant U M N D := by
  have := shortConstant_nonneg hU; have : 0 ≤ max M N := le_max_of_le_left hM
  unfold errorConstant; positivity

variable [CriticalNS.Scale.Exponents]
variable {Y : Bands L (wavelength L n) → ℤ → ℝ → Slice}

/-! Full-past correction, requiring neither a lower side-length bound nor cutoff parameters. -/
theorem correction_uncut
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hρ : 0 < ρ) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hU : 0 ≤ U) (hz : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, AppliedBand hL A p hc v a b F G s Y hZ (fun _ => none) w) :
    AppliedCorrection hL n A p hc v a b F G s Y hZ (fun _ => none) none 0 0 ρ := by
  let D := selectionP (Finset.Ico o q).card B L (wavelength L n)
  refine TimeCorrection.of_prices hv hL hB hℓ hρ
    (potentialTop_nonneg D hA hp hc none hU)
    (potentialOne_nonneg (by linarith) Scale.γ₂ hA hc₀ hc hU)
    (errorConstant_nonneg hU le_rfl (longConstant_nonneg hB hA hp hc₀ hc hρ D none) 0)
    hz hΔ hF hG (fun w => (hY w).2) fun t ht =>
    ⟨fun w => ((hY w).1.uniform hv hB hL hℓ Scale.γ₂_nonneg hA hp hc₀ ho hs hm hsp (by simp) ht hU hZ).1,
     fun w => (hY w).2.error t ht,
     fun w => (hY w).1.error_public hv hB hL hℓ hA hp hc₀ hρ ho hs hm hsp (by simp) ht hU hZ
       (fun r hr => hΔ r ⟨hr.1, hr.2.trans ht.2⟩) le_rfl le_rfl (cutoff_free_bound _ _ _ _ _ _ _ _ _ _ _)⟩

end

/-!
## Time-Derivative Bounds of Arbitrary Spatial Order

The heat input varies together with the terminal time of the solution. Each atom gives a jointly continuous time slope,
and switching in the finite sum is controlled by the sum of norms of all atomic slopes; only a finite step constant is needed here, while quantitative bounds still come from signed-prefix cancellation.
-/

section

open PDE.Analysis PDE.Analysis.ODE

variable {a b s L r₀ d ν R A : ℝ} {v Y : Velocity}

private theorem HeatImpulse.solution_joint (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hs : s ∈ Icc a b) (l : List Axis) :
    ContinuousOn (Function.uncurry fun r => partialsSlice l
      (solution L (retained L r₀) (wavelength L) v a b r s (Y r))) (Icc a b ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun r => partialsSlice l
      (solutionSlope ν L r₀ v a b r s (Y r))) (Icc a b ×ˢ univ) := by
  obtain ⟨hu, hκ, hp, hq, _, hf⟩ := dyadic_coefficients hL h₀ hv
  have h1 (i : Axis) := smooth_transport_final_varying hf hu hκ hs (h.spatial hd hL i (Icc a b))
  have h2 (i : Axis) := (smooth_transport_final_varying hf hu hκ hs
    (h.spatial_laplacian hd hL i)).sub_scalar (hu.generator hκ (h1 i))
  have hX (i : Axis) (r : ℝ) (hr : r ∈ Icc a b) := advect_wrap hf.isLipschitzFieldOn hp hq hs hr (Y r) i
  refine ⟨continuousOn_of_wrap (hs.1.trans hs.2) <| continuousOn_of_coords fun i =>
      ((h1 i).jet 1 l 0).continuousOn.congr fun z hz =>
        partialsSlice_lift i (hX i z.1 hz.1) ((h1 i).slice hz.1) l z.2,
    continuousOn_of_wrap (hs.1.trans hs.2) <| continuousOn_of_coords fun i =>
      ((h2 i).jet 1 l 0).continuousOn.congr fun z hz =>
        partialsSlice_lift i (fun y => by
          rw [solutionSlope, Pi.sub_apply, PiLp.sub_apply]
          exact congrArg₂ (· - ·)
            (advect_wrap hf.isLipschitzFieldOn hp hq hs hz.1 ((ν / L^2) • laplacianSlice (Y z.1)) i y)
            (generatorSlice_lift hp hq hz.1 i (hX i z.1 hz.1) (((h1 i).slice hz.1).differentiable (by simp)) y))
          ((h2 i).slice hz.1) l z.2⟩

section Prefix

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ}
  {Y : ι → ℝ → Slice} {R : ι → ℝ} {lo hi : ↥I → ℝ}
  {S : Finset Freq} {Z : ↥I → ℝ → Residual}

theorem correctedSlope_bound (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j)) (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j))
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (l : List Axis) :
    ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      ‖partialsSlice l (correctedSlope hd hL ν r₀ v a b s ω Y Z t) x‖ ≤ C := by
  let F (j : ι) (z : ℝ × Torus) :=
    (-ω j z.1) • partialsSlice l (solutionSlope ν L r₀ v a b z.1 (s j) (Y j z.1)) z.2 +
      (-(deriv (ω j) z.1)) • partialsSlice l
        (solution L (retained L r₀) (wavelength L) v a b z.1 (s j) (Y j z.1)) z.2
  have hf : ContinuousOn (fun z => ∑ j ∈ I, ‖F j z‖) (Icc a b ×ˢ univ) :=
    continuousOn_finsetSum _ fun j hj => by
      obtain ⟨hx, hy⟩ := (hY j hj).solution_joint hd hL h₀ hv (hs j hj) l
      exact ((((hw j hj).continuous.comp continuous_fst).neg.continuousOn.smul hy).add
        ((((hw j hj).continuous_deriv le_rfl).comp continuous_fst).neg.continuousOn.smul hx)).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
  let M := ((d/L)^l.length)⁻¹ * (bandPotentialConstant l.length * (A * (d^2)⁻¹))
  refine ⟨(C + I.card * M : ℝ).toNNReal, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (ae_all_iff.mpr fun j => (h j).bound)] with t ht hz
  have hbp (j : ↥I) := smooth_bandPotential hd hL ((hz j).trans_lt ENNReal.ofReal_lt_top).ne
  have hp := smooth_prefixSlope hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t) ω ν
  intro x
  have hpref : ‖partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y t) x‖ ≤ C := by
    rw [partialsSlice_prefixSlope hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t)]
    exact (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) fun _ _ _ => norm_nonneg _).trans <|
        (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm.trans_le
          (hC (t, x) ⟨ht, mem_univ _⟩)
  have hband (j : ↥I) : ‖partialsSlice l (bandPotential hd hL (Z j t)) x‖ ≤ M := by
    have := bandPotentialConstant_pos l.length; have := (h j).nonneg
    have hj := (Finset.single_le_sum (f := fun k => ‖(d/L)^k.length •
        partialsSlice k (bandPotential hd hL (Z j t)) x‖) (fun _ _ => norm_nonneg _)
        (mem_words.mpr le_rfl)).trans <|
      jetMass_le_top hL hd.le (hbp j) (by positivity)
        (bandPotential_bound l.length hd hL (h j).nonneg (hz j)).2 x
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hj
    exact (le_inv_mul_iff₀ (by positivity : 0 < (d/L)^l.length)).mpr hj
  simp only [correctedSlope, bandSourceSum,
    partialsSlice_sub hp (smoothSlice_sum _ fun j _ => hbp j), Pi.sub_apply,
    partialsSlice_sum hbp, Finset.sum_apply]
  refine (norm_sub_le _ _).trans <| le_trans ?_ (Real.le_coe_toNNReal _)
  calc _ ≤ C + ∑ j : ↥I, ‖partialsSlice l (bandPotential hd hL (Z j t)) x‖ := by
          gcongr; exact norm_sum_le _ _
    _ ≤ C + ∑ _j : ↥I, M := by gcongr with j; exact hband j
    _ = C + I.card * M := by simp

end Prefix

end

end CriticalNS.Damped

namespace CriticalNS.Fourier

/-!
## Localized Cut

From local input partial derivatives to bandwise projection bounds, retaining all three sources: peak, total mass, and closed-ball mass.
-/

open Damped Bogovskii Chart Scale Radial

variable {χ : Torus → ℝ} {u : Slice} {D R d B P Q ℓ a : ℝ} {K : ℕ → ℝ}

theorem CutJet.nonneg {r : ℝ} (H : CutJet r K χ) (hr : 0 < r) (n : ℕ) : 0 ≤ K n := by
  have h := (abs_nonneg _).trans (H.value (List.replicate n (0 : Axis)) 0)
  rw [List.length_replicate] at h
  simpa only [zero_mul] using (le_div_iff₀ (by positivity : 0 < r ^ n)).mp h

theorem CutJet.raw (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hd : 0 < d)
    (hr' : R/D < 1/2) (hu : SmoothSlice u)
    (hp : ∀ l : List Axis, l.length ≤ 2 → ∀ x, ‖physicalPartial D l u x‖ ≤ P / d^l.length)
    (hq : ∀ l : List Axis, l.length ≤ 2 → localBoxMass D (R/D) (physicalPartial D l u) ≤ Q / d^l.length) :
    RawCut D (min d R) (rawJetMax K curlTopFactor * P) (rawJetMax K curlMassFactor * Q)
      (unitLocal (div_pos hR hD) χ u) :=
  have ht : 0 ≤ P := by simpa using (norm_nonneg _).trans (hp [] (by simp) 0)
  have hm : 0 ≤ Q := by simpa using (localBoxMass_nonneg _ _ _).trans (hq [] (by simp))
  ⟨H.smooth_local (div_pos hR hD) hr' hu,
    fun l hl x => (H.physical_point hD hR hr' hu l (fun j => P/d^j) (fun b hb => hp b (hb.trans hl)) x).trans
      (unitLocalCost_uniform (lt_min hd hR) (min_le_right _ _) (min_le_left _ _)
        (H.nonneg (div_pos hR hD)) curlTopFactor_nonneg ht hl),
    fun l hl => (H.physical_mass hD hR hr' hu l (fun j => Q/d^j) (fun b hb => hq b (hb.trans hl))).trans
      (unitLocalCost_uniform (lt_min hd hR) (min_le_right _ _) (min_le_left _ _)
        (H.nonneg (div_pos hR hD)) curlMassFactor_nonneg hm hl)⟩

theorem CutJet.raw_exact (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hd : 0 < d)
    (hr' : R/D < 1/2) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hu : VelocityBounds D d B P Q u) :
    RawCut D (min d R) (rawJetMax K curlTopFactor * (P * bandPeak B d))
      (rawJetMax K curlMassFactor * min (Q * bandMass B d) (π*4/3*P * (R^3 * bandPeak B d)))
      (unitLocal (div_pos hR hD) χ u) :=
  H.raw hD hR hd hr' hu.smooth (hu.physicalPartial_point hD hd hB hP)
    (hu.localBox_exact hD hd hB hP hQ hR hr')

@[expose] def loczPeakCost (D ℓ P : ℝ) (K : ℕ → ℝ) := rawPeakCost D ℓ * rawJetMax K curlTopFactor * P

@[expose] def loczMassCost (D ℓ P Q : ℝ) (K : ℕ → ℝ) :=
  rawMassCost D ℓ * rawJetMax K curlMassFactor * max Q (π*4/3*P)

theorem loczPeakCost_nonneg (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) (hP : 0 ≤ P) (hK : ∀ k, 0 ≤ K k) :
    0 ≤ loczPeakCost D ℓ P K := by
  have := rawPeakCost_nonneg hℓ hℓD; have := rawJetMax_nonneg hK curlTopFactor_nonneg
  unfold loczPeakCost; positivity

theorem loczMassCost_nonneg (D ℓ P : ℝ) (hQ : 0 ≤ Q) (hK : ∀ k, 0 ≤ K k) :
    0 ≤ loczMassCost D ℓ P Q K := by
  have := rawMassCost_nonneg D ℓ; have := rawJetMax_nonneg hK curlMassFactor_nonneg
  have : 0 ≤ max Q (π * 4 / 3 * P) := le_max_of_le_left hQ
  unfold loczMassCost; positivity

variable [CriticalNS.Scale.Exponents]

theorem loczd_bands (n : ℕ) {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) {U : Bands D ℓ → Slice}
    (hu : ∀ w : Bands D ℓ, VelocityBounds D (wavelength D w) B P Q (U w)) (ha : |a| ≤ 1) (w : Bands D ℓ) :
    LocalizedBand D R B (wavelength D w) (loczPeakCost D ℓ P (layerCutCost n i j))
      (loczMassCost D ℓ P Q (layerCutCost n i j))
      (a • leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R i j) (U w))) := by
  have hD : 0 < D := by linarith
  have hs : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hd : ℓ ≤ wavelength D w := (mem_retained hℓ).mp w.property
  simpa only [LocalizedBand, loczPeakCost, loczMassCost, mul_assoc] using
    ((layerCut_jet n hR hr hi hij hj).raw hD hR (hℓ.trans_le hd) hs (hu w).smooth
      ((hu w).physicalPartial_point hD (hℓ.trans_le hd) hB hP)
      ((hu w).localBox hD (hℓ.trans_le hd) hB hP hQ hR hs)).project_minimum_smul
      hℓ (le_min hd hℓR) ((min_le_right _ _).trans (by linarith)) ha

end CriticalNS.Fourier

namespace CriticalNS.Damped

/-!
## Lipschitz Continuity of Time Primitives in Every Spatial Norm

All ordered partial derivatives up to a given spatial order and all spatial points share a single constant.
The slope is bounded only almost everywhere in time, while the primitive bound covers the entire closed interval and all switching times.
-/

open Chart
variable {a b L : ℝ} {V H : Velocity}

@[expose] def BoundedPartialsOn (H : Velocity) (a b : ℝ) : Prop :=
  ∀ l, ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, ‖partialsSlice l (H t) x‖ ≤ C

@[expose] def TimeLipschitzOn (V : Velocity) (a b : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ≥0, ∀ l : List Axis, l.length ≤ k → ∀ x,
    LipschitzOnWith C (fun t => partialsSlice l (V t) x) (Icc a b)

theorem BoundedPartialsOn.lipschitz (h : BoundedPartialsOn H a b)
    (hp : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b) : TimeLipschitzOn V a b := by
  choose C hC using h
  exact fun k => ⟨(words k).sup C, fun l hl x =>
    ((hp l x).lipschitz ((hC l).mono fun _ ht => ht x)).weaken
      (Finset.le_sup (f := C) (mem_words.mpr hl))⟩

theorem TimeLipschitzOn.continuous (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) (l : List Axis) :
    ContinuousOn (Function.uncurry fun t => partialsSlice l (V t)) (Icc a b ×ˢ univ) := by
  obtain ⟨C, hC⟩ := h l.length
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith _ C
    (fun t ht => (smooth_partialsSlice (hs t ht) l).continuous.continuousOn) (fun x _ => hC l le_rfl x)

theorem TimeLipschitzOn.transport (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) (hd : ∀ t ∈ Icc a b, divergenceX (V t) = 0) :
    TransportOn V a b := ⟨h.continuous hs [], hs, hd⟩

theorem BoundedPartialsOn.curl (h : BoundedPartialsOn H a b)
    (hs : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)) (L : ℝ) :
    BoundedPartialsOn (fun t => physicalCurl L (H t)) a b := fun l => by
  choose C hC using h
  refine ⟨(‖L⁻¹‖ * ∑ j, (C (j :: l) : ℝ)).toNNReal, ?_⟩
  filter_upwards [hs, ae_all_iff.mpr fun j => hC (j :: l)] with t ht hc x
  rw [physicalCurl, partialsSlice_smul (smooth_curlX ht), partialsSlice_curlX ht, Pi.smul_apply, norm_smul]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  gcongr; exact (norm_curlX_le _ _).trans (Finset.sum_le_sum fun j _ => hc j x)

theorem BoundedPartialsOn.sum {ι : Type} [Fintype ι] {Y : ι → Velocity}
    (h : ∀ i, BoundedPartialsOn (Y i) a b)
    (hs : ∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (Y i t)) :
    BoundedPartialsOn (fun t => ∑ i, Y i t) a b := fun l => by
  choose C hC using fun i => h i l
  refine ⟨∑ i, C i, ?_⟩
  filter_upwards [ae_all_iff.mpr hs, ae_all_iff.mpr hC] with t ht hc x
  rw [partialsSlice_sum fun i => ht i, Finset.sum_apply, NNReal.coe_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hc i x)

theorem BoundedPartialsOn.total {ι : Type} [Fintype ι] {Y : ι → Velocity}
    (h : ∀ i, BoundedPartialsOn (Y i) a b)
    (hs : ∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (Y i t)) (L : ℝ) :
    BoundedPartialsOn (totalVelocity L Y) a b :=
  BoundedPartialsOn.sum (Y := fun i t => physicalCurl L (Y i t))
    (fun i => (h i).curl (hs i) L) (fun i => (hs i).mono fun _ ht => smooth_physicalCurl ht L)

variable {B ρ P Q K : ℝ} {v : Velocity} {F G : ℝ → Residual} {n : ℕ}
variable [CriticalNS.Scale.Exponents]

theorem TimeCorrection.start {hL : 0 < L} {V H E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) (hab : a ≤ b) :
    (∀ w, V w a = 0) ∧ totalVelocity L V a = 0 :=
  ⟨fun w => funext fun x => ((h.evolution w).primitive [] x).start hab,
   funext fun x => (h.primitive [] x).start hab⟩

end CriticalNS.Damped
