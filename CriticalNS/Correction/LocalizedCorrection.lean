module

public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Correction.DampedPrefixes
public import CriticalNS.Correction.HarmonicAnnuli
public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Tactic.FieldSimp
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

section Shard_DampedEnergy

/-!
# Energy of the Correction Velocity and Physical Gradient

Interpolate the gradient and velocity together on a single band first; across bands use the triangle inequality and exact geometric series,
without assuming that transport preserves the original band.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {L d ℓ B P Q : ℝ} {f : Slice}

@[expose] def physicalEnergy (L : ℝ) (u : Torus → E) := ∫ x, ‖u x‖^2 ∂boxVolume L⁻¹

theorem physicalEnergy_nonneg (L : ℝ) (u : Torus → E) : 0 ≤ physicalEnergy L u :=
  integral_nonneg fun _ => sq_nonneg _

private theorem eLpNorm_two_energy {u : Torus → E} (hu : Continuous u) (L : ℝ) :
    eLpNorm u 2 (boxVolume L⁻¹) = ENNReal.ofReal (√(physicalEnergy L u)) := by
  have hm : MemLp u 2 (boxVolume L⁻¹) := hu.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hm,physicalEnergy,
    Real.sqrt_eq_rpow]
  norm_num

theorem physicalEnergy_sum {ι : Type} [Fintype ι] {U : ι → Torus → E}
    (h : ∀ i, Continuous (U i)) (L : ℝ) :
    √(physicalEnergy L (∑ i, U i)) ≤ ∑ i, √(physicalEnergy L (U i)) := by
  have ht : Continuous (∑ i, U i) := by
    have e : (∑ i, U i) = fun x => ∑ i, U i x := by ext; simp [Finset.sum_apply]
    rw [e]
    exact continuous_finsetSum _ fun i _ => h i
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _),
    ← eLpNorm_two_energy ht, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)]
  simp_rw [← eLpNorm_two_energy (h _)]
  exact eLpNorm_sum_le (by norm_num)

private theorem physicalEnergy_product {u : Torus → E} {v : Torus → F} (hu : Continuous u)
    (hv : Continuous v) (L : ℝ) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂boxVolume L⁻¹) ≤
      √(physicalEnergy L u) * √(physicalEnergy L v) := by
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := boxVolume L⁻¹) hp
    (f := fun x => ‖u x‖) (g := fun x => ‖v x‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (hu.norm.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hv.norm.memLp_of_hasCompactSupport (.of_compactSpace _))
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow,physicalEnergy] using h

private theorem square_product_le {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ C) :
    x^2 + y^2 ≤ C*(x+y) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (add_nonneg hx hy))
  nlinarith [mul_nonneg hx hy]

theorem VelocityBounds.energy (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    physicalEnergy L f + d^2 * physicalEnergy L (spatialGradient L f) ≤
      P * Q * (1/(B*d)) * sigma d := by
  let C := P * Scale.τ B * (d^3)⁻¹
  have hτ := Scale.τ_pos hB
  have hc : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun x => ‖f x‖^2) (boxVolume L⁻¹) :=
    (h.smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun x => ‖spatialGradient L f x‖^2) (boxVolume L⁻¹) :=
    ((continuous_spatialGradient L h.smooth).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (jetMass (d/L) 1 (fun j => partialsSlice j f)) (boxVolume L⁻¹) :=
    (continuous_jetMass h.smooth _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [physicalEnergy,physicalEnergy,← integral_const_mul (d^2),← integral_add hi (hj.const_mul _)]
  refine (integral_mono (hi.add (hj.const_mul _)) (hk.const_mul C) (fun x => ?_)).trans ?_
  · simp only [Pi.add_apply,← mul_pow]
    refine (square_product_le (norm_nonneg _) (mul_nonneg hd.le (norm_nonneg _))
      (h.top_point hL hd hB hP x)).trans ?_
    rw [jetMass_physical L hd.le]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (norm_gradient_le_sum _ _ _) hd.le)) hc
  rw [integral_const_mul,integral_jetMass_one hL hd.le h.smooth]
  refine (mul_le_mul_of_nonneg_left (h.one_mass hL hd hQ) hc).trans_eq ?_
  have hs := Real.sqrt_pos.mpr hB
  unfold C Scale.τ
  field_simp

private theorem sum_energy_bound (hB : 0 < B) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ)
    {C : ℝ} (hC : 0 ≤ C) {U : Bands L ℓ → Torus → E}
    (hU : ∀ w, Continuous (U w))
    (h : ∀ w, physicalEnergy L (U w) ≤ C * (1/(B*(wavelength L w)^(2*j+1)))) :
    physicalEnergy L (∑ w, U w) ≤ C * (sqrtBandFactor j)^2 * (1/(B*ℓ^(2*j+1))) := by
  have hh : √(physicalEnergy L (∑ w, U w)) ≤
      √C * ∑ w : Bands L ℓ, √(1/(B*(wavelength L w)^(2*j+1))) := by
    refine (physicalEnergy_sum hU L).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt (h w)
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (physicalEnergy_nonneg _ _),mul_pow,Real.sq_sqrt hC] at hs
  rw [mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left (sum_sqrt_bands_sq hB hL hℓ j) hC)

theorem spatialGradient_sum {ι : Type} [Fintype ι] {U : ι → Slice}
    (h : ∀ i, SmoothSlice (U i)) (L : ℝ) :
    spatialGradient L (∑ i, U i) = ∑ i, spatialGradient L (U i) := by
  funext x
  apply PiLp.ext
  intro j
  rw [spatialGradient_apply,partialSlice_sum h,Finset.sum_apply,Finset.sum_apply,Finset.smul_sum]
  exact (map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => Vec) j)
    (fun i => spatialGradient L (U i) x) _).symm

private theorem VelocityBounds.sum_energy (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) {U : Bands L ℓ → Slice}
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) :
    physicalEnergy L (∑ w, U w) ≤ P * Q * (sqrtBandFactor 0)^2 * (1/(B*ℓ)) ∧
    physicalEnergy L (spatialGradient L (∑ w, U w)) ≤
      P * Q * (sqrtBandFactor 1)^2 * (1/(B*ℓ^3)) := by
  have ht (w : Bands L ℓ) : physicalEnergy L (U w) +
      (wavelength L w)^2 * physicalEnergy L (spatialGradient L (U w)) ≤
      P * Q * (1/(B*wavelength L w)) := by
    have hd := wavelength_pos hL w
    exact ((h w).energy hL hd hB hP hQ).trans
      (mul_le_of_le_one_right (by positivity) (sigma_le_one _))
  rw [spatialGradient_sum (fun w => (h w).smooth)]
  constructor
  · simpa using sum_energy_bound hB hL hℓ 0 (mul_nonneg hP hQ)
      (U := U) (fun w => (h w).smooth.continuous) (by
        intro w
        simpa using (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
          (physicalEnergy_nonneg _ _))).trans (ht w))
  apply sum_energy_bound hB hL hℓ 1 (mul_nonneg hP hQ)
    (fun w => continuous_spatialGradient L (h w).smooth)
  intro w
  have hd := wavelength_pos hL w
  refine (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp ?_
  exact ((le_add_of_nonneg_left (physicalEnergy_nonneg _ _)).trans (ht w)).trans_eq (by
    norm_num
    field_simp)

theorem physicalEnergy_square (L : ℝ) (f : Slice) :
    tensorMass (boxVolume L⁻¹) (outerTensor f f) = physicalEnergy L f := by
  simp only [tensorMass,physicalEnergy,norm_outerTensor,sq]

theorem physicalEnergy_div (hL : 0 < L) (hf : SmoothSlice f) (hz : divergenceX f = 0) :
    physicalL1 L (physicalDiv L (outerTensor f f)) ≤
      √(physicalEnergy L f) * √(physicalEnergy L (spatialGradient L f)) := by
  rw [physicalL1_boxVolume hL,physicalDiv_outer hf hf hz]
  exact le_trans (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((hf.continuous.norm.mul (continuous_spatialGradient L hf).norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (.of_forall (norm_advection L f f)))
    (physicalEnergy_product hf.continuous (continuous_spatialGradient L hf) L)

/-! Divergence-freeness reduces the divergence of the quadratic term to a single gradient cost. -/
theorem VelocityBounds.quadratic (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) {U : Bands L ℓ → Slice}
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) :
    let z := ∑ w, U w
    tensorMass (boxVolume L⁻¹) (outerTensor z z) ≤ P * Q * (sqrtBandFactor 0)^2 * (1/(B*ℓ)) ∧
    physicalL1 L (physicalDiv L (outerTensor z z)) ≤
      P * Q * sqrtBandFactor 0 * sqrtBandFactor 1 * (1/(B*ℓ^2)) := by
  let z := ∑ w, U w
  obtain ⟨he,hg⟩ := VelocityBounds.sum_energy hL hℓ hB hP hQ h
  have hf (w) := (h w).smooth
  have hz : divergenceX z = 0 := by
    rw [show z = ∑ w, U w from rfl,divergenceX_sum hf]
    exact Finset.sum_eq_zero fun w _ => (h w).solenoidal
  refine ⟨(physicalEnergy_square L z).trans_le he, (physicalEnergy_div hL
    (smoothSlice_sum _ fun w _ => hf w) hz).trans ?_⟩
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (physicalEnergy_nonneg _ _),Real.sq_sqrt (physicalEnergy_nonneg _ _)]
  exact (mul_le_mul he hg (physicalEnergy_nonneg _ _) (by positivity)).trans_eq (by
    field_simp)

end CriticalNS.Damped

end Shard_DampedEnergy

section Shard_DampedTotal

/-!
# Full-Band Velocity and Derivative Costs

Combine gradient and velocity in a single bandwise bound first, then apply the minimum wavelength and geometric series.
First- and second-order masses enter only once in the same second-derivative sum, retaining the band count.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory

variable {L ℓ B P Q : ℝ} {U : Bands L ℓ → Slice}

private theorem VelocityBounds.sum_top (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B) (hP : 0 ≤ P)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) (x : Torus) :
    let z := ∑ w, U w
    ‖z x‖ + ℓ * ‖spatialGradient L z x‖ ≤ P * Scale.τ B * (inverseBandFactor 3 * (ℓ^3)⁻¹) := by
  have hτ := Scale.τ_pos hB
  dsimp only
  rw [spatialGradient_sum (fun w => (h w).smooth),Finset.sum_apply,Finset.sum_apply]
  refine (add_le_add (norm_sum_le _ _) (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hℓ.le)).trans ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_bands hL hℓ (by decide : 0 < 3))
    (by positivity : 0 ≤ P * Scale.τ B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ((mem_retained hℓ).mp w.property)
    (norm_nonneg _))).trans ((h w).top_point hL (wavelength_pos hL w) hB hP x)

private theorem VelocityBounds.sum_gradient (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B) (hP : 0 ≤ P)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) (x : Torus) :
    ‖spatialGradient L (∑ w, U w) x‖ ≤ P * Scale.τ B * (inverseBandFactor 4 * (ℓ^4)⁻¹) := by
  have hτ := Scale.τ_pos hB
  rw [spatialGradient_sum (fun w => (h w).smooth),Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_bands hL hℓ (by decide : 0 < 4))
    (by positivity : 0 ≤ P * Scale.τ B))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => (h w).gradient hL (wavelength_pos hL w) hB hP x

private theorem VelocityBounds.derivatives_top (hL : 0 < L) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hB : 0 < B) (hP : 0 ≤ P)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) (x : Torus) :
    let z := ∑ w, U w
    ‖z x‖ + ‖spatialGradient L z x‖ ≤ 8/7 * P * Scale.τ B * (ℓ^4)⁻¹ := by
  dsimp only
  apply (mul_le_mul_iff_right₀ hℓ).mp
  rw [mul_add]
  refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hℓ₁) le_rfl).trans
    ((VelocityBounds.sum_top hL hℓ hB hP h x).trans_eq ?_)
  norm_num [inverseBandFactor]
  field_simp

private theorem directionalMass_sum {ι : Type} [Fintype ι] {Z : ι → Slice}
    (hL : 0 < L) (h : ∀ i, SmoothSlice (Z i)) :
    directionalMass L (∑ i, Z i) ≤ ∑ i, directionalMass L (Z i) := by
  simp only [directionalMass,physicalDiff,partialSlice_sum h,Finset.smul_sum]
  rw [Finset.sum_comm (f := fun (i : ι) j => physicalL1 L (L⁻¹ • partialSlice j (Z i)))]
  exact Finset.sum_le_sum fun j _ => Fourier.physicalL1_sum_le hL
    (fun i => (smooth_physicalDiff (h i) L j).integrable)

private theorem VelocityBounds.derivatives_mass (hL : 0 < L) (hQ : 0 ≤ Q)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) :
    let z := ∑ w, U w
    directionalMass L z + physicalL1 L (physicalLaplace L z) ≤
      Fintype.card (Bands L ℓ) * (Q * √B) := by
  dsimp only
  have hs (w) := (h w).smooth
  rw [physicalLaplace_sum hs]
  refine (add_le_add (directionalMass_sum hL hs) (Fourier.physicalL1_sum_le hL
    (fun i => (smooth_physicalLaplace (hs i) L).integrable))).trans ?_
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun w _ => (h w).derivative_mass hL (wavelength_pos hL w) hQ)).trans_eq
    (by simp)

end CriticalNS.Damped

end Shard_DampedTotal

section Shard_LocalizedBounds

/-! Bounds required for a single localized band, with physical scale h, peak P, and mass M,
without assuming that localization preserves spectral localization. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Chart
open scoped Real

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

private theorem LocalizedBounds.peak_nonneg (H : LocalizedBounds D h P M u) : 0 ≤ P :=
  (norm_nonneg _).trans (H.value 0)

theorem LocalizedBounds.mass_nonneg (H : LocalizedBounds D h P M u) (hD : 0 < D) : 0 ≤ M :=
  (physicalL1_nonneg hD _).trans H.mass

theorem LocalizedBounds.mono (H : LocalizedBounds D h P M u) (hh : 0 < h)
    {P' M' : ℝ} (hp : P ≤ P') (hm : M ≤ M') : LocalizedBounds D h P' M' u where
  smooth := H.smooth
  mean := H.mean
  solenoidal := H.solenoidal
  value x := (H.value x).trans hp
  gradient x := (H.gradient x).trans (div_le_div_of_nonneg_right hp hh.le)
  mass := H.mass.trans hm
  gradientMass := H.gradientMass.trans (div_le_div_of_nonneg_right hm hh.le)
  laplace := H.laplace.trans (div_le_div_of_nonneg_right hm (sq_nonneg _))

theorem LocalizedBounds.smul_scaled (H : LocalizedBounds D h P M u) (a : ℝ) :
    LocalizedBounds D h (|a| * P) (|a| * M) (a • u) where
  smooth := H.smooth.smul _
  mean := by simp only [Pi.smul_apply,integral_smul,H.mean,smul_zero]
  solenoidal := by
    ext x
    rw [divergenceX_smul H.smooth,H.solenoidal]
    exact mul_zero _
  value x := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (H.value x) (abs_nonneg _)
  gradient x := by
    rw [Pulse.spatialGradient_smul H.smooth,norm_smul,Real.norm_eq_abs,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (H.gradient x) (abs_nonneg _)
  mass := by
    rw [physicalL1_smul,mul_comm (D^3) |a|,mul_assoc,← physicalL1]
    exact mul_le_mul_of_nonneg_left H.mass (abs_nonneg _)
  gradientMass := by
    simp only [Pulse.spatialGradient_smul H.smooth,norm_smul,Real.norm_eq_abs,integral_const_mul]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left H.gradientMass (abs_nonneg _)
  laplace := by
    have he : physicalLaplace D (a • u) = a • physicalLaplace D u := by
      rw [physicalLaplace,laplacianSlice_smul H.smooth,smul_comm,physicalLaplace]
    rw [he,physicalL1_smul,mul_comm (D^3) |a|,mul_assoc,← physicalL1,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left H.laplace (abs_nonneg _)

theorem LocalizedBounds.smul (H : LocalizedBounds D h P M u) (hD : 0 < D) (hh : 0 < h)
    {a : ℝ} (ha : |a| ≤ 1) : LocalizedBounds D h P M (a • u) :=
  (H.smul_scaled a).mono hh (mul_le_of_le_one_left H.peak_nonneg ha)
    (mul_le_of_le_one_left (H.mass_nonneg hD) ha)

private theorem physicalEnergy_le_peak_mass {E : Type*} [NormedAddCommGroup E] {v : Torus → E}
    (hv : Continuous v) (hp : ∀ x, ‖v x‖ ≤ P) (hm : (∫ x, ‖v x‖ ∂boxVolume D⁻¹) ≤ M) :
    physicalEnergy D v ≤ P * M := by
  have hP := (norm_nonneg _).trans (hp 0)
  have hi : Integrable (fun x => ‖v x‖) (boxVolume D⁻¹) :=
    hv.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hP)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul _) ?_
  exact ae_of_all _ fun x => (sq _).le.trans (mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _))

theorem LocalizedBounds.energy (H : LocalizedBounds D h P M u) (hD : 0 < D) :
    physicalEnergy D u ≤ P * M :=
  physicalEnergy_le_peak_mass H.smooth.continuous H.value ((physicalL1_boxVolume hD _).symm.le.trans
    H.mass)

private theorem LocalizedBounds.gradientEnergy (H : LocalizedBounds D h P M u) :
    physicalEnergy D (spatialGradient D u) ≤ P * M / h^2 := by
  refine (physicalEnergy_le_peak_mass (continuous_spatialGradient D H.smooth)
    H.gradient H.gradientMass).trans_eq ?_
  rw [div_mul_div_comm,sq]
end CriticalNS.Fourier

end Shard_LocalizedBounds

section Shard_RadiusMass

/-! Interior-ball mass of the old velocity: retain the true volume of an arbitrary set before substituting the three-dimensional ball volume and instantaneous energy. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Metric
open scoped ENNReal
variable {D R b a c t : ℝ} {u : Slice} {E : ℝ → ℝ}

private theorem mass_by_energy {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → V} (hf : MemLp f 2 μ) (s : Set X) :
    (∫ x in s, ‖f x‖ ∂μ) ≤
      Real.sqrt (μ.real s) * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h1 : MemLp (fun _ : X => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict s) :=
    memLp_const 1
  have hg : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) (μ.restrict s) := by
    simpa using hf.norm.restrict s
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict s) hpq
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun x => norm_nonneg (f x))
    h1 hg
  have hstep1 : (∫ x in s, ‖f x‖ ∂μ) ≤
      Real.sqrt (μ.real s) * Real.sqrt (∫ x in s, ‖f x‖ ^ 2 ∂μ) := by
    simpa [Real.sqrt_eq_rpow] using hholder
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    simpa using hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hle : (∫ x in s, ‖f x‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)
  exact hstep1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _))

theorem box_ball (hD : 0 < D) (hR : 0 ≤ R) (hs : R / D < 1/2) (x : Torus) :
    (boxVolume D⁻¹).real {z | flatDist z x ≤ R / D} = R^3 * (π * 4 / 3) := by
  rw [boxVolume,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),
    flatBall_volume_eq x hs,Measure.addHaar_real_closedBall volume _ (div_nonneg hR hD.le),
    finrank_euclideanSpace_fin,Hill.ball_volume]
  field_simp

theorem energy_radius_eq (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (a t : ℝ) :
    energyTime E b a t = √(E (timeUnit b (a/b)*t)) / (c*b) * shellRadius E c b a t := by
  rw [energyTime,shellRadius,div_mul_eq_mul_div,← mul_assoc,
    mul_comm _ (c * _),mul_assoc,← sq,Real.sq_sqrt (he _)]
  by_cases ha : a = 0
  · simp [ha]
  field_simp

theorem physicalEnergy_eq (hD : 0 < D) (u : Slice) :
    physicalEnergy D u = D^3 * ∫ z, ‖u z‖^2 ∂dx := by
  rw [physicalEnergy,integral_boxVolume (inv_pos.mpr hD),inv_pow,inv_inv]

theorem vradius {A : ℝ} (hD : 0 < D) (hR : 0 < R) (hs : R/D < 1/2)
    (hu : Continuous u) (hA : 0 ≤ A) (he : physicalEnergy D u ≤ A * R) :
    (∫ z in {z | flatDist z 0 ≤ R/D}, ‖u z‖ ∂boxVolume D⁻¹) ≤
      √(π * 4 / 3 * A) * R^2 := by
  have h := mass_by_energy (μ := boxVolume D⁻¹)
    (hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    {z | flatDist z 0 ≤ R/D}
  rw [box_ball hD hR.le hs] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← Real.sqrt_mul (by positivity),show R^3 * (π*4/3) * (A*R) = π*4/3*A*(R^2)^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (sq_nonneg _)]


open HarmonicMean Radial

private theorem harmonic_weight_loss {m z C H Z : ℝ} (hm : 0 ≤ m) (hz : 0 < z)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hZ : 0 ≤ Z) (h : z⁻¹ ≤ Z * m^2) :
    (C + z⁻¹ * H) / √(z ^ 3) ≤
      C * √Z ^ 3 * m^3 + H * √Z ^ 5 * m^5 := by
  have hs : (√(z^3))⁻¹ ≤ (√Z * m)^3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [inv_pow,Real.sq_sqrt (by positivity),← inv_pow,pow_right_comm,
      mul_pow,Real.sq_sqrt hZ]
    exact pow_le_pow_left₀ (by positivity) h 3
  rw [div_eq_mul_inv]
  refine (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hh))
    hs (by positivity) (by positivity)).trans_eq ?_
  have he : √Z ^ 5 = Z * √Z ^ 3 := by
    rw [show (5:ℕ) = 2 + 3 by decide,pow_add,Real.sq_sqrt hZ]
  rw [he]
  ring

private theorem outerConstant_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    outerConstant n ≤ profileL2 weight * √zetaInvScale ^ 3 * m N n ^ 3 +
      gradL2 weight * √zetaInvScale ^ 5 * m N n ^ 5 :=
  harmonic_weight_loss (m_nonneg N n) (zeta_pos n) (profileL2_nonneg _)
    (gradL2_nonneg _) zetaInvScale_pos.le (inv_zeta_le hN n)

private theorem radius_both (n : ℕ) (hE : LipEnergy E) (hc : 0 < c) (hb : 0 < b)
    (hD : 0 < D) (hR : 0 < R) (hs : R ≤ D/40)
    (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (hω : ∀ z, beta n * R / D < flatDist z 0 → curlX u z = 0)
    (he : physicalEnergy D u ≤ energyTime E b a t)
    (hr : R = shellRadius E c b a t) :
    let A := √(E (timeUnit b (a/b)*t)) / (c*b)
    (∫ z in {z | flatDist z 0 ≤ R/D}, ‖u z‖ ∂boxVolume D⁻¹) ≤ √(π * 4 / 3 * A) * R^2 ∧
      ∀ x, layer n R 2 ≤ D * flatDist x 0 →
        ‖u x‖ + R * ‖spatialGradient D u x‖ ≤ outerConstant n * √A / R := by
  rw [energy_radius_eq hE.nonneg hc hb,← hr] at he
  have hs' : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  refine ⟨vradius hD hR hs' hu.continuous (by positivity) he,fun x hx => ?_⟩
  rw [physicalEnergy_eq hD] at he
  refine vouter_energy n hR hs hu hd (fun z hz => hω z (lt_of_le_of_lt ?_ hz)) hx he
  rw [← layer_zero]
  exact div_le_div_of_nonneg_right ((layer_strict n hR).monotone zero_le_one) hD.le


end CriticalNS.Scheme

end Shard_RadiusMass

section Shard_DampedPrice

/-!
# Pointwise-in-Time Estimates for the Temporal Correction

The potential and error on each band may come from an arbitrary construction. The squared sums of velocity and gradient are summed geometrically in wavelength
without assuming orthogonality across evolved bands; pairing bounds use only the Laplacian mass of the old velocity.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped RealInnerProductSpace ENNReal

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

private theorem totalVelocity_pair (hL : 0 < L) (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hdiv : divergenceX (v t) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hV : ∀ w : Bands L ℓ, PotentialBounds L (wavelength L w) B P Q (V w t)) :
    |∫ x, ⟪v t x,totalVelocity L V t x⟫ ∂boxVolume L⁻¹| ≤ totalPairPrice L ℓ B ρ P Q := by
  have hℓ' := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _).trans_le hℓ
  have hi (w) : Integrable (fun x => ⟪v t x,physicalCurl L (V w t) x⟫) (boxVolume L⁻¹) :=
    integrable_inner_continuous hu.continuous
      (smooth_integrable_finite (smooth_physicalCurl (hV w).smooth L))
  simp only [totalVelocity,Finset.sum_apply,inner_sum]
  rw [integral_finsetSum _ (fun w _ => hi w)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun w _ =>
    (hV w).energy_pair hL hB (hℓ.trans ((mem_retained hℓ').mp w.property)) hρ hP hQ
      hu hm hdiv hΔ).trans_eq (by simp [totalPairPrice])

@[expose] def radii (L ℓ B : ℝ) (w : Bands L ℓ) := coarseRadius B (wavelength L w)

structure BandPrices (L ℓ B P Q K : ℝ) (V E : Bands L ℓ → Velocity) (t : ℝ) : Prop where
  potential : ∀ w : Bands L ℓ, PotentialBounds L (wavelength L w) B P Q (V w t)
  smooth : ∀ w, SmoothSlice (E w t)
  error : ∀ w : Bands L ℓ,
    let d := wavelength L w
    sliceNorm L d 1 1 (E w t) ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorDecay)) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 (E w t) ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorForceDecay))

theorem BandPrices.velocity (h : BandPrices L ℓ B P Q K V E t) (hL : 0 < L)
    (w : Bands L ℓ) :
    VelocityBounds L (wavelength L w) B P Q (physicalCurl L (V w t)) :=
  (h.potential w).curl (wavelength_pos hL w)

theorem BandPrices.total (h : BandPrices L ℓ B P Q K V E t)
    (hL : 0 < L) (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hu : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hdiv : divergenceX (v t) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    TotalBounds L ℓ B ρ P Q K (v t) (totalVelocity L V t)
      (totalStress L (radii L ℓ B) v V E t) := by
  have hb := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hv := h.velocity hL
  have hs (w) := (h.potential w).smooth
  have ht := smooth_totalVelocity L hs
  obtain ⟨he,hg⟩ := VelocityBounds.sum_energy hL hℓ' hb hP hQ hv
  refine ⟨ht,totalVelocity_mean L hs,totalVelocity_solenoidal L hs,?_,
    totalVelocity_pair hL hB hℓ hρ hP hQ hu hm hdiv hΔ h.potential,he,hg,
    VelocityBounds.sum_top hL hℓ' hb hP hv,VelocityBounds.sum_gradient hL hℓ' hb hP hv,
    VelocityBounds.derivatives_mass hL hQ hv⟩
  have hq := VelocityBounds.quadratic hL hℓ' hb hP hQ hv
  have hR (w : Bands L ℓ) := (h.potential w).stress hL hB
    (hℓ.trans ((mem_retained hℓ').mp w.property)) hρ hP hQ hK hu hm hdiv hΔ
    (h.smooth w) (h.error w).1 (h.error w).2
  exact StressPrice.add hL ⟨smooth_outerTensor ht ht,hq.1,hq.2⟩ (StressPrice.sum hL hR)

@[expose] def totalErrorPrice (L ℓ B ρ P Q K : ℝ) :=
  totalForcePrice L ℓ B ρ P Q K + totalMassPrice L ℓ B ρ P Q K +
    totalPairPrice L ℓ B ρ P Q + squareMass B ℓ P Q

variable {u f : Slice} {R : TensorField}

theorem TotalBounds.zerr (h : TotalBounds L ℓ B ρ P Q K u f R) (hL : 0 < L) :
    let F := stressResidual L h.stress.smooth
    forceNorm F + stressNorm L F + ENNReal.ofReal |∫ x, ⟪u x,f x⟫ ∂boxVolume L⁻¹| +
      ENNReal.ofReal (physicalEnergy L f) ≤ ENNReal.ofReal (totalErrorPrice L ℓ B ρ P Q K) := by
  have h₁ := h.stress.project hL
  have ha := (tensorMass_nonneg _ _).trans h.stress.mass
  have hb := (physicalL1_nonneg hL _).trans h.stress.div
  have hc := (abs_nonneg _).trans h.pair
  have hd := (physicalEnergy_nonneg _ _).trans h.energy
  rw [totalErrorPrice,ENNReal.ofReal_add (add_nonneg (add_nonneg hb ha) hc) hd,
    ENNReal.ofReal_add (add_nonneg hb ha) hc,ENNReal.ofReal_add hb ha]
  exact add_le_add (add_le_add (add_le_add h₁.2 h₁.1) (ENNReal.ofReal_le_ofReal h.pair))
    (ENNReal.ofReal_le_ofReal h.energy)

private theorem TotalBounds.zder (h : TotalBounds L ℓ B ρ P Q K u f R)
    (hL : 0 < L) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hB : 0 < B) (hP : 0 ≤ P) :
    (∀ x y, ‖f x‖ + ‖spatialGradient L f y‖ ≤
      (8/7+16/15) * P * Scale.τ B * (ℓ^4)⁻¹) ∧
    (∫ x, ‖spatialGradient L f x‖ ∂boxVolume L⁻¹) + physicalL1 L (physicalLaplace L f) ≤
      Fintype.card (Bands L ℓ) * (Q * √B) := by
  refine ⟨?_,(add_le_add (integral_gradient_le L hL h.smooth) le_rfl).trans h.derivative⟩
  intro x y
  have hτ := Scale.τ_pos hB
  have ha := (le_add_of_nonneg_right (mul_nonneg hℓ.le (norm_nonneg _))).trans (h.top x)
  have hi : (ℓ^3)⁻¹ ≤ (ℓ^4)⁻¹ :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hℓ.le hℓ₁ (by decide : 3 ≤ 4))
      |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le
  refine (add_le_add (ha.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (inverseBandFactor_pos (by decide : 0 < 3)).le)
    (by positivity))) (h.slope y)).trans_eq ?_
  norm_num [inverseBandFactor]
  ring

end CriticalNS.Damped

end Shard_DampedPrice

section Shard_LocalizedSum

/-! Bandwise estimates and totals for the localized correction. Interpolate on each single band first, retaining actual band weights;
summation requires no orthogonality, and the L² and pointwise bounds carry no extra band-count factor. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open Scale Damped
variable {D ℓ R b d P M : ℝ} {u : Slice} {U : Bands D ℓ → Slice}

abbrev LocalizedBand (D R b d P M : ℝ) (u : Slice) :=
  LocalizedBounds D (min d R) (P * bandPeak b d) (M * localMass b R d) u

private theorem local_energy_one (hD : 0 < D) (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (h : LocalizedBand D R b d P M u) :
    physicalEnergy D u ≤ P*M * (1/(b*d)) ∧
    physicalEnergy D (spatialGradient D u) ≤ P*M * (1/(b*d^3)) := by
  have h₀ : P * bandPeak b d * (M * localMass b R d) =
      P*M * (bandPeak b d * localMass b R d) := by ring
  obtain ⟨h₁,h₂⟩ := localMass_energy hb hr hd
  refine ⟨(h.energy hD).trans ?_,h.gradientEnergy.trans ?_⟩
  · rw [h₀]
    exact mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp hm)
  rw [h₀,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hm)

theorem local_energy_sum (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 1 ≤ b) (hr : 1 ≤ R)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (h : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P M (U w)) :
    physicalEnergy D (∑ w, U w) ≤ P*M * (sqrtBandFactor 0)^2 * (1/(b*ℓ)) ∧
    physicalEnergy D (spatialGradient D (∑ w, U w)) ≤
      P*M * (sqrtBandFactor 1)^2 * (1/(b*ℓ^3)) := by
  have hb' := zero_lt_one.trans_le hb
  have H (w : Bands D ℓ) := local_energy_one hD hb hr (wavelength_pos hD w) hp hm (h w)
  rw [spatialGradient_sum (fun w => (h w).smooth)]
  constructor
  · simpa using sum_energy_bound hb' hD hℓ 0 (mul_nonneg hp hm)
      (U := U) (fun w => (h w).smooth.continuous) (by intro w; simpa using (H w).1)
  exact sum_energy_bound hb' hD hℓ 1 (mul_nonneg hp hm)
    (fun w => continuous_spatialGradient D (h w).smooth) (fun w => (H w).2)

theorem local_top_sum (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 0 < b) (hr : ℓ ≤ R)
    (hp : 0 ≤ P) (h : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P M (U w)) (x : Torus) :
    let z := ∑ w, U w
    let T := P * τ b * (inverseBandFactor 3 * (ℓ^3)⁻¹)
    ‖z x‖ ≤ T ∧ ℓ * ‖spatialGradient D z x‖ ≤ T := by
  intro z T
  have hτ := τ_pos hb
  have H : (∑ w : Bands D ℓ, P * bandPeak b (wavelength D w)) ≤ T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_bands hD hℓ (by decide : 0 < 3))
      (by positivity : 0 ≤ P * τ b))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => by rw [bandPeak,div_eq_mul_inv,mul_assoc]
  unfold z
  rw [spatialGradient_sum (fun w => (h w).smooth),Finset.sum_apply,Finset.sum_apply]
  constructor
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => (h w).value x).trans H)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hℓ.le).trans (le_trans ?_ H)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hh := le_min ((mem_retained hℓ).mp w.property) hr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
    ((le_div_iff₀ (hℓ.trans_le hh)).mp ((h w).gradient x))

private theorem local_derivatives_mass (hD : 0 < D) (hb : 1 ≤ b) (hr : 1 ≤ R)
    (hm : 0 ≤ M) (h : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P M (U w)) :
    let z := ∑ w, U w
    let T := Fintype.card (Bands D ℓ) * (M * √b)
    (∫ x, ‖spatialGradient D z x‖ ∂boxVolume D⁻¹) ≤ T ∧
    physicalL1 D (physicalLaplace D z) ≤ T := by
  intro z T
  have H (w : Bands D ℓ) := localMass_derivatives hb hr (wavelength_pos hD w)
  have hs (w) := (h w).smooth
  unfold z
  rw [spatialGradient_sum hs,physicalLaplace_sum hs]
  have he : T = ∑ _w : Bands D ℓ, M * √b := by simp [T]
  rw [he]
  constructor
  · simp only [Finset.sum_apply]
    refine (integral_norm_sum_le (fun w => continuous_spatialGradient D (hs w)) _).trans ?_
    refine Finset.sum_le_sum fun w _ => (h w).gradientMass.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (H w).1 hm
  refine (physicalL1_sum_le hD (fun w => (smooth_physicalLaplace (hs w) D).integrable)).trans ?_
  refine Finset.sum_le_sum fun w _ => (h w).laplace.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (H w).2 hm


end CriticalNS.Fourier

end Shard_LocalizedSum

section Shard_DampedBoxMass

/-!
# Physical Masses of Derivatives on a Ball

Here r is the unit-torus radius; setting r = R/D gives ball volume (4π/3) R³.
Local estimates first retain the minimum of global mass and peak-times-volume before passing to a uniform constant.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart MeasureTheory Set Filter Scale
open scoped Real ENNReal

variable {D R d B P Q r s : ℝ} {u v : Slice}

namespace Fourier

@[expose] def localBoxMass (D r : ℝ) (u : Slice) : ℝ :=
  ∫ x in {x | flatDist x 0 ≤ r}, ‖u x‖ ∂boxVolume D⁻¹

theorem localBoxMass_nonneg (D r : ℝ) (u : Slice) : 0 ≤ localBoxMass D r u :=
  integral_nonneg fun _ => norm_nonneg _

private theorem localBoxMass_mono (hu : SmoothSlice u) (hrs : r ≤ s) :
    localBoxMass D r u ≤ localBoxMass D s u :=
  setIntegral_mono_set ((smooth_integrable_finite hu).norm.integrableOn)
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ h => le_trans h hrs)

theorem localBoxMass_le (hD : 0 < D) (hu : SmoothSlice u) (r : ℝ) :
    localBoxMass D r u ≤ physicalL1 D u := by
  rw [physicalL1_boxVolume hD]
  exact setIntegral_le_integral (smooth_integrable_finite hu).norm (.of_forall fun _ => norm_nonneg _)

private theorem localBoxMass_peak (hD : 0 < D) (hR : 0 ≤ R) (hs : R/D < 1/2)
    (hu : ∀ x, ‖u x‖ ≤ P) :
    localBoxMass D (R/D) u ≤ (R^3 * (π*4/3)) * P := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (integrable_const P) (.of_forall hu)).trans_eq ?_
  rw [setIntegral_const,Scheme.box_ball hD hR hs,smul_eq_mul]

theorem localBoxMass_smul (D r c : ℝ) (u : Slice) :
    localBoxMass D r (c • u) = |c| * localBoxMass D r u := by
  simp only [localBoxMass,Pi.smul_apply,norm_smul,Real.norm_eq_abs,integral_const_mul]

private theorem localBoxMass_physicalPartial (hD : 0 < D) (r : ℝ) (l : List Axis) (v : Slice) :
    localBoxMass D r (physicalPartial D l v) =
      D^3 * ((D^l.length)⁻¹ * ∫ x in {x | flatDist x 0 ≤ r}, ‖partialsSlice l v x‖ ∂dx) := by
  rw [physicalPartial,localBoxMass_smul,abs_of_pos (by positivity),localBoxMass,boxVolume,
    Measure.restrict_smul,integral_smul_measure,inv_pow,inv_inv,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_left_comm]

theorem physicalL1_le_localBoxMass (hD : 0 < D) (hu : SmoothSlice u)
    (hv : ∀ x, r < flatDist x 0 → v x = 0) (h : ∀ x, ‖v x‖ ≤ P * ‖u x‖) :
    physicalL1 D v ≤ P * localBoxMass D r u := by
  rw [physicalL1_boxVolume hD,localBoxMass,← integral_const_mul]
  have he (x) (hx : x ∉ {x : Torus | flatDist x 0 ≤ r}) : ‖v x‖ = 0 := by
    rw [hv x (lt_of_not_ge hx),norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (((smooth_integrable_finite hu).norm).const_mul P) (.of_forall h)

end Fourier

namespace Damped

private theorem physicalPartial_le_jetMass (D : ℝ) (hd : 0 ≤ d) (u : Slice)
    {k : ℕ} (l : List Axis) (hl : l.length ≤ k) (x : Torus) :
    d^l.length * ‖physicalPartial D l u x‖ ≤
      jetMass (d/D) k (fun i => partialsSlice i u) x := by
  unfold jetMass
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => norm_nonneg _) (mem_words.mpr hl))
  rw [physicalPartial,Pi.smul_apply,div_pow,div_eq_mul_inv,mul_smul,norm_smul (d^l.length),
    Real.norm_of_nonneg (pow_nonneg hd _)]

namespace VelocityBounds

private theorem physicalPartial_point (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (l : List Axis) (hl : l.length ≤ 2) (x : Torus) :
    ‖physicalPartial D l u x‖ ≤ P * bandPeak B d / d^l.length := by
  have ht := τ_pos hB
  rw [le_div_iff₀ (by positivity),mul_comm,bandPeak,div_eq_mul_inv,← mul_assoc]
  exact (physicalPartial_le_jetMass D hd.le u l hl x).trans
    (jetMass_le_top hD hd.le h.smooth (by positivity) h.top x)

private theorem physicalPartial_mass (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hQ : 0 ≤ Q) (l : List Axis) (hl : l.length ≤ 2) :
    physicalL1 D (physicalPartial D l u) ≤ Q * bandMass B d / d^l.length := by
  have hs := sigma_pos hd
  have hj := h.one
  rw [jetMass_box hD hd.le h.smooth,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hj
  rw [le_div_iff₀ (by positivity),mul_comm,physicalL1_boxVolume hD,← integral_const_mul]
  exact (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (by positivity) (norm_nonneg _))
    ((continuous_jetMass h.smooth (d/D) 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall (physicalPartial_le_jetMass D hd.le u l hl))).trans hj

theorem localBox_exact (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R/D < 1/2)
    (l : List Axis) (hl : l.length ≤ 2) :
    localBoxMass D (R/D) (physicalPartial D l u) ≤
      min (Q * bandMass B d) (π*4/3*P * (R^3 * bandPeak B d)) / d^l.length := by
  rw [le_div_iff₀ (by positivity)]
  refine le_min ?_ ?_
  · exact (le_div_iff₀ (by positivity)).mp ((localBoxMass_le hD
      ((smooth_partialsSlice h.smooth l).smul _) _).trans (h.physicalPartial_mass hD hd hQ l hl))
  refine (le_div_iff₀ (by positivity)).mp ?_
  exact (localBoxMass_peak hD hR.le hs (h.physicalPartial_point hD hd hB hP l hl)).trans_eq
    (by ring)

theorem localBox (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R/D < 1/2)
    (l : List Axis) (hl : l.length ≤ 2) :
    localBoxMass D (R/D) (physicalPartial D l u) ≤
      max Q (π*4/3*P) * localMass B R d / d^l.length := by
  refine (h.localBox_exact hD hd hB hP hQ hR hs l hl).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [localMass,mul_min_of_nonneg _ _ (le_max_of_le_left hQ)]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) (bandMass_pos hB hd).le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) (bandPeak_pos hB hd).le))

end VelocityBounds
end Damped
end CriticalNS

end Shard_DampedBoxMass

section Shard_RawCut

/-! Second-order cutoff bounds at physical scale h transferred to projection and amplitude correction;
the second-order input enters only the post-projection first-order bound and the logarithm-free Laplacian bound. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory Damped Chart
open scoped Real

structure RawCut (D h P M : ℝ) (u : Slice) : Prop where
  smooth : SmoothSlice u
  point : ∀ l : List Axis, l.length ≤ 2 → ∀ x, ‖physicalPartial D l u x‖ ≤ P / h^l.length
  mass : ∀ l : List Axis, l.length ≤ 2 → physicalL1 D (physicalPartial D l u) ≤ M / h^l.length

@[expose] def rawPeakCost (D h : ℝ) := √3 * lerayJetLog D h (√6)
@[expose] def rawMassCost (D h : ℝ) := max 9 (3 * lerayJetLog D h 3)

variable {D h P M : ℝ} {u : Slice}

theorem rawPeakCost_nonneg (hh : 0 < h) (hhD : h ≤ D) : 0 ≤ rawPeakCost D h :=
  mul_nonneg (Real.sqrt_nonneg _) (lerayJetLog_nonneg hh hhD (Real.sqrt_nonneg _))

theorem rawMassCost_nonneg (D h : ℝ) : 0 ≤ rawMassCost D h :=
  le_trans (by norm_num : (0:ℝ) ≤ 9) (le_max_left _ _)

private theorem RawCut.peak_nonneg (H : RawCut D h P M u) : 0 ≤ P := by
  simpa using (norm_nonneg _).trans (H.point [] (by simp) 0)

theorem RawCut.mass_nonneg (H : RawCut D h P M u) (hD : 0 < D) : 0 ≤ M := by
  simpa using (physicalL1_nonneg hD _).trans (H.mass [] (by simp))

theorem RawCut.leray_point (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D)
    (l : List Axis) (hl : l.length ≤ 1) (x : Torus) :
    ‖physicalPartial D l (leray u) x‖ ≤ lerayJetLog D h (√6) * P / h^l.length := by
  refine (leray_jet_point (V := P / h^(l.length+1)) (hh.trans_le hhD) H.smooth l (H.point l (by omega))
    (fun i => H.point (i::l) (by simp [hl])) x).trans ?_
  exact lerayPrice_le_jetLog hh hhD (Real.sqrt_nonneg _) H.peak_nonneg l.length

private theorem RawCut.leray_mass (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D)
    (l : List Axis) (hl : l.length ≤ 1) :
    physicalL1 D (physicalPartial D l (leray u)) ≤ lerayJetLog D h 3 * M / h^l.length := by
  have hD := hh.trans_le hhD
  refine (leray_jet_mass (V := M / h^(l.length+1)) hD H.smooth l (H.mass l (by omega))
    (fun i => H.mass (i::l) (by simp [hl]))).trans ?_
  exact lerayPrice_le_jetLog hh hhD (by norm_num) (H.mass_nonneg hD) l.length

theorem RawCut.leray_laplace (H : RawCut D h P M u) (hD : 0 < D) :
    physicalL1 D (physicalLaplace D (leray u)) ≤ 9 * M / h^2 := by
  rw [mul_div_assoc]
  exact laplace_leray_jet_mass hD H.smooth (fun i j => H.mass [i,j] (by simp))

theorem RawCut.project (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D) :
    LocalizedBounds D h (rawPeakCost D h * P) (rawMassCost D h * M) (leray u) := by
  have hD := hh.trans_le hhD
  have hp := H.peak_nonneg
  have hm := H.mass_nonneg hD
  have hl := lerayJetLog_nonneg hh hhD (by norm_num : (0:ℝ) ≤ 3)
  have ht := lerayJetLog_nonneg hh hhD (Real.sqrt_nonneg 6)
  have hk : 3 * lerayJetLog D h 3 * M ≤ rawMassCost D h * M :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hm
  refine ⟨smooth_leray H.smooth,integral_leray H.smooth,divergenceX_leray H.smooth,
    ?_,?_,?_,?_,?_⟩
  · intro x
    have ha : 1 ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht ha) hp)
    simpa using H.leray_point hh hhD [] (by simp) x
  · intro x
    rw [rawPeakCost,mul_assoc,mul_div_assoc]
    apply norm_spatialGradient_le_columns
    intro i
    simpa only [physicalPartial_singleton,List.length_singleton,pow_one] using
      H.leray_point hh hhD [i] (by simp) x
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hl (by norm_num : (1:ℝ) ≤ 3)) hm).trans hk)
    simpa using H.leray_mass hh hhD [] (by simp)
  · refine (integral_gradient_le D hD (smooth_leray H.smooth)).trans
      (le_trans ?_ (div_le_div_of_nonneg_right hk hh.le))
    rw [mul_assoc,mul_div_assoc]
    apply directionalMass_le_columns
    intro i
    simpa only [physicalPartial_singleton,List.length_singleton,pow_one] using
      H.leray_mass hh hhD [i] (by simp)
  · exact (H.leray_laplace hD).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) (sq_nonneg _))

private theorem RawCut.project_smul (H : RawCut D h P M u) (hh : 0 < h) (hhD : h ≤ D)
    {a : ℝ} (ha : |a| ≤ 1) :
    LocalizedBounds D h (rawPeakCost D h * P) (rawMassCost D h * M) (a • leray u) :=
  (H.project hh hhD).smul (hh.trans_le hhD) hh ha

end CriticalNS.Fourier

end Shard_RawCut

section Shard_DampedCorrection

/-!
# Equations and Bounds for the Temporal Correction

Here F is the source to be cancelled, G is the sum of projected ideal cell impulses, and V, H, E are the bandwise
potential, time-derivative representative, and error. Time derivatives and equations are understood in integrated form on the closed interval,
and pointwise bounds include both endpoints.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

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
    (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n) (hρ : 0 < ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hm : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (he : ∀ w, BandEvolution L (√B)⁻¹ (radii L (wavelength L n) B w) a b v
      (V w) (H w) (E w) (velocitySource hL F G (wavelength L n) w))
    (h : ∀ t ∈ Icc a b, BandPrices L (wavelength L n) B P Q K V E t) :
    TimeCorrection hL n B ρ P Q K a b v F G V H E := by
  obtain ⟨_,hp,hq⟩ := BandEvolution.projected hL hv.smooth hF hG he
  exact ⟨he,h,fun t ht => (h t ht).total hL hB hℓ hρ hP hQ hK
    (hv.smooth t ht) (hm t ht) (hv.div t ht) (hΔ t ht),hp,hq⟩

theorem TimeCorrection.zall {hL : 0 < L}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (w : Bands L (wavelength L n)) {t : ℝ} (ht : t ∈ Icc a b) :
    let d := wavelength L w
    PotentialBounds L d B P Q (V w t) ∧ VelocityBounds L d B P Q (physicalCurl L (V w t)) :=
  ⟨(h.bands t ht).potential w,(h.bands t ht).velocity hL w⟩

variable {hL : 0 < L}

@[expose] def TimeCorrection.residual (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) (t : ℝ) :
    Residual :=
  if ht : t ∈ Icc a b then stressResidual L (h.total t ht).stress.smooth else 0

theorem TimeCorrection.residual_eq (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    h.residual t = stressResidual L (h.total t ht).stress.smooth := dite_eq_left ht

theorem TimeCorrection.zeq (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) :
    let hℓ := div_pos (wavelength_pos hL n) hL
    let z := totalVelocity L V
    let X := totalVelocity L H
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ φ : SpatialTest,
      boxPair L φ (rawMomentum L (√B)⁻¹ (v t) (z t) (X t)) =
        -lowResidual hℓ (F t) φ - lowResidual hℓ (G t) φ + h.residual t φ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.equation] with t ht he
  obtain ⟨_,he⟩ := he
  rw [h.residual_eq ht]
  exact he

theorem TimeCorrection.zerr (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let z := totalVelocity L V
    forceNorm (h.residual t) + stressNorm L (h.residual t) +
      ENNReal.ofReal |∫ x, ⟪v t x,z t x⟫ ∂boxVolume L⁻¹| + ENNReal.ofReal (physicalEnergy L (z t)) ≤
      ENNReal.ofReal (totalErrorPrice L (wavelength L n) B ρ P Q K) := by
  rw [h.residual_eq ht]
  exact (h.total t ht).zerr hL

private theorem TimeCorrection.zder (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hℓ : wavelength L n ≤ 1) (hB : 0 < B) (hP : 0 ≤ P) {t : ℝ} (ht : t ∈ Icc a b) :
    let z := totalVelocity L V t
    (∀ x y, ‖z x‖ + ‖spatialGradient L z y‖ ≤
      (8/7+16/15) * P * Scale.τ B * ((wavelength L n)^4)⁻¹) ∧
    (∫ x, ‖spatialGradient L z x‖ ∂boxVolume L⁻¹) + physicalL1 L (physicalLaplace L z) ≤
      (n+1 : ℝ) * (Q * √B) := by
  have he := (h.total t ht).zder hL (wavelength_pos hL n) hℓ hB hP
  rwa [bands_card hL,Nat.cast_add,Nat.cast_one] at he

end CriticalNS.Damped

end Shard_DampedCorrection

section Shard_PhysicalLocalJet

/-! Rescale from the unit torus to physical units: the D factors from derivatives cancel against the segment length in the adjoint,
while mass rescaling retains the physical volume D³. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory Damped Bogovskii Chart

variable {χ : Torus → ℝ} {u : Slice} {D R : ℝ} {K : ℕ → ℝ}

private theorem cutJetCost_rescale (hD : 0 < D) (hR : 0 < R) (K N : ℕ → ℝ) (t : ℝ)
    (m k : ℕ) :
    cutJetCost (R/D) K (fun b => N b * (D^b*t)) m k =
      cutJetCost R K N m k * (D^(k+m)*t) := by
  rw [cutJetCost,cutJetCost,← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [← e,div_pow,show a+b+m=a+m+b by omega,pow_add D (a+m)]
  field_simp

private theorem unitLocalCost_rescale (hD : 0 < D) (hR : 0 < R) (K C N : ℕ → ℝ)
    (t : ℝ) (k : ℕ) :
    unitLocalCost (R/D) K C (fun b => N b * (D^b*t)) k =
      unitLocalCost R K C N k * (D^k*t) := by
  rw [unitLocalCost,unitLocalCost,add_mul,cutJetCost_rescale hD hR,Nat.add_zero,
    curlJetCost,curlJetCost,← leibnizSum_mul]
  congr 1
  refine leibnizSum_congr fun a b e => ?_
  rw [cutJetCost_rescale hD hR,← e,div_pow,pow_add D a,pow_succ]
  field_simp

private theorem norm_physicalPartial_eq (hD : 0 < D) (l : List Axis) (v : Slice) (x : Torus) :
    ‖physicalPartial D l v x‖ = (D^l.length)⁻¹ * ‖partialsSlice l v x‖ := by
  rw [physicalPartial,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]

private theorem mass_physicalPartial_eq (hD : 0 < D) (l : List Axis) (v : Slice) :
    physicalL1 D (physicalPartial D l v) = D^3 * ((D^l.length)⁻¹ * sliceMass l v) := by
  simp only [physicalL1,norm_physicalPartial_eq hD,integral_const_mul,sliceMass]

private theorem CutJet.physical_point (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hr' : R/D < 1/2) (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length → ∀ x, ‖physicalPartial D b u x‖ ≤ N b.length)
    (x : Torus) :
    ‖physicalPartial D l (unitLocal (div_pos hR hD) χ u) x‖ ≤ unitLocalCost R K curlTopFactor N l.length := by
  have he (b : List Axis) (hb : b.length ≤ l.length) (y : Torus) :
      ‖partialsSlice b u y‖ ≤ N b.length * (D^b.length*1) := by
    have h := hN b hb y
    rw [norm_physicalPartial_eq hD,inv_mul_le_iff₀ (by positivity)] at h
    rwa [mul_one,mul_comm]
  have h := H.point (div_pos hR hD) hr' hu l (fun b => N b * (D^b*1)) he x
  rw [unitLocalCost_rescale hD hR,mul_one,mul_comm] at h
  rwa [norm_physicalPartial_eq hD,inv_mul_le_iff₀ (by positivity)]

private theorem CutJet.physical_mass (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hr' : R/D < 1/2) (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      localBoxMass D (R/D) (physicalPartial D b u) ≤ N b.length) :
    physicalL1 D (physicalPartial D l (unitLocal (div_pos hR hD) χ u)) ≤
      unitLocalCost R K curlMassFactor N l.length := by
  have he (b : List Axis) (hb : b.length ≤ l.length) :
      (∫ x in {x | flatDist x 0 ≤ R/D}, ‖partialsSlice b u x‖ ∂dx) ≤ N b.length * (D^b.length*(D^3)⁻¹) := by
    have h := hN b hb
    rw [localBoxMass_physicalPartial hD,← le_div_iff₀' (by positivity),
      inv_mul_le_iff₀ (by positivity)] at h
    exact h.trans_eq (by ring)
  have h := H.mass (div_pos hR hD) hr' hu l (fun b => N b * (D^b*(D^3)⁻¹)) he
  rw [unitLocalCost_rescale hD hR] at h
  rw [mass_physicalPartial_eq hD,← le_div_iff₀' (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

end CriticalNS.Fourier

end Shard_PhysicalLocalJet

section Shard_RawCutScale

/-! The projection cost may be deferred and uniformized to the lowest wavelength, while the derivative scale keeps each band's own h. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open scoped Real

variable {D h ℓ P M : ℝ} {u : Slice}

private theorem lerayJetLog_antitone (hD : 0 < D) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (c : ℝ) :
    lerayJetLog D h c ≤ lerayJetLog D ℓ c := by
  have hh := hℓ.trans_le hℓh
  have he := Real.log_le_log (div_pos hD hh) (div_le_div_of_nonneg_left hD.le hℓ hℓh)
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (add_le_add_right (div_le_div_of_nonneg_right he (Real.log_nonneg (by norm_num))) _)
    lerayBandCost_nonneg) _

theorem rawPeakCost_antitone (hD : 0 < D) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) :
    rawPeakCost D h ≤ rawPeakCost D ℓ :=
  mul_le_mul_of_nonneg_left (lerayJetLog_antitone hD hℓ hℓh _) (Real.sqrt_nonneg _)

private theorem rawMassCost_antitone (hD : 0 < D) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) :
    rawMassCost D h ≤ rawMassCost D ℓ :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (lerayJetLog_antitone hD hℓ hℓh _) (by norm_num))

private theorem RawCut.project_minimum (H : RawCut D h P M u)
    (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (hhD : h ≤ D) :
    LocalizedBounds D h (rawPeakCost D ℓ * P) (rawMassCost D ℓ * M) (leray u) := by
  have hh := hℓ.trans_le hℓh
  have hD := hh.trans_le hhD
  exact (H.project hh hhD).mono hh
    (mul_le_mul_of_nonneg_right (rawPeakCost_antitone hD hℓ hℓh) H.peak_nonneg)
    (mul_le_mul_of_nonneg_right (rawMassCost_antitone hD hℓ hℓh) (H.mass_nonneg hD))

theorem RawCut.project_minimum_smul (H : RawCut D h P M u)
    (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (hhD : h ≤ D) {a : ℝ} (ha : |a| ≤ 1) :
    LocalizedBounds D h (rawPeakCost D ℓ * P) (rawMassCost D ℓ * M) (a • leray u) :=
  (H.project_minimum hℓ hℓh hhD).smul ((hℓ.trans_le hℓh).trans_le hhD) (hℓ.trans_le hℓh) ha

end CriticalNS.Fourier

end Shard_RawCutScale

section Shard_DampedAppliedCorrection

/-!
# From Joint Selection to Temporal Correction

The discrete input Y and distributional input Z arise from the same option family. Time windows may vary by band;
the only parameters entering constants are the variation factor and the two cutoff-error coefficients, both of which vanish when untruncated.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {o q : ℤ} {L ℓ B A U ρ p c a b M N : ℝ} {v : Velocity}
  {s : ℤ → ℝ} {F G : ℝ → Residual} {n : ℕ}
  {Z : ↥(Finset.Ico o q) → ℝ → Residual} {hc : c < 1/4}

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

theorem errorConstant_nonneg {D : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M) (hD : 0 ≤ D) (N : ℝ) :
    0 ≤ errorConstant U M N D :=
  add_nonneg (add_nonneg (hM.trans (le_max_left _ _)) hD)
    (mul_nonneg (shortConstant_nonneg hU) (by positivity))

private theorem variation_transfer {T T₀ : Option ℝ} (he : variationFactor T = variationFactor T₀)
    (B D A p : ℝ) (hc : c < 1/4) (U ρ : ℝ) :
    potentialTop D A p hc T U = potentialTop D A p hc T₀ U ∧
    longConstant B D A p hc T ρ = longConstant B D A p hc T₀ ρ := by
  simp only [potentialTop,longConstant,selectedCommutatorConstant,selectedDampingConstant,
    stepTopConstant,he,and_self]

variable {Y : Bands L (wavelength L n) → ℤ → ℝ → Slice}
  {T : Bands L (wavelength L n) → Option ℝ} {T₀ : Option ℝ}

private theorem correction_of_cutoff
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L)
    (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hρ : 0 < ρ) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hU : 0 ≤ U) (hz : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, AppliedBand hL A p hc v a b F G s Y hZ T w)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hT : ∀ w, ∀ r ∈ T w, 0 < r)
    (h₀ : ∀ w, variationFactor (T w) = variationFactor T₀)
    (hcut : ∀ (w : Bands L (wavelength L n)) t, t ∈ Icc a b →
      sliceNorm L (wavelength L w) 1 1 (cutoffError L (radii L (wavelength L n) B w) v
        a b (Finset.Ico o q) s (timeWeights (T w) s) (Y w) t) ≤
        ENNReal.ofReal (capRate B (wavelength L w) M N)) :
    AppliedCorrection hL n A p hc v a b F G s Y hZ T T₀ M N ρ := by
  let D := selectionP (Finset.Ico o q).card B L (wavelength L n)
  have hb := zero_lt_one.trans_le hB
  have hP := potentialTop_nonneg D hA hp hc T₀ hU
  have hQ := potentialOne_nonneg hb Scale.γ₂ hA hc₀ hc hU
  have hK := errorConstant_nonneg hU hM (longConstant_nonneg hB hA hp hc₀ hc hρ D T₀) N
  refine TimeCorrection.of_prices hv hL hB hℓ hρ hP hQ hK hz hΔ hF hG
    (fun w => (hY w).2) (fun t ht => ⟨?_,fun w => (hY w).2.error t ht,?_⟩)
  · intro w
    have he := ((hY w).1.uniform hv hB hL hℓ Scale.γ₂_nonneg hA hp hc₀ ho
      hs hm hsp (hT w) ht hU hZ).1
    rw [(variation_transfer (h₀ w) B _ A p hc U ρ).1] at he
    exact he
  intro w
  have he := (hY w).1.error_public hv hB hL hℓ hA hp hc₀ hρ ho hs hm hsp (hT w) ht hU hZ
    (fun r hr => hΔ r ⟨hr.1,hr.2.trans ht.2⟩) hM hN (hcut w t ht)
  dsimp only at he
  rw [(variation_transfer (h₀ w) B _ A p hc U ρ).2] at he
  exact he

/-! Full-past correction, requiring neither a lower side-length bound nor cutoff parameters. -/
theorem correction_uncut
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L)
    (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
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
    AppliedCorrection hL n A p hc v a b F G s Y hZ (fun _ => none) none 0 0 ρ :=
  correction_of_cutoff hv hB hL hℓ hA hp hc₀ hρ ho hs hm hsp hU hz hΔ hF hG hZ hY
    le_rfl le_rfl (by simp) (fun _ => rfl) (fun _ _ _ => cutoff_free_bound _ _ _ _ _ _ _ _ _ _ _)

end CriticalNS.Damped

end Shard_DampedAppliedCorrection

section Shard_DampedSlope

/-!
# Time-Derivative Bounds of Arbitrary Spatial Order

The heat input varies together with the terminal time of the solution. Each atom gives a jointly continuous time slope,
and switching in the finite sum is controlled by the sum of norms of all atomic slopes; only a finite step constant is needed here, while quantitative bounds still come from signed-prefix cancellation.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter PDE.Analysis PDE.Analysis.ODE
open scoped ENNReal NNReal

variable {a b s L r₀ d ν R A : ℝ} {v Y : Velocity}

private theorem HeatImpulse.solution_joint (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hs : s ∈ Icc a b)
    (l : List Axis) :
    ContinuousOn (Function.uncurry fun r => partialsSlice l
      (solution L (retained L r₀) (wavelength L) v a b r s (Y r))) (Icc a b ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun r => partialsSlice l
      (solutionSlope ν L r₀ v a b r s (Y r))) (Icc a b ×ˢ univ) := by
  obtain ⟨hu,hκ,hp,hq,_,hf⟩ := dyadic_coefficients hL h₀ hv
  have he (i : Axis) :
      ContinuousOn (fun z : ℝ × Vec => partialsSlice l
        (solution L (retained L r₀) (wavelength L) v a b z.1 s (Y z.1)) (wrap z.2) i)
        (Icc a b ×ˢ univ) ∧
      ContinuousOn (fun z : ℝ × Vec => partialsSlice l
        (solutionSlope ν L r₀ v a b z.1 s (Y z.1)) (wrap z.2) i) (Icc a b ×ˢ univ) := by
    have hZ := smooth_transport_final_varying hf hu hκ hs (h.spatial hd hL i (Icc a b))
    have hD := (smooth_transport_final_varying hf hu hκ hs
      (h.spatial_laplacian hd hL i)).sub_scalar (hu.generator hκ hZ)
    have hX (r : ℝ) (hr : r ∈ Icc a b) := advect_wrap hf.isLipschitzFieldOn hp hq hs hr (Y r) i
    refine ⟨(hZ.jet 1 l 0).continuousOn.congr (fun z hz =>
      partialsSlice_lift i (hX z.1 hz.1) (hZ.slice hz.1) l z.2),?_⟩
    refine (hD.jet 1 l 0).continuousOn.congr fun z hz => ?_
    refine partialsSlice_lift i ?_ (hD.slice hz.1) l z.2
    intro y
    rw [solutionSlope,Pi.sub_apply,PiLp.sub_apply]
    exact congrArg₂ (· - ·)
      (advect_wrap hf.isLipschitzFieldOn hp hq hs hz.1 ((ν/L^2) • laplacianSlice (Y z.1)) i y)
      (generatorSlice_lift hp hq hz.1 i (hX z.1 hz.1) ((hZ.slice hz.1).differentiable (by simp)) y)
  exact ⟨continuousOn_of_wrap (hs.1.trans hs.2) (continuousOn_of_coords fun i => (he i).1),
    continuousOn_of_wrap (hs.1.trans hs.2) (continuousOn_of_coords fun i => (he i).2)⟩

section Prefix

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ}
  {Y : ι → ℝ → Slice} {R : ι → ℝ} {lo hi : ↥I → ℝ}
  {S : Finset Freq} {Z : ↥I → ℝ → Residual}

private theorem prefixSlope_bound (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (l : List Axis) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc a b, ∀ x,
      ‖partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y t) x‖ ≤ C := by
  let F (j : ι) (z : ℝ × Torus) :=
    (-ω j z.1) • partialsSlice l (solutionSlope ν L r₀ v a b z.1 (s j) (Y j z.1)) z.2 +
      (-(deriv (ω j) z.1)) • partialsSlice l
        (solution L (retained L r₀) (wavelength L) v a b z.1 (s j) (Y j z.1)) z.2
  have hf : ContinuousOn (fun z => ∑ j ∈ I, ‖F j z‖) (Icc a b ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun j hj => ?_
    obtain ⟨hx,hy⟩ := (hY j hj).solution_joint hd hL h₀ hv (hs j hj) l
    have h₁ := (hw j hj).continuous.comp (continuous_fst (Y := Torus))
    have h₂ := ((hw j hj).continuous_deriv le_rfl).comp (continuous_fst (Y := Torus))
    exact ((h₁.neg.continuousOn.smul hy).add (h₂.neg.continuousOn.smul hx)).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
  refine ⟨C.toNNReal,fun t ht x => ?_⟩
  rw [partialsSlice_prefixSlope hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t)]
  have hh := hC (t,x) ⟨ht,mem_univ _⟩
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hh
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ I) (fun j _ _ => norm_nonneg (F j (t,x)))).trans
    (hh.trans (Real.le_coe_toNNReal _)))


@[expose] def shortSlopeCost (L d A : ℝ) (k : ℕ) :=
  ((d/L)^k)⁻¹ * (bandPotentialConstant k * (A * (d^2)⁻¹))

private theorem shortSlopeCost_nonneg (hL : 0 < L) (hd : 0 < d) (hA : 0 ≤ A) (k : ℕ) :
    0 ≤ shortSlopeCost L d A k := by
  have hc := bandPotentialConstant_pos k
  unfold shortSlopeCost
  positivity

private theorem bandPotential_partial_bound (hd : 0 < d) (hL : 0 < L) (hA : 0 ≤ A)
    {G : Residual} (hG : forceNorm G ≤ ENNReal.ofReal A) (l : List Axis) (x : Torus) :
    ‖partialsSlice l (bandPotential hd hL G) x‖ ≤ shortSlopeCost L d A l.length := by
  have hc := bandPotentialConstant_pos l.length
  have hj := jetMass_le_top hL hd.le
    (smooth_bandPotential hd hL (hG.trans_lt ENNReal.ofReal_lt_top).ne) (by positivity)
    (bandPotential_bound l.length hd hL hA hG).2 x
  have hf := (Finset.single_le_sum (f := fun j => ‖(d/L)^j.length •
    partialsSlice j (bandPotential hd hL G) x‖) (fun _ _ => norm_nonneg _)
    (mem_words.mpr (le_refl l.length))).trans hj
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hf
  exact (le_inv_mul_iff₀ (by positivity : 0 < (d/L)^l.length)).mpr hf

theorem correctedSlope_bound (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j))
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (l : List Axis) :
    ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      ‖partialsSlice l (correctedSlope hd hL ν r₀ v a b s ω Y Z t) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := prefixSlope_bound hd hL h₀ hv hs hY hw l
  refine ⟨(C + I.card * shortSlopeCost L d A l.length : ℝ).toNNReal,?_⟩
  have hb : ∀ᵐ t, ∀ j : ↥I, forceNorm (Z j t) ≤ ENNReal.ofReal A :=
    ae_all_iff.mpr fun j => (h j).bound
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hb] with t ht hz
  have hf (j : ↥I) := smooth_bandPotential hd hL ((hz j).trans_lt ENNReal.ofReal_lt_top).ne
  have hp := smooth_prefixSlope hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t) ω ν
  intro x
  simp only [correctedSlope,bandSourceSum,
    partialsSlice_sub hp (smoothSlice_sum _ fun j _ => hf j),Pi.sub_apply,
    partialsSlice_sum hf,Finset.sum_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (hC t ht x) ?_).trans (Real.le_coe_toNNReal _))
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    bandPotential_partial_bound hd hL (h j).nonneg (hz j) l x).trans_eq (by simp))

end Prefix
end CriticalNS.Damped

end Shard_DampedSlope

section Shard_LocalizedCut

/-! From local input partial derivatives to bandwise projection bounds, retaining all three sources: peak, total mass, and closed-ball mass. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory Damped Bogovskii Chart Scale Radial
open scoped Real

variable {χ : Torus → ℝ} {u : Slice} {D R d B P Q ℓ a : ℝ} {K : ℕ → ℝ}

theorem CutJet.nonneg {r : ℝ} (H : CutJet r K χ) (hr : 0 < r) (n : ℕ) : 0 ≤ K n := by
  have h := (abs_nonneg _).trans (H.value (List.replicate n (0:Axis)) 0)
  rw [List.length_replicate] at h
  simpa only [zero_mul] using (le_div_iff₀ (pow_pos hr n)).mp h

theorem CutJet.raw (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hd : 0 < d)
    (hr' : R/D < 1/2) (hu : SmoothSlice u)
    (hp : ∀ l : List Axis, l.length ≤ 2 → ∀ x, ‖physicalPartial D l u x‖ ≤ P / d^l.length)
    (hq : ∀ l : List Axis, l.length ≤ 2 →
      localBoxMass D (R/D) (physicalPartial D l u) ≤ Q / d^l.length) :
    RawCut D (min d R) (rawJetMax K curlTopFactor * P) (rawJetMax K curlMassFactor * Q)
      (unitLocal (div_pos hR hD) χ u) := by
  have ht : 0 ≤ P := by simpa only [List.length_nil,pow_zero,div_one] using
    (norm_nonneg _).trans (hp [] (by simp) 0)
  have hm : 0 ≤ Q := by simpa only [List.length_nil,pow_zero,div_one] using
    (localBoxMass_nonneg _ _ _).trans (hq [] (by simp))
  have hK := H.nonneg (div_pos hR hD)
  have hh := lt_min hd hR
  refine ⟨H.smooth_local (div_pos hR hD) hr' hu,?_,?_⟩
  · intro l hl x
    exact (H.physical_point hD hR hr' hu l (fun j => P/d^j)
      (fun b hb => hp b (hb.trans hl)) x).trans
        (unitLocalCost_uniform hh (min_le_right _ _) (min_le_left _ _)
          hK curlTopFactor_nonneg ht hl)
  · intro l hl
    exact (H.physical_mass hD hR hr' hu l (fun j => Q/d^j)
      (fun b hb => hq b (hb.trans hl))).trans
        (unitLocalCost_uniform hh (min_le_right _ _) (min_le_left _ _)
          hK curlMassFactor_nonneg hm hl)

theorem CutJet.raw_exact (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hd : 0 < d)
    (hr' : R/D < 1/2) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : VelocityBounds D d B P Q u) :
    RawCut D (min d R) (rawJetMax K curlTopFactor * (P * bandPeak B d))
      (rawJetMax K curlMassFactor *
        min (Q * bandMass B d) (π*4/3*P * (R^3 * bandPeak B d)))
      (unitLocal (div_pos hR hD) χ u) :=
  H.raw hD hR hd hr' hu.smooth (hu.physicalPartial_point hD hd hB hP)
    (hu.localBox_exact hD hd hB hP hQ hR hr')

private theorem CutJet.raw_band (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hd : 0 < d)
    (hr' : R/D < 1/2) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : VelocityBounds D d B P Q u) :
    RawCut D (min d R) (rawJetMax K curlTopFactor * (P * bandPeak B d))
      (rawJetMax K curlMassFactor * (max Q (π*4/3*P) * localMass B R d))
      (unitLocal (div_pos hR hD) χ u) :=
  H.raw hD hR hd hr' hu.smooth (hu.physicalPartial_point hD hd hB hP)
    (hu.localBox hD hd hB hP hQ hR hr')

@[expose] def loczPeakCost (D ℓ P : ℝ) (K : ℕ → ℝ) := rawPeakCost D ℓ * rawJetMax K curlTopFactor * P

@[expose] def loczMassCost (D ℓ P Q : ℝ) (K : ℕ → ℝ) :=
  rawMassCost D ℓ * rawJetMax K curlMassFactor * max Q (π*4/3*P)

theorem loczPeakCost_nonneg (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) (hP : 0 ≤ P) (hK : ∀ k, 0 ≤ K k) :
    0 ≤ loczPeakCost D ℓ P K :=
  mul_nonneg (mul_nonneg (rawPeakCost_nonneg hℓ hℓD)
    (rawJetMax_nonneg hK curlTopFactor_nonneg)) hP

theorem loczMassCost_nonneg (D ℓ P : ℝ) (hQ : 0 ≤ Q) (hK : ∀ k, 0 ≤ K k) :
    0 ≤ loczMassCost D ℓ P Q K :=
  mul_nonneg (mul_nonneg (rawMassCost_nonneg _ _) (rawJetMax_nonneg hK curlMassFactor_nonneg))
    (le_max_of_le_left hQ)

private theorem CutJet.loczd (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hr' : R/D < 1/2)
    (hℓ : 0 < ℓ) (hℓd : ℓ ≤ d) (hℓR : ℓ ≤ R) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : VelocityBounds D d B P Q u) (ha : |a| ≤ 1) :
    LocalizedBand D R B d (loczPeakCost D ℓ P K) (loczMassCost D ℓ P Q K)
      (a • leray (unitLocal (div_pos hR hD) χ u)) := by
  have hRD : R ≤ D := ((div_le_one hD).mp (hr'.le.trans (by norm_num)))
  have h := H.raw_band hD hR (hℓ.trans_le hℓd) hr' hB hP hQ hu
  simpa only [LocalizedBand,loczPeakCost,loczMassCost,mul_assoc] using
    h.project_minimum_smul hℓ (le_min hℓd hℓR) ((min_le_right _ _).trans hRD) ha

private theorem loczd_layer (n : ℕ) {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (hℓd : ℓ ≤ d) (hℓR : ℓ ≤ R)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hu : VelocityBounds D d B P Q u)
    (ha : |a| ≤ 1) :
    LocalizedBand D R B d (loczPeakCost D ℓ P (layerCutCost n i j))
      (loczMassCost D ℓ P Q (layerCutCost n i j))
      (a • leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R i j) u)) := by
  have hD : 0 < D := by linarith
  have hs : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  exact (layerCut_jet n hR hr hi hij hj).loczd hD hR hs hℓ hℓd hℓR hB hP hQ hu ha

theorem loczd_bands (n : ℕ) {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) {U : Bands D ℓ → Slice}
    (hu : ∀ w : Bands D ℓ, VelocityBounds D (wavelength D w) B P Q (U w)) (ha : |a| ≤ 1)
    (w : Bands D ℓ) :
    LocalizedBand D R B (wavelength D w) (loczPeakCost D ℓ P (layerCutCost n i j))
      (loczMassCost D ℓ P Q (layerCutCost n i j))
      (a • leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R i j) (U w))) :=
  loczd_layer n hi hij hj hR hr hℓ ((mem_retained hℓ).mp w.property) hℓR hB hP hQ (hu w) ha

end CriticalNS.Fourier

end Shard_LocalizedCut

section Shard_DampedLipschitz

/-!
# Lipschitz Continuity of Time Primitives in Every Spatial Norm

All ordered partial derivatives up to a given spatial order and all spatial points share a single constant.
The slope is bounded only almost everywhere in time, while the primitive bound covers the entire closed interval and all switching times.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {a b L : ℝ} {V H : Velocity}

@[expose] def BoundedPartialsOn (H : Velocity) (a b : ℝ) : Prop :=
  ∀ l, ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, ‖partialsSlice l (H t) x‖ ≤ C

@[expose] def TimeLipschitzOn (V : Velocity) (a b : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ≥0, ∀ l : List Axis, l.length ≤ k → ∀ x,
    LipschitzOnWith C (fun t => partialsSlice l (V t) x) (Icc a b)

theorem BoundedPartialsOn.lipschitz (h : BoundedPartialsOn H a b)
    (hp : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b) :
    TimeLipschitzOn V a b := by
  choose C hC using h
  intro k
  refine ⟨(words k).sup C,fun l hl x => ?_⟩
  exact ((hp l x).lipschitz ((hC l).mono fun _ ht => ht x)).weaken
    (Finset.le_sup (f := C) (mem_words.mpr hl))

theorem TimeLipschitzOn.continuous (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) (l : List Axis) :
    ContinuousOn (Function.uncurry fun t => partialsSlice l (V t)) (Icc a b ×ˢ univ) := by
  obtain ⟨C,hC⟩ := h l.length
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith _ C
    (fun t ht => (smooth_partialsSlice (hs t ht) l).continuous.continuousOn)
    (fun x _ => hC l le_rfl x)

theorem TimeLipschitzOn.transport (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hd : ∀ t ∈ Icc a b, divergenceX (V t) = 0) :
    TransportOn V a b := ⟨h.continuous hs [],hs,hd⟩

theorem BoundedPartialsOn.curl (h : BoundedPartialsOn H a b)
    (hs : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)) (L : ℝ) :
    BoundedPartialsOn (fun t => physicalCurl L (H t)) a b := by
  intro l
  choose C hC using h
  refine ⟨(‖L⁻¹‖ * ∑ j, (C (j::l) : ℝ)).toNNReal,?_⟩
  filter_upwards [hs,ae_all_iff.mpr (fun j => hC (j::l))] with t ht hc
  intro x
  rw [physicalCurl,partialsSlice_smul (smooth_curlX ht),partialsSlice_curlX ht,
    Pi.smul_apply,norm_smul]
  exact (mul_le_mul_of_nonneg_left ((norm_curlX_le _ _).trans
    (Finset.sum_le_sum fun j _ => hc j x)) (norm_nonneg _)).trans (Real.le_coe_toNNReal _)

theorem BoundedPartialsOn.sum {ι : Type} [Fintype ι] {Y : ι → Velocity}
    (h : ∀ i, BoundedPartialsOn (Y i) a b)
    (hs : ∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (Y i t)) :
    BoundedPartialsOn (fun t => ∑ i, Y i t) a b := by
  intro l
  choose C hC using fun i => h i l
  refine ⟨∑ i, C i,?_⟩
  filter_upwards [ae_all_iff.mpr hs,ae_all_iff.mpr hC] with t ht hc
  intro x
  rw [partialsSlice_sum (fun i => ht i),Finset.sum_apply,NNReal.coe_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hc i x)

theorem BoundedPartialsOn.total {ι : Type} [Fintype ι] {Y : ι → Velocity}
    (h : ∀ i, BoundedPartialsOn (Y i) a b)
    (hs : ∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (Y i t)) (L : ℝ) :
    BoundedPartialsOn (totalVelocity L Y) a b :=
  BoundedPartialsOn.sum (Y := fun i t => physicalCurl L (Y i t))
    (fun i => (h i).curl (hs i) L)
    (fun i => (hs i).mono fun _ ht => smooth_physicalCurl ht L)

variable {o q : ℤ} {B ℓ A U p c ν ρ P Q K : ℝ} {v : Velocity}
  {s : ℤ → ℝ} {F G : ℝ → Residual} {n : ℕ}
  {Z : ↥(Finset.Ico o q) → ℝ → Residual} {hc : c < 1/4}
  {Y : Bands L ℓ → ℤ → ℝ → Slice} {T : Bands L ℓ → Option ℝ}

private theorem appliedSlope_bounded (hv : TransportOn v a b) (hL : 0 < L) (hB : 1 ≤ B)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, JointBound o q L ℓ B A p hc v a b s w (Y w))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) :
    BoundedPartialsOn (appliedSlope hL B v a b s Y Z T w) a b := by
  have hd := wavelength_pos hL w
  exact fun l => correctedSlope_bound hd hL (hd.trans_le (coarseRadius_ge hB hd))
    hv.continuous hs (R := fun _ => A * Scale.τ B) (hY w).1
    (fun j _ => timeWeights_smooth (T w) s j) hZ l


private theorem applied_time_lipschitz (hv : TransportOn v a b) (hL : 0 < L) (hB : 1 ≤ B)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, AppliedBand hL A p hc v a b F G s Y hZ T w) :
    let V := appliedPotential hL v a b s Y hZ T
    let X := appliedSlope hL B v a b s Y Z T
    (∀ w, TimeLipschitzOn (V w) a b ∧
      TimeLipschitzOn (fun t => physicalCurl L (V w t)) a b) ∧
    BoundedPartialsOn (totalVelocity L X) a b ∧
    TimeLipschitzOn (totalVelocity L V) a b ∧
    TransportOn (totalVelocity L V) a b := by
  intro V X
  have h (w) := (hY w).2
  have hx (w) : BoundedPartialsOn (X w) a b :=
    appliedSlope_bounded hv hL hB hs hZ (fun j => (hY j).1) T w
  have hf (w) := (h w).smooth
  have hg (w) := (h w).slope
  have hp (w) := (h w).primitive
  have hz := BoundedPartialsOn.total hx hg L
  have ht : TimeLipschitzOn (totalVelocity L V) a b :=
    hz.lipschitz (totalVelocity_primitive hf hg hp L)
  refine ⟨fun w => ⟨(hx w).lipschitz (hp w),?_⟩,hz,ht,
    ht.transport (fun t ht => smooth_totalVelocity L (fun w => hf w t ht))
      (fun t ht => totalVelocity_solenoidal L (fun w => hf w t ht))⟩
  exact ((hx w).curl (hg w) L).lipschitz fun l x =>
    physicalCurl_primitive_partials L x (hf w) (hg w) (fun j => hp w j x) l

theorem TimeCorrection.start {hL : 0 < L}
    {V H E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) (hab : a ≤ b) :
    (∀ w, V w a = 0) ∧ totalVelocity L V a = 0 := by
  refine ⟨fun w => funext fun x => ?_,funext fun x => ?_⟩
  · exact ((h.evolution w).primitive [] x).start hab
  exact (h.primitive [] x).start hab

end CriticalNS.Damped

end Shard_DampedLipschitz
