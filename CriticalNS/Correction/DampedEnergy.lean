module

public import CriticalNS.Correction.DampedFineProd
public import CriticalNS.Correction.DampedGeometric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 修正速度及物理梯度的能量

单带先把梯度和速度同时插值。跨带用三角不等式和精确几何级数，
不使用输运后仍在原频带内的假设。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {L d ℓ B P Q : ℝ} {f : Slice}

def physicalEnergy (L : ℝ) (u : Torus → E) := ∫ x, ‖u x‖^2 ∂boxVolume L⁻¹

theorem physicalEnergy_nonneg (L : ℝ) (u : Torus → E) : 0 ≤ physicalEnergy L u :=
  integral_nonneg fun _ => sq_nonneg _

theorem eLpNorm_two_energy {u : Torus → E} (hu : Continuous u) (L : ℝ) :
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

theorem physicalEnergy_product {u : Torus → E} {v : Torus → F} (hu : Continuous u)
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

theorem square_product_le {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ C) :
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

theorem sum_energy_bound (hB : 0 < B) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ)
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

theorem VelocityBounds.sum_energy (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B)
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

/-- 无散度使二次项的散度只需一份梯度代价。 -/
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
