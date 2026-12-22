module

public import CriticalNS.Correction.DampedFrobenius
public import CriticalNS.Correction.DampedSolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 局部变形与势的配对

每个物理偏导直接由同一份频带包络控制。估计只有一次空间配对，
不使用旧速度的总动能，分界参数 z 可在最后选取。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

variable {L r₀ d t B P Q z : ℝ} {v : Velocity} {f u : Slice}

def driftCost := velocityCosts 36 lowerMass 0

theorem driftCost_nonneg : 0 ≤ driftCost := velocityCosts_nonneg _ lowerMass_pos.le _

theorem coarseDiff_bound (hL : 0 < L) (h₀ : 0 < r₀)
    (v : Velocity) (t : ℝ) (i j : Axis) (x : Torus) :
    |physicalDiff L i (coarseVelocity L r₀ (v t)) x j| ≤
      driftCost * majorant L r₀ v t x := by
  let u := coarseVelocity L r₀ (v t)
  let m (x : Torus) := L⁻¹ * u x j
  have hm : SmoothScalar m := ContDiff.mul contDiff_const (smooth_coarse hL r₀ (v t) j)
  have h := actual_kernel.majorized hL h₀ (J := retained L r₀) (ρ := wavelength L)
    (fun k hk => (mem_retained h₀).mp hk) v 1 t (rep x)
  have hb := h.drift i j [] (by simp)
  have he : (fun y => coarseDrift L (retained L r₀) (wavelength L) v t y j) = m ∘ wrap := by
    funext y
    rw [coarseDrift_apply]
    rfl
  rw [jet_nil,he,step,one_mul,
    ← partialX_lift (g := m) (v := m ∘ wrap) (fun _ => rfl)
      ((smooth_wrap hm).differentiable (by simp)),wrap_rep,← majorant_wrap,wrap_rep] at hb
  unfold m u at hb
  rw [partialX_const_mul (smooth_coarse hL r₀ (v t) j)] at hb
  exact hb

theorem coarseGradient_bound (hL : 0 < L) (h₀ : 0 < r₀)
    (v : Velocity) (t : ℝ) (x : Torus) :
    ‖spatialGradient L (coarseVelocity L r₀ (v t)) x‖ ≤
      3 * driftCost * majorant L r₀ v t x := by
  have hm := majorant_nonneg hL r₀ v t x
  have hc := driftCost_nonneg
  have hi (i : Axis) := norm_le_sqrt_three (z := physicalDiff L i (coarseVelocity L r₀ (v t)) x)
    (mul_nonneg hc hm) (fun j => coarseDiff_bound hL h₀ v t i j x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow (√3),
    Real.sq_sqrt (by norm_num)]
  norm_num
  ring

theorem continuous_jetMass (hf : SmoothSlice f) (r : ℝ) (k : ℕ) :
    Continuous (jetMass r k (fun j => partialsSlice j f)) :=
  continuous_finsetSum _ fun j _ => ((smooth_partialsSlice hf j).smul _).continuous.norm

theorem jetMass_box (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) (k : ℕ) :
    sliceNorm L d k 1 f = ENNReal.ofReal
      (∫ x, jetMass (d/L) k (fun j => partialsSlice j f) x ∂boxVolume L⁻¹) := by
  rw [sliceNorm,physicalNorm_one_jetMass hL hd
    (fun j _ => (smooth_partialsSlice hf j).integrable),
    integral_boxVolume (inv_pos.mpr hL),inv_pow,inv_inv]

theorem PotentialBounds.pair (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (h₀ : 0 < r₀) (hB : 0 < B) (hd : 0 < d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    (∫ x, majorant L r₀ v t x * jetMass (d/L) 1 (fun j => partialsSlice j f) x
      ∂boxVolume L⁻¹) ≤ balancedConstant z P Q * balancedCost B d (3/2) (sigma d) := by
  let Y := jetMass (d/L) 1 (fun j => partialsSlice j f)
  have hs := sigma_pos hd
  have hi : Integrable Y dx :=
    jetMass_integrable _ (fun j _ => (smooth_partialsSlice h.smooth j).integrable)
  have ht := (sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans h.top
  rw [Scale.τ_rpow hB] at ht
  have htop (x : Torus) : ‖Y x‖ ≤ P * B ^ (-(3/2 : ℝ)) * (d ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (show 0 ≤ Y x from jetMass_nonneg _ _ _ _)]
    exact jetMass_le_top hL hd.le h.smooth (by positivity) ht x
  have hone := (sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans h.one
  rw [jetMass_box hL hd.le h.smooth,integral_boxVolume (inv_pos.mpr hL),inv_pow,inv_inv,
    ENNReal.ofReal_le_ofReal_iff (by positivity),← mul_assoc Q,← mul_assoc Q] at hone
  have hmass : L^3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * √B * d^3 * sigma d := by
    simp_rw [Real.norm_of_nonneg ((show ∀ x, 0 ≤ Y x from fun _ => jetMass_nonneg _ _ _ _) _)]
    exact hone
  have hp := pairing_balanced (β := 3/2) hL h₀ hB hd hz hP hQ hs.le hv hΔ hi
    (Eventually.of_forall htop) hmass
  rw [integral_boxVolume (inv_pos.mpr hL),inv_pow,inv_inv]
  refine le_trans (le_of_eq ?_) hp
  congr 1
  exact integral_congr_ae <| Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (mul_nonneg (majorant_nonneg hL r₀ v t x)
      (jetMass_nonneg (d/L) 1 (fun j => partialsSlice j f) x))).symm

theorem physicalCurl_pair (hL : 0 < L) (hu : SmoothSlice u) (hf : SmoothSlice f) :
    (∫ x, ⟪u x, physicalCurl L f x⟫ ∂boxVolume L⁻¹) =
      ∫ x, ⟪physicalCurl L u x, f x⟫ ∂boxVolume L⁻¹ := by
  have he : (∫ x, ⟪u x, physicalCurl L f x⟫ ∂boxVolume L⁻¹) =
      ∫ x, ⟪leray u x, physicalCurl L f x⟫ ∂boxVolume L⁻¹ := by
    rw [integral_boxVolume (inv_pos.mpr hL),integral_boxVolume (inv_pos.mpr hL),
      integral_inner_leray_eq hu (smooth_physicalCurl hf L) (physicalCurl_zero_mean hf L)
        (physicalCurl_divergence hf L)]
  rw [he,← physicalDiv_skewMatrix hf]
  have h : (∫ x, ⟪-spatialGradient L (leray u) x,tensorValue (skewMatrix f) x⟫
      ∂boxVolume L⁻¹) =
      (∫ x, ⟪leray u x, physicalDiv L (skewMatrix f) x⟫ ∂boxVolume L⁻¹) :=
    stressResidual_stress hL (smooth_skewMatrix hf) (projectTest u hu)
  rw [← h]
  simp only [skewMatrix_gradient,physicalCurl,curlX_leray hu]

theorem majorant_jet_integrable (hL : 0 < L) (d r₀ : ℝ) (v : Velocity) (t : ℝ)
    (hf : SmoothSlice f) :
    Integrable (fun x => majorant L r₀ v t x * jetMass (d/L) 1 (fun j => partialsSlice j f) x)
      (boxVolume L⁻¹) :=
  ((majorant_smooth hL r₀ v t).continuous.mul (continuous_jetMass hf _ _)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

def curlPrice (z P Q : ℝ) := 3 * driftCost * balancedConstant z P Q

theorem curlPrice_nonneg (hz : 0 ≤ z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ curlPrice z P Q :=
  mul_nonneg (mul_nonneg (by norm_num) driftCost_nonneg) (balancedConstant_nonneg hz hP hQ)

theorem PotentialBounds.curl_pair (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (h₀ : 0 < r₀) (hB : 0 < B) (hd : 0 < d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    |∫ x, ⟪coarseVelocity L r₀ (v t) x,physicalCurl L f x⟫ ∂boxVolume L⁻¹| ≤
      √2 * curlPrice z P Q * balancedCost B d (3/2) (sigma d) := by
  let C := √2 * (3 * driftCost)
  have hc := driftCost_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  rw [physicalCurl_pair hL (smooth_coarse hL r₀ _) h.smooth,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((majorant_jet_integrable hL d r₀ v t h.smooth).const_mul C) ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    refine (curl_inner_le _ _ _ _).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (coarseGradient_bound hL h₀ v t x) (by positivity))
      (jetMass_one_le _ _ _) (norm_nonneg _) (by have := majorant_nonneg hL r₀ v t x; positivity)).trans_eq
        (by unfold C; ring)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.pair hL h₀ hB hd hz hP hQ hv hΔ) hC).trans_eq
    (by unfold C curlPrice; ring)

theorem PotentialBounds.curl_stress (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (h₀ : 0 < r₀) (hB : 0 < B) (hd : 0 < d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hdiv : divergenceX (v t) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    let S := curlStress L (coarseVelocity L r₀ (v t)) f
    tensorMass (boxVolume L⁻¹) S + d * physicalL1 L (physicalDiv L S) ≤
      2 * curlPrice z P Q * balancedCost B d (3/2) (sigma d) := by
  let u := coarseVelocity L r₀ (v t)
  let S := curlStress L u f
  let C := 2 * (3 * driftCost)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (mul_nonneg (by norm_num) driftCost_nonneg)
  have hu := smooth_coarse hL r₀ (v t)
  have hS : SmoothTensor S := smooth_curlStress hu h.smooth L
  have hi : Integrable (tensorValue S) (boxVolume L⁻¹) :=
    (continuous_tensorValue hS).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (physicalDiv L S) (boxVolume L⁻¹) :=
    smooth_integrable_finite (hS.div.smul _)
  dsimp only
  rw [physicalL1_boxVolume hL,tensorMass,← integral_const_mul,← integral_add hi.norm
    (hj.norm.const_mul _)]
  refine (integral_mono (hi.norm.add (hj.norm.const_mul d))
    ((majorant_jet_integrable hL d r₀ v t h.smooth).const_mul C) (fun x => ?_)).trans ?_
  · change ‖tensorValue (curlStress L u f) x‖ + d * ‖physicalDiv L (curlStress L u f) x‖ ≤ _
    rw [div_curlStress hu h.smooth (divergenceX_coarse hL hv hdiv _)]
    exact (norm_curlStress_defect hd.le L u f x).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coarseGradient_bound hL h₀ v t x)
        zero_le_two) (jetMass_nonneg _ _ _ _)).trans_eq (by unfold C; ring))
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.pair hL h₀ hB hd hz hP hQ hv hΔ) hC).trans_eq
    (by unfold C curlPrice; ring)

end CriticalNS.Damped
