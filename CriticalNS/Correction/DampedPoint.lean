module

public import CriticalNS.Correction.DampedCurlPair
public import CriticalNS.Correction.DampedLowEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# 由带权偏导范数提取物理估计

首阶偏导按列范数之和计算，梯度的 Frobenius 范数由它控制。
同一系数同时控制函数和它的 d 加权梯度。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {L d B P Q C r₀ : ℝ} {f u : Slice} {k : ℕ}

def directionalMass (L : ℝ) (f : Slice) := ∑ j, physicalL1 L (physicalDiff L j f)

theorem physicalL1_nonneg (hL : 0 < L) (f : Slice) : 0 ≤ physicalL1 L f := by
  rw [physicalL1_boxVolume hL]
  exact integral_nonneg fun _ => norm_nonneg _

theorem directionalMass_nonneg (hL : 0 < L) (f : Slice) : 0 ≤ directionalMass L f :=
  Finset.sum_nonneg fun _ _ => physicalL1_nonneg hL _

theorem sliceNorm_zero_order (L d : ℝ) (q : ℝ≥0∞) (f : Slice) :
    sliceNorm L d 0 q f = eLpNorm f q (boxVolume L⁻¹) := by
  have he : words 0 = {[]} := by ext; simp
  rw [sliceNorm_eq,he]
  simp

theorem physicalL1_of_norm (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) (hC : 0 ≤ C)
    (h : sliceNorm L d k 1 f ≤ ENNReal.ofReal C) : physicalL1 L f ≤ C := by
  have h₀ := (sliceNorm_mono L (le_refl d) (Nat.zero_le k) 1 f).trans h
  have he : words 0 = {[]} := by ext; simp
  rw [sliceNorm_one_eq hL (d := d) hd 0 hf,he] at h₀
  simpa [ENNReal.ofReal_le_ofReal_iff hC] using h₀

theorem norm_of_top (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) (hC : 0 ≤ C)
    (h : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C) (x : Torus) : ‖f x‖ ≤ C := by
  have h₀ := jetMass_le_top hL hd hf hC
    ((sliceNorm_mono L (le_refl d) (Nat.zero_le k) ∞ f).trans h) x
  have he : words 0 = {[]} := by ext; simp
  simpa [jetMass,he] using h₀

theorem integral_jetMass_one (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) :
    (∫ x, jetMass (d/L) 1 (fun j => partialsSlice j f) x ∂boxVolume L⁻¹) =
      physicalL1 L f + d * directionalMass L f := by
  have hi (j : Axis) : Integrable (fun x => ‖physicalDiff L j f x‖) (boxVolume L⁻¹) :=
    (smooth_integrable_finite (smooth_physicalDiff hf L j)).norm
  simp only [jetMass_physical L hd,directionalMass,physicalL1_boxVolume hL]
  rw [integral_add (smooth_integrable_finite hf).norm
    ((integrable_finsetSum _ (fun j _ => hi j)).const_mul d),
    integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]

theorem integral_gradient_le (L : ℝ) (hL : 0 < L) (hf : SmoothSlice f) :
    (∫ x, ‖spatialGradient L f x‖ ∂boxVolume L⁻¹) ≤ directionalMass L f := by
  have hi (j : Axis) : Integrable (fun x => ‖physicalDiff L j f x‖) (boxVolume L⁻¹) :=
    (smooth_integrable_finite (smooth_physicalDiff hf L j)).norm
  simp only [directionalMass,physicalL1_boxVolume hL]
  rw [← integral_finsetSum _ fun j _ => hi j]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hi j)) (.of_forall (norm_gradient_le_sum L f))

theorem VelocityBounds.top_point (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (x : Torus) :
    ‖f x‖ + d * ‖spatialGradient L f x‖ ≤ P * Scale.τ B * (d^3)⁻¹ := by
  have hτ := Scale.τ_pos hB
  have hj := jetMass_le_top hL hd.le h.smooth (by positivity : 0 ≤ P * Scale.τ B * (d^3)⁻¹)
    ((sliceNorm_mono L le_rfl (by decide : 1 ≤ 2) ∞ f).trans h.top) x
  rw [jetMass_physical L hd.le] at hj
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (norm_gradient_le_sum L f x) hd.le)).trans hj

theorem VelocityBounds.one_mass (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    physicalL1 L f + d * directionalMass L f ≤ Q * (√B * d^2 * sigma d) := by
  have hs := sigma_pos hd
  have hj := (sliceNorm_mono L le_rfl (by decide : 1 ≤ 2) 1 f).trans h.one
  rwa [jetMass_box hL hd.le h.smooth,integral_jetMass_one hL hd.le h.smooth,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hj

theorem VelocityBounds.laplace_one (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    physicalL1 L (physicalLaplace L f) ≤ Q * √B * sigma d := by
  have hs := sigma_pos hd
  have h₁ := (sliceNorm_laplace h.smooth hd L 0 le_rfl).trans (mul_le_mul_right h.one _)
  rw [← ENNReal.ofReal_mul (by positivity),
    show (d^2)⁻¹ * (Q * (√B * d^2 * sigma d)) = Q * √B * sigma d by field_simp] at h₁
  exact physicalL1_of_norm hL hd.le (smooth_physicalLaplace h.smooth L) (by positivity) h₁

theorem VelocityBounds.value (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (x : Torus) :
    ‖f x‖ ≤ P * Scale.τ B * (d^3)⁻¹ :=
  (le_add_of_nonneg_right (mul_nonneg hd.le (norm_nonneg _))).trans (h.top_point hL hd hB hP x)

theorem VelocityBounds.gradient (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (x : Torus) :
    ‖spatialGradient L f x‖ ≤ P * Scale.τ B * (d^4)⁻¹ := by
  have h₁ := (le_add_of_nonneg_left (norm_nonneg (f x))).trans (h.top_point hL hd hB hP x)
  rw [← le_div_iff₀' hd] at h₁
  exact h₁.trans_eq (by field_simp)

theorem VelocityBounds.gradient_one (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    directionalMass L f ≤ Q * √B * (d * sigma d) := by
  have h₁ := (le_add_of_nonneg_left (physicalL1_nonneg hL _)).trans (h.one_mass hL hd hQ)
  rw [← le_div_iff₀' hd] at h₁
  exact h₁.trans_eq (by field_simp)

theorem jetMass_two_ge (L : ℝ) (hd : 0 ≤ d) (f : Slice) (x : Torus) :
    ‖f x‖ + d * (∑ j, ‖physicalDiff L j f x‖) + d^2 * ‖physicalLaplace L f x‖ ≤
      jetMass (d/L) 2 (fun j => partialsSlice j f) x := by
  let J (l : List Axis) := ‖(d/L)^l.length • partialsSlice l f x‖
  have hdiag : (∑ i, J [i,i]) ≤ ∑ i, ∑ j, J [i,j] :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => show 0 ≤ J [i,j] from norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖f x‖ + d * (∑ j, ‖physicalDiff L j f x‖) = ∑ l ∈ words 1, J l :=
    (jetMass_physical _ hd _ _).symm
  have hw : ∑ l ∈ words 2, J l =
      (∑ l ∈ words 1, J l) + ∑ i, ∑ j, J [i,j] := by
    have h0 : words 0 = {[]} := by ext; simp
    have h1 (F : List Axis → ℝ) :
        (∑ l ∈ words 1, F l) = F [] + ∑ i : Axis, F [i] := by
      rw [words_succ_sum 0,h0]
      simp
    rw [words_succ_sum 1,h1 J,add_assoc,← Finset.sum_add_distrib]
    exact congrArg (J [] + ·) (Finset.sum_congr rfl fun i _ => h1 (fun l => J (i::l)))
  rw [hj,jetMass,hw]
  apply add_le_add le_rfl
  refine le_trans ?_ hdiag
  rw [physicalLaplace,laplacianSlice,Pi.smul_apply,Finset.sum_apply,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (L^2)⁻¹),← mul_assoc,← div_eq_mul_inv,
    ← div_pow]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg (d/L))).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold J
  rw [norm_smul,Real.norm_of_nonneg (by exact sq_nonneg (d/L))]
  rfl

theorem VelocityBounds.all_mass (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    physicalL1 L f + d * directionalMass L f + d^2 * physicalL1 L (physicalLaplace L f) ≤
      Q * (√B * d^2 * sigma d) := by
  have hs := sigma_pos hd
  have hj := h.one
  rw [jetMass_box hL hd.le h.smooth, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hj
  have ic (k : ℕ) := (continuous_jetMass h.smooth (d/L) k).integrable_of_hasCompactSupport
    (μ := boxVolume L⁻¹) (.of_compactSpace _)
  have il : Integrable (physicalLaplace L f) (boxVolume L⁻¹) :=
    smooth_integrable_finite (smooth_physicalLaplace h.smooth L)
  rw [← integral_jetMass_one hL hd.le h.smooth,physicalL1_boxVolume hL,
    ← integral_const_mul (d^2),← integral_add (ic 1) (il.norm.const_mul _)]
  refine (integral_mono ((ic 1).add (il.norm.const_mul _)) (ic 2) (fun x => ?_)).trans hj
  rw [Pi.add_apply,jetMass_physical L hd.le]
  exact jetMass_two_ge L hd.le f x

theorem VelocityBounds.derivative_mass (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    directionalMass L f + physicalL1 L (physicalLaplace L f) ≤ Q * √B := by
  have he := h.all_mass hL hd hQ
  have h₁ := directionalMass_nonneg hL f
  have h₂ := physicalL1_nonneg hL (physicalLaplace L f)
  have hs := sigma_pos hd
  have hh : d^2 * sigma d * (directionalMass L f + physicalL1 L (physicalLaplace L f)) ≤
      d^2 * sigma d * (Q * √B) := by
    rw [mul_add]
    refine (add_le_add (le_add_of_nonneg_left (physicalL1_nonneg hL f) |>.trans' ?_)
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg d) (sigma_le_one d)) h₂)).trans
        (he.trans_eq (by ring))
    apply mul_le_mul_of_nonneg_right _ h₁
    rw [sq,mul_assoc]
    exact mul_le_of_le_one_right hd.le (mul_sigma_le_one hd)
  exact le_of_mul_le_mul_left hh (by positivity)

end CriticalNS.Damped
