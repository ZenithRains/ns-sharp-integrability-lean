module

public import CriticalNS.Correction.DampedAppliedPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 物理阻尼乘积的首阶范数

求导打到包络时使用其真实最小波长 r₀，保留因子 d/r₀。
对势本身与包络相乘后的有序导数按总质量作一次配对。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped ENNReal

variable {L d r₀ t r C B U A z : ℝ} {m : Torus → ℝ} {f : Slice} {v : Velocity}

theorem smooth_scalar_product (hm : SmoothScalar m) (hf : SmoothSlice f) :
    SmoothSlice (m • f) :=
  fun i => ContDiff.mul hm (hf i)

theorem partialSlice_product (hm : SmoothScalar m) (hf : SmoothSlice f) (j : Axis) :
    partialSlice j (m • f) = (partialX j m) • f + m • partialSlice j f := by
  ext x i
  rw [partialSlice_apply]
  exact partialX_mul hm (hf i) j x

theorem words_one : words 1 = insert [] (Finset.univ.image (fun j : Axis => [j])) := by
  ext l
  cases l with
  | nil => simp
  | cons j l =>
    cases l with
    | nil => simp
    | cons => simp

theorem jetMass_one (r : ℝ) (f : Slice) (x : Torus) :
    jetMass r 1 (fun j => partialsSlice j f) x =
      ‖f x‖ + ∑ i, ‖r • partialSlice i f x‖ := by
  rw [jetMass, words_one, Finset.sum_insert (by simp), Finset.sum_image]
  · simp
  · intro i _ j _ h
    simpa using h

theorem jetMass_one_le (r : ℝ) (f : Slice) (x : Torus) :
    ‖f x‖ ≤ jetMass r 1 (fun j => partialsSlice j f) x := by
  rw [jetMass_one]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem jetMass_product (hm : SmoothScalar m) (hf : SmoothSlice f) (r : ℝ) (x : Torus) :
    jetMass r 1 (fun j => partialsSlice j (m • f)) x ≤
      |m x| * jetMass r 1 (fun j => partialsSlice j f) x +
      (∑ i, |r * partialX i m x|) * ‖f x‖ := by
  have hsm (m : Torus → ℝ) (f : Slice) : (m • f) x = m x • f x := rfl
  rw [jetMass_one, jetMass_one, hsm, norm_smul, Real.norm_eq_abs, mul_add,
    add_assoc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [partialSlice_product hm hf, Pi.add_apply, hsm, hsm, smul_add,
    smul_smul, smul_comm r (m x), add_comm]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])

theorem jetMass_product_le (hm : SmoothScalar m) (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ i x, |r * partialX i m x| ≤ C * |m x|) (x : Torus) :
    jetMass r 1 (fun j => partialsSlice j (m • f)) x ≤
      (1+3*C) * jetMass r 1 (fun j y => m y • partialsSlice j f y) x := by
  have h : (∑ i, |r * partialX i m x|) ≤ 3 * (C * |m x|) := by
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      Finset.sum_le_card_nsmul Finset.univ _ (C * |m x|) (fun i _ => hb i x)
  rw [jetMass_smul (g := fun j => partialsSlice j f), norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]
  refine (jetMass_product hm hf r x).trans ((add_le_add le_rfl
    (mul_le_mul h (jetMass_one_le r f x) (norm_nonneg _) (by positivity))).trans_eq ?_)
  ring

theorem sliceNorm_product (hL : 0 < L) (hd : 0 ≤ d) (hm : SmoothScalar m)
    (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ i x, |d/L * partialX i m x| ≤ C * |m x|) :
    sliceNorm L d 1 1 (m • f) ≤ ENNReal.ofReal (1+3*C) *
      physicalNorm L d 1 1 (fun j x => m x • partialsSlice j f x) := by
  have hmf := smooth_scalar_product hm hf
  have hi (j : List Axis) (_ : j ∈ words 1) := (smooth_partialsSlice hmf j).integrable
  have hj (j : List Axis) (_ : j ∈ words 1) : Integrable (fun x => m x • partialsSlice j f x) dx :=
    (smooth_scalar_product hm (smooth_partialsSlice hf j)).integrable
  rw [sliceNorm, physicalNorm_one_jetMass hL hd hi, physicalNorm_one_jetMass hL hd hj,
    ← ENNReal.ofReal_mul (by positivity), mul_left_comm (1+3*C), ← integral_const_mul (1+3*C)]
  exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
    (integral_mono (jetMass_integrable _ hi) ((jetMass_integrable _ hj).const_mul _)
      (jetMass_product_le hm hf hC hb)) (pow_pos hL _).le

theorem majorant_partial_bound (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀)
    (v : Velocity) (t : ℝ) (i : Axis) (x : Torus) :
    |d/L * partialX i (majorant L r₀ v t) x| ≤
      (d/r₀ * envelopeCosts 36 4 0) * |majorant L r₀ v t x| := by
  have h := Scheme.actual_kernel.majorized hL h₀ (J := retained L r₀) (ρ := wavelength L)
    (fun j hj => (mem_retained h₀).mp hj) v 1 t (rep x)
  have he : totalEnvelope Scheme.positiveKernel L (retained L r₀) (wavelength L) v t =
      majorant L r₀ v t ∘ wrap := (funext (majorant_wrap L r₀ v t)).symm
  have hb := h.envelope i [] (by simp)
  have hjet := jet_wrap (g := majorant L r₀ v t) (G := majorant L r₀ v t ∘ wrap)
    (fun _ => rfl) (smooth_wrap (majorant_smooth hL r₀ v t)) (r₀/L) [i] (rep x)
  rw [jet_cons, jet_nil, List.length_singleton, pow_one, partials_cons, partials_nil, wrap_rep] at hjet
  rw [he, jet_nil, hjet, Function.comp_apply, wrap_rep] at hb
  rw [show d/L = d/r₀*(r₀/L) by field_simp, mul_assoc, abs_mul,
    abs_of_nonneg (div_nonneg hd h₀.le), abs_of_nonneg (majorant_nonneg hL _ _ _ _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (div_nonneg hd h₀.le)

def dampingTerm (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  fixedDamping • (majorant L r₀ v t • f)

def dampingProductCost (d r₀ : ℝ) : ℝ :=
  fixedDamping * (1+3*(d/r₀ * envelopeCosts 36 4 0))

theorem fixedDamping_pos : 0 < fixedDamping :=
  zero_lt_one.trans_le (dampingCoeff_ge _ _ _)

theorem dampingProductCost_nonneg (hd : 0 ≤ d) (h₀ : 0 < r₀) :
    0 ≤ dampingProductCost d r₀ := by
  have h := envelopeCosts_nonneg 36 4 0
  have h' := fixedDamping_pos
  unfold dampingProductCost
  positivity

theorem sliceNorm_damping (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀)
    (v : Velocity) (t : ℝ) (hf : SmoothSlice f) :
    sliceNorm L d 1 1 (dampingTerm L r₀ v t f) ≤ ENNReal.ofReal (dampingProductCost d r₀) *
      physicalNorm L d 1 1 (fun j x => majorant L r₀ v t x • partialsSlice j f x) := by
  have hm := majorant_smooth hL r₀ v t
  rw [dampingTerm, sliceNorm_smul _ _ _ _ (smooth_scalar_product hm hf),
    abs_of_pos fixedDamping_pos, dampingProductCost, ENNReal.ofReal_mul fixedDamping_pos.le,
    mul_assoc]
  exact mul_le_mul_right (sliceNorm_product hL hd hm hf
    (mul_nonneg (div_nonneg hd h₀.le) (envelopeCosts_nonneg _ _ _))
    (majorant_partial_bound hL hd h₀ v t)) _

theorem sliceNorm_damping_interpolation (hz : 0 < z) (hL : 0 < L) (hd : 0 ≤ d)
    (h₀ : 0 < r₀) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hf : SmoothSlice f) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : sliceNorm L d 1 ∞ f ≤ ENNReal.ofReal U)
    (hone : sliceNorm L d 1 1 f ≤ ENNReal.ofReal A) :
    sliceNorm L d 1 1 (dampingTerm L r₀ v t f) ≤
      ENNReal.ofReal (dampingProductCost d r₀ *
        ((midConstant*z + farConstant*(z^2)⁻¹) * √B * (U^(2/3 : ℝ) * A^(1/3 : ℝ)))) := by
  rw [ENNReal.ofReal_mul (dampingProductCost_nonneg hd h₀)]
  exact (sliceNorm_damping hL hd h₀ v t hf).trans (mul_le_mul_right
    (physicalNorm_interpolation hz hL hd h₀ hv hΔ (k := 1) (g := fun l => partialsSlice l f)
      (fun l _ => (smooth_partialsSlice hf l).integrable) hU hA htop hone) _)

theorem sliceNorm_damping_balanced {P Q : ℝ} (hz : 0 < z) (hL : 0 < L)
    (hd : 0 < d) (h₀ : 0 < r₀) (hB : 0 < B) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) (hf : SmoothSlice f)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (htop : sliceNorm L d 3 ∞ f ≤ ENNReal.ofReal (P * Scale.τ B * (d^2)⁻¹ * sigma d))
    (hone : sliceNorm L d 3 1 f ≤ ENNReal.ofReal (Q * (√B * d^3 * sigma d))) :
    sliceNorm L d 1 1 (dampingTerm L r₀ v t f) ≤ ENNReal.ofReal
      (dampingProductCost d r₀ * balancedConstant z P Q * commutatorScale B d (3/2)) := by
  have hs := sigma_pos hd
  rw [Scale.τ_rpow hB] at htop
  rw [← mul_assoc Q, ← mul_assoc Q] at hone
  have he := sliceNorm_damping_interpolation hz hL hd.le h₀ hv hΔ hf
    (U := P * B ^ (-(3/2 : ℝ)) * (d^2)⁻¹ * sigma d)
    (A := Q * √B * d^3 * sigma d) (by positivity) (by positivity)
    ((sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans htop)
    ((sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans hone)
  rw [mul_assoc _ (√B), commutatorScale_interpolation hB hd hP hQ] at he
  simpa only [balancedConstant, mul_assoc] using he

open Set

variable {o q : ℤ} {ℓ p c a b γ : ℝ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice}
  {T : Option ℝ} {hc : c < 1/4} {w : Bands L ℓ}

def selectedDampingConstant (B γ d D A p : ℝ) (hc : c < 1/4) (T : Option ℝ) (z : ℝ) : ℝ :=
  dampingProductCost d (coarseRadius B d) *
    balancedConstant z (stepTopConstant D A p hc T) (prefixOneConstant B γ A 1 hc 3)

theorem selectedDampingConstant_nonneg (hB : 1 ≤ B) (hd : 0 < d) (hA : 0 ≤ A)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hz : 0 < z) (γ D : ℝ) (T : Option ℝ) :
    0 ≤ selectedDampingConstant B γ d D A p hc T z :=
  mul_nonneg (dampingProductCost_nonneg hd.le (hd.trans_le (coarseRadius_ge hB hd)))
    (balancedConstant_nonneg hz.le (stepTopConstant_nonneg _ hA hp hc T)
      (prefixOneConstant_nonneg (zero_lt_one.trans_le hB) hA zero_le_one hc₀ hc γ 3))

theorem JointBound.damping (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y t t
    let C := selectedDampingConstant B γ d (selectionP I.card B L ℓ) A p hc T z
    sliceNorm L d 1 1 (dampingTerm L (coarseRadius B d) v t H) ≤ ENNReal.ofReal
      (C * commutatorScale B d (3/2)) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  obtain ⟨hf,htop⟩ := h.top hv hB hL hℓ' hA hp ho hs hm hT ht le_rfl
  have hone := (h.one hv hB hL hℓ hA hc₀ hs hsp T ht le_rfl).2
  simp only [sub_self,mul_zero,neg_zero,Real.exp_zero,mul_one] at htop hone
  exact sliceNorm_damping_balanced hz hL hd (hd.trans_le (coarseRadius_ge hB hd)) hB'
    (hv.smooth t ht) hΔ hf (stepTopConstant_nonneg _ hA hp hc T)
    (prefixOneConstant_nonneg hB' hA zero_le_one hc₀ hc γ 3) htop hone


theorem damping_public_bound {M : ℝ≥0∞}
    (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hC : 0 ≤ C)
    (h : M ≤ ENNReal.ofReal (C * commutatorScale B d (3 / 2))) :
    M ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorDecay)) ∧
    ENNReal.ofReal d⁻¹ * M ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorForceDecay)) := by
  obtain ⟨h₁, h₂⟩ := commutatorScale_public hB hd
  refine ⟨h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₁ hC)),
    (mul_le_mul_right h _).trans ?_⟩
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd'.le), mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₂ hC)

theorem JointBound.damping_public (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y t t
    let C := selectedDampingConstant B Scale.γ₂ d (selectionP I.card B L ℓ) A p hc T z
    let E := dampingTerm L (coarseRadius B d) v t H
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorDecay)) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 E ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorForceDecay)) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  exact damping_public_bound hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (selectedDampingConstant_nonneg hB (wavelength_pos hL w) hA hp hc₀ hc hz _ _ T)
    (h.damping hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hΔ)

end CriticalNS.Damped
