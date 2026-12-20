module

public import Hexagon.DampedError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 两种时间选择下的公开余量

主项在除 d 前后分别是 B^(−33/100)、B^(−8/25)。
截断的热尾不损失 d⁻¹，空间上限与短项保留各自的幂次。
完整常数只依赖允许的参数，不出现频带、具体时刻或空间支撑半径。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive MeasureTheory Set
open scoped ENNReal Real

variable {B d U H J C D W r X : ℝ}

def capRate (B d H J : ℝ) := max (H * (d*sigma d) * (B^10)⁻¹) (J * sigma d * (B^2)⁻¹)

theorem capRate_nonneg (hd : 0 < d) (hH : 0 ≤ H) (B J : ℝ) : 0 ≤ capRate B d H J := by
  have hs := sigma_pos hd
  exact le_trans (by positivity) (le_max_left _ _)

theorem capRate_zero (B d : ℝ) : capRate B d 0 0 = 0 := by simp [capRate]

theorem capRate_loss (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hr : 0 ≤ r) (hrX : r ≤ X) (hrd : r * (d*sigma d) ≤ 1) (B : ℝ) :
    r * capRate B d H J ≤ max (H * (B^10)⁻¹) (J * X * (B^2)⁻¹) := by
  rw [capRate,mul_max_of_nonneg _ _ hr]
  apply max_le_max
  · rw [← mul_assoc,mul_left_comm r H]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hH hrd) (by positivity)
  rw [← mul_assoc,mul_left_comm r J]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right hr (sigma_le_one d)).trans hrX) hJ) (by positivity)

def errorEnvelope (B U H J D X : ℝ) :=
  max (H * (B^10)⁻¹) (J * X * (B^2)⁻¹) +
  D * (X * B^(-(33/100 : ℝ))) + shortTransportRate B U * (X * B^Scale.γ₂)

theorem errorEnvelope_nonneg (hB : 0 < B) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (J : ℝ) :
    0 ≤ errorEnvelope B U H J D X := by
  have hs := shortTransportRate_nonneg hB hU
  unfold errorEnvelope
  exact add_nonneg (add_nonneg ((by positivity : 0 ≤ H * (B^10)⁻¹).trans (le_max_left _ _))
    (by positivity)) (by positivity)

theorem errorRate_loss (hB : 0 < B) (hd : B^(-Scale.γ₂) ≤ d) (hU : 0 ≤ U)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hW : 0 ≤ W) (hD : 0 ≤ D)
    {D' : ℝ} (hD' : C*W+D ≤ D') (hr : 0 ≤ r) (hrX : r ≤ X) (hrd : r * (d*sigma d) ≤ 1) :
    r * errorRate B d U (capRate B d H J) C W D ≤ errorEnvelope B U H J D' X := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hs := sigma_pos hd'
  have hX := hr.trans hrX
  have hS : 0 ≤ commutatorScale B d (3/2) := by unfold commutatorScale; positivity
  have hc := shortTransportRate_nonneg hB hU
  rw [errorRate,errorEnvelope,mul_add,mul_add,mul_left_comm r (C*W+D),
    mul_left_comm r (shortTransportRate B U)]
  exact add_le_add (add_le_add (capRate_loss hH hJ hr hrX hrd B)
    (mul_le_mul hD' (mul_le_mul hrX (commutatorScale_public hB hd).1 hS hX)
      (mul_nonneg hr hS) ((add_nonneg (mul_nonneg hC hW) hD).trans hD')))
    (mul_le_mul_of_nonneg_left (mul_le_mul hrX (inv_le_of_cutoff hB hd)
      (inv_pos.mpr hd').le hX) hc)

theorem errorRate_public (hB : 1 ≤ B) (hd : B^(-Scale.γ₂) ≤ d) (hU : 0 ≤ U)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hW : 0 ≤ W) (hD : 0 ≤ D)
    {D' : ℝ} (hD' : C*W+D ≤ D') {M : ℝ≥0∞}
    (h : M ≤ ENNReal.ofReal (errorRate B d U (capRate B d H J) C W D)) :
    M ≤ ENNReal.ofReal (errorEnvelope B U H J D' 1) ∧
    ENNReal.ofReal d⁻¹ * M ≤ ENNReal.ofReal (errorEnvelope B U H J D' (B^Scale.γ₂)) := by
  have hB' := zero_lt_one.trans_le hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  have he {r X : ℝ} := errorRate_loss (r := r) (X := X) hB' hd hU hH hJ hC hW hD hD'
  refine ⟨h.trans (ENNReal.ofReal_le_ofReal ?_), (mul_le_mul_right h _).trans ?_⟩
  · simpa only [one_mul] using he (r := 1) (X := 1) zero_le_one le_rfl
      (by rw [one_mul]; exact mul_sigma_le_one hd')
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hd').le]
  exact ENNReal.ofReal_le_ofReal (he (inv_pos.mpr hd').le (inv_le_of_cutoff hB' hd)
    (by rw [inv_mul_cancel_left₀ hd'.ne']; exact sigma_le_one _))

theorem shortTransportRate_public (hB : 1 ≤ B) (hU : 0 ≤ U) :
    shortTransportRate B U ≤
      shortConstant U * (16*(3/π)^3+1) * B^(-(29/20 : ℝ)) := by
  have hb := zero_lt_one.trans_le hB
  have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hB (by norm_num : -(9/20:ℝ) ≤ 0)
  have h₂ : (B^2)⁻¹ ≤ B^(-(29/20 : ℝ)) := by
    rw [← Real.rpow_ofNat, ← Real.rpow_neg hb.le]
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  rw [shortTransportRate,mul_assoc (shortConstant U),add_mul (16*(3/π)^3),one_mul]
  apply mul_le_mul_of_nonneg_left _ (shortConstant_nonneg hU)
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) h₂
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) h₁)
    (by positivity : 0 ≤ 8*(3/π)^3)).trans_eq (by ring)

def errorConstant (U H J D : ℝ) := max H J + D + shortConstant U * (16*(3/π)^3+1)

theorem errorEnvelope_bound (hB : 1 ≤ B) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) {e : ℝ} (he : 0 ≤ e) (D : ℝ) :
    errorEnvelope B U H J D (B^e) ≤ errorConstant U H J D * B^(e-33/100) := by
  have hB' := zero_lt_one.trans_le hB
  have hm := shortConstant_nonneg hU
  rw [errorEnvelope,errorConstant,add_mul,add_mul,Real.rpow_sub hB',
    div_eq_mul_inv (B^e), ← Real.rpow_neg hB'.le]
  refine add_le_add (add_le_add (max_le ?_ ?_) le_rfl) ?_
  · apply mul_le_mul (le_max_left _ _) _ (by positivity) (le_max_of_le_left hH)
    rw [← Real.rpow_ofNat,← Real.rpow_neg hB'.le,← Real.rpow_add hB']
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num;linarith)
  · rw [mul_assoc J]
    apply mul_le_mul (le_max_right _ _) _ (by positivity) (le_max_of_le_right hJ)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_ofNat,← Real.rpow_neg hB'.le]
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  refine (mul_le_mul_of_nonneg_right (shortTransportRate_public hB hU) (by positivity)).trans ?_
  rw [mul_assoc (shortConstant U * _),← Real.rpow_add hB',← Real.rpow_add hB',
    ← Real.rpow_add hB']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
    (by unfold Scale.γ₂; linarith)) (by positivity)

theorem errorEnvelope_public (hB : 1 ≤ B) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) (D : ℝ) :
    errorEnvelope B U H J D 1 ≤ errorConstant U H J D * B^(-(33/100 : ℝ)) ∧
    errorEnvelope B U H J D (B^Scale.γ₂) ≤ errorConstant U H J D * B^(-(8/25 : ℝ)) := by
  constructor
  · simpa using errorEnvelope_bound hB hU hH hJ (le_refl 0) D
  · have h := errorEnvelope_bound hB hU hH hJ (by norm_num [Scale.γ₂] : 0 ≤ Scale.γ₂) D
    rwa [show Scale.γ₂-33/100 = -(8/25 : ℝ) by norm_num [Scale.γ₂]] at h

theorem dampingProductCost_scale (hd : 0 < d) (B : ℝ) :
    dampingProductCost d (coarseRadius B d) =
      dampingProductCost 1 (coarseRadius B 1) := by
  simp only [dampingProductCost,coarseRadius,mul_one]
  rw [mul_comm _ d,div_mul_eq_div_div,div_self hd.ne']

theorem sliceNorm_zero (L d : ℝ) (k : ℕ) (p : ℝ≥0∞) : sliceNorm L d k p 0 = 0 := by
  have h : SmoothSlice 0 := fun _ => contDiff_const
  simpa using sliceNorm_smul L d k p h 0

theorem cutoff_free_bound (L d r₀ B : ℝ) (v : Velocity) (a b : ℝ)
    (I : Finset ℤ) (s : ℤ → ℝ) (Y : ℤ → ℝ → Slice) (t : ℝ) :
    sliceNorm L d 1 1 (cutoffError L r₀ v a b I s (timeWeights none s) Y t) ≤
      ENNReal.ofReal (capRate B d 0 0) := by
  rw [show timeWeights none s = (fun _ _ => 1) from rfl,
    cutoffError_free,sliceNorm_zero,capRate_zero,ENNReal.ofReal_zero]

variable {o q : ℤ} {L ℓ A p c a b t z : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {Y : ℤ → ℝ → Slice} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
  {hc : c < 1/4} {w : Bands L ℓ} {T : Option ℝ}

def longConstant (B P A p : ℝ) (hc : c < 1/4) (T : Option ℝ) (z : ℝ) : ℝ :=
  selectedCommutatorConstant B Scale.γ₂ P A p hc T z * ((2*p+c)/3)⁻¹ +
    selectedDampingConstant B Scale.γ₂ 1 P A p hc T z

theorem longConstant_nonneg (hB : 1 ≤ B) (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c)
    (hc : c < 1/4) (hz : 0 < z) (P : ℝ) (T : Option ℝ) :
    0 ≤ longConstant B P A p hc T z :=
  add_nonneg (mul_nonneg (selectedCommutatorConstant_nonneg
    (zero_lt_one.trans_le hB) hA hp hc₀ hc hz _ P T) (by positivity))
    (selectedDampingConstant_nonneg hB zero_lt_one hA hp hc₀ hc hz _ _ T)

theorem JointBound.error_public (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b) (hU : 0 ≤ U)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B)
    (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hcut : sliceNorm L (wavelength L w) 1 1 (cutoffError L
      (coarseRadius B (wavelength L w)) v a b (Finset.Ico o q) s (timeWeights T s) Y t)
      ≤ ENNReal.ofReal (capRate B (wavelength L w) H J)) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := potentialError (wavelength_pos hL w) hL (√B)⁻¹ (coarseRadius B d)
      v a b s (timeWeights T s) Y h t
    let P := selectionP I.card B L ℓ
    let K := errorConstant U H J (longConstant B P A p hc T z)
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal (K * B^(-(33/100 : ℝ))) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 E ≤ ENNReal.ofReal (K * B^(-(8/25 : ℝ))) := by
  let d := wavelength L w
  let P := selectionP (Finset.Ico o q).card B L ℓ
  have hd : 0 < d := wavelength_pos hL w
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have he := hy.error hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hU h hΔ
    (capRate_nonneg hd hH B J) hcut
  have hC := selectedCommutatorConstant_nonneg hB' hA hp hc₀ hc hz Scale.γ₂ P T
  have hD := selectedDampingConstant_nonneg hB hd hA hp hc₀ hc hz Scale.γ₂ P T
  have hc' : 0 < (2*p+c)/3 := by positivity
  have hW := heatWindow_nonneg hc' hd (by positivity : 0 < (√B)⁻¹) ht.1
  obtain ⟨he₀,he₁⟩ := errorRate_public hB (hℓ.trans ((mem_retained hℓ').mp w.property))
    hU hH hJ hC hW hD (D' := longConstant B P A p hc T z) (by
      unfold longConstant selectedDampingConstant
      rw [dampingProductCost_scale hd]
      exact add_le_add (mul_le_mul_of_nonneg_left (heatWindow_le_inv hc' _ _ _ _) hC) le_rfl) he
  obtain ⟨hm₀,hm₁⟩ := errorEnvelope_public hB hU hH hJ (longConstant B P A p hc T z)
  exact ⟨he₀.trans (ENNReal.ofReal_le_ofReal hm₀),he₁.trans (ENNReal.ofReal_le_ofReal hm₁)⟩

theorem JointBound.cutoff_margin {cE δ : ℝ} (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 < B) (hL : 1 ≤ L) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B)) (ht : t ∈ Icc a b)
    (hC : 0 < C) (hsize : 1 ≤ C * Real.log B) (h20 : 20 ≤ c*C)
    (hcE : 0 < cE) (hδ : 0 < δ) (he : L * δ = B ^ (1-Scale.γ₁)) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let T := some (timeCap B L d C (timeFraction cE δ))
    let H := prefixOneConstant B Scale.γ₂ A (cutoffVariation/2) hc 3
    let J := cutoffHigh B (selectionP I.card B L ℓ) A p hc C cE
    (∀ r ∈ T, 0 < r) ∧ 0 ≤ H ∧ 0 ≤ J ∧
    sliceNorm L d 1 1 (cutoffError L (coarseRadius B d) v a b I s (timeWeights T s) Y t) ≤
      ENNReal.ofReal (capRate B d H J) := by
  have h₁ := zero_lt_one.trans hB
  have h₂ := zero_lt_one.trans_le hL
  refine ⟨?_,prefixOneConstant_nonneg h₁ hA (div_nonneg cutoffVariation_nonneg zero_le_two)
    hc₀ hc _ _,cutoffHigh_nonneg hB _ hA hp hc hC cE,?_⟩
  · intro r hr
    rw [← Option.mem_some_iff.mp hr]
    exact timeCap_pos hB h₂ (wavelength_pos h₂ w) hC (timeFraction_pos hcE hδ)
  exact (sliceNorm_mono _ le_rfl (by decide : 1 ≤ 3) _ _).trans
    (hy.cutoff hv hB hL hℓ hA hp hc₀ ho hs hm hsp ht hC hsize h20 hcE hδ he)

end Hexagon.Damped
