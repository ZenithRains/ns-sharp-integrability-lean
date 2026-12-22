module

public import CriticalNS.Correction.DampedSelected
public import CriticalNS.Correction.DampedOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 完整势与速度的两个端点

短项保留真实的时间长度和长波损失。在单带估计中使用随 d 变化的
精确常数，跨波段求和时可再取与 d 无关的上界。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory
open scoped ENNReal

variable {L d B γ P Q U A : ℝ} {f g : Slice}

def shortRatio (B d : ℝ) := (B^2)⁻¹ * max ((d^2)⁻¹) d⁻¹

theorem shortRatio_nonneg (hB : 0 < B) (hd : 0 < d) : 0 ≤ shortRatio B d := by
  unfold shortRatio
  positivity

theorem shortRatio_eq (hB : 0 < B) (hd : 0 < d) :
    shortRatio B d * (√B * d^3 * sigma d) = Scale.τ B * d := by
  have hs := Real.sqrt_pos.mpr hB
  unfold shortRatio Scale.τ sigma
  rcases le_total d 1 with h|h
  · have he := one_le_inv₀ hd |>.mpr h
    rw [min_eq_left he,max_eq_left (by rw [← inv_pow]; exact le_self_pow₀ he (by decide))]
    field_simp
    rw [Real.sq_sqrt hB.le]
  · have he := inv_le_one_of_one_le₀ h
    rw [min_eq_right he,max_eq_right (by
      rw [← inv_pow]
      exact pow_le_of_le_one (inv_pos.mpr hd).le he (by decide))]
    field_simp
    rw [Real.sq_sqrt hB.le]

theorem shortRatio_margin (hB : 1 ≤ B) (hγ : 0 ≤ γ) (hd : B^(-γ) ≤ d) :
    shortRatio B d ≤ B^(2*γ-2) := by
  have hB' := zero_lt_one.trans_le hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  have hi := inv_le_of_cutoff hB' hd
  have hp := Real.one_le_rpow hB hγ
  have hh : max ((d^2)⁻¹) d⁻¹ ≤ (B^γ)^2 :=
    max_le (by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hi 2)
      (hi.trans (le_self_pow₀ hp (by decide)))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (B^2)⁻¹)).trans_eq ?_
  rw [Real.rpow_sub hB', div_eq_mul_inv, mul_comm, ← Real.rpow_mul_natCast hB'.le]
  norm_num
  ring_nf
  simp

theorem shortRatio_public (hB : 1 ≤ B) (hd : B ^ (-Scale.γ₂) ≤ d) :
    shortRatio B d ≤ B ^ (-Scale.shortRatioDecay) := by
  have h := shortRatio_margin hB Scale.γ₂_nonneg hd
  rwa [show 2 * Scale.γ₂ - 2 = -Scale.shortRatioDecay by unfold Scale.shortRatioDecay; ring] at h

def shortConstant (U : ℝ) := bandPotentialConstant 3 * (U * (2/3))

theorem shortConstant_nonneg (hU : 0 ≤ U) : 0 ≤ shortConstant U :=
  mul_nonneg (bandPotentialConstant_pos _).le (mul_nonneg hU (by norm_num))

structure PotentialBounds (L d B P Q : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  top : sliceNorm L d 3 ∞ f ≤ ENNReal.ofReal (P * Scale.τ B * (d^2)⁻¹)
  one : sliceNorm L d 3 1 f ≤ ENNReal.ofReal (Q * (√B * d^3 * sigma d))

structure VelocityBounds (L d B P Q : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  mean : (∫ x, f x ∂dx) = 0
  solenoidal : divergenceX f = 0
  top : sliceNorm L d 2 ∞ f ≤ ENNReal.ofReal (P * Scale.τ B * (d^3)⁻¹)
  one : sliceNorm L d 2 1 f ≤ ENNReal.ofReal (Q * (√B * d^2 * sigma d))

theorem PotentialBounds.curl (h : PotentialBounds L d B P Q f) (hd : 0 < d) :
    VelocityBounds L d B P Q (physicalCurl L f) := by
  refine ⟨smooth_physicalCurl h.smooth _,physicalCurl_zero_mean h.smooth _,
    physicalCurl_divergence h.smooth _,?_,?_⟩
  · refine (sliceNorm_curl h.smooth hd L 2 le_top).trans
      ((mul_le_mul_right h.top _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hd).le]
    congr 1
    field_simp
  · refine (sliceNorm_curl h.smooth hd L 2 le_rfl).trans
      ((mul_le_mul_right h.one _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hd).le]
    congr 1
    field_simp

theorem PotentialBounds.mono (h : PotentialBounds L d B P Q f) (hB : 0 < B) (hd : 0 < d)
    {P' Q' : ℝ} (hP : P ≤ P') (hQ : Q ≤ Q') : PotentialBounds L d B P' Q' f := by
  have hτ := Scale.τ_pos hB
  have hs := sigma_pos hd
  exact ⟨h.smooth,h.top.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    h.one.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

theorem add_short_bounds (hB : 0 < B) (hd : 0 < d) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hU : 0 ≤ U) (hf : SmoothSlice f) (hg : SmoothSlice g)
    (hft : sliceNorm L d 3 ∞ f ≤ ENNReal.ofReal (P * Scale.τ B * (d^2)⁻¹ * sigma d))
    (hfo : sliceNorm L d 3 1 f ≤ ENNReal.ofReal (Q * (√B * d^3 * sigma d)))
    (hgt : sliceNorm L d 3 ∞ g ≤ ENNReal.ofReal
      (bandPotentialConstant 3 * (U * (2*Scale.τ B/3) * (d^2)⁻¹)))
    (hgo : sliceNorm L d 3 1 g ≤ ENNReal.ofReal
      (bandPotentialConstant 3 * (U * (2*Scale.τ B/3) * d))) :
    PotentialBounds L d B (P*sigma d + shortConstant U)
      (Q + shortConstant U * shortRatio B d) (f+g) := by
  have hs := sigma_pos hd
  have hτ := Scale.τ_pos hB
  have hc := bandPotentialConstant_pos 3
  refine ⟨hf.add hg,?_,?_⟩
  · refine (sliceNorm_add_le L d 3 le_top hf hg).trans ((add_le_add hft hgt).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),shortConstant]
    congr 1
    ring
  · refine (sliceNorm_add_le L d 3 le_rfl hf hg).trans ((add_le_add hfo hgo).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul,mul_assoc (shortConstant U),
      shortRatio_eq hB hd,shortConstant]
    congr 1
    ring

variable {o q : ℤ} {p c a b t ℓ : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {Y : ℤ → ℝ → Slice} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
  {T : Option ℝ} {hc : c < 1/4} {w : Bands L ℓ}

theorem JointBound.potential (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b) (hU : 0 ≤ U)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j)) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := correctedPotential (wavelength_pos hL w) hL (coarseRadius B d)
      v a b s (timeWeights T s) Y h t
    let P := stepTopConstant (selectionP I.card B L ℓ) A p hc T
    let Q := prefixOneConstant B γ A 1 hc 3
    PotentialBounds L d B (P*sigma d + shortConstant U)
      (Q + shortConstant U * shortRatio B d) H := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  have hτ := Scale.τ_pos hB'
  obtain ⟨hf,htop⟩ := hy.top hv hB hL hℓ' hA hp ho hs hm hT ht le_rfl
  have hone := (hy.one hv hB hL hℓ hA hc₀ hs hsp T ht le_rfl).2
  simp only [sub_self,mul_zero,neg_zero,Real.exp_zero,mul_one] at htop hone
  obtain ⟨hgo,hgt⟩ := shortSum_bounds hd hL h hU hsp (ρ := 2*Scale.τ B/3)
    (by positivity) (by linarith) (fun _ => le_rfl) (fun _ => le_rfl) a b t 3
  exact add_short_bounds hB' hd (stepTopConstant_nonneg _ hA hp hc T)
    (prefixOneConstant_nonneg hB' hA zero_le_one hc₀ hc γ 3) hU hf
    (shortSum_smooth hd hL a b s h t) htop hone hgt hgo

def potentialTop (D A p : ℝ) (hc : c < 1/4) (T : Option ℝ) (U : ℝ) :=
  stepTopConstant D A p hc T + shortConstant U

def potentialOne (B γ A : ℝ) (hc : c < 1/4) (U : ℝ) :=
  prefixOneConstant B γ A 1 hc 3 + shortConstant U * B^(2*γ-2)

theorem potentialTop_nonneg (D : ℝ) (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4)
    (T : Option ℝ) (hU : 0 ≤ U) :
    0 ≤ potentialTop D A p hc T U :=
  add_nonneg (stepTopConstant_nonneg D hA hp hc T) (shortConstant_nonneg hU)

theorem potentialOne_nonneg (hB : 0 < B) (γ : ℝ) (hA : 0 ≤ A) (hc₀ : 0 < c)
    (hc : c < 1/4) (hU : 0 ≤ U) :
    0 ≤ potentialOne B γ A hc U :=
  add_nonneg (prefixOneConstant_nonneg hB hA zero_le_one hc₀ hc γ 3)
    (mul_nonneg (shortConstant_nonneg hU) (Real.rpow_nonneg hB.le _))

theorem JointBound.uniform (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b) (hU : 0 ≤ U)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j)) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := correctedPotential (wavelength_pos hL w) hL (coarseRadius B d)
      v a b s (timeWeights T s) Y h t
    let P := potentialTop (selectionP I.card B L ℓ) A p hc T U
    let Q := potentialOne B γ A hc U
    PotentialBounds L d B P Q H ∧ VelocityBounds L d B P Q (physicalCurl L H) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  have he := hy.potential hv hB hL hℓ hA hp hc₀ ho hs hm hsp hT ht hU h
  have hu := he.mono hB' hd
    (add_le_add (mul_le_of_le_one_right (stepTopConstant_nonneg _ hA hp hc T)
      (sigma_le_one _)) le_rfl)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (shortRatio_margin hB hγ (hℓ.trans ((mem_retained hℓ').mp w.property)))
      (shortConstant_nonneg hU)))
  exact ⟨hu,hu.curl hd⟩

end CriticalNS.Damped
