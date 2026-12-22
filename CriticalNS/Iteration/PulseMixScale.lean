module

public import CriticalNS.Iteration.PulseMixCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
实际混合项的物理代价。允许新旧脉冲使用不同核、半径和对数界。
宽漂移、旧小脉冲、修正和新脉冲之间的相互作用逐项保留。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ}
  {u v z : Slice} {K : ι → Hill.Kernel} {ξ : ι → Vec} {X : ι → Torus} {r A : ι → ℝ}
  {K' : κ → Hill.Kernel} {η : κ → Vec} {Y : κ → Torus} {s B S L' : κ → ℝ}
  {b l P Q L F G O : ℝ}

theorem smooth_wave_family {a : ι → ℝ} (hl : 0 < l)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (ξ : ι → Vec) (X : ι → Torus) :
    ∀ i ∈ I, SmoothSlice (a i • profile l (r i) (K i) (ξ i) (X i)) := by
  intro i hi
  exact (smooth_profile hl (hr i hi)
    (by nlinarith [mul_pos hl (hr i hi), hs i hi, hK i hi] : l*r i*(K i).rOut < 1/2)
    (ξ i) (X i)).smul _

theorem small_old_products (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (h₃ : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (h₂ : ∀ i ∈ I, |A i| * r i ^ 2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (hlog : ∀ i ∈ I, profileLog (l*r i) ≤ L)
    (ht : ∀ j ∈ J, 0 < s j ∧ l*s j ≤ 1/100 ∧ s j ≤ b^(-(9/20:ℝ)))
    (hK' : ∀ j ∈ J, (K' j).rOut ≤ 1) (hη : ∀ j ∈ J, ‖η j‖ = 1)
    (hB : ∀ j ∈ J, |B j| * s j ≤ S j * √b)
    (hL' : ∀ j ∈ J, 0 ≤ L' j ∧ profileLog (l*s j) ≤ L' j)
    (hsep : ∀ i ∈ I, ∀ j ∈ J, l * separation b ≤ flatDist (X i) (Y j)) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (X i)
    let f := ∑ j ∈ J, B j • profile l (s j) (K' j) (η j) (Y j)
    ∀ i ∈ I, EntryProducts l f (w i) (∑ j ∈ J, priorPairScale b (S j) (L' j) P Q L) := by
  intro w f i hi
  have hw := smooth_wave_family (a := A) hl hr hs hK ξ X
  have hv := smooth_wave_family (a := B) hl (fun j hj => (ht j hj).1)
    (fun j hj => (ht j hj).2.1) hK' η Y
  refine EntryProducts.sum_left hv (hw i hi) fun j hj => ?_
  exact prior_products hl hb (hsep i hi j hj) (hr i hi) (hs i hi) (hK i hi) (hξ i hi)
    (ht j hj).1 (ht j hj).2.1 (hK' j hj) (hη j hj) (h₃ i hi) (h₂ i hi)
    (ht j hj).2.2 (hB j hj) hL (hlog i hi) (hL' j hj).1 (hL' j hj).2

def mixPulsePrice (n : ℕ) (b P Q L F G O a c : ℝ) :=
  mixCost n a c (3*F * waveMassCost P L * b^(-(11/20:ℝ)))
    (G * waveMassCost P L * b^(-(1/10:ℝ))) O
    ((2 * (entryMassCost*L*P) + entrySlopeCost*Q) * b^(-(1/2:ℝ)))
    (newPairScale b (separation b) P Q L)

theorem mix_pulse_price (hl : 0 < l) (hb : 1 ≤ b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (h₃ : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (h₂ : ∀ i ∈ I, |A i| * r i ^ 2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (hlog : ∀ i ∈ I, profileLog (l*r i) ≤ L)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ))) (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G * b^((7/5:ℝ)))
    (hz : SmoothSlice z) (hz₀ : ∀ x, ‖z x‖ ≤ 1) (hz₁ : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1)
    (hv : SmoothSlice v)
    (hO : ∀ i ∈ I, EntryProducts l v (A i • profile l (r i) (K i) (ξ i) (X i)) O) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (X i)
    ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c (mixStress I u v z X w) ≤ mixPulsePrice I.card b P Q L F G O a c := by
  intro w a ha c hc
  have hb' : 0 < b := by linarith
  have hw := smooth_wave_family (a := A) hl hr hs hK ξ X
  have hd (i : ι) (hi : i ∈ I) := wave_drift hl (hr i hi) (hs i hi) (hK i hi)
    (hξ i hi) hb' (h₃ i hi) hL (hlog i hi) hu hu₀ hF hG (X i)
  refine mix_cost_uniform hl ha hc hu hv hz hw (fun i hi => (hd i hi).1)
    (fun i hi => (hd i hi).2.1) hO ?_ ?_
  · intro i hi
    exact (correction_products hl hb (hr i hi) (hs i hi) (hK i hi) (hξ i hi)
      (h₃ i hi) (h₂ i hi) hL (hlog i hi) (X i) hz hz₀ hz₁).symm
  intro i hi j hj hji
  exact new_products hl hb' (separation_pos hb') (hsep i hi j hj hji)
    (hr i hi) (hs i hi) (hK i hi) (hξ i hi) (hr j hj) (hs j hj) (hK j hj) (hξ j hj)
    (h₃ i hi) (h₂ i hi) (h₃ j hj) (h₂ j hj) hL (hlog i hi) (hlog j hj)

def newPairCoefficient (P Q L : ℝ) :=
  2*(farValueCost*P)*(entryMassCost*L*P) +
  2*(farFirstCost*P)*(entryMassCost*L*P) +
  2*(farValueCost*P)*(entrySlopeCost*Q)

def priorPairCoefficient (S J P Q L : ℝ) :=
  farValueCost*S*(entryMassCost*L*P) + farValueCost*P*(entryMassCost*J*S) +
  ((farFirstCost*S*(entryMassCost*L*P) + farValueCost*P*(entrySlopeCost*S)) +
  (farValueCost*S*(entrySlopeCost*Q) + farFirstCost*P*(entryMassCost*J*S)))

theorem prior_budget_sum (hb : 1 ≤ b) (hS : ∀ j ∈ J, 0 ≤ S j) (hJ : ∀ j ∈ J, 0 ≤ L' j)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (Q : ℝ) :
    (∑ j ∈ J, priorPairScale b (S j) (L' j) P Q L) ≤
      (∑ j ∈ J, priorPairCoefficient (S j) (L' j) P Q L) * b^(-(3/5:ℝ)) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => priorPairScale_le hb (hS j hj) (hJ j hj) hP hL Q

def mixCoefficient (n : ℕ) (P Q L T R : ℝ) :=
  (n:ℝ) * (R * waveMassCost P L + 18*T +
    18*(2*(entryMassCost*L*P) + entrySlopeCost*Q) +
    ((n-1:ℕ):ℝ) * (9*newPairCoefficient P Q L))

theorem mixPulsePrice_le {T a c σ : ℝ} (n : ℕ) (hb : 1 ≤ b)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hO : O ≤ T * b^(-(3/5:ℝ))) (hσ : σ ≤ 1/2)
    (hd : a * (3*F * waveMassCost P L * b^(-(11/20:ℝ))) +
      c * (G * waveMassCost P L * b^(-(1/10:ℝ))) ≤
        (a*(3*F)+c*G) * waveMassCost P L * b^(-σ)) :
    mixPulsePrice n b P Q L F G O a c ≤ mixCoefficient n P Q L T (a*(3*F)+c*G) * b^(-σ) := by
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  have hp : 0 ≤ newPairCoefficient P Q L := by
    have hf := farValueCost_pos
    have hg := farFirstCost_pos
    unfold newPairCoefficient
    positivity
  have hp₀ := (newPairScale_le hb hP hL Q).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
      (by linarith : -(17/10:ℝ) ≤ -σ)) hp)
  have ho := hO.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith : -(3/5:ℝ) ≤ -σ)) hT)
  rw [mixPulsePrice, mixCost]
  conv_rhs =>
    rw [mixCoefficient, mul_assoc (n:ℝ), add_mul, add_mul, add_mul, mul_assoc 18 T,
      mul_assoc 18 (2*_+_), mul_assoc ((n-1:ℕ):ℝ), mul_assoc 9]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (add_le_add hd (mul_le_mul_of_nonneg_left ho (by norm_num))) ?_) ?_) (by positivity)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hσ)) (by positivity)) (by norm_num)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp₀ (by norm_num)) (by positivity)

theorem mixPulsePrice_bounds {T : ℝ} (n : ℕ) (hb : 1 ≤ b)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hO : O ≤ T * b^(-(3/5:ℝ))) (hF : 0 ≤ F) (G : ℝ) :
    mixPulsePrice n b P Q L F G O 1 0 ≤ mixCoefficient n P Q L T (3*F) * b^(-(1/2:ℝ)) ∧
    mixPulsePrice n b P Q L F G O 0 1 ≤ mixCoefficient n P Q L T G * b^(-(1/10:ℝ)) := by
  have hm : 0 ≤ waveMassCost P L := by
    have := velocityCost_pos
    unfold waveMassCost
    positivity
  constructor
  · have hd : 1 * (3*F * waveMassCost P L * b^(-(11/20:ℝ))) +
        0 * (G * waveMassCost P L * b^(-(1/10:ℝ))) ≤
        (1*(3*F)+0*G) * waveMassCost P L * b^(-(1/2:ℝ)) := by
      simp only [one_mul, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
        (by norm_num : -(11/20:ℝ) ≤ -(1/2:ℝ))) (by positivity)
    simpa only [one_mul, zero_mul, add_zero] using
      mixPulsePrice_le n hb hP hQ hL hT hO le_rfl hd
  · simpa only [one_mul, zero_mul, zero_add] using
      mixPulsePrice_le (F := F) (G := G) (a := 0) (c := 1) n hb hP hQ hL hT hO
        (by norm_num : (1/10:ℝ) ≤ 1/2) (by simp)

theorem mix_residual_bounds {T : ℝ} {R : TensorField} (hl : 0 < l) (hR : SmoothTensor R)
    (n : ℕ) (hb : 1 ≤ b) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hO : O ≤ T * b^(-(3/5:ℝ))) (hF : 0 ≤ F)
    (h : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c R ≤ mixPulsePrice n b P Q L F G O a c) :
    forceNorm (stressResidual l⁻¹ hR) ≤
      ENNReal.ofReal (mixCoefficient n P Q L T G * b^(-(1/10:ℝ))) ∧
    stressNorm l⁻¹ (stressResidual l⁻¹ hR) ≤
      ENNReal.ofReal (mixCoefficient n P Q L T (3*F) * b^(-(1/2:ℝ))) := by
  obtain ⟨hm,hd⟩ := mixPulsePrice_bounds n hb hP hQ hL hT hO hF G
  obtain ⟨h₀,h₁⟩ := weighted_residual hl hR h
  exact ⟨h₀.trans (ENNReal.ofReal_le_ofReal hd), h₁.trans (ENNReal.ofReal_le_ofReal hm)⟩

/-- 新脉冲与全部旧小核的有穷和。此处已不再假设任何分量乘积界。 -/
theorem actual_mix_price (hl : 0 < l) (hb : 1 ≤ b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (h₃ : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (h₂ : ∀ i ∈ I, |A i| * r i ^ 2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (hlog : ∀ i ∈ I, profileLog (l*r i) ≤ L)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (ht : ∀ j ∈ J, 0 < s j ∧ l*s j ≤ 1/100 ∧ s j ≤ b^(-(9/20:ℝ)))
    (hK' : ∀ j ∈ J, (K' j).rOut ≤ 1) (hη : ∀ j ∈ J, ‖η j‖ = 1)
    (hB : ∀ j ∈ J, |B j| * s j ≤ S j * √b)
    (hL' : ∀ j ∈ J, 0 ≤ L' j ∧ profileLog (l*s j) ≤ L' j)
    (hxy : ∀ i ∈ I, ∀ j ∈ J, l * separation b ≤ flatDist (X i) (Y j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ))) (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G * b^((7/5:ℝ)))
    (hz : SmoothSlice z) (hz₀ : ∀ x, ‖z x‖ ≤ 1) (hz₁ : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (X i)
    let v := ∑ j ∈ J, B j • profile l (s j) (K' j) (η j) (Y j)
    let O := ∑ j ∈ J, priorPairScale b (S j) (L' j) P Q L
    ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c (mixStress I u v z X w) ≤ mixPulsePrice I.card b P Q L F G O a c := by
  have hv := smoothSlice_sum J (smooth_wave_family (a := B) hl (fun j hj => (ht j hj).1)
    (fun j hj => (ht j hj).2.1) hK' η Y)
  exact mix_pulse_price hl hb hr hs hK hξ h₃ h₂ hL hlog hsep hu hu₀ hF hG hz hz₀ hz₁ hv
    (small_old_products hl (by linarith : 0 < b) hr hs hK hξ h₃ h₂ hL hlog
      ht hK' hη hB hL' hxy)

end CriticalNS.Pulse
