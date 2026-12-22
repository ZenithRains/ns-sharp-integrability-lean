module

public import CriticalNS.Iteration.PulseEntries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
第 4 节分离脉冲的相互作用。P、Q 分别控制振幅乘半径三次和二次，
L 只在需要速度质量的项中出现。允许两脉冲使用不同半径与平滑核。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale
open scoped Real

variable {l r s b d A B P Q S L J : ℝ} {K K' : Hill.Kernel} {ξ η : Vec} {x y : Torus}

/-- 半径下界 c/b 与三阶矩给出二阶矩。 -/
theorem new_second_moment {c : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) :
    |A| * r^2 ≤ (P/c) * b^(-(1/2:ℝ)) := by
  have ht : b * τ b = b^(-(1/2:ℝ)) := by
    rw [τ_rpow hb]
    calc
      _ = b^(1:ℝ) * b^(-(3/2:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hb]; norm_num
  rw [← ht, div_mul_eq_mul_div, le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ |A| * r^2)).trans ?_
  convert mul_le_mul_of_nonneg_left h₃ hb.le using 1 <;> ring

theorem new_entry_bounds (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hd : 0 < d)
    (h₃ : |A| * r^3 ≤ P * τ b) (h₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (x : Torus) (j i : Axis) :
    let f := entry l r K ξ x A i
    SmoothScalar f ∧
    FarBound f x l d (farValueCost * P * τ b / d^3) ∧
    FarBound (spatialD l j f) x l d (farFirstCost * P * τ b / d^4) ∧
    mass (boxVolume l) f ≤ entryMassCost * L * P * τ b ∧
    mass (boxVolume l) (spatialD l j f) ≤ entrySlopeCost * Q * b^(-(1/2:ℝ)) := by
  simpa only [mul_assoc] using entry_bounds hl hr hr' hK hξ hd h₃ h₂ hL hlog x j i

def newPairScale (b d P Q L : ℝ) :=
  pairScale b d (2*(farValueCost*P)*(entryMassCost*L*P))
    (2*(farFirstCost*P)*(entryMassCost*L*P)) (2*(farValueCost*P)*(entrySlopeCost*Q))

theorem new_pair (hl : 0 < l) (hb : 0 < b) (hd : 0 < d) (hsep : l*d ≤ flatDist x y)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hB₃ : |B| * s^3 ≤ P * τ b) (hB₂ : |B| * s^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (hc : profileLog (l*s) ≤ L)
    (i k j : Axis) :
    let f := entry l r K ξ x A i
    let g := entry l s K' η y B k
    mass (boxVolume l) (f*g) + mass (boxVolume l) (spatialD l j (f*g)) ≤
      newPairScale b d P Q L := by
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA₃)
    (τ_pos hb)
  obtain ⟨hf, hf₀, hf₁, hfM, hfN⟩ :=
    new_entry_bounds hl hr hr' hK hξ hd hA₃ hA₂ hL ha x j i
  obtain ⟨hg, hg₀, hg₁, hgM, hgN⟩ :=
    new_entry_bounds hl hs hs' hK' hη hd hB₃ hB₂ hL hc y j k
  exact pair_integral hf hg hl hb hd (mul_nonneg farValueCost_pos.le hP)
    (mul_nonneg farFirstCost_pos.le hP) hsep hf₀ hg₀ hf₁ hg₁ hfM hgM hfN hgN

theorem newPairScale_le (hb : 1 ≤ b) (hP : 0 ≤ P) (hL : 0 ≤ L) (Q : ℝ) :
    newPairScale b (separation b) P Q L ≤
      (2*(farValueCost*P)*(entryMassCost*L*P) +
        2*(farFirstCost*P)*(entryMassCost*L*P) +
        2*(farValueCost*P)*(entrySlopeCost*Q)) * b^(-(17/10:ℝ)) := by
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hm := entryMassCost_pos
  exact pairScale_le hb (by positivity) (by positivity)

/-- 旧脉冲的尺度变换已计入振幅 B 和半径 s。 -/
theorem prior_moments (hb : 0 < b) (hs : 0 < s) (hs₀ : s ≤ b^(-(9/20:ℝ)))
    (hB : |B| * s ≤ S * √b) :
    |B| * s^3 ≤ S * (√b * b^(-(18/20:ℝ))) ∧
    |B| * s^2 ≤ S * b^((1/20:ℝ)) := by
  have hS := nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg B) hs.le).trans hB)
    (Real.sqrt_pos.mpr hb)
  constructor
  · rw [show |B| * s^3 = |B| * s * s^2 by ring, ← mul_assoc]
    refine mul_le_mul hB ?_ (sq_nonneg _) (by positivity)
    refine (pow_le_pow_left₀ hs.le hs₀ 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hb.le]
    norm_num
  · rw [pow_two, ← mul_assoc]
    refine (mul_le_mul hB hs₀ hs.le (by positivity)).trans_eq ?_
    rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hb]
    norm_num

theorem prior_entry_bounds (hl : 0 < l) (hb : 0 < b)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK : K.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hs₀ : s ≤ b^(-(9/20:ℝ))) (hB : |B| * s ≤ S * √b)
    (hJ : 0 ≤ J) (hlog : profileLog (l*s) ≤ J)
    (hsep : l * separation b ≤ flatDist x y) (j i : Axis) :
    let u := entry l s K η y B i
    SmoothScalar u ∧
    NearBound u x l (separation b) (farValueCost * S * b^(-(1/10:ℝ))) ∧
    NearBound (spatialD l j u) x l (separation b) (farFirstCost * S) ∧
    mass (boxVolume l) u ≤ entryMassCost * J * S * b^(-(2/5:ℝ)) ∧
    mass (boxVolume l) (spatialD l j u) ≤ entrySlopeCost * S * b^((1/20:ℝ)) := by
  obtain ⟨h₃,h₂⟩ := prior_moments hb hs hs₀ hB
  obtain ⟨hu, hf, hg, hm, hn⟩ :=
    entry_bounds hl hs hs' hK hη (separation_pos hb) h₃ h₂ hJ hlog y j i
  have hd : √b * b^(-(18/20:ℝ)) = b^(-(2/5:ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]
    norm_num
  rw [← mul_assoc, mul_div_assoc, (prior_core_near hb).1] at hf
  rw [← mul_assoc, mul_div_assoc, (prior_core_near hb).2, mul_one] at hg
  rw [hd, ← mul_assoc] at hm
  rw [← mul_assoc] at hn
  exact ⟨hu, near_of_separated hl hsep hf, near_of_separated hl hsep hg, hm, hn⟩

def priorPairScale (b S J P Q L : ℝ) := priorScale b
  (farValueCost*S) (farFirstCost*S) (farValueCost*P) (farFirstCost*P)
  (entryMassCost*J*S) (entrySlopeCost*S) (entryMassCost*L*P) (entrySlopeCost*Q)

theorem prior_pair (hl : 0 < l) (hb : 0 < b) (hsep : l * separation b ≤ flatDist x y)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hs₀ : s ≤ b^(-(9/20:ℝ))) (hB : |B| * s ≤ S * √b)
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (hJ : 0 ≤ J) (hc : profileLog (l*s) ≤ J)
    (i k j : Axis) :
    let w := entry l r K ξ x A i
    let u := entry l s K' η y B k
    mass (boxVolume l) (u*w) + mass (boxVolume l) (spatialD l j (u*w)) ≤
      priorPairScale b S J P Q L := by
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA₃)
    (τ_pos hb)
  have hS := nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg B) hs.le).trans hB)
    (Real.sqrt_pos.mpr hb)
  obtain ⟨hw, hw₀, hw₁, hwM, hwN⟩ :=
    new_entry_bounds hl hr hr' hK hξ (separation_pos hb) hA₃ hA₂ hL ha x j i
  obtain ⟨hu, hu₀, hu₁, huM, huN⟩ :=
    prior_entry_bounds hl hb hs hs' hK' hη hs₀ hB hJ hc hsep j k
  rw [mul_div_assoc] at hw₀ hw₁
  exact prior_integral hu hw hb (mul_nonneg farValueCost_pos.le hS)
    (mul_nonneg farFirstCost_pos.le hS) (mul_nonneg farValueCost_pos.le hP)
    (mul_nonneg farFirstCost_pos.le hP) hu₀ hu₁ hw₀ hw₁ huM huN hwM hwN

theorem priorPairScale_le (hb : 1 ≤ b) (hS : 0 ≤ S) (hJ : 0 ≤ J)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (Q : ℝ) :
    priorPairScale b S J P Q L ≤
      (farValueCost*S*(entryMassCost*L*P) + farValueCost*P*(entryMassCost*J*S) +
        ((farFirstCost*S*(entryMassCost*L*P) + farValueCost*P*(entrySlopeCost*S)) +
        (farValueCost*S*(entrySlopeCost*Q) + farFirstCost*P*(entryMassCost*J*S)))) *
        b^(-(3/5:ℝ)) := by
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  exact priorScale_le hb (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)

theorem correction_pair {u : Torus → ℝ} (hl : 0 < l) (hb : 1 ≤ b)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (x : Torus) (i j : Axis)
    (hu : SmoothScalar u) (hu₀ : ∀ t, |u t| ≤ 1) (hu₁ : ∀ t, |spatialD l j u t| ≤ 1) :
    let w := entry l r K ξ x A i
    mass (boxVolume l) (w*u) + mass (boxVolume l) (spatialD l j (w*u)) ≤
      (2 * (entryMassCost*L*P) + entrySlopeCost*Q) * b^(-(1/2:ℝ)) := by
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA₃)
    (τ_pos (by linarith : 0 < b))
  have hm := entryMassCost_pos
  obtain ⟨hw, _, _, hwM, hwN⟩ :=
    new_entry_bounds hl hr hr' hK hξ zero_lt_one hA₃ hA₂ hL ha x j i
  exact correction_integral hu hw hb (by positivity : 0 ≤ entryMassCost*L*P) hu₀ hu₁ hwM hwN

end CriticalNS.Pulse
