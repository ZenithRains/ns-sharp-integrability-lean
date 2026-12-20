module

public import Hexagon.DampedChosen
public import Hexagon.DampedVariation
public import Hexagon.DampedTimeCap
public import Hexagon.PrefixGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 时间截断误差

热尾估计仅用积分端点和脉冲间距。第二个估计先对加权有符号前缀
取上确界，最后乘物理体积。两者都保留完整长波增益和导数尺度。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Set
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {Y : ι → ℝ → Slice}
  {L d r₀ a b t ν c A τ T B γ K : ℝ} {k n : ℕ} {v : Velocity}

/-- 任意正热扩散率和采样间隔。截断窗口不要求与热时间有固定比例。 -/
theorem TransportOn.cutoff_tail (hv : TransportOn v a b) (hL : 0 < L)
    (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ≤ t → a ≤ s j)
    (hτ : 0 < τ) (hsp : Spaced I s τ) (hc : 0 < c) (hc' : c < 1/4) (hν : 0 < ν)
    (hA : 0 ≤ A) (hT : 0 < T)
    (hY : ∀ j ∈ I, s j ≤ t → HeatImpulse L d ν (s j) (A*τ) (Y j)) :
    sliceNorm L d k 1 (cutoffError L r₀ v a b I s (timeWeight T s) Y t) ≤
      ENNReal.ofReal ((normCost k).toReal * impulseConstant hc' k * A *
        (cutoffVariation/2) * (τ / bandTime d ν + c⁻¹) * (d * sigma d) *
        (bandTime d ν / T * Real.exp (-(c*T/(2 * bandTime d ν))))) := by
  have hw : 0 ≤ cutoffVariation / 2 / T :=
    div_nonneg (div_nonneg cutoffVariation_nonneg zero_le_two) hT.le
  have hb := (hv.prefix_heat_one (ω := fun j => deriv (timeWeight T s j)) (D := T/2)
    hL hd hr hk ht le_rfl (fun j hj h => ⟨hs j hj h, h.trans ht.2⟩)
    hτ hsp hc hc' hν hA hw (fun j _ _ => abs_deriv_timeWeight_le hT s j t)
    (fun _ _ _ hj => (deriv_timeWeight_support hT hj).1.le) hY).2
  rw [sub_self, max_eq_right (by positivity : 0 ≤ T/2)] at hb
  refine hb.trans_eq ?_
  have h₀ := bandTime_pos hd hν
  have he : c / bandTime d ν * (T / 2) = c*T / (2 * bandTime d ν) := by ring
  rw [he]
  congr 1
  field_simp

theorem TransportOn.cutoff_tail_scaled (hv : TransportOn v a b) (hL : 0 < L)
    (hB : 0 < B) (hd : B ^ (-γ) ≤ d) (hr : d ≤ r₀) (hk : k ≤ 6) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ≤ t → a ≤ s j)
    (hsp : Spaced I s (Scale.τ B)) (hc : 0 < c) (hc' : c < 1/4)
    (hA : 0 ≤ A) (hT : 0 < T)
    (hY : ∀ j ∈ I, s j ≤ t → HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j)) :
    sliceNorm L d k 1 (cutoffError L r₀ v a b I s (timeWeight T s) Y t) ≤
      ENNReal.ofReal (prefixOneConstant B γ A (cutoffVariation/2) hc' k * (d * sigma d) *
        (bandTime d (√B)⁻¹ / T * Real.exp (-(c*T/(2 * bandTime d (√B)⁻¹))))) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hν : 0 < (√B)⁻¹ := by positivity
  have h₀ := bandTime_pos hd' hν
  have hsig := sigma_pos hd'
  have hC := impulseConstant_pos hc' k
  have hV := cutoffVariation_nonneg
  refine (hv.cutoff_tail hL hd' hr hk ht hs (Scale.τ_pos hB) hsp hc hc' hν hA hT hY).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (spacing_heat_margin hB hd) le_rfl)
      (by positivity)) (by positivity)) (by positivity)

def prefixTopConstant (n k : ℕ) (K W : ℝ) : ℝ :=
  W * (n+1 : ℝ) * (normCost k).toReal * K

theorem prefixTopConstant_nonneg {W : ℝ} (hK : 0 ≤ K) (hW : 0 ≤ W) (n k : ℕ) :
    0 ≤ prefixTopConstant n k K W := by
  unfold prefixTopConstant
  positivity

section Signed

variable {o q : ℤ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice}

/-- 用后选的时间权重导数进行 Abel 求和，最后才用体积从 L∞ 传到 L¹。 -/
theorem TransportOn.cutoff_signed (hv : TransportOn v a b)
    (hB : 0 < B) (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hT : 0 < T) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hsel : SelectedBlocks o n (Finset.Ico o q) L d r₀ k v a b s Y
      (K * Scale.τ B * (d^2)⁻¹ * sigma d) (c / bandTime d (√B)⁻¹))
    (ho : o ≤ q) (hq : q ≤ o + 2^n) (hmono : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hs : ∀ j ∈ Finset.Ico o q, s j ≤ t → a ≤ s j)
    (hY : ∀ j ∈ Finset.Ico o q, s j ≤ t → SmoothSlice (Y j t)) :
    sliceNorm L d k 1 (cutoffError L r₀ v a b (Finset.Ico o q) s (timeWeight T s) Y t) ≤
      ENNReal.ofReal (prefixTopConstant n k K cutoffVariation * sigma d *
        (L^3 * Scale.τ B * (d^2)⁻¹ / T)) := by
  have hb := (hv.prefix_Ainf (ω := fun j => deriv (timeWeight T s j)) (W := cutoffVariation / T)
    hB hL hd hr hk ht le_rfl hK hc hsel ho hq hmono
    (fun j hj h => ⟨hs j hj h, h.trans ht.2⟩) hY
    (fun r _ hr h => abelMass_deriv_timeWeight hT
      (hmono.mono (Finset.coe_subset.mpr (Finset.Ico_subset_Ico le_rfl hr))) h)).2
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hb
  refine (sliceNorm_one_le_top hL hd.le k _).trans ((mul_le_mul_right hb _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (pow_pos hL _).le]
  congr 1
  unfold prefixTopConstant
  ring

variable {C β p : ℝ}

/-- 保留截断是哪一个上限生效。C 是时间截断系数，K 是二进块选取常数，
p 是选取后衰减率，c 是单个脉冲的热核衰减率。 -/
theorem TransportOn.cutoff_cap (hv : TransportOn v a b)
    (hB : 1 < B) (hL : 0 < L) (hd : B ^ (-γ) ≤ d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hsel : SelectedBlocks o n (Finset.Ico o q) L d r₀ k v a b s Y
      (K * Scale.τ B * (d^2)⁻¹ * sigma d) (p / bandTime d (√B)⁻¹))
    (ho : o ≤ q) (hq : q ≤ o + 2^n) (hmono : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hs : ∀ j ∈ Finset.Ico o q, s j ≤ t → a ≤ s j)
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B)) (hc : 0 < c) (hc' : c < 1/4)
    (hA : 0 ≤ A) (hC : 0 < C) (hβ : 0 < β)
    (hY : ∀ j ∈ Finset.Ico o q, s j ≤ t →
      HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j)) :
    sliceNorm L d k 1 (cutoffError L r₀ v a b (Finset.Ico o q) s
      (timeWeight (timeCap B L d C β) s) Y t) ≤
      ENNReal.ofReal (if heatCap B d C ≤ domainCap B L β then
        prefixOneConstant B γ A (cutoffVariation/2) hc' k * (d * sigma d) *
          ((C * Real.log B)⁻¹ * B ^ (-(c*C/2)))
        else prefixTopConstant n k K cutoffVariation * sigma d *
          (C * Real.log B * (B^2)⁻¹ / (L * β^2))) := by
  have hB' := zero_lt_one.trans hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  by_cases h : heatCap B d C ≤ domainCap B L β
  · rw [ite_eq_left h, timeCap, min_eq_left h, ← heatCap_factor hB hd' hC c]
    exact hv.cutoff_tail_scaled hL hB' hd hr hk ht hs hsp hc hc' hA (heatCap_pos hB hd' hC) hY
  · have h' := (lt_of_not_ge h).le
    rw [ite_eq_right h, timeCap, min_eq_right h']
    refine (hv.cutoff_signed hB' hL hd' hr hk ht (domainCap_pos hB' hL hβ)
      hK hp hsel ho hq hmono hs (fun j hj hjt => (hY j hj hjt).smooth hd' hL t)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (domainCap_factor hB' hL hβ hd' h')
      (mul_nonneg (prefixTopConstant_nonneg hK cutoffVariation_nonneg _ _) (sigma_pos hd').le)

/-- 代入空间封顶 β，显式阈值 cC ≥ 20 与 C log B ≥ 1 给出热尾的十次幂。
长波支路保留对数以及 σ(d)。 -/
theorem TransportOn.cutoff_cap_public {δ cE : ℝ} (hv : TransportOn v a b)
    (hB : 1 < B) (hL : 1 ≤ L) (hd : B ^ (-Scale.γ₂) ≤ d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hsel : SelectedBlocks o n (Finset.Ico o q) L d r₀ k v a b s Y
      (K * Scale.τ B * (d^2)⁻¹ * sigma d) (p / bandTime d (√B)⁻¹))
    (ho : o ≤ q) (hq : q ≤ o + 2^n) (hmono : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hs : ∀ j ∈ Finset.Ico o q, s j ≤ t → a ≤ s j)
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B)) (hc : 0 < c) (hc' : c < 1/4)
    (hA : 0 ≤ A) (hC : 0 < C) (hsize : 1 ≤ C * Real.log B) (h20 : 20 ≤ c*C)
    (hcE : 0 < cE) (hδ : 0 < δ) (he : L * δ = B ^ (1-Scale.γ₁))
    (hY : ∀ j ∈ Finset.Ico o q, s j ≤ t →
      HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j)) :
    sliceNorm L d k 1 (cutoffError L r₀ v a b (Finset.Ico o q) s
      (timeWeight (timeCap B L d C (timeFraction cE δ)) s) Y t) ≤
      ENNReal.ofReal (max
        (prefixOneConstant B Scale.γ₂ A (cutoffVariation/2) hc' k * (d * sigma d) * (B^10)⁻¹)
        (prefixTopConstant n k K cutoffVariation * sigma d * (C * Real.log B * (B^2)⁻¹ / cE^2))) := by
  have hB' := zero_lt_one.trans hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  have hsig := (sigma_pos hd').le
  refine (hv.cutoff_cap hB (zero_lt_one.trans_le hL) hd hr hk ht hK hp hsel ho hq hmono
    hs hsp hc hc' hA hC (timeFraction_pos hcE hδ) hY).trans (ENNReal.ofReal_le_ofReal ?_)
  split
  · refine le_max_of_le_left <| mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (prefixOneConstant_nonneg hB' hA
        (div_nonneg cutoffVariation_nonneg zero_le_two) hc hc' _ _) (mul_nonneg hd'.le hsig))
    have h := heatCap_factor_le hB hd' hC hsize (m := 10) (c := c) (by linarith)
    rw [heatCap_factor hB hd' hC c, Real.rpow_neg hB'.le 10, Real.rpow_ofNat] at h
    exact h
  · have hl := Real.log_pos hB
    exact le_max_of_le_right <| mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hcE _)
        (timeFraction_lower hB.le hL (by norm_num [Scale.γ₁]) hδ.le he cE))
      (mul_nonneg (prefixTopConstant_nonneg hK cutoffVariation_nonneg _ _) hsig)

end Signed
end Hexagon.Damped
