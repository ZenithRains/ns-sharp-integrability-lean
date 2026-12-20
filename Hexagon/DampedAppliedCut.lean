module

public import Hexagon.DampedAppliedPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 联合选取后的时间截断误差

保留长波因子、热尾原有十次幂、空间上限中的对数及首阶物理导数。
无截断方案直接给出恒等于零。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Set MeasureTheory
open scoped ENNReal

variable {o q : ℤ} {L ℓ B A p c a b t C cE δ d : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {Y : ℤ → ℝ → Slice} {hc : c < 1/4} {w : Bands L ℓ}

theorem cutoff_none (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ℤ) (s : ℤ → ℝ)
    (Y : ℤ → ℝ → Slice) (t : ℝ) :
    cutoffError L r₀ v a b I s (timeWeights none s) Y t = 0 :=
  cutoffError_free L r₀ v a b I s Y t

def cutoffHigh (B P A p : ℝ) (hc : c < 1/4) (C cE : ℝ) : ℝ :=
  prefixTopConstant (selectionDepth P) 3 (blockCoefficient p hc * A * Real.log P ^ 10)
    cutoffVariation * (C * Real.log B / cE^2)

theorem cutoffHigh_nonneg (hB : 1 < B) (P : ℝ) (hA : 0 ≤ A) (hp : 0 < p)
    (hc : c < 1/4) (hC : 0 < C) (cE : ℝ) : 0 ≤ cutoffHigh B P A p hc C cE := by
  have h := blockCoefficient_nonneg hp hc
  exact mul_nonneg (prefixTopConstant_nonneg (by positivity) cutoffVariation_nonneg _ _)
    (div_nonneg (mul_pos hC (Real.log_pos hB)).le (sq_nonneg _))

theorem JointBound.cutoff (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 < B) (hL : 1 ≤ L) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B)) (ht : t ∈ Icc a b)
    (hC : 0 < C) (hsize : 1 ≤ C * Real.log B) (h20 : 20 ≤ c*C)
    (hcE : 0 < cE) (hδ : 0 < δ) (he : L * δ = B ^ (1-Scale.γ₁)) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let T := timeCap B L d C (timeFraction cE δ)
    let E := cutoffError L (coarseRadius B d) v a b I s (timeWeights (some T) s) Y t
    let U := prefixOneConstant B Scale.γ₂ A (cutoffVariation/2) hc 3
    let V := cutoffHigh B (selectionP I.card B L ℓ) A p hc C cE
    sliceNorm L d 3 1 E ≤ ENNReal.ofReal
      (max (U * (d * sigma d) * (B^10)⁻¹) (V * sigma d * (B^2)⁻¹)) := by
  have hB' := zero_lt_one.trans hB
  have hL' := zero_lt_one.trans_le hL
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL' w
  obtain ⟨hD,hN,_⟩ := selectionP_bounds hB'.le hL' hℓ' (Finset.Ico o q).card
  have hK := blockCoefficient_nonneg hp hc
  have hb := hv.cutoff_cap_public hB hL (hℓ.trans ((mem_retained hℓ').mp w.property))
    (coarseRadius_ge hB.le hd) (by decide : 3 ≤ 6) ht (by positivity) hp.le h.2.1
    ho (selection_grid_covers (by linarith) hN) hm (fun j hj _ => (hs j hj).1)
    hsp hc₀ hc hA hC hsize h20 hcE hδ he (fun j hj _ => h.1 j hj)
  refine hb.trans_eq ?_
  congr 2
  unfold cutoffHigh
  ring

theorem cutoff_loss {U V : ℝ} {Z : ℝ≥0∞} (hB : 0 < B)
    (hd : B ^ (-Scale.γ₂) ≤ d) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hZ : Z ≤ ENNReal.ofReal
      (max (U * (d * sigma d) * (B^10)⁻¹) (V * sigma d * (B^2)⁻¹))) :
    Z ≤ ENNReal.ofReal (max (U * (B^10)⁻¹) (V * (B^2)⁻¹)) ∧
    ENNReal.ofReal d⁻¹ * Z ≤
      ENNReal.ofReal (max (U * (B^10)⁻¹) (V * B ^ (-(199/100 : ℝ)))) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hσ := sigma_le_one d
  have hn := (inv_pos.mpr hd').le
  constructor
  · exact hZ.trans <| ENNReal.ofReal_le_ofReal <| max_le_max
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hU (mul_sigma_le_one hd'))
        (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hV hσ) (by positivity))
  refine (mul_le_mul_right hZ (ENNReal.ofReal d⁻¹)).trans ?_
  rw [← ENNReal.ofReal_mul hn, mul_max_of_nonneg _ _ hn]
  apply ENNReal.ofReal_le_ofReal
  apply max_le_max
  · rw [← mul_assoc, mul_left_comm d⁻¹ U, inv_mul_cancel_left₀ hd'.ne']
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hU hσ) (by positivity)
  · rw [← mul_assoc, mul_left_comm d⁻¹ V, mul_assoc V]
    have he : B ^ (-(199/100 : ℝ)) = B ^ Scale.γ₂ * (B^2)⁻¹ := by
      rw [show -(199/100 : ℝ) = Scale.γ₂ - 2 by norm_num [Scale.γ₂],
        Real.rpow_sub hB, Real.rpow_ofNat, div_eq_mul_inv]
    rw [he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hn hσ).trans (inv_le_of_cutoff hB hd)) (by positivity)) hV

end Hexagon.Damped
