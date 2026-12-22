module

public import CriticalNS.Iteration.DampedCommCost
public import CriticalNS.Correction.LocalizedCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# 扩散交换子的力界与应力界

实际半径 R，单位半径 R/D。第一种展开保留三条物理方向导数的局部质量。
第二种展开只使用零阶质量，靠与限制在球内的平均测试场配对取得长度增益。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric Pulse Rotations CriticalNS.Scheme
open scoped ContDiff ENNReal

variable {D R r b : ℝ} {u : Slice} {χ : Torus → ℝ} {K : ℕ → ℝ}

theorem diffusion_mass_exact (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    physicalL1 D (diffusionInput D hr χ u) ≤
      (D^2)⁻¹ * ∑ j, (2 * physicalL1 D (cutCommutator hr χ j (partialSlice j u)) +
        physicalL1 D (cutDouble hr χ j u)) := by
  have ha j := cutCommutator_smooth hr h₀ hb hχ hc (smooth_partialSlice hu j) j
  have hq j := cutDouble_smooth hr h₀ hb hχ hc hu j
  rw [diffusion_force_form D hr h₀ hb hχ hc hu,physicalL1_smul_eq,abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (physicalL1_sum_le hD (fun j => (((ha j).smul 2).add (hq j)).integrable)).trans
    (Finset.sum_le_sum fun j _ => ?_)
  simpa only [physicalL1_smul_eq,abs_of_pos (by norm_num : (0:ℝ) < 2)] using
    physicalL1_add hD ((ha j).smul 2) (hq j)

theorem diffusion_stress_exact (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hu : SmoothSlice u) (he : Equivariant u) :
    stressNorm D (sliceResidual D (diffusionInput_smooth D hr h₀ hb hχ hc hu)) ≤
      ENNReal.ofReal ((D^2)⁻¹ * ∑ j, (2 * (D * physicalL1 D (cutCommutator hr χ j u)) +
        D*b * physicalL1 D (cutDouble hr χ j u))) := by
  have hp : 0 < b := lt_of_lt_of_le (by positivity) h₀
  have hc₁ j := cutCommutator_smooth hr h₀ hb hχ hc hu j
  have hc₂ j := cutDouble_smooth hr h₀ hb hχ hc hu j
  have hv j := (smooth_partialSlice (hc₁ j) j).smul 2
  have hg := sliceResidual_equivariant hD (diffusionInput_smooth D hr h₀ hb hχ hc hu)
    (diffusionInput_equivariant D hr h₀ hb hχ hc ha hu he)
  refine (stressNorm_le_iff (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hD.le (physicalL1_nonneg hD _)))
      (mul_nonneg (by positivity) (physicalL1_nonneg hD _))))).mpr fun φ hφ => ?_
  have hφ' := (stressTest_norm_le_iff D φ).mpr hφ
  rw [← hg.average_test,sliceResidual_apply,diffusion_stress_form D hr h₀ hb hχ hc hu,
    boxPair_smul,boxPair_finset D _ (fun j _ => (hv j).sub (hc₂ j)),abs_mul,
    abs_of_pos (by positivity : 0 < (D^2)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [boxPair_sub _ _ (hv j) (hc₂ j),boxPair_smul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (boxPair_partial_average hD (hc₁ j) hφ' j) (by norm_num)
  exact boxPair_average_local hD (hc₂ j) (cutDouble_outside hr h₀ hb hc j u) hφ'

namespace CutJet

theorem smul (h : CutJet r K χ) {c : ℝ} (hc : |c| ≤ 1) :
    CutJet r K (fun x => c * χ x) := by
  refine ⟨ContDiff.mul contDiff_const h.smooth,fun x hx => by rw [h.outside x hx,mul_zero],?_,?_⟩
  · intro l x
    rw [partials_const_mul h.smooth,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h.value l x)
  intro l x
  rw [partials_const_mul h.smooth,gradientX_const_mul (h.smooth.partials l),
    Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.grad l x)

theorem diffusion_mass (h : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hs : R/D < 1/2) (hu : SmoothSlice u) :
    physicalL1 D (diffusionInput D (div_pos hR hD) χ u) ≤
      2 * cutSingleCost K / R * (∑ j, localBoxMass D (R/D) (physicalDiff D j u)) +
      3 * cutDoubleCost K / R^2 * localBoxMass D (R/D) u := by
  have hr := div_pos hR hD
  have h₀ : R/D/16 ≤ R/D := div_le_self hr.le (by norm_num)
  have hf (j : Axis) := h.commutator_mass hD hr hs (smooth_partialSlice hu j) j
  refine (diffusion_mass_exact hD hr h₀ hs h.smooth h.outside hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    add_le_add (mul_le_mul_of_nonneg_left (hf j) (by norm_num)) (h.double_mass hD hr hs hu j))
      (by positivity : 0 ≤ (D^2)⁻¹)).trans_eq ?_
  simp only [physicalDiff,localBoxMass_smul,abs_of_pos (inv_pos.mpr hD),Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card Axis = 3 by decide,Nat.cast_ofNat]
  field_simp

theorem diffusion_stress (h : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hs : R/D < 1/2) (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hu : SmoothSlice u) (he : Equivariant u) :
    stressNorm D (sliceResidual D (diffusionInput_smooth D (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs h.smooth h.outside hu)) ≤
      ENNReal.ofReal (3 * (2 * cutSingleCost K + cutDoubleCost K) / R * localBoxMass D (R/D) u) := by
  have hr := div_pos hR hD
  have h₀ : R/D/16 ≤ R/D := div_le_self hr.le (by norm_num)
  refine (diffusion_stress_exact hD hr h₀ hs h.smooth h.outside ha hu he).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h.commutator_mass hD hr hs hu j) hD.le) (by norm_num))
      (mul_le_mul_of_nonneg_left (h.double_mass hD hr hs hu j) (by positivity)))
      (by positivity : 0 ≤ (D^2)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Axis = 3 by decide,nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

end CutJet
end CriticalNS.Fourier
