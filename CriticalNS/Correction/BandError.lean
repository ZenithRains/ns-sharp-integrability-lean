module

public import CriticalNS.Correction.ErrorCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
实际频带应力的局域误差。物理小尺度 S 可以独立选取，
每阶保留 (S/d)^k。取 S = min(d,R) 得三个低阶的共同界。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii
open scoped Real ENNReal

variable {χ : Torus → ℝ} {D d R S b ρ M : ℝ} {K K' : ℕ → ℝ} {G : Residual}

def bandStressConstant (k : ℕ) := (bandStress_mass_cell k).choose

theorem bandStressConstant_pos (k : ℕ) : 0 < bandStressConstant k :=
  (bandStress_mass_cell k).choose_spec.1

def scaledBandCost (z : ℝ) (k : ℕ) : ℝ := bandStressConstant k * z^k

theorem scaledBandCost_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ scaledBandCost z k :=
  mul_nonneg (bandStressConstant_pos k).le (pow_nonneg hz k)

theorem scaledBandCost_le {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (k : ℕ) :
    scaledBandCost z k ≤ bandStressConstant k :=
  mul_le_of_le_one_right (bandStressConstant_pos k).le (pow_le_one₀ hz hz₁)

theorem bandStress_mass_scaled (hd : 0 < d) (hD : 0 < D) (hS : 0 < S) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (js : List Axis) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
      scaledBandCost (S/d) js.length * (ρ * min d 1) / S^js.length := by
  refine ((bandStress_mass_cell js.length).choose_spec.2 hd hD hρ hf ht js rfl).trans_eq ?_
  rw [scaledBandCost, bandStressConstant, div_pow]
  field_simp

theorem localError_band (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D) (hS : 0 < S) (hsr : S ≤ R)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (js : List Axis) (hK : CutoffPartials (R/D) K (js.length+2) χ) :
    physicalL1 D (Damped.physicalPartial D js
        (localError D (div_pos hR hD) χ (bandStress hd hD G))) ≤
      localErrorCost (S/R) (Real.log (R/S)) K (scaledBandCost (S/d)) js.length *
        (ρ * min d 1) / R / S^js.length :=
  localError_physical hD hR h₀ hb hbr hS hsr hχ hc
    (smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)) js hK
    (fun ks _ => bandStress_mass_scaled hd hD hS hρ hf ht ks)

theorem localError_band_uniform (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R/D) K 4 χ) (hKn : ∀ k, 0 ≤ K k)
    (hM : 0 ≤ M) (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (js : List Axis) (hj : js.length ≤ 2) :
    physicalL1 D (Damped.physicalPartial D js
        (localError D (div_pos hR hD) χ (bandStress hd hD G))) ≤
      (localErrorMax K' bandStressConstant * (M * max 1 (Real.log (R/min d R))) * ρ) *
        min d 1 / R / (min d R)^js.length := by
  have hS := lt_min hd hR
  have hK₀ : CutoffPartials (R/D) K (js.length+2) χ :=
    fun ks hp hk => hK ks hp (by omega)
  refine (localError_band hd hD hR h₀ hb hbr hS (min_le_right d R)
    hχ hc hρ hf ht js hK₀).trans ?_
  have hL := Real.log_nonneg ((one_le_div hS).mpr (min_le_right d R))
  have hz := (div_pos hS hd).le
  have hz₁ := (div_le_one hd).mpr (min_le_left d R)
  have h := localErrorCost_uniform (div_pos hS hR).le ((div_le_one hR).mpr (min_le_right d R))
    hL hM hKn (scaledBandCost_nonneg hz) hK' (fun k _ => scaledBandCost_le hz hz₁ k) hj
  rw [mul_assoc _ ρ (min d 1)]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (mul_nonneg hρ (lt_min hd zero_lt_one).le))
      hR.le) (pow_nonneg hS.le _)

end CriticalNS.Fourier
