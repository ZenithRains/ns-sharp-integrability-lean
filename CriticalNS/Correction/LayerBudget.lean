module

public import CriticalNS.Correction.LayerStress
public import CriticalNS.Correction.PositionLaw
public import CriticalNS.Correction.RadiusWindow
public import CriticalNS.Scales.BandDepth
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
令 X 为保留的总频带数，z 为截断相对宽度的倒数。
总应力的 W¹,¹ 常数至多为 C z⁴ X³，占用率另乘实际位置频带数。
以 X ≤ C m⁴、z ≤ 80m² 代入，分别得到 m²⁰ 与 m²⁴ 的代价。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Filter Radial CriticalNS.Scheme
open scoped Real Topology

variable {x z L T d g q γ R i j A : ℝ} {N n k l : ℕ}

def patchPolynomial : ℝ :=
  (1+Radial.cost 1) * bandStressConstant 0 + 3 * bandStressConstant 1 +
    compactConstant * localErrorMax Radial.cost bandStressConstant

theorem patchPolynomial_nonneg : 0 ≤ patchPolynomial := by
  have h₀ := bandStressConstant_pos 0
  have h₁ := bandStressConstant_pos 1
  have hc := Radial.cost_nonneg 1
  have h := compactConstant_pos
  have hE := localErrorMax_nonneg Radial.cost_nonneg (fun k => (bandStressConstant_pos k).le)
  unfold patchPolynomial
  positivity

theorem patchCost_polynomial (hx : 1 ≤ x) (hz : 1 ≤ z) (hL : L ≤ Radial.cost 1 * z)
    (hTx : 1+T ≤ x) :
    patchCost L (z^4) T Radial.cost ≤ patchPolynomial * z^4 * x^2 := by
  have hz₄ : (1:ℝ) ≤ z^4 := one_le_pow₀ hz
  have hx₂ : (1:ℝ) ≤ x^2 := one_le_pow₀ hx
  have h₀ := bandStressConstant_pos 0
  have h₁ := bandStressConstant_pos 1
  have hc := Radial.cost_nonneg 1
  have h := compactConstant_pos
  have hE := localErrorMax_nonneg Radial.cost_nonneg (fun k => (bandStressConstant_pos k).le)
  have ht : max 1 T ≤ x := max_le hx ((le_add_of_nonneg_left zero_le_one).trans hTx)
  have hχ : 1 + L ≤ (1+Radial.cost 1) * z^4 := by
    have hzz : z ≤ z^4 := le_self_pow₀ hz (by norm_num)
    rw [add_mul, one_mul]
    exact add_le_add hz₄ (hL.trans (mul_le_mul_of_nonneg_left hzz hc))
  have hv := add_le_add (mul_le_mul_of_nonneg_right hχ h₀.le)
    (le_mul_of_one_le_right (by positivity : 0 ≤ 3 * bandStressConstant 1) hz₄)
  have hv' := hv.trans (le_mul_of_one_le_right (by positivity) hx₂)
  have hw := mul_le_mul (mul_le_mul_of_nonneg_left hTx h.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ z^4)) hE)
    (by positivity) (by positivity)
  refine (add_le_add hv' hw).trans_eq ?_
  unfold patchPolynomial
  ring

theorem layerPatchCost_polynomial (n k : ℕ) (hR : 1 ≤ R)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    layerPatchCost n k R i j ≤ patchPolynomial * layerFactor n i j ^ 4 * ((k:ℝ)+1)^3 := by
  have hf := layerFactor_ge_one n hi hij hj
  have hl : layerCutCost n i j 1 / R ≤ Radial.cost 1 * layerFactor n i j :=
    (div_le_self (layerCutCost_nonneg n hij _) hR).trans_eq (by rw [layerCutCost, pow_one])
  have hu : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : 1 + k * Real.log 2 ≤ (k:ℝ)+1 := by
    rw [add_comm]
    exact add_le_add_left (mul_le_of_le_one_right (by positivity) hu) _
  have hp := patchCost_polynomial (by simp : 1 ≤ (k:ℝ)+1) hf hl ht
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (k:ℝ)+1)).trans_eq (by ring)

theorem layerFactor_cell_le (hN : 1 ≤ N) (n : ℕ) :
    layerFactor n 2 4 ≤ 80 * Scale.m N n ^ 2 := by
  have h := Scale.inv_zeta_le hN n
  rw [layerFactor, mul_inv]
  norm_num
  linarith

def patchScale (A : ℝ) : ℝ := patchPolynomial * 80^4 * A^3

def layerOccupationCost (A γ : ℝ) : ℝ :=
  A * (bandCost 2 γ * (max lowMass bandMoment * patchScale A))

theorem layerPatchCost_scale (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hk : (k:ℝ)+1 ≤ A * Scale.m N n ^ 4) :
    layerPatchCost n k R 2 4 ≤ patchScale A * Scale.m N n ^ 20 := by
  have hp := patchPolynomial_nonneg
  have hz := layerFactor_pos n (by norm_num : (2:ℝ) < 4)
  refine (layerPatchCost_polynomial n k hR (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)).trans ?_
  calc
    _ ≤ patchPolynomial * (80 * Scale.m N n ^ 2)^4 * (A * Scale.m N n ^ 4)^3 := by
      have hf := layerFactor_cell_le hN n
      gcongr
    _ = _ := by unfold patchScale; ring

theorem layerOccupation_scale (hN : 1 ≤ N) (hR : 1 ≤ R) (hγ : 0 < γ)
    (hk : (k:ℝ)+1 ≤ A * Scale.m N n ^ 4) (hl : l ≤ k) :
    positionBudget γ (layerPatchCost n k R 2 4 * Scale.ρ N n) l ≤
      layerOccupationCost A γ * Scale.m N n ^ 24 * Scale.ρ N n := by
  have hb := bandCost_nonneg (by norm_num : (0:ℝ) < 2) hγ
  have hm := lowMass_pos.le.trans (le_max_left lowMass bandMoment)
  have hw := layerPatchCost_nonneg n k (zero_lt_one.trans_le hR) (by norm_num : (2:ℝ) < 4)
  have ht := layerPatchCost_scale hN hR hk
  have hρ := Scale.ρ_pos N n
  have hh : (l:ℝ)+1 ≤ A * Scale.m N n ^ 4 :=
    le_trans (add_le_add_left (Nat.cast_le.mpr hl) 1) hk
  have ha : 0 ≤ A * Scale.m N n ^ 4 := (by positivity : 0 ≤ (l:ℝ)+1).trans hh
  unfold positionBudget
  calc
    _ ≤ (A * Scale.m N n ^ 4) *
        (bandCost 2 γ * (max lowMass bandMoment * (patchScale A * Scale.m N n ^ 20 * Scale.ρ N n))) := by
      exact mul_le_mul hh (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hρ.le) hm) hb)
        (by positivity) ha
    _ = _ := by unfold layerOccupationCost; ring

theorem eventual_layer_budget (A : ℝ) (hγ : 0 < γ)
    {εH εP : ℝ} (hH : 0 < εH) (hP : 0 < εP) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, (k:ℝ)+1 ≤ A * Scale.m N n ^ 4 →
      ∀ R : ℝ, 1 ≤ R → layerPatchCost n k R 2 4 * Scale.ρ N n < εH ∧
        ∀ l ≤ k, positionBudget γ (layerPatchCost n k R 2 4 * Scale.ρ N n) l < εP := by
  filter_upwards [eventually_ge_atTop (1:ℕ), Scale.polynomial_ρ_small (patchScale A) 20 hH,
    Scale.polynomial_ρ_small (layerOccupationCost A γ) 24 hP] with N hN hn hp
  intro n k hk R hR
  exact ⟨(mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk)
    (Scale.ρ_pos N n).le).trans_lt (hn n),
    fun _ hl => (layerOccupation_scale hN hR hγ hk hl).trans_lt (hp n)⟩

theorem eventual_layer_occupation (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hγ : 0 < γ)
    {εH εP : ℝ} (hH : 0 < εH) (hP : 0 < εP) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      Scale.η (Scale.B N n) q ≤ Damped.wavelength (1/Scale.L d g N n) k →
      ∀ R : ℝ, 1 ≤ R → layerPatchCost n k R 2 4 * Scale.ρ N n < εH ∧
        ∀ l ≤ k, positionBudget γ (layerPatchCost n k R 2 4 * Scale.ρ N n) l < εP := by
  filter_upwards [Scale.eventually_m (eventually_ge_atTop (1:ℝ)),
    eventual_layer_budget (Scale.depthCost d g q) hγ hH hP] with N hm he
  intro n k h
  exact he n k (Scale.depth_le hd hg hq (hm n) h)

end CriticalNS.Fourier
