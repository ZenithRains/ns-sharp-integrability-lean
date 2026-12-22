module

public import CriticalNS.Correction.UnitLocalJet
public import CriticalNS.Correction.DampedBoxMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 由单位环面转为物理尺度。导数的 D 因子与转置中线段长度配对消去。
质量换算保留物理体积 D³。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory Damped Bogovskii Chart

variable {χ : Torus → ℝ} {u : Slice} {D R : ℝ} {K : ℕ → ℝ}

theorem cutJetCost_rescale (hD : 0 < D) (hR : 0 < R) (K N : ℕ → ℝ) (t : ℝ)
    (m k : ℕ) :
    cutJetCost (R/D) K (fun b => N b * (D^b*t)) m k =
      cutJetCost R K N m k * (D^(k+m)*t) := by
  rw [cutJetCost,cutJetCost,← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [← e,div_pow,show a+b+m=a+m+b by omega,pow_add D (a+m)]
  field_simp

theorem unitLocalCost_rescale (hD : 0 < D) (hR : 0 < R) (K C N : ℕ → ℝ)
    (t : ℝ) (k : ℕ) :
    unitLocalCost (R/D) K C (fun b => N b * (D^b*t)) k =
      unitLocalCost R K C N k * (D^k*t) := by
  rw [unitLocalCost,unitLocalCost,add_mul,cutJetCost_rescale hD hR,Nat.add_zero,
    curlJetCost,curlJetCost,← leibnizSum_mul]
  congr 1
  refine leibnizSum_congr fun a b e => ?_
  rw [cutJetCost_rescale hD hR,← e,div_pow,pow_add D a,pow_succ]
  field_simp

theorem norm_physicalPartial_eq (hD : 0 < D) (l : List Axis) (v : Slice) (x : Torus) :
    ‖physicalPartial D l v x‖ = (D^l.length)⁻¹ * ‖partialsSlice l v x‖ := by
  rw [physicalPartial,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem mass_physicalPartial_eq (hD : 0 < D) (l : List Axis) (v : Slice) :
    physicalL1 D (physicalPartial D l v) = D^3 * ((D^l.length)⁻¹ * sliceMass l v) := by
  simp only [physicalL1,norm_physicalPartial_eq hD,integral_const_mul,sliceMass]

theorem CutJet.physical_point (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hr' : R/D < 1/2) (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length → ∀ x, ‖physicalPartial D b u x‖ ≤ N b.length)
    (x : Torus) :
    ‖physicalPartial D l (unitLocal (div_pos hR hD) χ u) x‖ ≤ unitLocalCost R K curlTopFactor N l.length := by
  have he (b : List Axis) (hb : b.length ≤ l.length) (y : Torus) :
      ‖partialsSlice b u y‖ ≤ N b.length * (D^b.length*1) := by
    have h := hN b hb y
    rw [norm_physicalPartial_eq hD,inv_mul_le_iff₀ (by positivity)] at h
    rwa [mul_one,mul_comm]
  have h := H.point (div_pos hR hD) hr' hu l (fun b => N b * (D^b*1)) he x
  rw [unitLocalCost_rescale hD hR,mul_one,mul_comm] at h
  rwa [norm_physicalPartial_eq hD,inv_mul_le_iff₀ (by positivity)]

theorem CutJet.physical_mass (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hr' : R/D < 1/2) (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      localBoxMass D (R/D) (physicalPartial D b u) ≤ N b.length) :
    physicalL1 D (physicalPartial D l (unitLocal (div_pos hR hD) χ u)) ≤
      unitLocalCost R K curlMassFactor N l.length := by
  have he (b : List Axis) (hb : b.length ≤ l.length) :
      (∫ x in {x | flatDist x 0 ≤ R/D}, ‖partialsSlice b u x‖ ∂dx) ≤ N b.length * (D^b.length*(D^3)⁻¹) := by
    have h := hN b hb
    rw [localBoxMass_physicalPartial hD,← le_div_iff₀' (by positivity),
      inv_mul_le_iff₀ (by positivity)] at h
    exact h.trans_eq (by ring)
  have h := H.mass (div_pos hR hD) hr' hu l (fun b => N b * (D^b*(D^3)⁻¹)) he
  rw [unitLocalCost_rescale hD hR] at h
  rw [mass_physicalPartial_eq hD,← le_div_iff₀' (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

end CriticalNS.Fourier
