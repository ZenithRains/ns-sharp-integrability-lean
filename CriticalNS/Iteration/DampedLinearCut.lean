module

public import CriticalNS.Iteration.DampedDiffusionBound
public import CriticalNS.Iteration.DampedJointMass
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# 时间和扩散与局域化的联合交换

线性化方程先在压力投影前展开，余项等于运动项减去黏性系数乘以扩散项。
两端测试使用同一份输入，支撑和强质量估计也对这份代表成立。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Pulse Rotations CriticalNS.Scheme MeasureTheory Set
open scoped Real ENNReal

variable {D R r b ν q M : ℝ} {u X : Slice} {χ ψ : Torus → ℝ} {K : ℕ → ℝ}

def linearInput (D ν : ℝ) (hr : 0 < r) (χ ψ : Torus → ℝ) (q : ℝ) (u : Slice) : Slice :=
  unitLocalMotion hr χ ψ q u - ν • diffusionInput D hr χ u

theorem linearInput_smooth (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (q : ℝ) : SmoothSlice (linearInput D ν hr χ ψ q u) :=
  (unitLocalMotion_smooth hr h₀ hb hχ hψ hc hd hu q).sub
    ((diffusionInput_smooth D hr h₀ hb hχ hc hu).smul ν)

theorem linearInput_outside (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (q : ℝ) (u : Slice) (x : Torus) (hx : b < flatDist x 0) :
    linearInput D ν hr χ ψ q u x = 0 := by
  rw [linearInput,Pi.sub_apply,Pi.smul_apply,unitLocalMotion_outside hr h₀ hb hc hd q u x hx,
    diffusionInput_outside D hr h₀ hb hc u x hx,smul_zero,sub_zero]

theorem linearInput_equivariant (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hu : SmoothSlice u) (he : Equivariant u) (hm : Equivariant (unitLocalMotion hr χ ψ q u)) :
    Equivariant (linearInput D ν hr χ ψ q u) := by
  have hh := diffusionInput_equivariant D hr h₀ hb hχ hc ha hu he
  intro g x
  simp only [linearInput,Pi.sub_apply,Pi.smul_apply,hm g,hh g,map_sub,map_smul]

theorem unitLocal_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (hX : SmoothSlice X) :
    unitLocal hr χ (u-X) = unitLocal hr χ u - unitLocal hr χ X := by
  have hh := unitLocal_add hr h₀ hb hχ hc hu (hX.smul (-1))
  rw [unitLocal_smul,neg_one_smul,neg_one_smul] at hh
  simpa only [sub_eq_add_neg] using hh

theorem linearInput_raw (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (ψ : Torus → ℝ) (q : ℝ) :
    unitLocal hr χ X + unitLocalMotion hr χ ψ q u - ν • physicalLaplace D (unitLocal hr χ u) =
      unitLocal hr χ (X - ν • physicalLaplace D u) + linearInput D ν hr χ ψ q u := by
  rw [unitLocal_sub hr h₀ hb hχ hc hX ((smooth_physicalLaplace hu D).smul _),
    unitLocal_smul,linearInput,diffusionInput,smul_sub]
  abel

theorem linearInput_projected (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (q : ℝ) :
    leray (unitLocal hr χ X + unitLocalMotion hr χ ψ q u) -
      ν • physicalLaplace D (leray (unitLocal hr χ u)) =
      leray (unitLocal hr χ (X - ν • physicalLaplace D u)) +
      leray (linearInput D ν hr χ ψ q u) := by
  have hV := unitLocal_smooth hr h₀ hb hχ hc hu
  have he : leray (physicalLaplace D (unitLocal hr χ u)) =
      physicalLaplace D (leray (unitLocal hr χ u)) := by
    rw [physicalLaplace,physicalLaplace,leray_smul (smooth_laplacianSlice hV),
      leray_laplacianSlice hV]
  have hY := (unitLocal_smooth hr h₀ hb hχ hc hX).add
    (unitLocalMotion_smooth hr h₀ hb hχ hψ hc hd hu q)
  rw [← he,← leray_smul (smooth_physicalLaplace hV D),
    ← leray_sub hY ((smooth_physicalLaplace hV D).smul _),
    linearInput_raw D ν hr h₀ hb hχ hc hu hX,
    leray_add (unitLocal_smooth hr h₀ hb hχ hc (hX.sub ((smooth_physicalLaplace hu D).smul ν)))
      (linearInput_smooth D ν hr h₀ hb hχ hψ hc hd hu q)]

def linearStressCost (K : ℕ → ℝ) (M : ℝ) :=
  M + 3 * (2 * cutSingleCost K + cutDoubleCost K)

def linearForceCost (K : ℕ → ℝ) (M : ℝ) :=
  max (M + 3 * cutDoubleCost K) (2 * cutSingleCost K)

theorem linearStressCost_nonneg (hK : ∀ j, 0 ≤ K j) (hM : 0 ≤ M) :
    0 ≤ linearStressCost K M := by
  have h₁ := cutSingleCost_nonneg hK
  have h₂ := cutDoubleCost_nonneg hK
  unfold linearStressCost
  positivity

theorem linearForceCost_nonneg (hK : ∀ j, 0 ≤ K j) :
    0 ≤ linearForceCost K M :=
  le_max_of_le_right (mul_nonneg (by norm_num) (cutSingleCost_nonneg hK))

namespace CutJet

theorem linear_mass (h : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hs : R/D < 1/2) (hν : 0 ≤ ν) (hu : SmoothSlice u)
    (hψ : SmoothScalar ψ) (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      ν * M / R^2 * localBoxMass D (R/D) u) :
    physicalL1 D (linearInput D ν (div_pos hR hD) χ ψ q u) ≤
      ν * ((M + 3 * cutDoubleCost K) / R^2 * localBoxMass D (R/D) u +
        2 * cutSingleCost K / R * (∑ j, localBoxMass D (R/D) (physicalDiff D j u))) := by
  have hr := div_pos hR hD
  have h₀ : R/D/16 ≤ R/D := div_le_self hr.le (by norm_num)
  have h₁ := unitLocalMotion_smooth hr h₀ hs h.smooth hψ h.outside hp hu q
  have h₂ := diffusionInput_smooth D hr h₀ hs h.smooth h.outside hu
  refine (physicalL1_sub hD h₁ (h₂.smul ν)).trans ?_
  rw [physicalL1_smul_eq,abs_of_nonneg hν]
  exact (add_le_add hm (mul_le_mul_of_nonneg_left (h.diffusion_mass hD hR hs hu) hν)).trans_eq
    (by ring)

theorem linear_stress (h : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hs : R/D < 1/2) (hν : 0 ≤ ν) (hu : SmoothSlice u) (he : Equivariant u)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hψ : SmoothScalar ψ) (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0)
    (heq : Equivariant (unitLocalMotion (div_pos hR hD) χ ψ q u))
    (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      ν * M / R^2 * localBoxMass D (R/D) u) :
    stressNorm D (sliceResidual D (linearInput_smooth D ν (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs h.smooth hψ h.outside hp hu q)) ≤
      ENNReal.ofReal (ν * linearStressCost K M / R * localBoxMass D (R/D) u) := by
  have hr := div_pos hR hD
  have h₀ : R/D/16 ≤ R/D := div_le_self hr.le (by norm_num)
  have h₁ := unitLocalMotion_smooth hr h₀ hs h.smooth hψ h.outside hp hu q
  have h₂ := diffusionInput_smooth D hr h₀ hs h.smooth h.outside hu
  have hs₁ := stressNorm_sliceResidual hD h₁ heq hr.le
    (unitLocalMotion_outside hr h₀ hs h.outside hp q u)
  have hs₂ := h.diffusion_stress hD hR hs ha hu he
  have hx := physicalL1_nonneg hD (unitLocalMotion hr χ ψ q u)
  have hy := localBoxMass_nonneg D (R/D) u
  have ha₀ := cutSingleCost_nonneg (h.nonneg hr)
  have hb₀ := cutDoubleCost_nonneg (h.nonneg hr)
  have hc := linearStressCost_nonneg (h.nonneg hr) hM
  refine (stressNorm_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [sliceResidual_apply,linearInput,boxPair_sub D φ h₁ (h₂.smul ν),boxPair_smul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hν]
  have hf := (stressNorm_le_iff (by positivity)).mp hs₁ φ hφ
  have hg := (stressNorm_le_iff (by positivity)).mp hs₂ φ hφ
  refine (add_le_add (hf.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
    (mul_le_mul_of_nonneg_left hg hν)).trans_eq ?_
  unfold linearStressCost
  field_simp

end CutJet
end CriticalNS.Fourier
