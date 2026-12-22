module

public import CriticalNS.Vortex.UnitCurlAdj
import Mathlib.Tactic.Ring

/-!
环面上的空间局域算子。物理梯度 D⁻¹ 与旋度原像中的长度 D 抵消。
先给一般输入场的算子，再把逐带应力修正的散度写成局域算子作用。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Rotations
open scoped Real ENNReal

variable {u : Slice} {χ : Torus → ℝ} {D d r b : ℝ} {F : TensorField} {G : Residual}

def cutoffCross (χ : Torus → ℝ) (u : Slice) : Slice :=
  fun x => crossVec (u x) (gradientX χ x)

def unitLocal (hr : 0 < r) (χ : Torus → ℝ) (u : Slice) : Slice :=
  fun x => χ x • u x + unitCurlAdj hr (cutoffCross χ u) x

def localError (D : ℝ) (hr : 0 < r) (χ : Torus → ℝ) (F : TensorField) : Slice :=
  patchError D χ F (unitCurlAdj hr (cutoffCross χ (tensorDiv F)))

theorem cutoffCross_apply (χ : Torus → ℝ) (u : Slice) (x : Torus) (i : Axis) :
    cutoffCross χ u x i = u x (i+1) * partialX (i+2) χ x - u x (i+2) * partialX (i+1) χ x :=
  cross_apply_cyclic (u x).ofLp (gradientX χ x).ofLp i

theorem cutoffCross_smooth (hχ : SmoothScalar χ) (hu : SmoothSlice u) :
    SmoothSlice (cutoffCross χ u) := by
  intro i
  simp only [cutoffCross_apply]
  exact ContDiff.sub (ContDiff.mul (hu _) (hχ.partialX _)) (ContDiff.mul (hu _) (hχ.partialX _))

theorem cutoffCross_outside (hχ : ∀ x, b < flatDist x 0 → χ x = 0) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : cutoffCross χ u x = 0 := by
  ext i
  simp only [cutoffCross_apply, partialX_outside hχ hx, mul_zero, sub_zero, PiLp.zero_apply]

theorem cutoffCross_equivariant (hχ : SmoothScalar χ)
    (hc : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hu : Equivariant u) :
    Equivariant (cutoffCross χ u) := by
  intro g x
  rw [cutoffCross, cutoffCross, hu g, equivariant_gradient hχ hc g x, rotate_crossVec]

theorem unitLocal_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    SmoothSlice (unitLocal hr χ u) := by
  have h : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  exact h.add (unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u))

theorem unitLocal_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : unitLocal hr χ u x = 0 := by
  rw [unitLocal, hc x hx, zero_smul, zero_add,
    unitCurlAdj_outside hr h₀ hb (cutoffCross_outside hc u) x hx]

theorem unitLocal_equivariant (hr : 0 < r) (hχ : SmoothScalar χ)
    (hc : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hu : Equivariant u) :
    Equivariant (unitLocal hr χ u) := by
  have he := unitCurlAdj_equivariant hr (cutoffCross_equivariant hχ hc hu)
  intro g x
  rw [unitLocal, unitLocal, hc g, hu g, he g, map_add, map_smul]

theorem localError_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hF : SmoothTensor F) :
    SmoothSlice (localError D hr χ F) :=
  patchError_smooth D hχ hF (unitCurlAdj_smooth hr h₀ hb
    (cutoffCross_smooth hχ hF.div) (cutoffCross_outside hc _))

theorem localError_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (F : TensorField) (x : Torus)
    (hx : b < flatDist x 0) : localError D hr χ F x = 0 :=
  patchError_outside D hc F (unitCurlAdj_outside hr h₀ hb (cutoffCross_outside hc _)) x hx

theorem localError_equivariant (D : ℝ) (hr : 0 < r) (hχ : SmoothScalar χ)
    (hc : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : SmoothTensor F)
    (he : EquivariantTensor F) : Equivariant (localError D hr χ F) :=
  patchError_equivariant D hχ hc he
    (unitCurlAdj_equivariant hr (cutoffCross_equivariant hχ hc (he.div hF)))

theorem compactPatch_div_local (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : SmoothTensor F)
    (he : EquivariantTensor F) :
    D⁻¹ • tensorDiv (compactPatch D hr χ F (localError D hr χ F)) =
      D⁻¹ • unitLocal hr χ (tensorDiv F) := by
  rw [compactPatch_div hD hr h₀ hb hχ hF (localError_smooth D hr h₀ hb hχ hc hF)
    (localError_outside D hr h₀ hb hc F) (localError_equivariant D hr hχ hg hF he)
    (W := unitCurlAdj hr (cutoffCross χ (tensorDiv F))) rfl]
  funext x
  rw [Pi.smul_apply, unitLocal, smul_add, smul_comm]

theorem compactLift_const_mul (a : ℝ) (f : Torus → ℝ) (x : Vec) :
    compactLift (fun y => a * f y) x = a * compactLift f x := by
  unfold compactLift
  split <;> simp

theorem localSegment_const_mul (hr : 0 < r) (w : ℝ → ℝ) (a : ℝ) (f : Torus → ℝ) :
    localSegment hr w (fun y => a * f y) = a • localSegment hr w f := by
  have h (t : ℝ) (x z : Vec) :
      fiber (density hr) (compactLift (fun y => a * f y)) id t x z =
        a • fiber (density hr) (compactLift f) id t x z := by
    rw [fiber, compactLift_const_mul, fiber, mul_left_comm, mul_smul]
  funext x
  simp_rw [localSegment, period, periodSum, weighted, Bogovskii.slab, h, integral_smul,
    smul_comm (w _) a, intervalIntegral.integral_smul, tsum_const_smul'', Pi.smul_apply]
  rfl

theorem unitCurlAdj_smul (hr : 0 < r) (a : ℝ) (u : Slice) :
    unitCurlAdj hr (a • u) = a • unitCurlAdj hr u := by
  ext x i
  simp only [unitCurlAdj_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    localSegment_const_mul, mul_sub]

theorem cutoffCross_smul (χ : Torus → ℝ) (a : ℝ) (u : Slice) :
    cutoffCross χ (a • u) = a • cutoffCross χ u := by
  ext x i
  simp only [cutoffCross_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, mul_assoc]

theorem unitLocal_smul (hr : 0 < r) (χ : Torus → ℝ) (a : ℝ) (u : Slice) :
    unitLocal hr χ (a • u) = a • unitLocal hr χ u := by
  funext x
  simp only [unitLocal, Pi.smul_apply, cutoffCross_smul, unitCurlAdj_smul, smul_add,
    smul_comm _ a]

theorem localBand_div (hD : 0 < D) (hd : 0 < d) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hf : forceNorm G ≠ ∞)
    (he : EquivariantResidual G) :
    D⁻¹ • tensorDiv (compactPatch D hr χ (bandStress hd hD G)
      (localError D hr χ (bandStress hd hD G))) = -unitLocal hr χ (residualBand hd hD G) := by
  rw [compactPatch_div_local hD hr h₀ hb hχ hc hg (smooth_bandStress hd hD hf)
    (he.bandStress_eq hd hD hf), ← unitLocal_smul, bandStress_div hd hD hf,
    ← neg_one_smul ℝ (residualBand hd hD G), unitLocal_smul, neg_one_smul]

end CriticalNS.Fourier
