module

public import CriticalNS.Vortex.TensorSums
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
局域应力的一带。在单位坐标中 W 表示旋度原像的转置项。
转换到物理散度只乘一次 D⁻¹，乘积产生的 F∇χ 被改正项逐点抵消。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real ENNReal

variable {D r b R d ρ : ℝ} {χ : Torus → ℝ} {F : TensorField} {u W : Slice} {G : Residual}

def patchError (D : ℝ) (χ : Torus → ℝ) (F : TensorField) (W : Slice) : Slice :=
  D⁻¹ • (W - tensorApply F (gradientX χ))

def compactPatch (D : ℝ) (hr : 0 < r) (χ : Torus → ℝ) (F : TensorField) (u : Slice) : TensorField :=
  cutoffTensor χ F + compactCorrection D hr u

theorem patchError_smooth (D : ℝ) (hχ : SmoothScalar χ) (hF : SmoothTensor F) (hW : SmoothSlice W) :
    SmoothSlice (patchError D χ F W) :=
  (hW.sub (smooth_tensorApply hF (smooth_gradientX hχ))).smul _

theorem patchError_equivariant (D : ℝ) (hχ : SmoothScalar χ)
    (hc : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : EquivariantTensor F) (hW : Equivariant W) :
    Equivariant (patchError D χ F W) := by
  have he := hF.apply (equivariant_gradient hχ hc)
  intro g x
  simp only [patchError, Pi.smul_apply, Pi.sub_apply, hW g, he g, map_smul, map_sub]

theorem gradientX_outside (hχ : ∀ x, b < flatDist x 0 → χ x = 0) {x : Torus}
    (hx : b < flatDist x 0) : gradientX χ x = 0 := by
  ext i
  exact partialX_outside hχ hx i

theorem patchError_outside (D : ℝ) (hχ : ∀ x, b < flatDist x 0 → χ x = 0)
    (F : TensorField) (hW : ∀ x, b < flatDist x 0 → W x = 0)
    (x : Torus) (hx : b < flatDist x 0) : patchError D χ F W x = 0 := by
  have he : tensorApply F (gradientX χ) x = 0 := by
    ext i
    simp [tensorApply, gradientX_outside hχ hx]
  rw [patchError, Pi.smul_apply, Pi.sub_apply, hW x hx, he, sub_zero, smul_zero]

theorem compactPatch_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hF : SmoothTensor F) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothTensor (compactPatch D hr χ F u) :=
  smoothTensor_add (smooth_cutoffTensor hχ hF) (compactCorrection_smooth D hr h₀ hb hu hs)

theorem compactPatch_symmetric (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (χ : Torus → ℝ) (hF : ∀ x i j, F i j x = F j i x) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (x : Torus) (i j : Axis) : compactPatch D hr χ F u i j x = compactPatch D hr χ F u j i x := by
  simp only [compactPatch, Pi.add_apply, cutoffTensor_symmetric χ hF x i j,
    compactCorrection_symmetric D hr h₀ hb hu hs x i j]

theorem compactPatch_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : ∀ x, b < flatDist x 0 → χ x = 0) (F : TensorField)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) (hx : b < flatDist x 0)
    (i j : Axis) : compactPatch D hr χ F u i j x = 0 := by
  simp only [compactPatch, Pi.add_apply, cutoffTensor_outside hχ F x hx,
    compactCorrection_outside D hr h₀ hb hs x hx, zero_add]

theorem compactPatch_div (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hF : SmoothTensor F) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u)
    (hw : u = patchError D χ F W) :
    D⁻¹ • tensorDiv (compactPatch D hr χ F u) =
      fun x => χ x • (D⁻¹ • tensorDiv F x) + D⁻¹ • W x := by
  rw [compactPatch, tensorDiv_add (smooth_cutoffTensor hχ hF)
    (compactCorrection_smooth D hr h₀ hb hu hs), smul_add, compactCorrection_div hD hr h₀ hb hu hs he,
    tensorDiv_cutoff hχ hF, hw]
  funext x
  simp only [patchError, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_add, smul_sub]
  rw [smul_comm, add_assoc, add_sub_cancel]

theorem compactPatch_band_div (hD : 0 < D) (hd : 0 < d) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ) (hf : forceNorm G ≠ ∞) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u)
    (hw : u = patchError D χ (bandStress hd hD G) W) :
    D⁻¹ • tensorDiv (compactPatch D hr χ (bandStress hd hD G) u) =
      fun x => -(χ x • residualBand hd hD G x) + D⁻¹ • W x := by
  rw [compactPatch_div hD hr h₀ hb hχ (smooth_bandStress hd hD hf) hu hs he hw]
  funext x
  have ht : D⁻¹ • tensorDiv (bandStress hd hD G) x = -residualBand hd hD G x :=
    congrFun (bandStress_div hd hD hf) x
  rw [ht, smul_neg]

theorem compactPatch_bound {A : ℝ} (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D) (hχ : SmoothScalar χ)
    (hF : SmoothTensor F) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hd : 0 < d) (hA : 0 ≤ A)
    (hU : ∀ js : List Axis, js.length ≤ 2 →
      physicalL1 D (Damped.physicalPartial D js u) ≤ A * min d 1 / R / (min d R)^js.length) :
    tensorW11 D (compactPatch D (div_pos (zero_lt_one.trans_le hR) hD) χ F u) ≤
      tensorW11 D (cutoffTensor χ F) + compactConstant * (1 + Real.log (R / min d R)) * A :=
  (tensorW11_add_le D (smooth_cutoffTensor hχ hF)
    (compactCorrection_smooth D _ h₀ hb hu hs)).trans
    (add_le_add_right (compactCorrection_band hD hR h₀ hb hbr hu hs hd hA hU) _)

theorem compactPatch_band_bound :
    ∃ C₀ > (0:ℝ), ∃ C₁ > (0:ℝ), ∀ {D d R b ρ A L : ℝ}
      (hD : 0 < D) (hd : 0 < d) (hR : 1 ≤ R), R/D/16 ≤ b → b < 1/2 → b ≤ R/D →
      ∀ {χ : Torus → ℝ}, SmoothScalar χ → (∀ x, |χ x| ≤ 1) → (∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L) →
      ∀ {G : Residual}, 0 ≤ ρ → forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      ∀ {u : Slice}, SmoothSlice u → (∀ x, b < flatDist x 0 → u x = 0) → 0 ≤ A →
      (∀ js : List Axis, js.length ≤ 2 →
        physicalL1 D (Damped.physicalPartial D js u) ≤ A * min d 1 / R / (min d R)^js.length) →
      tensorW11 D (compactPatch D (div_pos (zero_lt_one.trans_le hR) hD) χ (bandStress hd hD G) u) ≤
        ((1+L)*C₀ + C₁) * ρ + compactConstant * (1 + Real.log (R / min d R)) * A := by
  obtain ⟨C₀, hC₀, C₁, hC₁, hC⟩ := bandStress_cutoff_bound
  refine ⟨C₀, hC₀, C₁, hC₁, ?_⟩
  intro D d R b ρ A L hD hd hR h₀ hb hbr χ hχ hχ₀ hχ₁ G hρ hf ht u hu hs hA hU
  have hF := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  exact (compactPatch_bound hD hR h₀ hb hbr hχ hF hu hs hd hA hU).trans
    (add_le_add_left (hC hd hD hρ hf ht hχ hχ₀ hχ₁) _)

end CriticalNS.Fourier
