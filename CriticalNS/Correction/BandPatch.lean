module

public import CriticalNS.Correction.BandError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
紧支撑的单带修补。未投影的散度等式含负号。质量和一阶导数的界分别保留
min(d,1) 与 min(d,1)/d；两次对数代价分别来自输入分部积分和第二次散度逆。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real ENNReal

variable {χ : Torus → ℝ} {D d R b ρ M L T : ℝ} {K K' : ℕ → ℝ} {G : Residual}

def bandPatch (hd : 0 < d) (hD : 0 < D) (hR : 0 < R) (χ : Torus → ℝ)
    (G : Residual) : TensorField :=
  compactPatch D (div_pos hR hD) χ (bandStress hd hD G)
    (localError D (div_pos hR hD) χ (bandStress hd hD G))

theorem smooth_bandPatch (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞) :
    SmoothTensor (bandPatch hd hD hR χ G) :=
  compactPatch_smooth D _ h₀ hb hχ (smooth_bandStress hd hD hf)
    (localError_smooth D _ h₀ hb hχ hc (smooth_bandStress hd hD hf))
    (localError_outside D _ h₀ hb hc _)

theorem bandPatch_symmetric (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞)
    (x : Torus) (i j : Axis) :
    bandPatch hd hD hR χ G i j x = bandPatch hd hD hR χ G j i x :=
  compactPatch_symmetric D _ h₀ hb χ (bandStress_symmetric hd hD G)
    (localError_smooth D _ h₀ hb hχ hc (smooth_bandStress hd hD hf))
    (localError_outside D _ h₀ hb hc _) x i j

theorem bandPatch_outside (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (G : Residual) (x : Torus) (hx : b < flatDist x 0) (i j : Axis) :
    bandPatch hd hD hR χ G i j x = 0 :=
  compactPatch_outside D _ h₀ hb hc _ (localError_outside D _ h₀ hb hc _) x hx i j

theorem bandPatch_div (hd : 0 < d) (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hf : forceNorm G ≠ ∞) (he : EquivariantResidual G) :
    D⁻¹ • tensorDiv (bandPatch hd hD hR χ G) =
      -unitLocal (div_pos hR hD) χ (residualBand hd hD G) :=
  localBand_div hD hd _ h₀ hb hχ hc hg hf he

def bandPatchCost (d R L M : ℝ) (K : ℕ → ℝ) : ℝ :=
  let T := Real.log (R/min d R)
  ((1+L) * bandStressConstant 0 + 3 * bandStressConstant 1 / d) * min d 1 +
    compactConstant * (1+T) * (localErrorMax K bandStressConstant * (M * max 1 T))

def patchCost (L M T : ℝ) (K : ℕ → ℝ) : ℝ :=
  (1+L) * bandStressConstant 0 + 3 * bandStressConstant 1 +
    compactConstant * (1+T) * (localErrorMax K bandStressConstant * (M * max 1 T))

theorem bandStress_cutoff_cost (hd : 0 < d) (hD : 0 < D)
    (hχ : SmoothScalar χ) (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    tensorW11 D (cutoffTensor χ (bandStress hd hD G)) ≤
      ((1+L) * bandStressConstant 0 + 3 * bandStressConstant 1 / d) * min d 1 * ρ := by
  have h := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  have hl := (norm_nonneg _).trans (hL 0)
  have hm := (bandStress_mass_cell 0).choose_spec.2 hd hD hρ hf ht [] rfl
  rw [physicalTensorPartial_nil] at hm
  have hg := (tensorGradientMass_le_sum h D).trans (sum_axes_le fun j =>
    (bandStress_mass_cell 1).choose_spec.2 hd hD hρ hf ht [j] rfl)
  refine ((tensorW11_cutoff_le hχ h ha hL).trans (add_le_add
    (mul_le_mul_of_nonneg_left hm (by positivity)) (mul_le_mul_of_nonneg_left hg zero_le_one))).trans_eq ?_
  unfold bandStressConstant
  ring

theorem bandPatch_bound (hd : 0 < d) (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R/D) K 4 χ) (hKn : ∀ k, 0 ≤ K k)
    (hM : 0 ≤ M) (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hKn' : ∀ k, 0 ≤ K' k) :
    tensorW11 D (bandPatch hd hD (zero_lt_one.trans_le hR) χ G) ≤ bandPatchCost d R L M K' * ρ := by
  have h := smooth_bandStress hd hD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  have hu := localError_smooth D (div_pos (zero_lt_one.trans_le hR) hD) h₀ hb hχ hc h
  have hU := localError_band_uniform hd hD (zero_lt_one.trans_le hR) h₀ hb hbr hχ hc
    hρ hf ht hK hKn hM hK'
  have hm := localErrorMax_nonneg hKn' (fun k => (bandStressConstant_pos k).le)
  refine (compactPatch_bound hD hR h₀ hb hbr hχ h hu (localError_outside D _ h₀ hb hc _) hd
    (by positivity) hU).trans ?_
  refine (add_le_add_left (bandStress_cutoff_cost hd hD hχ ha hL hρ hf ht) _).trans_eq ?_
  unfold bandPatchCost
  ring

theorem patchCost_nonneg (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hK : ∀ k, 0 ≤ K k) : 0 ≤ patchCost L M T K := by
  have h := localErrorMax_nonneg hK (fun k => (bandStressConstant_pos k).le)
  have h₀ := bandStressConstant_pos 0
  have h₁ := bandStressConstant_pos 1
  have h₂ := compactConstant_pos
  unfold patchCost
  positivity

theorem bandPatchCost_le (hd : 0 < d) (hR : 0 < R) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hT : Real.log (R/min d R) ≤ T) (hK : ∀ k, 0 ≤ K k) :
    bandPatchCost d R L M K ≤ patchCost L M T K := by
  have hl := Real.log_nonneg ((one_le_div (lt_min hd hR)).mpr (min_le_right d R))
  have hm := localErrorMax_nonneg hK (fun k => (bandStressConstant_pos k).le)
  have h₀ := bandStressConstant_pos 0
  have h₁ := bandStressConstant_pos 1
  have h₂ := compactConstant_pos
  unfold bandPatchCost patchCost
  dsimp only
  refine add_le_add ?_ ?_
  · rw [add_mul]
    refine add_le_add (mul_le_of_le_one_right (by positivity) (min_le_right _ _)) ?_
    exact (mul_le_mul_of_nonneg_left (min_le_left d 1)
      (by positivity : 0 ≤ 3 * bandStressConstant 1 / d)).trans_eq (div_mul_cancel₀ _ hd.ne')
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hT _) h₂.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le_max le_rfl hT) hM) hm)
      (by positivity) (mul_nonneg h₂.le (add_nonneg zero_le_one (hl.trans hT)))

end CriticalNS.Fourier
