module

public import CriticalNS.Correction.BandPatch
public import CriticalNS.Correction.UnitResidual
public import CriticalNS.Vortex.ResidualDyadic
public import CriticalNS.Vortex.PositionBands
import Mathlib.Tactic.Positivity

/-!
尺度 D 至 D/2^N 的有限和仅在最后做一次群平均。
先证明未投影的散度恒等式，再在无散零均值测试空间中给出局域低通的精确负号。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations Damped
open scoped Real RealInnerProductSpace ENNReal

variable {χ : Torus → ℝ} {D R b ρ M L T : ℝ} {K K' : ℕ → ℝ} {G : Residual}

def compactStress (hD : 0 < D) (hR : 0 < R) (χ : Torus → ℝ) (G : Residual)
    (N : ℕ) : TensorField :=
  tensorAverage (∑ j : Fin (N+1), bandPatch (wavelength_pos hD j.val) hD hR χ G)

theorem smooth_compactStress (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞) (N : ℕ) :
    SmoothTensor (compactStress hD hR χ G N) :=
  smooth_tensorAverage (smoothTensor_sum (fun j : Fin (N+1) =>
    smooth_bandPatch (wavelength_pos hD j.val) hD hR h₀ hb hχ hc hf))

theorem compactStress_equivariant (hD : 0 < D) (hR : 0 < R) (χ : Torus → ℝ)
    (G : Residual) (N : ℕ) : EquivariantTensor (compactStress hD hR χ G N) :=
  tensorAverage_equivariant _

theorem compactStress_symmetric (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞)
    (N : ℕ) (x : Torus) (i j : Axis) :
    compactStress hD hR χ G N i j x = compactStress hD hR χ G N j i x := by
  unfold compactStress
  refine tensorAverage_sum_symmetric ?_ x i j
  intro a
  exact bandPatch_symmetric (wavelength_pos hD a.val) hD hR h₀ hb hχ hc hf

theorem compactStress_outside (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (G : Residual) (N : ℕ) (x : Torus) (hx : b < flatDist x 0) :
    tensorValue (compactStress hD hR χ G N) x = 0 := by
  unfold compactStress
  refine tensorAverage_sum_outside ?_ x hx
  intro a
  exact bandPatch_outside (wavelength_pos hD a.val) hD hR h₀ hb hc G

theorem compactStress_div (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hf : forceNorm G ≠ ∞) (he : EquivariantResidual G) (N : ℕ) :
    D⁻¹ • tensorDiv (compactStress hD hR χ G N) =
      -unitLocal (div_pos hR hD) χ
        (∑ j : Fin (N+1), residualBand (wavelength_pos hD j.val) hD G) := by
  let V (j : Fin (N+1)) := bandPatch (wavelength_pos hD j.val) hD hR χ G
  let U (j : Fin (N+1)) := residualBand (wavelength_pos hD j.val) hD G
  have hv (j : Fin (N+1)) : SmoothTensor (V j) := smooth_bandPatch _ hD hR h₀ hb hχ hc hf
  have hu (j : Fin (N+1)) : SmoothSlice (U j) := smooth_residualBand _ hD hf
  have hu' : Equivariant (∑ j, U j) := by
    intro g x
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => he.band _ hD g x
  have hr := div_pos hR hD
  have hd : D⁻¹ • tensorDiv (∑ j, V j) = -unitLocal hr χ (∑ j, U j) := by
    rw [tensorDiv_sum hv, Finset.smul_sum, unitLocal_sum hr h₀ hb hχ hc _ (fun j _ => hu j),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => bandPatch_div _ hD hR h₀ hb hχ hc hg hf he
  have ha : Equivariant (tensorDiv (∑ j, V j)) := by
    have hx : tensorDiv (∑ j, V j) = D • -unitLocal hr χ (∑ j, U j) := by
      rw [← hd, smul_inv_smul₀ hD.ne']
    rw [hx]
    intro g x
    simp only [Pi.smul_apply, Pi.neg_apply, unitLocal_equivariant hr hχ hg hu' g x,
      map_smul, map_neg]
  rw [compactStress, tensorDiv_average (smoothTensor_sum hv), ha.average_eq_self]
  exact hd

theorem integral_unitLocal_box (hD : 0 < D) {r : ℝ} (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    {u φ : Slice} (hu : SmoothSlice u) (hφ : SmoothSlice φ) :
    (∫ x, ⟪φ x, unitLocal hr χ u x⟫ ∂boxVolume D⁻¹) =
      ∫ x, ⟪unitTest hr χ φ x, u x⟫ ∂boxVolume D⁻¹ := by
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp_rw [real_inner_comm (unitLocal _ _ _ _), real_inner_comm _ (unitTest _ _ _ _)]
  rw [integral_unitLocal hr h₀ hb hχ hc hu hφ]

theorem compactStress_residual (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hf : forceNorm G ≠ ∞) (he : EquivariantResidual G) (N : ℕ) :
    stressResidual D (smooth_compactStress hD hR h₀ hb hχ hc hf N) =
      -localizeResidual (div_pos hR hD) hb hχ hc (lowResidual (div_pos (wavelength_pos hD N) hD) G) := by
  let U (j : Fin (N+1)) := residualBand (wavelength_pos hD j.val) hD G
  have hu : SmoothSlice (∑ j, U j) :=
    smoothSlice_sum _ (fun j _ => smooth_residualBand (wavelength_pos hD j.val) hD hf)
  have hd (x : Torus) : D⁻¹ • tensorDiv (compactStress hD hR χ G N) x =
      -unitLocal (div_pos hR hD) χ (∑ j, U j) x :=
    congrFun (compactStress_div hD hR h₀ hb hχ hc hg hf he N) x
  ext φ
  rw [stressResidual_apply, LinearMap.neg_apply, localizeResidual_apply,
    ← residualBand_sum_action hD hf N, localizeTest_apply]
  simp_rw [hd, inner_neg_right, integral_neg]
  exact congrArg Neg.neg (integral_unitLocal_box hD (div_pos hR hD) h₀ hb hχ hc hu (test_smooth φ))

theorem compactStress_sum_bound (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R/D) K 4 χ) (hKn : ∀ k, 0 ≤ K k)
    (hM : 0 ≤ M) (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hKn' : ∀ k, 0 ≤ K' k) (N : ℕ) :
    tensorW11 D (compactStress hD (zero_lt_one.trans_le hR) χ G N) ≤
      ∑ j : Fin (N+1), bandPatchCost (wavelength D j.val) R L M K' * ρ := by
  have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hv (j : Fin (N+1)) :=
    smooth_bandPatch (wavelength_pos hD j.val) hD (zero_lt_one.trans_le hR) h₀ hb hχ hc hf'
  unfold compactStress
  refine le_trans (b := ∑ j : Fin (N+1), tensorW11 D
    (bandPatch (wavelength_pos hD j.val) hD (zero_lt_one.trans_le hR) χ G)) ?_ ?_
  · apply tensorAverage_sum_bound hD
    exact hv
  apply Finset.sum_le_sum
  intro j _
  exact bandPatch_bound (wavelength_pos hD j.val) hD hR h₀ hb hbr hχ hc ha hL hρ hf ht
    hK hKn hM hK' hKn'

theorem patchLog_le (hD : 0 < D) (hR : 0 < R) {i N : ℕ} (hi : i ≤ N) :
    Real.log (R/min (wavelength D i) R) ≤ Real.log (R/min (wavelength D N) R) := by
  apply Real.log_le_log (div_pos hR (lt_min (wavelength_pos hD _) hR))
  exact div_le_div_of_nonneg_left hR.le (lt_min (wavelength_pos hD _) hR)
    (min_le_min ((wavelength_strictAnti hD).antitone hi) le_rfl)

theorem compactStress_bound (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R/D) K 4 χ) (hKn : ∀ k, 0 ≤ K k)
    (hM : 0 ≤ M) (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hKn' : ∀ k, 0 ≤ K' k)
    (N : ℕ) (hT : Real.log (R/min (wavelength D N) R) ≤ T) :
    tensorW11 D (compactStress hD (zero_lt_one.trans_le hR) χ G N) ≤
      ((N:ℝ)+1) * patchCost L M T K' * ρ := by
  have hp := zero_lt_one.trans_le hR
  refine (compactStress_sum_bound hD hR h₀ hb hbr hχ hc ha hL hρ hf ht hK hKn hM hK' hKn' N).trans ?_
  have h (j : Fin (N+1)) := bandPatchCost_le (wavelength_pos hD j.val) hp
    ((norm_nonneg _).trans (hL 0)) hM
    ((patchLog_le hD hp (Nat.le_of_lt_succ j.isLt)).trans hT) hKn'
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_right (h j) hρ)).trans_eq ?_
  simp [mul_assoc]

theorem patchLog_le_dyadic (hD : 0 < D) (hR : 0 < R) (hRD : R ≤ D) (N : ℕ) :
    Real.log (R/min (wavelength D N) R) ≤ (N:ℝ) * Real.log 2 := by
  have hd := wavelength_pos hD N
  rw [← Real.log_pow]
  apply Real.log_le_log (div_pos hR (lt_min hd hR))
  rw [div_le_iff₀' (lt_min hd hR), min_mul_of_nonneg _ _ (by positivity : 0 ≤ (2:ℝ)^N)]
  refine le_min ?_ (le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num)))
  rw [wavelength, div_mul_cancel₀ _ (by positivity : (2:ℝ)^N ≠ 0)]
  exact hRD

end CriticalNS.Fourier
