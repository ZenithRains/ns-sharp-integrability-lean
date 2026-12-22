module

public import CriticalNS.Correction.CompactStress
public import CriticalNS.Vortex.ShellScale
public import CriticalNS.Correction.RadialGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
把紧支撑应力应用到同心球截断。两层间隔为 (j-i)ζR，
截断梯度代价为一次逆宽，误差的共同代价为四次逆相对宽。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations Damped Radial
open scoped Real ENNReal

variable {D R i j ρ : ℝ} {G : Residual}

def layerFactor (n : ℕ) (i j : ℝ) : ℝ := ((j-i) * zeta n)⁻¹

theorem layerFactor_pos (n : ℕ) (hij : i < j) : 0 < layerFactor n i j :=
  inv_pos.mpr (mul_pos (sub_pos.mpr hij) (zeta_pos n))

theorem layerFactor_ge_one (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    1 ≤ layerFactor n i j := by
  have h := (layer_width n zero_lt_one hi hij hj).2
  have h' := (layer_range n zero_lt_one hi (hij.le.trans hj)).2
  rw [layerFactor, one_le_inv₀ (mul_pos (sub_pos.mpr hij) (zeta_pos n))]
  linarith

def layerCutCost (n : ℕ) (i j : ℝ) (k : ℕ) : ℝ := Radial.cost k * layerFactor n i j ^ k

theorem layerCutCost_nonneg (n : ℕ) (hij : i < j) (k : ℕ) : 0 ≤ layerCutCost n i j k :=
  mul_nonneg (Radial.cost_nonneg k) (pow_nonneg (layerFactor_pos n hij).le k)

theorem layerCutCost_le (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (k : ℕ) (hk : k ≤ 4) : layerCutCost n i j k ≤ Radial.cost k * layerFactor n i j ^ 4 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (layerFactor_ge_one n hi hij hj) hk)
    (Radial.cost_nonneg k)

theorem layerCut_partials_scaled (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (m : ℕ) :
    CutoffPartials (R/D) (layerCutCost n i j) m (layerCut n D R i j) := by
  intro ks _ _ x
  refine (layerCut_partials n hR hD hi hij hj ks x).trans_eq ?_
  have hd : 0 < D := by linarith
  have hw := mul_pos (sub_pos.mpr hij) (zeta_pos n)
  rw [layerCutCost, layerFactor, div_pow, mul_pow, inv_pow, div_pow]
  field_simp

theorem layerCut_gradient (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (x : Torus) :
    ‖D⁻¹ • gradientX (layerCut n D R i j) x‖ ≤ layerCutCost n i j 1 / R := by
  obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
  refine (cutoff_gradient (by linarith : 0 < D) (hb.trans_le hba) hb
    (by rw [layer_gap]; exact layer_small n hR hD (hi.trans hij.le) hj) x).trans_eq ?_
  rw [layerCutCost, pow_one, layerFactor, ← div_eq_mul_inv, div_div]

theorem layerCut_outside (n : ℕ) (hR : 0 < R) (hd : 0 < D) (hij : i < j)
    (x : Torus) (hx : layer n R j / D < flatDist x 0) : layerCut n D R i j x = 0 :=
  layerCut_zero n hR hij ((div_lt_iff₀' hd).mp hx).le

theorem layerCut_inside (n : ℕ) (hR : 0 < R) (hd : 0 < D) (hij : i < j)
    (x : Torus) (hx : flatDist x 0 ≤ layer n R i / D) : layerCut n D R i j x = 1 :=
  layerCut_one n hR hij ((le_div_iff₀' hd).mp hx)

theorem layer_bounds (n : ℕ) (hR : 0 < R) (hd : 0 < D) (hj : 0 ≤ j) (hj' : j ≤ 20) :
    R/D/16 ≤ layer n R j / D ∧ layer n R j / D ≤ R/D := by
  obtain ⟨hl,hu⟩ := layer_range n hR hj hj'
  rw [div_right_comm R D 16]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hd.le,
    div_le_div_of_nonneg_right (by linarith) hd.le⟩

def layerLocalize (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) : Residual →ₗ[ℝ] Residual :=
  localizeResidual (div_pos hR (by linarith : 0 < D))
    (layer_small n hR hD (hi.trans hij.le) hj)
    (layerCut_smooth n hR hD hi hij hj) (layerCut_outside n hR (by linarith) hij)

theorem layerLocalize_eq_of_agree (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hG : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ layer n R i / D → φ.val x = ψ.val x) →
      G φ = G ψ) :
    layerLocalize n hR hD hi hij hj G = G := by
  have hd : 0 < D := by linarith
  have h := (layer_range n hR hi (hij.le.trans hj)).1
  exact localizeResidual_eq_of_agree (div_pos hR hd)
    (layer_small n hR hD (hi.trans hij.le) hj)
    (layerCut_smooth n hR hD hi hij hj) (layerCut_outside n hR hd hij)
    (div_pos ((half_pos hR).trans_le h) hd) (fun x hx => layerCut_inside n hR hd hij x hx.le) hG

def layerPatchCost (n N : ℕ) (R i j : ℝ) : ℝ :=
  ((N:ℝ)+1) * patchCost (layerCutCost n i j 1 / R)
    (layerFactor n i j ^ 4) (N * Real.log 2) Radial.cost

theorem layerPatchCost_nonneg (n N : ℕ) (hR : 0 < R) (hij : i < j) :
    0 ≤ layerPatchCost n N R i j := by
  have hc := layerCutCost_nonneg n hij 1
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  exact mul_nonneg (by positivity) (patchCost_nonneg (by positivity) (by positivity)
    (by positivity) Radial.cost_nonneg)

/-- 取 i=2、j=4 即用于单个时间胞的紧支撑应力引理。 -/
theorem exists_layerStress (n N : ℕ) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    let hd : 0 < D := by linarith
    ∃ F : TensorField, ∃ hF : SmoothTensor F, EquivariantTensor F ∧
      (∀ x k l, F k l x = F l k x) ∧
      (∀ x, layer n R j / D < flatDist x 0 → tensorValue F x = 0) ∧
      stressResidual D hF = -layerLocalize n (zero_lt_one.trans_le hR) hD hi hij hj
        (lowResidual (div_pos (wavelength_pos hd N) hd) G) ∧
      tensorW11 D F ≤ layerPatchCost n N R i j * ρ := by
  have hd : 0 < D := by linarith
  have hr := zero_lt_one.trans_le hR
  have hχ := layerCut_smooth n hr hD hi hij hj
  have hc := layerCut_outside n hr hd hij
  have hb := layer_small n hr hD (hi.trans hij.le) hj
  have ⟨h₀,hbr⟩ := layer_bounds n hr hd (hi.trans hij.le) hj
  have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  refine ⟨compactStress hd hr (layerCut n D R i j) G N,
    smooth_compactStress hd hr h₀ hb hχ hc hf' N, compactStress_equivariant _ _ _ _ _,
    compactStress_symmetric hd hr h₀ hb hχ hc hf' N,
    compactStress_outside hd hr h₀ hb hc G N, ?_, ?_⟩
  · exact compactStress_residual hd hr h₀ hb hχ hc (cutoff_act D _ _) hf' he N
  · exact compactStress_bound hd hR h₀ hb hbr hχ hc (cutoff_abs D _ _)
      (layerCut_gradient n hr hD hi hij hj) hρ hf ht
      (layerCut_partials_scaled n hr hD hi hij hj 4) (layerCutCost_nonneg n hij)
      (by positivity : 0 ≤ layerFactor n i j^4) (layerCutCost_le n hi hij hj) Radial.cost_nonneg
      N (patchLog_le_dyadic hd hr (by linarith) N)

end CriticalNS.Fourier
