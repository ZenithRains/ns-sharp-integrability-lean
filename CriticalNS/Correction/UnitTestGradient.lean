module

public import CriticalNS.Correction.UnitTestDerivative
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 物理坐标的一阶测试估计。逐列取范数后才用三角不等式，保留原场梯度前的系数。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Bogovskii Rotations

def rowSizes {E : Type*} [NormedAddCommGroup E] (A : PiLp 2 (fun _ : Axis => E)) : Vec :=
  WithLp.toLp 2 (fun j => ‖A j‖)

theorem norm_rowSizes {E : Type*} [NormedAddCommGroup E] (A : PiLp 2 (fun _ : Axis => E)) :
    ‖rowSizes A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [rowSizes,norm_norm]

theorem norm_stress_le_rows {A : StressSpace} {w : Vec} (h : ∀ j, ‖A j‖ ≤ w j) :
    ‖A‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [Real.norm_eq_abs]
  exact (h j).trans (le_abs_self _)

theorem norm_stress_le_rows_const {A : StressSpace} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ‖A j‖ ≤ C) : ‖A‖ ≤ Real.sqrt 3 * C := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)).trans_eq ?_
  simp [Axis]

theorem norm_rows_le {A B H : StressSpace} {P : Vec} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ j, ‖A j‖ ≤ (a*‖P j‖ + b*‖B j‖) + (c*‖H j‖ + d)) :
    ‖A‖ ≤ (a*‖P‖ + b*‖B‖) + (c*‖H‖ + Real.sqrt 3*d) := by
  let O : Vec := WithLp.toLp 2 (fun _ => (1:ℝ))
  have hO : ‖O‖ = Real.sqrt 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    simp [O,Axis]
  let w := a • rowSizes P + b • rowSizes B + (c • rowSizes H + d • O)
  have he : ‖A‖ ≤ ‖w‖ := norm_stress_le_rows fun j => by
    simpa only [w,PiLp.add_apply,PiLp.smul_apply,rowSizes,O,smul_eq_mul,mul_one] using h j
  refine he.trans ((norm_add_le _ _).trans ((add_le_add (norm_add_le _ _)
    (norm_add_le _ _)).trans_eq ?_))
  simp only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,Real.norm_of_nonneg hc,
    Real.norm_of_nonneg hd,norm_rowSizes,hO,mul_comm d]

variable {D r b M N : ℝ} {χ : Torus → ℝ} {φ : Slice}

theorem spatialGradient_unitTest_raw (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ b → ‖spatialGradient D φ z‖ ≤ N)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖spatialGradient D (unitTest hr χ φ) x‖ ≤
      (‖φ x‖ * ‖D⁻¹ • gradientX χ x‖ + |χ x| * ‖spatialGradient D φ x‖) +
      (M*(D*(flatDist x 0+r/16))/2 * ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ +
       Real.sqrt 3 * (‖D⁻¹ • gradientX χ x‖ * (M/2 + N*(D*(flatDist x 0+r/16))/3))) := by
  have hM₀ := (norm_nonneg _).trans (hM x hx)
  have hN₀ := (norm_nonneg _).trans (hN x hx)
  have hx₀ : 0 ≤ flatDist x 0 := by rw [← rep_norm]; exact norm_nonneg _
  refine norm_rows_le (norm_nonneg _) (abs_nonneg _) (by positivity) (by positivity) (fun j => ?_)
  have h := norm_partialSlice_unitTest hr h₀ hb hχ hc hφ j hM (N := D*N)
    (fun z hz => (norm_partialSlice_le_gradient hD φ z j).trans
      (mul_le_mul_of_nonneg_left (hN z hz) hD.le)) x hx
  simp only [spatialGradient_apply,PiLp.smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hD).le]
  refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr hD).le).trans_eq ?_
  rw [show ‖gradientX χ x j‖ = |partialX j χ x| from Real.norm_eq_abs _]
  field_simp

theorem unitTest_physical_raw (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (χ : Torus → ℝ) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖unitTest hr χ φ x‖ ≤ |χ x| * ‖φ x‖ +
      ‖D⁻¹ • gradientX χ x‖ * (M*(D*(flatDist x 0 + r/16))/2) := by
  refine (norm_unitTest_le hr h₀ χ hM x hx).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le]
  field_simp

variable {A G H : ℝ}

theorem unitTest_physical (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ A)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M) (x : Torus) :
    ‖unitTest hr χ φ x‖ ≤ A*M + G * (M*(D*(b+r/16))/2) := by
  have hb := (show 0 < r/16 by positivity).trans_le h₀
  have hM₀ := (norm_nonneg _).trans (hM 0 (by simpa [flatDist] using hb.le))
  have hA₀ := (abs_nonneg _).trans (hA 0)
  have hG₀ := (norm_nonneg _).trans (hG 0)
  rcases le_or_gt (flatDist x 0) b with hx | hx
  · refine (unitTest_physical_raw hD hr h₀ χ hM x hx).trans ?_
    have hx₀ : 0 ≤ flatDist x 0 := by rw [← rep_norm]; exact norm_nonneg _
    exact add_le_add (mul_le_mul (hA x) (hM _ hx) (norm_nonneg _) hA₀)
      (mul_le_mul (hG x) (by gcongr) (by positivity) hG₀)
  rw [unitTest_outside hr hc _ _ hx,norm_zero]
  positivity

theorem spatialGradient_unitTest (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (hA : ∀ x, |χ x| ≤ A) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ b → ‖spatialGradient D φ z‖ ≤ N) (x : Torus) :
    ‖spatialGradient D (unitTest hr χ φ) x‖ ≤
      (M * G + A * N) + (M*(D*(b+r/16))/2 * H + Real.sqrt 3 * (G * (M/2 + N*(D*(b+r/16))/3))) := by
  have hb₀ := (show 0 < r/16 by positivity).trans_le h₀
  have h₁ : flatDist 0 0 ≤ b := by simpa [flatDist] using hb₀.le
  have hM₀ := (norm_nonneg _).trans (hM 0 h₁)
  have hN₀ := (norm_nonneg _).trans (hN 0 h₁)
  have hA₀ := (abs_nonneg _).trans (hA 0)
  have hG₀ := (norm_nonneg _).trans (hG 0)
  have hH₀ := (norm_nonneg _).trans (hH 0)
  rcases le_or_gt (flatDist x 0) b with hx | hx
  · refine (spatialGradient_unitTest_raw hD hr h₀ hb hχ hc hφ hM hN x hx).trans ?_
    have hx₀ : 0 ≤ flatDist x 0 := by rw [← rep_norm]; exact norm_nonneg _
    have hW : D*(flatDist x 0+r/16) ≤ D*(b+r/16) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hx _) hD.le
    exact add_le_add (add_le_add (mul_le_mul (hM _ hx) (hG x) (norm_nonneg _) hM₀)
      (mul_le_mul (hA x) (hN _ hx) (norm_nonneg _) hA₀))
      (add_le_add (mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW hM₀) (by norm_num)) (hH x) (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul (hG x)
          (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hN₀)
            (by norm_num))) (by positivity) hG₀) (Real.sqrt_nonneg _)))
  have hz : spatialGradient D (unitTest hr χ φ) x = 0 := by
    ext j
    rw [spatialGradient_apply,partialSlice_outside (unitTest_outside hr hc _) j x hx,smul_zero]
    rfl
  rw [hz,norm_zero]
  positivity
end CriticalNS.Fourier
