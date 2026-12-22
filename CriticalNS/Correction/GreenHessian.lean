module

public import CriticalNS.Vortex.GreenMass
public import CriticalNS.Correction.Hessian
public import CriticalNS.Vortex.TensorTranslation
import CriticalNS.Vortex.CompactEntries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
周期速度的物理 Hessian。中心项只用平移所给的二阶质量，常数与平滑宽度无关。
常数模误差逐点取完整三阶张量的 Frobenius 范数后再积分。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory Chart Bogovskii CriticalNS.Fourier
open scoped Real ContDiff

variable {a r D : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

/-- 有序偏导，最外一层为最后作用的坐标。 -/
def velocityHessian (D : ℝ) (u : Slice) (x : Torus) : TensorGradientSpace :=
  D⁻¹^2 • WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun i => partialsSlice [j,i] u x))

theorem velocityHessian_apply (D : ℝ) (u : Slice) (x : Torus) (j i : Axis) :
    velocityHessian D u x j i = D⁻¹^2 • partialSlice j (partialSlice i u) x := rfl

theorem norm_velocityHessian {D : ℝ} (u : Slice) (x : Torus) :
    ‖velocityHessian D u x‖ = D⁻¹^2 * ‖velocityHessian 1 u x‖ := by
  rw [velocityHessian, velocityHessian, inv_one, one_pow, one_smul, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]

def centerSecond (a : ℝ) (K : Kernel) (ξ : Vec) (j i : Axis) (x : Vec) : Vec :=
  (a^2)⁻¹ • dirs [axis j, axis i] (average K (V ξ)) (a⁻¹ • x)

theorem integral_scaled_cube_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec → E} (ha : 0 < a) (hf : Integrable f) (k : ℕ) :
    (∫ x in cube, ‖(a^k)⁻¹ • f (a⁻¹ • x)‖) ≤
      (a^k)⁻¹ * a^3 * (∫ x, ‖f x‖) := by
  simp only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (a^k)⁻¹)]
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi := (hf.comp_smul (inv_ne_zero ha.ne')).norm
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans_eq ?_
  exact integral_scaled ha (fun x => ‖f x‖)

def hessianConstant : ℝ := hessian_mass.choose

theorem hessianConstant_pos : 0 < hessianConstant := hessian_mass.choose_spec.1

theorem centerSecond_integrable (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (j i : Axis) :
    Integrable (centerSecond a K ξ j i) := by
  have hi := (hessian_mass.choose_spec.2 hξ K i j).1
  exact (hi.comp_smul (inv_ne_zero ha.ne')).smul ((a^2)⁻¹)

theorem centerSecond_mass (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (j i : Axis) :
    (∫ x in cube, ‖centerSecond a K ξ j i x‖) ≤ a * hessianConstant := by
  have hi := hessian_mass.choose_spec.2 hξ K i j
  refine (integral_scaled_cube_le ha hi.1 2).trans ?_
  rw [show (a^2)⁻¹ * a^3 = a by field_simp]
  exact mul_le_mul_of_nonneg_left hi.2 ha.le

theorem GreenComparison.hessian_le (h : GreenComparison a K ξ H)
    {x : Vec} (hx : x ∈ cube) :
    ‖velocityHessian 1 (periodVelocity a K ξ) (wrap x)‖ ≤
      (∑ j, ∑ i, ‖centerSecond a K ξ j i x‖) + 3 * √3 * (H 2 * a^3) := by
  let U : TensorGradientSpace :=
    WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun i => centerSecond a K ξ j i x))
  rw [add_comm]
  refine (norm_le_norm_sub_add _ U).trans (add_le_add ?_ ?_)
  · rw [show 3 * √3 * (H 2 * a^3) = √3 * (√3 * (√3 * (H 2 * a^3))) by
      rw [← mul_assoc √3 √3, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring]
    refine norm_columns_le _ fun j => norm_columns_le _ fun i => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, velocityHessian_apply, inv_one, one_pow, one_smul]
    exact h.vector [j,i] hx
  · exact (norm_three_le_sum U).trans (Finset.sum_le_sum fun j _ => norm_three_le_sum (U j))

theorem GreenComparison.hessian_mass_unit (h : GreenComparison a K ξ H)
    (ha : 0 < a) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖velocityHessian 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      9 * (a * hessianConstant) + 3 * √3 * (H 2 * a^3) := by
  have hi (j i : Axis) : IntegrableOn (fun x => ‖centerSecond a K ξ j i x‖) cube :=
    (centerSecond_integrable ha hξ K j i).norm.integrableOn
  have hj (j : Axis) : IntegrableOn (fun x => ∑ i, ‖centerSecond a K ξ j i x‖) cube :=
    integrable_finsetSum _ (fun i _ => hi j i)
  have hs : IntegrableOn (fun x => ∑ j, ∑ i, ‖centerSecond a K ξ j i x‖) cube :=
    integrable_finsetSum _ (fun j _ => hj j)
  have hc : IntegrableOn (fun _ : Vec => 3 * √3 * (H 2 * a^3)) cube :=
    integrableOn_const (by rw [cube_volume]; simp)
  rw [integral_wrap]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hs.add hc) ((ae_restrict_mem cube_measurable).mono fun _ hx => h.hessian_le hx)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hs hc, setIntegral_const, measureReal_def, cube_volume, ENNReal.toReal_one,
    one_smul, integral_finsetSum _ (fun j _ => hj j)]
  simp_rw [integral_finsetSum _ (fun i _ => hi _ i)]
  refine add_le_add ?_ le_rfl
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    centerSecond_mass ha hξ K j i).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

theorem GreenComparison.hessian_mass_physical (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖velocityHessian D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      9 * hessianConstant * r + 3 * √3 * H 2 * (r^3 / D^2) := by
  simp_rw [norm_velocityHessian (D := D)]
  rw [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, integral_const_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.hessian_mass_unit (div_pos hr hD) hξ)
    (by positivity)).trans_eq ?_
  field_simp

theorem GreenComparison.gradw_sharp (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) +
      r * (∫ x, ‖velocityHessian D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      (4*π/3 * gradientTailCost H * (1/(r/D+1))^3 +
        9 * hessianConstant + 3 * √3 * H 2 * (r/D)^2) * r^2 := by
  refine (add_le_add (h.gradient_mass hD hr hr' hK hξ)
    (mul_le_mul_of_nonneg_left (h.hessian_mass_physical hD hr hξ) hr.le)).trans_eq ?_
  ring

def gradientMassCost (H : ℕ → ℝ) :=
  4*π/3 * gradientTailCost H + 9 * hessianConstant + 3 * √3 * H 2 * (1/100)^2

theorem GreenComparison.gradw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) +
      r * (∫ x, ‖velocityHessian D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      gradientMassCost H * r^2 := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have h₂ := h.nonneg ha 2
  have hg := h.gradient_cost_nonneg ha
  refine (h.gradw_sharp hD hr hr' hK hξ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  unfold gradientMassCost
  refine add_le_add (add_le_add (mul_le_of_le_one_right (by positivity) ?_) le_rfl)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ha' 2) (by positivity))
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))

end CriticalNS.Hill
