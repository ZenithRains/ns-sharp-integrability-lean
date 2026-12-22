module

public import CriticalNS.Results.PressureEquation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 压力在固定紧时间集上的线性和连续性。四阶测试代价仅使用空间导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set CriticalNS.Fourier
open scoped Real

variable {I K : Set ℝ} {u : Velocity} {ψ η : ℝ → Torus → ℝ} {A : ℝ}

theorem pressure_sub (hu : LocalL2 I u) (hf : Test I ψ) (hg : Test I η) :
    pressure I u (fun t x => ψ t x - η t x) = pressure I u ψ - pressure I u η := by
  unfold pressure
  rw [← integral_sub (hu.integrable_pressurePair hf) (hu.integrable_pressurePair hg)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have ha := smooth_solvePoisson (hf.smoothScalar z.1)
  have hb := smooth_solvePoisson (hg.smoothScalar z.1)
  simp only [pressurePair,doubleDivPair,solvePoisson_sub (hf.smoothScalar z.1) (hg.smoothScalar z.1),
    partialX_sub ha hb,partialX_sub (ha.partialX _) (hb.partialX _),mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem pressure_add (hu : LocalL2 I u) (hf : Test I ψ) (hg : Test I η) :
    pressure I u (fun t x => ψ t x + η t x) = pressure I u ψ + pressure I u η := by
  have he := pressure_sub hu (hf.add hg) hg
  simp only [add_sub_cancel_right] at he
  exact (sub_eq_iff_eq_add.mp he.symm)

theorem pressure_const_mul (u : Velocity) (hf : Test I ψ) (c : ℝ) :
    pressure I u (fun t x => c * ψ t x) = c * pressure I u ψ := by
  unfold pressure
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have ha := smooth_solvePoisson (hf.smoothScalar z.1)
  simp only [pressurePair,doubleDivPair,solvePoisson_const_mul (hf.smoothScalar z.1),
    partialX_const_mul ha,partialX_const_mul (ha.partialX _),mul_neg,Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

/-- 在单个点估计，因子 3 来自三维向量的 ℓ¹ 与 ℓ² 范数比较。 -/
theorem pressurePair_abs (u : Velocity) {t : ℝ} (h : SmoothScalar (ψ t)) (hA : 0 ≤ A)
    (hb : ∀ i j y, |laplacianX (partialX j (partialX i (ψ t))) y| ≤ A) (x : Torus) :
    |pressurePair u ψ (t,x)| ≤ (3 * ((π ^ 2)⁻¹)^2 * 25 * A) * ‖u t x‖ ^ 2 := by
  let v := u t x
  let C := ((π ^ 2)⁻¹)^2 * 25 * A
  have hv : (∑ i, |v i|) ^ 2 ≤ 3 * ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Axis,Real.norm_eq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Axis => (1:ℝ)) (fun i => ‖v i‖)
  simp only [pressurePair,doubleDivPair,abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, ∑ j, (|v i| * |v j|) * C := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (solvePoisson_hessian_abs h i j (hb i j) x) (by positivity)
    _ = (∑ i, |v i|)^2 * C := by simp only [sq,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ (3 * ‖v‖^2) * C := mul_le_mul_of_nonneg_right hv (by unfold C; positivity)
    _ = _ := by unfold C v; ring

theorem pressure_restrict (u : Velocity) (hk : MeasurableSet K) (hi : K ⊆ I)
    (hz : ∀ t ∉ K, ∀ x, ψ t x = 0) :
    pressure I u ψ = pressure K u ψ := by
  let S := K ×ˢ (univ : Set Torus)
  have hs : MeasurableSet S := hk.prod MeasurableSet.univ
  have he : timeSpace K = (timeSpace I).restrict S := by
    unfold timeSpace S
    rw [← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict hk,
      inter_eq_left.mpr hi]
  rw [pressure,pressure,he,← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : z.1 ∈ K
  · exact (indicator_of_mem (show z ∈ S from ⟨h,trivial⟩) _).symm
  rw [indicator_of_notMem (show z ∉ S from fun h' => h h'.1)]
  have hψ : ψ z.1 = 0 := funext (hz z.1 h)
  simp [pressurePair,doubleDivPair,hψ,solvePoisson_zero,partialX]

/-- 固定紧时间支撑上，压力由局部动能积分和纯空间四阶导数半范数控制。 -/
theorem LocalL2.pressure_abs (hu : LocalL2 I u) (h : Test I ψ) (hk : IsCompact K)
    (hi : K ⊆ I) (hz : ∀ t ∉ K, ∀ x, ψ t x = 0) (hA : 0 ≤ A)
    (hb : ∀ t ∈ K, ∀ i j y, |laplacianX (partialX j (partialX i (ψ t))) y| ≤ A) :
    |pressure I u ψ| ≤
      (3 * ((π ^ 2)⁻¹)^2 * 25 * A) * ∫ z, ‖u z.1 z.2‖ ^ 2 ∂timeSpace K := by
  have hL := hu.memLp_compact K hk hi
  have hint := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  rw [pressure_restrict u hk.measurableSet hi hz,pressure,← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hk.measurableSet)]
    with z ht
  rw [Real.norm_eq_abs]
  exact pressurePair_abs u (h.smoothScalar z.1) hA (hb _ ht) _

end CriticalNS
