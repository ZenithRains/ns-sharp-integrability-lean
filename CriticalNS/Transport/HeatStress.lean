module

public import CriticalNS.Transport.PhysicalEstimates
public import CriticalNS.Transport.Tensor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
矩阵值测度的行散度作为热核源。沿列取空间偏导，允许任意可积密度，
无对称性要求。保留逐列总质量，另给 Frobenius 总变差的换算。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real RealInnerProductSpace

variable {D d ν t : ℝ} {μ : Measure Torus} {u : Slice} {R : TensorField}

def tensorValue (R : TensorField) (x : Torus) : PiLp 2 (fun _ : Axis => Vec) :=
  WithLp.toLp 2 fun j => column R j x

def tensorMass (μ : Measure Torus) (R : TensorField) : ℝ := ∫ x, ‖tensorValue R x‖ ∂μ

theorem tensorValue_norm_sq (R : TensorField) (x : Torus) :
    ‖tensorValue R x‖^2 = ∑ j, ∑ i, (R i j x)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem integrable_column (hR : Integrable (tensorValue R) μ) (j : Axis) :
    Integrable (column R j) μ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => Vec) j).integrable_comp hR

theorem integrable_tensorValue (h : ∀ j, Integrable (column R j) μ) :
    Integrable (tensorValue R) μ := by
  let L (j : Axis) := ContinuousLinearMap.single ℝ (fun _ : Axis => Vec) j
  have he : (fun x j => column R j x) = fun x => ∑ j, L j (column R j x) := by
    funext x i
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [L]
    · intro j _ hj
      simp [L, Pi.single_eq_of_ne hj.symm]
  have hi : Integrable (fun x j => column R j x) μ := by
    rw [he]
    exact integrable_finsetSum _ fun j _ => (L j).integrable_comp (h j)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => Vec)).symm.toContinuousLinearMap.integrable_comp hi

theorem sum_norm_column_le (R : TensorField) (x : Torus) :
    (∑ j, ‖column R j x‖) ≤ Real.sqrt 3 * ‖tensorValue R x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), PiLp.norm_sq_eq_of_L2]
  simpa [tensorValue, Axis] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Axis => (1:ℝ)) (fun j => ‖column R j x‖)

theorem sum_integral_column_le (hR : Integrable (tensorValue R) μ) :
    (∑ j, ∫ y, ‖column R j y‖ ∂μ) ≤ Real.sqrt 3 * tensorMass μ R := by
  rw [tensorMass, ← integral_const_mul, ← integral_finsetSum _ (fun j _ => (integrable_column hR j).norm)]
  exact integral_mono (integrable_finsetSum _ (fun j _ => (integrable_column hR j).norm))
    (hR.norm.const_mul _) (sum_norm_column_le R)

theorem partialSlice_sum {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ j, SmoothSlice (V j))
    (l : Axis) : partialSlice l (∑ j, V j) = ∑ j, partialSlice l (V j) := by
  ext x i
  have he (y : Torus) : (∑ j, V j) y i = ∑ j, V j y i := by
    rw [Finset.sum_apply]
    exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => V j y) _
  rw [partialSlice_apply]
  simp_rw [he, partialX_sum _ (g := fun j y => V j y i) (fun j _ => hV j i)]
  rw [Finset.sum_apply]
  exact (map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => partialSlice l (V j) x) _).symm

theorem partialsSlice_sum {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ j, SmoothSlice (V j))
    (js : List Axis) : partialsSlice js (∑ j, V j) = ∑ j, partialsSlice js (V j) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, partialSlice_sum (V := fun l => partialsSlice js (V l))
      (fun l => smooth_partialsSlice (hV l) js)]
    rfl

theorem partialsSlice_append (js ks : List Axis) (u : Slice) :
    partialsSlice (js ++ ks) u = partialsSlice js (partialsSlice ks u) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.cons_append, partialsSlice_cons, ih, partialsSlice_cons]

def physicalStressPotential (D d ν : ℝ) (μ : Measure Torus) (R : TensorField) (t : ℝ) : Slice :=
  ∑ j, D⁻¹ • partialSlice j (physicalPotential D d ν μ (column R j) t)

theorem physicalMixed_iterated (D : ℝ) (i : ℕ) (js : List Axis)
    (U : ℝ → Slice) (t : ℝ) (x : Torus) :
    physicalMixed D i js U t x = iteratedDeriv i (fun s => physicalMixed D 0 js U s x) t := by
  simp only [physicalMixed, iteratedDeriv_zero, iteratedDeriv_fun_const_smul_field]

theorem hasDerivAt_physicalMixed_potential (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hu : Integrable u μ) (i : ℕ) (js : List Axis) (x : Torus) :
    HasDerivAt (fun s => physicalMixed D i js (physicalPotential D d ν μ u) s x)
      (physicalMixed D (i+1) js (physicalPotential D d ν μ u) t x) t := by
  simp_rw [physicalMixed_potential hd hD _ _ hu, Pi.smul_apply, mixedBandSymbol, mixedHeatSymbol,
    ← heatSymbol_derivs, ← timeSymbol_derivs]
  exact (((finite_bandSymbol (div_pos hd hD)).derivs js).hasDerivAt_heat_potential hu
    (d/D) (ν/d^2) t i x).const_smul ((D^js.length)⁻¹ * (D/D^3))

theorem physicalStress_spatial (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hR : Integrable (tensorValue R) μ) (js : List Axis) :
    physicalMixed D 0 js (physicalStressPotential D d ν μ R) t =
      ∑ j, physicalMixed D 0 (js ++ [j]) (physicalPotential D d ν μ (column R j)) t := by
  have hs (j : Axis) := smooth_physicalPotential hd hD ν t (integrable_column hR j)
  funext x
  simp only [physicalMixed, iteratedDeriv_zero, physicalStressPotential,
    partialsSlice_sum (V := fun j => D⁻¹ • partialSlice j (physicalPotential D d ν μ (column R j) t))
      (fun j => (smooth_partialSlice (hs j) j).smul _), Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialsSlice_smul (smooth_partialSlice (hs j) j), Pi.smul_apply, smul_smul,
    List.length_append, List.length_singleton, pow_succ, mul_inv, partialsSlice_append]
  rfl

theorem physicalMixed_stress (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hR : Integrable (tensorValue R) μ) (i : ℕ) (js : List Axis) :
    physicalMixed D i js (physicalStressPotential D d ν μ R) t =
      ∑ j, physicalMixed D i (js ++ [j]) (physicalPotential D d ν μ (column R j)) t := by
  funext x
  let F (n : ℕ) (s : ℝ) := ∑ j,
    physicalMixed D n (js ++ [j]) (physicalPotential D d ν μ (column R j)) s x
  have hF (n : ℕ) (s : ℝ) : HasDerivAt (F n) (F (n+1) s) s :=
    HasDerivAt.fun_sum fun j _ => hasDerivAt_physicalMixed_potential hd hD ν s
      (integrable_column hR j) n (js ++ [j]) x
  rw [physicalMixed_iterated]
  simp_rw [physicalStress_spatial hd hD ν _ hR, Finset.sum_apply]
  simpa only [one_smul] using congrFun (iteratedDeriv_smul_family F hF 1 i) t

theorem vectorDensity_smul (m : (Axis → ℤ) → ℂ) (μ : Measure Torus) (u : Slice) (a : ℝ) :
    vectorDensity m μ (a • u) = a • vectorDensity m μ u := by
  funext x
  simp only [vectorDensity, Pi.smul_apply, smul_comm _ a, integral_smul]

theorem FiniteSymbol.vectorDensity_sum {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ j, Integrable (V j) μ) :
    vectorDensity m μ (∑ j, V j) = ∑ j, vectorDensity m μ (V j) := by
  funext x
  simp only [vectorDensity, Finset.sum_apply, Finset.smul_sum]
  exact integral_finsetSum _ fun j _ => integrable_smul_convolution hm.smooth_kernel.continuous (hV j) x

theorem physicalPotential_smul (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hu : Integrable u μ) (a : ℝ) :
    physicalPotential D d ν μ (a • u) t = a • physicalPotential D d ν μ u t := by
  rw [physicalPotential, vectorDensity_smul, vectorPotential_smul
    ((finite_heatBandSymbol hd hD ν t).smooth_vectorDensity hu), physicalPotential, smul_comm]

theorem physicalPotential_sum (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ j, Integrable (V j) μ) :
    physicalPotential D d ν μ (∑ j, V j) t = ∑ j, physicalPotential D d ν μ (V j) t := by
  have h := finite_heatBandSymbol hd hD ν t
  simp only [physicalPotential, h.vectorDensity_sum hV, vectorPotential_sum
    (V := fun j => vectorDensity (heatBandSymbol D d ν t) μ (V j))
    (fun j => h.smooth_vectorDensity (hV j)), Finset.smul_sum]

theorem physicalPotential_partialSlice_box (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hu : SmoothSlice u) (j : Axis) :
    physicalPotential D d ν (Chart.boxVolume D⁻¹) (partialSlice j u) t =
      partialSlice j (physicalPotential D d ν (Chart.boxVolume D⁻¹) u t) := by
  have h := finite_heatBandSymbol hd hD ν t
  rw [physicalPotential_boxVolume hd hD ν t (smooth_partialSlice hu j).integrable,
    physicalPotential_boxVolume hd hD ν t hu.integrable, h.vector_partialSlice hu,
    vectorPotential_partialSlice (h.smooth_vector u),
    partialSlice_smul (smooth_vectorPotential (h.smooth_vector u))]

theorem smooth_integrable_finite {μ : Measure Torus} [IsFiniteMeasure μ] (hu : SmoothSlice u) :
    Integrable u μ := hu.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem physicalStressPotential_box (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hR : SmoothTensor R) :
    physicalStressPotential D d ν (Chart.boxVolume D⁻¹) R t =
      physicalPotential D d ν (Chart.boxVolume D⁻¹) (D⁻¹ • tensorDiv R) t := by
  rw [physicalPotential_smul hd hD ν t (smooth_integrable_finite hR.div), tensorDiv,
    physicalPotential_sum hd hD ν t (V := fun j => partialSlice j (column R j))
      (fun j => smooth_integrable_finite (smooth_partialSlice (hR.column j) j)),
    Finset.smul_sum, physicalStressPotential]
  exact Finset.sum_congr rfl fun j _ => by
    rw [physicalPotential_partialSlice_box hd hD ν t (hR.column j)]


theorem physicalL1_sum_le (hD : 0 < D) {ι : Type*} [Fintype ι] {V : ι → Slice}
    (hV : ∀ j, Integrable (V j) dx) :
    physicalL1 D (∑ j, V j) ≤ ∑ j, physicalL1 D (V j) := by
  simp only [physicalL1, Finset.sum_apply]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ => (hV j).norm)]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => (hV j).norm)) ?_) (by positivity)
  exact ae_of_all _ fun _ => norm_sum_le _ _

theorem physicalStress_LInf (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hR : Integrable (tensorValue R) μ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalStressPotential D d ν μ R) t x‖ ≤
      3 * (3/π)^3 * 2^(js.length + 2*i) / d^3 * heatFactor d (ν/d^2) t (1/4) i js.length *
        ∑ j, ∫ y, ‖column R j y‖ ∂μ := by
  rw [physicalMixed_stress hd hD ν t hR, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (physicalPotential_LInf hd hD ht (integrable_column hR j) i (js ++ [j]) x).trans_eq ?_)
  rw [List.length_append, List.length_singleton, heatFactor_succ,
    show js.length + 1 + 2*i - 1 + (1 - (js.length + 1 + 2*i)) = js.length + 2*i by omega]
  field_simp

theorem physicalStress_estimates_columns {c : ℝ} (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {R : TensorField}, Integrable (tensorValue R) μ →
        physicalL1 D (physicalMixed D i js (physicalStressPotential D d ν μ R) t) ≤
          C * heatFactor d (ν/d^2) t c i j * (∑ l, ∫ y, ‖column R l y‖ ∂μ) ∧
        ∀ x, ‖physicalMixed D i js (physicalStressPotential D d ν μ R) t x‖ ≤
          C / d^3 * heatFactor d (ν/d^2) t c i j * ∑ l, ∫ y, ‖column R l y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := physicalPotential_estimates hc n (j+1)
  refine ⟨C, hC, ?_⟩
  intro i hi js hj D d ν t hd hD ht μ _ R hR
  have h (l : Axis) := hb i hi (js ++ [l]) (by simp [hj]) hd hD ht (integrable_column hR l)
  have hs (l : Axis) :=
    (smooth_physicalMixed_potential hd hD ν t (integrable_column hR l) i (js ++ [l])).integrable
  rw [physicalMixed_stress hd hD ν t hR]
  constructor
  · rw [Finset.mul_sum]
    refine (physicalL1_sum_le hD hs).trans (Finset.sum_le_sum fun l _ =>
      (h l).1.trans_eq ?_)
    rw [heatFactor_succ]
    field_simp
  · intro x
    rw [Finset.sum_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
      ((h l).2 x).trans_eq ?_)
    rw [heatFactor_succ]
    field_simp

/-- 对任意矩阵密度，散度恰增加 d⁻¹ 的代价。体积与时间特征尺度不变。 -/
theorem physicalStress_estimates {c : ℝ} (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {R : TensorField}, Integrable (tensorValue R) μ →
        physicalL1 D (physicalMixed D i js (physicalStressPotential D d ν μ R) t) ≤
          C * heatFactor d (ν/d^2) t c i j * tensorMass μ R ∧
        ∀ x, ‖physicalMixed D i js (physicalStressPotential D d ν μ R) t x‖ ≤
          C / d^3 * heatFactor d (ν/d^2) t c i j * tensorMass μ R := by
  obtain ⟨C, hC, hb⟩ := physicalStress_estimates_columns hc n j
  refine ⟨C * Real.sqrt 3, by positivity, ?_⟩
  intro i hi js hj D d ν t hd hD ht μ _ R hR
  obtain ⟨h₁, hmax⟩ := hb i hi js hj hd hD ht hR
  have hf := heatFactor_nonneg hd.le (ν/d^2) t c i j
  constructor
  · exact h₁.trans ((mul_le_mul_of_nonneg_left (sum_integral_column_le hR)
      (mul_nonneg hC.le hf)).trans_eq (by ring))
  · intro x
    exact (hmax x).trans ((mul_le_mul_of_nonneg_left (sum_integral_column_le hR)
      (mul_nonneg (div_nonneg hC.le (by positivity)) hf)).trans_eq (by ring))

end CriticalNS.Fourier
