module

public import Hexagon.MeasureRepresentation

/-! 测度族的弱可测性。先由 Fourier 测试得到任意连续测试的可测性，此步仅用各时刻分别有界。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology

open UnitAddTorus

variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace T]

def realMode (v : H) : C(Torus, ℂ) →L[ℝ] C(Torus, H) :=
  ContinuousLinearMap.compLeftContinuous ℝ Torus (Complex.reCLM.smulRight v)

def imagMode (v : H) : C(Torus, ℂ) →L[ℝ] C(Torus, H) :=
  ContinuousLinearMap.compLeftContinuous ℝ Torus (Complex.imCLM.smulRight v)

theorem realMode_mul (v : H) (z : ℂ) (p : C(Torus, ℂ)) :
    realMode v (z • p) = z.re • realMode v p - z.im • imagMode v p := by
  ext x
  change (z * p x).re • v = z.re • ((p x).re • v) - z.im • ((p x).im • v)
  rw [Complex.mul_re, sub_smul, smul_smul, smul_smul]

variable {L : T → C(Torus, H) →L[ℝ] ℝ}

theorem measurable_realMode (v : H) (h : ∀ k : Axis → ℤ,
    (Measurable fun t => L t (realMode v (mFourier k))) ∧
    (Measurable fun t => L t (imagMode v (mFourier k)))) (p : C(Torus, ℂ)) :
    Measurable fun t => L t (realMode v p) := by
  let S : Submodule ℂ C(Torus, ℂ) := Submodule.span ℂ (range (mFourier (d := Axis)))
  have hm : ∀ q ∈ S, ∀ z : ℂ, Measurable fun t => L t (realMode v (z • q)) := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      intro z
      simp only [realMode_mul, map_sub, map_smul, smul_eq_mul]
      exact (measurable_const.mul (h k).1).sub (measurable_const.mul (h k).2)
    | zero => simp
    | add f g _ _ hf hg =>
      intro z
      have he : z • (f+g) = z • f + z • g := by
        ext x
        exact mul_add z (f x) (g x)
      simp only [he, map_add]
      exact (hf z).add (hg z)
    | smul c f _ hf =>
      intro z
      simp only [← mul_smul]
      exact hf (z*c)
  have hp : p ∈ closure (S : Set C(Torus, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]
    change p ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨q, hq, hl⟩ := mem_closure_iff_seq_limit.mp hp
  refine measurable_of_tendsto_metrizable (f := fun i t => L t (realMode v (q i))) ?_ ?_
  · intro i
    simpa only [one_smul] using hm (q i) (hq i) 1
  · exact tendsto_pi_nhds.mpr fun t =>
      (((L t).continuous.comp (realMode v).continuous).tendsto p).comp hl

theorem measurable_of_mFourier [FiniteDimensional ℝ H]
    (h : ∀ (v : H) (k : Axis → ℤ),
      (Measurable fun t => L t (realMode v (mFourier k))) ∧
      (Measurable fun t => L t (imagMode v (mFourier k))))
    (f : C(Torus, H)) : Measurable fun t => L t f := by
  let b := Module.finBasis ℝ H
  let p (i : Fin (Module.finrank ℝ H)) : C(Torus, ℂ) :=
    ⟨fun x => (b.coord i (f x) : ℂ),
      Complex.continuous_ofReal.comp ((b.coord i).continuous_of_finiteDimensional.comp f.continuous)⟩
  have he : f = ∑ i, realMode (b i) (p i) := by
    ext x
    rw [ContinuousMap.sum_apply]
    exact (b.sum_repr (f x)).symm
  rw [he]
  simp only [map_sum]
  exact Finset.measurable_sum _ fun i _ => measurable_realMode (b i) (h (b i)) (p i)

section Functional

variable (σ : VectorMeasure Torus H) [IsFiniteMeasure σ.variation]

theorem norm_vectorPairing_le (v : C(Torus, H)) :
    ‖vectorPairing σ v‖ ≤ σ.variation.real univ * ‖v‖ := by
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (B := innerSL ℝ)
    (ae_of_all σ.variation v.norm_coe_le_norm)).trans ?_
  rw [mul_comm (σ.variation.real univ)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ) (norm_nonneg v)).trans_eq (mul_one _))
    measureReal_nonneg

def vectorFunctional : C(Torus, H) →L[ℝ] ℝ := by
  let L : C(Torus, H) →ₗ[ℝ] ℝ :=
    { toFun := fun f => vectorPairing σ f
      map_add' := fun f g => VectorMeasure.integral_add (μ := σ) (B := innerSL ℝ)
        (f := f) (g := g)
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => VectorMeasure.integral_smul f σ (innerSL ℝ) c }
  exact L.mkContinuous _ (norm_vectorPairing_le σ)

theorem vectorFunctional_apply (f : C(Torus,H)) :
    vectorFunctional σ f = vectorPairing σ f := rfl

theorem norm_vectorFunctional :
    ‖vectorFunctional σ‖ ≤ σ.variation.real univ :=
  (vectorFunctional σ).opNorm_le_bound measureReal_nonneg (norm_vectorPairing_le σ)

end Functional

/-- 在时间上对原测度的连续测试配对积分，可用任意可积的质量上界。 -/
theorem exists_integral_measure [CompleteSpace H] {μ : Measure T} {M : T → ℝ}
    (hm : ∀ f, Measurable fun t => L t f) (hM : Integrable M μ)
    (hb : ∀ᵐ t ∂μ, ‖L t‖ ≤ M t) :
    ∃ σ : VectorMeasure Torus H, IsFiniteMeasure σ.variation ∧
      σ.variation.real univ ≤ ∫ t, M t ∂μ ∧
      ∀ f : C(Torus, H), vectorPairing σ f = ∫ t, L t f ∂μ := by
  have hpos : 0 ≤ ∫ t, M t ∂μ :=
    integral_nonneg_of_ae (hb.mono fun t ht => (norm_nonneg (L t)).trans ht)
  have hbound (f : C(Torus,H)) : ∀ᵐ t ∂μ, ‖L t f‖ ≤ M t * ‖f‖ := by
    filter_upwards [hb] with t ht
    exact ((L t).le_opNorm f).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hi (f : C(Torus,H)) : Integrable (fun t => L t f) μ :=
    (hM.mul_const ‖f‖).mono' (hm f).aestronglyMeasurable (hbound f)
  let A : C(Torus,H) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t, L t f ∂μ
      map_add' := fun f g => by simp only [map_add, integral_add (hi f) (hi g)]
      map_smul' := fun c f => by simp only [map_smul, integral_smul, RingHom.id_apply] }
  have hA : ∀ f, ‖A f‖ ≤ (∫ t, M t ∂μ) * ‖f‖ := fun f =>
    (norm_integral_le_of_norm_le (hM.mul_const _) (hbound f)).trans_eq (integral_mul_const _ _)
  obtain ⟨ρ, hρ, he, u, hu, hp, hrep⟩ := exists_polar_density (A.mkContinuous _ hA)
  have hv := variation_polar hu hp
  refine ⟨ρ.withDensityᵥ u, by rw [hv]; exact hρ, ?_, fun f => ?_⟩
  · rw [hv, he]
    exact A.mkContinuous_norm_le hpos hA
  · rw [vectorPairing_polar hu hp
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact hrep f

variable [FiniteDimensional ℝ H] {σ : T → VectorMeasure Torus H}
  [∀ t, IsFiniteMeasure (σ t).variation]

/-- 任一 Fourier 系数在每个向量方向的实部与虚部均可测。 -/
def MeasurableModes (σ : T → VectorMeasure Torus H) : Prop :=
  ∀ (v : H) (k : Axis → ℤ),
    (Measurable fun t => vectorPairing (σ t) (realMode v (mFourier k))) ∧
    (Measurable fun t => vectorPairing (σ t) (imagMode v (mFourier k)))

theorem MeasurableModes.pair (hm : MeasurableModes σ) (f : C(Torus, H)) :
    Measurable fun t => vectorPairing (σ t) f :=
  measurable_of_mFourier (L := fun t => vectorFunctional (σ t)) hm f

theorem MeasurableModes.integral {μ : Measure T} {M : T → ℝ} (hm : MeasurableModes σ)
    (hM : Integrable M μ) (hb : ∀ᵐ t ∂μ, (σ t).variation.real univ ≤ M t) :
    ∃ ρ : VectorMeasure Torus H, IsFiniteMeasure ρ.variation ∧
      ρ.variation.real univ ≤ ∫ t, M t ∂μ ∧
      ∀ f : C(Torus, H), vectorPairing ρ f = ∫ t, vectorPairing (σ t) f ∂μ := by
  let : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  exact exists_integral_measure (L := fun t => vectorFunctional (σ t)) hm.pair hM
    (hb.mono fun t ht => (norm_vectorFunctional (σ t)).trans ht)

theorem MeasurableModes.setIntegral {μ : Measure T} {S : Set T} {B : ℝ}
    (hm : MeasurableModes σ) (hS : μ S ≠ ∞)
    (hb : ∀ᵐ t ∂μ.restrict S, (σ t).variation.real univ ≤ B) :
    ∃ ρ : VectorMeasure Torus H, IsFiniteMeasure ρ.variation ∧
      ρ.variation.real univ ≤ μ.real S * B ∧
      ∀ f : C(Torus, H), vectorPairing ρ f = ∫ t in S, vectorPairing (σ t) f ∂μ := by
  simpa only [setIntegral_const, smul_eq_mul] using
    hm.integral (M := fun _ => B) (integrableOn_const hS) hb

end Hexagon.Fourier
