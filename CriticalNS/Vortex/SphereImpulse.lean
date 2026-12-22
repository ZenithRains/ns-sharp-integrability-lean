module

public import CriticalNS.Vortex.DirectionMoment
public import CriticalNS.Vortex.ImpulseBudget
public import CriticalNS.Vortex.MeanResidual
public import CriticalNS.Vortex.PulseImpulse
public import CriticalNS.Transport.TorusTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 第 5 节补偿脉冲。从球心出发，对整个时间窗的振幅导数取平均。
给定一次主选项后，振幅与行程均独立于方向。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Directions

open MeasureTheory Set Filter Metric CriticalNS.Fourier Chart Rotations
open scoped Real RealInnerProductSpace Topology ContDiff ENNReal


open Pulse CriticalNS.Scheme
variable {A : ℝ → ℝ} {a b : ℝ}

theorem continuous_distance (hA : Continuous A) (a : ℝ) :
    Continuous fun t => ∫ r in a..t, A r := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable a t)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt).continuousAt

theorem flux_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {g r : Y → ℝ} (hg : Integrable g ν) (hr : Measurable r) (φ : SpatialTest) :
    (∫ x, (∫ t, g t * ⟪x.val,φ.val (wrap (r t • x.val))⟫ ∂ν) ∂sphereLaw) = 0 := by
  let f := fun (x : UnitVector) (t : Y) => ⟪x.val,φ.val (wrap (r t • x.val))⟫
  have hφ := (test_smooth φ).continuous
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hdom : Integrable (fun p : UnitVector × Y => C * ‖g p.2‖) (sphereLaw.prod ν) :=
    (integrable_const C).mul_prod hg.norm
  have hmg : AEStronglyMeasurable (fun p : UnitVector × Y => g p.2) (sphereLaw.prod ν) := by
    simpa using ((integrable_const (1 : ℝ)).mul_prod hg).aestronglyMeasurable
  have hmf : Measurable (Function.uncurry f) := by
    have hx := (measurable_subtype_coe.comp
      (measurable_fst : Measurable (Prod.fst : UnitVector × Y → UnitVector)))
    have hy := hφ.measurable.comp (wrap_continuous.measurable.comp
      ((hr.comp measurable_snd).smul hx))
    exact (continuous_fst.inner continuous_snd : Continuous (fun p : Vec × Vec => ⟪p.1,p.2⟫)).measurable.comp
      (hx.prodMk hy)
  have hi : Integrable (Function.uncurry fun x t => g t * f x t) (sphereLaw.prod ν) := by
    refine hdom.mono' (hmg.mul hmf.aestronglyMeasurable) (ae_of_all _ ?_)
    rintro ⟨x,t⟩
    change ‖g t * f x t‖ ≤ C * ‖g t‖
    rw [norm_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm x.val _).trans ?_) (norm_nonneg _)
    rw [vector_norm,one_mul]
    exact hC _ trivial
  rw [integral_integral_swap hi]
  simp only [f, integral_const_mul, flux_zero, mul_zero,integral_zero]

def radialImpulse (hab : a ≤ b) (hA : Continuous A)
    (hac : AbsolutelyContinuousOnInterval A a b) (D R : ℝ) (x : UnitVector) : Residual :=
  windowImpulse hab (idealPath_motion hA.continuousOn 0 x.val) hac D R 0

theorem radialImpulse_zero (hab : a ≤ b) (hA : Continuous A)
    (hac : AbsolutelyContinuousOnInterval A a b) (D R : ℝ) (φ : SpatialTest) :
    (∫ x, radialImpulse hab hA hac D R x φ ∂sphereLaw) = 0 := by
  simp only [radialImpulse,windowImpulse,LinearMap.coe_mk,AddHom.coe_mk,idealPath,zero_add,
    probe,scaledWrap,smul_smul,integral_const_mul]
  rw [flux_integral (r := fun t => D⁻¹ * ∫ r in a..t, A r) hac.intervalIntegrable_deriv.1
    (measurable_const.mul (continuous_distance hA a).measurable) φ,mul_zero]


theorem radialImpulse_continuous (hab : a ≤ b) (hA : Continuous A)
    (hac : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    (D R : ℝ) (φ : SpatialTest) :
    Continuous fun x => radialImpulse hab hA hac D R x φ := by
  simp only [radialImpulse, windowImpulse_stress hab _ hac ha hb,← integral_Icc_eq_integral_Ioc]
  apply continuous_const.mul
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  have hx : Continuous (fun p : UnitVector × ℝ => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : UnitVector × ℝ => (0:Torus) +
      scaledWrap D⁻¹ (idealPath a 0 p.1.val A p.2)) :=
    (continuous_const (y := (0:Torus))).add (wrap_continuous.comp ((continuous_const (y := D⁻¹)).smul
      ((continuous_const (y := (0:Vec))).add (((continuous_distance hA a).comp continuous_snd).smul hx))))
  refine ((hA.comp continuous_snd).pow 2).mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  exact (((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp hx).mul
    ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous.comp hx)).mul
      ((stressEntry_smooth D φ i j).continuous.comp hy)


end CriticalNS.Directions
