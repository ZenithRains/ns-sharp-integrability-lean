module

public import CriticalNS.Transport.Hill
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 平滑估计只用核的局部性质。构造时显式选同一个径向函数的各级伸缩。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Function Metric

structure Kernel where
  rOut : ℝ
  rOut_pos : 0 < rOut
  raw : Vec → ℝ
  smooth : ContDiff ℝ ∞ raw
  nonneg : ∀ x, 0 ≤ raw x
  support_eq : support raw = ball 0 rOut

def ofBump (B : ContDiffBump (0 : Vec)) : Kernel where
  rOut := B.rOut
  rOut_pos := B.rOut_pos
  raw := B
  smooth := B.contDiff
  nonneg := fun _ => B.nonneg
  support_eq := B.support_eq

namespace Kernel

variable (K : Kernel) {μ : Measure Vec}

def normed (μ : Measure Vec) (x : Vec) := K.raw x / (∫ y, K.raw y ∂μ)

theorem nonneg_normed (x : Vec) : 0 ≤ K.normed μ x :=
  div_nonneg (K.nonneg x) (integral_nonneg K.nonneg)

theorem contDiff_normed {n : ℕ∞} : ContDiff ℝ n (K.normed μ) :=
  (K.smooth.of_le (by simp)).div_const _

theorem continuous_normed : Continuous (K.normed μ) :=
  K.smooth.continuous.div_const _

theorem compact : HasCompactSupport K.raw := by
  rw [HasCompactSupport, tsupport, K.support_eq, closure_ball _ K.rOut_pos.ne']
  exact isCompact_closedBall _ _

theorem hasCompactSupport_normed : HasCompactSupport (K.normed μ) :=
  K.compact.comp_left (g := fun t => t / (∫ y, K.raw y ∂μ)) (zero_div _)

variable [IsLocallyFiniteMeasure μ]

theorem integrable : Integrable K.raw μ :=
  K.smooth.continuous.integrable_of_hasCompactSupport K.compact

theorem integrable_normed : Integrable (K.normed μ) μ :=
  K.integrable.div_const _

variable [μ.IsOpenPosMeasure]

theorem integral_pos : 0 < ∫ x, K.raw x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg K.nonneg K.integrable, K.support_eq]
  exact measure_ball_pos μ 0 K.rOut_pos

theorem integral_normed : (∫ x, K.normed μ x ∂μ) = 1 := by
  rw [show K.normed μ = fun x => K.raw x / ∫ y, K.raw y ∂μ by rfl,
    integral_div, div_self (K.integral_pos (μ := μ)).ne']

theorem support_normed_eq : support (K.normed μ) = ball 0 K.rOut := by
  ext x
  rw [← K.support_eq, mem_support, mem_support]
  exact ⟨fun h => (div_ne_zero_iff.mp h).1,
    fun h => div_ne_zero h (K.integral_pos (μ := μ)).ne'⟩

end Kernel

theorem ofBump_normed (B : ContDiffBump (0 : Vec)) (μ : Measure Vec) :
    (ofBump B).normed μ = B.normed μ := rfl

def radialShape (x : Vec) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace Vec).toFun 2 ((2 : ℝ) • x)

theorem smooth_radialShape : ContDiff ℝ ∞ radialShape := by
  have h := (ContDiffBumpBase.ofInnerProductSpace Vec).smooth
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hg : ContDiff ℝ ∞ (fun z : Vec => ((2:ℝ), (2:ℝ) • z)) :=
    contDiff_const.prodMk (contDiff_id.const_smul _)
  exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show ((2:ℝ), (2:ℝ) • x) ∈ Ioi 1 ×ˢ (univ : Set Vec) from
      ⟨by norm_num, mem_univ _⟩))).comp (f := fun z : Vec => ((2:ℝ), (2:ℝ) • z)) x hg.contDiffAt

theorem radialShape_support : support radialShape = ball 0 1 := by
  ext x
  change (2:ℝ) • x ∈ support ((ContDiffBumpBase.ofInnerProductSpace Vec).toFun 2) ↔ _
  rw [(ContDiffBumpBase.ofInnerProductSpace Vec).support 2 (by norm_num),
    mem_ball_zero_iff, mem_ball_zero_iff, norm_smul]
  norm_num

def bump {ε : ℝ} (hε : 0 < ε) : Kernel where
  rOut := ε
  rOut_pos := hε
  raw x := radialShape (ε⁻¹ • x)
  smooth := smooth_radialShape.comp (contDiff_id.const_smul ε⁻¹)
  nonneg x := ((ContDiffBumpBase.ofInnerProductSpace Vec).mem_Icc 2 _).1
  support_eq := by
    ext x
    change ε⁻¹ • x ∈ support radialShape ↔ _
    rw [radialShape_support, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hε).le, inv_mul_lt_iff₀ hε, mul_one]

theorem bump_normed_isometry {ε : ℝ} (hε : 0 < ε) (g : Vec ≃ₗᵢ[ℝ] Vec) (x : Vec) :
    (bump hε).normed volume (g x) = (bump hε).normed volume x := by
  unfold Kernel.normed
  congr 1
  change radialShape (ε⁻¹ • g x) = radialShape (ε⁻¹ • x)
  simp [radialShape, ContDiffBumpBase.ofInnerProductSpace, norm_smul]

theorem integral_bump_raw {ε : ℝ} (hε : 0 < ε) :
    (∫ x, (bump hε).raw x) = ε^3 * ∫ x, radialShape x := by
  simpa [Vec, Axis, bump, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg volume radialShape hε.le

def unitKernel := bump (ε := 1) zero_lt_one

theorem normed_dilation {ε : ℝ} (hε : 0 < ε) (x : Vec) :
    (bump hε).normed volume x = (ε^3)⁻¹ * unitKernel.normed volume (ε⁻¹ • x) := by
  rw [Kernel.normed, unitKernel, Kernel.normed, integral_bump_raw, integral_bump_raw]
  simp only [bump, one_pow, one_mul, inv_one, one_smul, div_eq_mul_inv, mul_inv]
  ring

theorem bump_deriv_dilation {ε : ℝ} (hε : 0 < ε) (x h : Vec) :
    fderiv ℝ ((bump hε).normed volume) x h =
      (ε^4)⁻¹ * fderiv ℝ (unitKernel.normed volume) (ε⁻¹ • x) h := by
  have hf : ContDiff ℝ 1 (unitKernel.normed volume) := unitKernel.contDiff_normed (n := 1)
  have hd := ((hf.differentiable one_ne_zero (ε⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ε⁻¹)).const_smul (ε^3)⁻¹
  rw [show (bump hε).normed volume = (ε^3)⁻¹ • (unitKernel.normed volume ∘
    (fun z : Vec => ε⁻¹ • z)) from funext (normed_dilation hε)]
  rw [hd.fderiv, smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  simp only [smul_eq_mul, ← inv_pow]
  ring


end CriticalNS.Hill
