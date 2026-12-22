module

public import CriticalNS.Transport.PeriodConvolution
public import CriticalNS.Transport.HillSmooth
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 缩放、平滑与周期化。在任意可积输入上保留卷积的精确导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open ContinuousLinearMap Hill
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec → F} {a : ℝ} {K : Kernel}

def kernelAt (a : ℝ) (K : Kernel) (y : Vec) : ℝ :=
  (a^3)⁻¹ * scaled a (K.normed volume) y

theorem kernelAt_smooth (a : ℝ) (K : Kernel) : ContDiff ℝ ∞ (kernelAt a K) :=
  contDiff_const.mul ((K.contDiff_normed (n := ⊤)).comp (contDiff_id.const_smul a⁻¹))

theorem kernelAt_compact (ha : 0 < a) (K : Kernel) : HasCompactSupport (kernelAt a K) :=
  ((K.hasCompactSupport_normed (μ := volume)).comp_homeomorph
    (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))).comp_left
      (g := fun x : ℝ => (a^3)⁻¹*x) (mul_zero _)

theorem kernelAt_zero (ha : 0 < a) (K : Kernel) (y : Vec) (hy : a*K.rOut ≤ ‖y‖) :
    kernelAt a K y = 0 := by
  suffices scaled a (K.normed volume) y = 0 by rw [kernelAt, this, mul_zero]
  by_contra h
  change a⁻¹ • y ∈ Function.support (K.normed volume) at h
  rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_lt_iff₀ ha] at h
  exact h.not_ge hy

theorem scaled_average (ha : 0 < a) (K : Kernel) (f : Vec → F) :
    scaled a (average K f) = kernelAt a K ⋆[lsmul ℝ ℝ, volume] (scaled a f) := by
  funext x
  let G (z : Vec) := K.normed volume z • f (a⁻¹ • x - z)
  have h := integral_scaled ha G
  change (∫ z, G z) = ∫ y, kernelAt a K y • scaled a f (x-y)
  calc
    _ = (a^3)⁻¹ • ∫ y, scaled a G y := by rw [h, inv_smul_smul₀ (by positivity)]
    _ = _ := by
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [scaled, G, kernelAt, smul_sub, smul_smul]

theorem scaled_deriv (hf : Differentiable ℝ f) (a : ℝ) (x h : Vec) :
    fderiv ℝ (scaled a f) x h = a⁻¹ • fderiv ℝ f (a⁻¹ • x) h := by
  have he := (hf (a⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul a⁻¹)
  change fderiv ℝ (f ∘ (fun y : Vec => a⁻¹ • y)) x h = _
  rw [he.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]

variable [CompleteSpace F]

theorem smooth_period_average (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f) :
    ContDiff ℝ ∞ (periodSum (scaled a (average K f))) := by
  rw [scaled_average ha]
  exact smooth_period_convolution (hf.comp_smul (inv_ne_zero ha.ne')) (kernelAt_smooth a K)
    (kernelAt_compact ha K) (fun y hy => kernelAt_zero ha K y (hK.le.trans hy))

theorem summable_period_average (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f)
    (x : Vec) :
    Summable (fun k : Index => scaled a (average K f) (x + lattice k)) := by
  rw [scaled_average ha]
  exact summable_period_convolution (hf.comp_smul (inv_ne_zero ha.ne'))
    (kernelAt_smooth a K).continuous (kernelAt_compact ha K)
    (fun y hy => kernelAt_zero ha K y (hK.le.trans hy)) x

theorem period_average_deriv (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f) (x h : Vec) :
    fderiv ℝ (periodSum (scaled a (average K f))) x h =
      periodSum (fun y => fderiv ℝ (scaled a (average K f)) y h) x := by
  rw [scaled_average ha]
  exact period_convolution_deriv (hf.comp_smul (inv_ne_zero ha.ne'))
    ((kernelAt_smooth a K).of_le (by simp)) (kernelAt_compact ha K) hK (kernelAt_zero ha K) x h

theorem summable_period_average_deriv (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f)
    (x h : Vec) :
    Summable (fun k : Index => fderiv ℝ (scaled a (average K f)) (x + lattice k) h) := by
  rw [scaled_average ha]
  exact summable_period_convolution_deriv (hf.comp_smul (inv_ne_zero ha.ne'))
    ((kernelAt_smooth a K).of_le (by simp)) (kernelAt_compact ha K) hK (kernelAt_zero ha K) x h

omit [CompleteSpace F] in
theorem contDiff_of_lift {f : Torus → F} {g : Vec → F}
    (h : ∀ x, f (wrap x) = g x) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => f (project y)) := by
  have he : (fun y => f (project y)) = g ∘ WithLp.toLp 2 := funext fun y => h _
  rw [he]
  exact hg.comp PiLp.contDiff_toLp

theorem wrap_axis (t : ℝ) (j : Axis) : wrap (t • axis j) = project (Pi.single j t) := by
  unfold wrap
  congr 1
  ext i
  change (t • axis j) i = _
  by_cases h : i = j
  · subst i; simp
  · simp [h, Ne.symm h]

theorem partialX_lift {g : Torus → ℝ} {v : Vec → ℝ} (h : ∀ x, g (wrap x) = v x)
    (hv : Differentiable ℝ v) (x : Vec) (j : Axis) :
    partialX j g (wrap x) = fderiv ℝ v x (axis j) := by
  unfold partialX
  have he : (fun t : ℝ => g (wrap x + project (Pi.single j t))) =
      (v ∘ fun t : ℝ => x + t • axis j) := by
    funext t
    rw [← wrap_axis, ← wrap_add, h]
    rfl
  rw [he]
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add x)
  have he' := ((hv _).hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  simpa only [zero_smul, add_zero, one_smul] using! he'

def averaged (a : ℝ) (K : Kernel) (f : Vec → F) : Torus → F :=
  period (scaled a (average K f))

omit [CompleteSpace F] in
theorem averaged_wrap (a : ℝ) (K : Kernel) (f : Vec → F) (x : Vec) :
    averaged a K f (wrap x) = periodSum (scaled a (average K f)) x := period_wrap _ _

theorem smooth_averaged (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f) :
    ContDiff ℝ ∞ (fun y => averaged a K f (project y)) :=
  contDiff_of_lift (averaged_wrap a K f) (smooth_period_average ha hK hf)

theorem partialX_averaged {f : Vec → ℝ} (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f)
    (x : Vec) (j : Axis) :
    partialX j (averaged a K f) (wrap x) =
      ∑' k : Index, fderiv ℝ (scaled a (average K f)) (x + lattice k) (axis j) := by
  rw [partialX_lift (averaged_wrap a K f) ((smooth_period_average ha hK hf).differentiable (by simp))]
  exact period_average_deriv ha hK hf x (axis j)

theorem integral_averaged (ha : 0 < a) (K : Kernel) (hf : Integrable f) :
    (∫ x, averaged a K f x ∂dx) = a^3 • (∫ x, f x) := by
  rw [averaged, integral_period_scaled ha (average_isIntegrable K hf), integral_average K hf]

theorem averaged_sub {g : Vec → F} (ha : 0 < a) (hK : a*K.rOut < 1/2)
    (hf : Integrable f) (hg : Integrable g) :
    averaged a K (fun y => f y - g y) = averaged a K f - averaged a K g := by
  have he (x : Vec) : average K (fun y => f y - g y) x = average K f x - average K g x := by
    rw [Hill.average_eq, Hill.average_eq, Hill.average_eq, ← integral_sub
      (average_integrable K hf.locallyIntegrable x) (average_integrable K hg.locallyIntegrable x)]
    exact integral_congr_ae (ae_of_all _ fun y => smul_sub _ _ _)
  funext x
  exact (tsum_congr (fun k : Index => he (a⁻¹ • (rep x + lattice k)))).trans
    ((summable_period_average ha hK hf _).tsum_sub (summable_period_average ha hK hg _))

theorem averaged_mul_const (a : ℝ) (K : Kernel) (f : Vec → ℝ) (c : ℝ) :
    averaged a K (fun y => f y * c) = fun x => averaged a K f x * c := by
  have he (x : Vec) : average K (fun y => f y * c) x = average K f x * c := by
    rw [Hill.average_eq, Hill.average_eq, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => (mul_assoc _ _ _).symm)
  funext x
  unfold averaged period periodSum scaled
  simp_rw [he, tsum_mul_right]

theorem averaged_coord {f : Vec → Vec} (ha : 0 < a) (hK : a*K.rOut < 1/2)
    (hf : Integrable f) (i : Axis) :
    (fun x => averaged a K f x i) = averaged a K (fun y => f y i) := by
  funext x
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  refine (L.map_tsum (summable_period_average ha hK hf (rep x))).trans ?_
  exact tsum_congr fun k => congrFun (average_coord K hf.locallyIntegrable i)
    (a⁻¹ • (rep x + lattice k))

theorem averaged_div {v : Axis → Vec → ℝ} (ha : 0 < a) (hK : a*K.rOut < 1/2)
    (hv : ∀ j, Integrable (v j))
    (hdiv : ∀ y, (∑ j, fderiv ℝ (average K (v j)) y (axis j)) = 0) (x : Torus) :
    (∑ j, partialX j (averaged a K (v j)) x) = 0 := by
  obtain ⟨y,rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  simp_rw [fun j => partialX_averaged ha hK (hv j) y j]
  rw [← Summable.tsum_finsetSum (fun j _ => summable_period_average_deriv ha hK (hv j) y (axis j))]
  refine (tsum_congr (g := fun _ : Index => (0 : ℝ)) (fun k => ?_)).trans tsum_zero
  simp_rw [fun j => scaled_deriv ((average_smooth K (hv j).locallyIntegrable).differentiable
    (by simp)) a (y + lattice k) (axis j), ← Finset.smul_sum, hdiv, smul_zero]


end CriticalNS.Chart
