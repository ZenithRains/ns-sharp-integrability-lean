module

public import CriticalNS.Correction.HarmonicMean
public import CriticalNS.Correction.UnitTestDual
public import CriticalNS.Transport.ScaledAverage
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! 缩放核与局部平均的环面积分表达。保留核未除以体积时的精确缩放。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → E} {K : Vec → ℝ} {t : ℝ}

def profile (K : Vec → ℝ) (t : ℝ) (x z : Torus) : ℝ :=
  period (scaled t K) (z + -x)

theorem scaled_support (ht : 0 < t) (hs : tsupport K ⊆ closedBall 0 1) :
    tsupport (scaled t K) ⊆ closedBall 0 t := by
  simpa only [mul_one] using tsupport_scaled_subset ht hs

theorem scaled_zero (ht : 0 < t) (hs : tsupport K ⊆ closedBall 0 1)
    {y : Vec} (hy : t < ‖y‖) : K (t⁻¹ • y) = 0 := by
  change scaled t K y = 0
  exact image_eq_zero_of_notMem_tsupport (fun h =>
    hy.not_ge (by simpa only [mem_closedBall,dist_zero_right] using (scaled_support ht hs h)))

theorem scaled_smooth (t : ℝ) (hK : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (scaled t K) :=
  hK.comp (contDiff_id.const_smul _)

theorem profile_eq (ht : 0 < t) (ht' : t < 1/2) (hs : tsupport K ⊆ closedBall 0 1)
    (x z : Torus) : profile K t x z = K (t⁻¹ • rep (z - x)) := by
  rw [profile,period_eq_rep ht' (scaled_support ht hs),sub_eq_add_neg]
  rfl

theorem profile_smooth (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) : SmoothScalar (profile K t x) :=
  smooth_translate (contDiff_local_period ht' (scaled_support ht hs) (scaled_smooth _ hK)) (-x)

theorem profile_partial (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) (i : Axis) :
    partialX i (profile K t x) = fun z => t⁻¹ * profile (dir (axis i) K) t x z := by
  unfold profile
  rw [partialX_translate]
  funext z
  rw [partialX_local_period ht' (scaled_support ht hs) (scaled_smooth _ hK),
    scaled_deriv (hK.differentiable (by simp)),smul_eq_mul,
    period_eq_rep ht' (scaled_support ht ((tsupport_dir _ _).trans hs))]
  rfl

theorem integral_profile_smul (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (f : Torus → E) (x : Torus) :
    (∫ z, profile K t x z • f z ∂dx) = t^3 • mean K t f x := by
  have he := integral_scaled ht (fun y : Vec => K y • f (x + wrap (t • y)))
  have hc := integral_local_rep (g := scaled t (fun y : Vec => K y • f (x + wrap (t • y))))
    ht' (by
      intro y hy
      have hm := scaled_zero ht hs hy
      simp only [scaled,hm,zero_smul])
  let _ : Measure.IsAddLeftInvariant dx := by unfold dx; infer_instance
  rw [← integral_add_left_eq_self (fun z => profile K t x z • f z) x]
  refine Eq.trans ?_ (hc.trans he)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [profile_eq ht ht' hs,add_sub_cancel_left,scaled,smul_inv_smul₀ ht.ne',wrap_rep]

theorem integral_profile_sq (ht : 0 < t) (ht' : t < 1/2)
    (hs : tsupport K ⊆ closedBall 0 1) (x : Torus) :
    (∫ z, ‖profile K t x z‖^2 ∂dx) = t^3 * ∫ y, ‖K y‖^2 := by
  have he := integral_scaled ht (fun y : Vec => ‖K y‖^2)
  have hc := integral_local_rep (g := scaled t (fun y : Vec => ‖K y‖^2)) ht' (by
    intro y hy
    have hm := scaled_zero ht hs hy
    simp [scaled,hm])
  let _ : Measure.IsAddLeftInvariant dx := by unfold dx; infer_instance
  rw [← integral_add_left_eq_self (fun z => ‖profile K t x z‖^2) x,← smul_eq_mul,← he,← hc]
  simp only [profile_eq ht ht' hs,add_sub_cancel_left,scaled]

theorem norm_integral_smul_le_sq (hg : Continuous f) {g : Torus → ℝ} (hk : Continuous g) :
    ‖∫ z, g z • f z ∂dx‖ ≤ Real.sqrt (∫ z, ‖g z‖^2 ∂dx) * Real.sqrt (∫ z, ‖f z‖^2 ∂dx) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul]
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := dx) hp
    (f := fun z => ‖g z‖) (g := fun z => ‖f z‖)
    (ae_of_all _ fun z => norm_nonneg _) (ae_of_all _ fun z => norm_nonneg _)
    (hk.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h

def profileL2 (K : Vec → ℝ) := Real.sqrt (∫ y, ‖K y‖^2)

def localScale (t : ℝ) (f : Torus → E) :=
  Real.sqrt (∫ z, ‖f z‖^2 ∂dx) / Real.sqrt (t^3)

theorem profileL2_nonneg (K : Vec → ℝ) : 0 ≤ profileL2 K := Real.sqrt_nonneg _

omit [NormedSpace ℝ E] in
theorem localScale_nonneg (t : ℝ) (f : Torus → E) : 0 ≤ localScale t f :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem norm_mean_le_sq (ht : 0 < t) (ht' : t < 1/2)
    (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) (hf : Continuous f) (x : Torus) :
    ‖mean K t f x‖ ≤ profileL2 K * localScale t f := by
  have h := norm_integral_smul_le_sq hf (profile_smooth ht ht' hK hs x).continuous
  have ht3 := pow_pos ht 3
  rw [integral_profile_smul ht ht' hs,integral_profile_sq ht ht' hs,
    norm_smul,Real.norm_of_nonneg ht3.le,Real.sqrt_mul ht3.le] at h
  refine (mul_le_mul_iff_right₀ ht3).mp (h.trans_eq ?_)
  unfold profileL2 localScale
  have hs0 := Real.sqrt_pos.mpr ht3
  field_simp
  rw [Real.sq_sqrt ht3.le]
end CriticalNS.HarmonicMean
