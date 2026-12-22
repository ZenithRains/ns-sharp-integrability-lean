module
public import CriticalNS.Foundation.FiniteMultiplier
public import CriticalNS.Foundation.Chart
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.Ring

/-!
第 2.2 节的周期化转移。以 Fourier 系数在连续测试函数上的唯一性取代
逐点求和，只要求欧氏核可积。权函数随推前映射拉回，估计常数为一。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations Chart Set
open scoped Real FourierTransform RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : α → ℂ}
  {p : α → Torus} {m : (Axis → ℤ) → ℂ}

theorem integrable_test_push (hK : Integrable K μ) (hp : Measurable p) (f : C(Torus, ℂ)) :
    Integrable (fun x => K x * f (p x)) μ :=
  hK.mul_bdd (f.continuous.measurable.comp hp).aestronglyMeasurable
    (ae_of_all _ fun x => f.norm_coe_le_norm (p x))

def testPush (hK : Integrable K μ) (hp : Measurable p) : C(Torus, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, K x * f (p x) ∂μ
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_test_push hK hp f) (integrable_test_push hK hp g)
      map_smul' := by
        intro c f
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_left_comm (K _) c, integral_const_mul] }
    (∫ x, ‖K x‖ ∂μ) fun f => by
      change ‖∫ x, K x * f (p x) ∂μ‖ ≤ _
      rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (integrable_test_push hK hp f).norm (hK.norm.mul_const _) ?_)
      intro x
      change ‖K x * f (p x)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

theorem FiniteSymbol.integral_test_eq (hm : FiniteSymbol m) (hK : Integrable K μ)
    (hp : Measurable p)
    (hs : ∀ k, (∫ y, K y * mFourier (-k) (p y) ∂μ) = m k) (f : C(Torus, ℂ)) :
    (∫ x, (kernel m x : ℂ) * f x ∂dx) = ∫ y, K y * f (p y) ∂μ := by
  have hi := Complex.ofRealCLM.integrable_comp ((hm.smooth_kernel.memLp 1).integrable le_rfl)
  have he : testPush hi (measurable_id (α := Torus)) = testPush hK hp := by
    refine ContinuousLinearMap.ext_on (s := Set.range (mFourier (d := Axis))) ?_ ?_
    · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
        span_mFourier_closure_eq_top]
      rfl
    · rintro _ ⟨k, rfl⟩
      change (∫ x, (kernel m x : ℂ) * mFourier k x ∂dx) = ∫ y, K y * mFourier k (p y) ∂μ
      simpa only [mFourierCoeff_eq_integral_dx, neg_neg] using
        (hm.coeff_kernel (-k)).trans (hs (-k)).symm
  exact DFunLike.congr_fun he f

theorem FiniteSymbol.integral_test_le (hm : FiniteSymbol m) (hK : Integrable K μ)
    (hp : Measurable p)
    (hs : ∀ k, (∫ y, K y * mFourier (-k) (p y) ∂μ) = m k)
    {f : Torus → ℝ} (hf : Continuous f) {g : α → ℝ} (hg : Integrable g μ)
    (hle : ∀ y, ‖K y‖ * |f (p y)| ≤ g y) :
    (∫ x, kernel m x * f x ∂dx) ≤ ∫ y, g y ∂μ := by
  let F : C(Torus, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul]
  change ‖∫ x, (kernel m x : ℂ) * F x ∂dx‖ ≤ _
  rw [hm.integral_test_eq hK hp hs F]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_test_push hK hp F).norm hg ?_)
  intro y
  change ‖K y * (f (p y) : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hle y

/-- 正则化符号函数，分母的 ε 直接给出逐点误差。 -/
theorem integral_weighted_of_tests {u w : Torus → ℝ} {B : ℝ}
    (hu : Continuous u) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (ht : ∀ f : Torus → ℝ, Continuous f → (∀ x, |f x| ≤ w x) →
      (∫ x, u x * f x ∂dx) ≤ B) :
    (∫ x, |u x| * w x ∂dx) ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let f := fun x => w x * (u x * w x) / (|u x| * w x + ε)
  have hp (x) : 0 < |u x| * w x + ε := add_pos_of_nonneg_of_pos
    (mul_nonneg (abs_nonneg _) (hw0 _)) hε
  have hf : Continuous f :=
    (hw.mul (hu.mul hw)).div ((hu.abs.mul hw).add continuous_const) (fun x => (hp x).ne')
  have hb (x) : |f x| ≤ w x := by
    unfold f
    rw [abs_div, abs_of_pos (hp x), abs_mul, abs_mul,
      abs_of_nonneg (hw0 x), div_le_iff₀ (hp x)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (hw0 x)
  have hi : Integrable (fun x => u x * f x) dx :=
    (hu.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Integrable (fun _ : Torus => ε) dx := integrable_const _
  calc
    (∫ x, |u x| * w x ∂dx) ≤ ∫ x, u x * f x + ε ∂dx := by
      refine integral_mono ((hu.abs.mul hw).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (hi.add hc) fun x => ?_
      change |u x| * w x ≤ u x * (w x * (u x * w x) / (|u x| * w x + ε)) + ε
      rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ (hp x),
        mul_comm (_ - ε), ← sq_sub_sq, mul_pow, sq_abs]
      exact (sub_le_self _ (sq_nonneg ε)).trans_eq (by ring)
    _ ≤ B + ε := by
      rw [integral_add hi hc, integral_const, probReal_univ, one_smul]
      exact add_le_add_left (ht f hf hb) _

theorem FiniteSymbol.integral_weighted_le (hm : FiniteSymbol m) (hK : Integrable K μ)
    (hp : Measurable p)
    (hs : ∀ k, (∫ y, K y * mFourier (-k) (p y) ∂μ) = m k)
    {w : Torus → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    {g : α → ℝ} (hg : Integrable g μ) (hle : ∀ y, ‖K y‖ * w (p y) ≤ g y) :
    (∫ x, |kernel m x| * w x ∂dx) ≤ ∫ y, g y ∂μ := by
  refine integral_weighted_of_tests hm.smooth_kernel.continuous hw hw0
    (fun _ hf hfw => hm.integral_test_le hK hp hs hf hg fun y => ?_)
  exact (mul_le_mul_of_nonneg_left (hfw _) (norm_nonneg _)).trans (hle _)

theorem mFourier_scaled_wrap (a : ℝ) (x : Vec) (k : Axis → ℤ) :
    mFourier (-k) (wrap (a • x)) =
      Complex.exp ((↑(-2 * π * ⟪x, a • frequency k⟫) * Complex.I)) := by
  rw [wrap, mFourier_project, PiLp.inner_apply]
  simp only [Pi.neg_apply, Int.cast_neg, PiLp.smul_apply, smul_eq_mul, frequency,
    RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem fourier_scaled_wrap (K : Vec → ℂ) (a : ℝ) (k : Axis → ℤ) :
    (∫ x, K x * mFourier (-k) (wrap (a • x))) = 𝓕 K (a • frequency k) := by
  simp only [mFourier_scaled_wrap, Real.fourier_eq', smul_eq_mul, mul_comm (K _)]

theorem FiniteSymbol.weighted_transfer (hm : FiniteSymbol m)
    {K : Vec → ℂ} (hK : Integrable K) {a : ℝ}
    (hs : ∀ k, 𝓕 K (a • frequency k) = m k)
    {w : Torus → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    {g : Vec → ℝ} (hg : Integrable g) (hle : ∀ y, ‖K y‖ * w (wrap (a • y)) ≤ g y) :
    (∫ x, |kernel m x| * w x ∂dx) ≤ ∫ y, g y :=
  hm.integral_weighted_le hK (p := fun y => wrap (a • y))
    (wrap_continuous.comp (continuous_id.const_smul a)).measurable
    (fun k => (fourier_scaled_wrap K a k).trans (hs k)) hw hw0 hg hle

theorem FiniteSymbol.integral_abs_le_fourier (hm : FiniteSymbol m)
    {K : Vec → ℂ} (hK : Integrable K)
    (hs : ∀ k, 𝓕 K (frequency k) = m k) :
    (∫ x, |kernel m x| ∂dx) ≤ ∫ y, ‖K y‖ := by
  simpa only [mul_one] using hm.weighted_transfer hK (a := 1)
    (fun k => by rw [one_smul, hs k]) (w := fun _ => 1) continuous_const (fun _ => zero_le_one) hK.norm (fun _ => (mul_one _).le)

end CriticalNS.Fourier
