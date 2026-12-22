module

public import CriticalNS.Foundation.KernelYoung
public import CriticalNS.Foundation.SobolevLimit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
用保留零频的低通乘子逼近环面上的弱导数。
强 L¹ 极限可传递原常数，L∞ 只引入固定的低通核 L¹ 因子。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory Filter Set UnitAddTorus
open scoped ENNReal Topology Real FourierTransform

variable {u v : Slice} {m : (Axis → ℤ) → ℂ}

theorem FiniteSymbol.vector_sub_integrable (hm : FiniteSymbol m)
    (hu : Integrable u dx) (hv : Integrable v dx) :
    vectorMultiplier m (u - v) = vectorMultiplier m u - vectorMultiplier m v := by
  funext x
  rw [Pi.sub_apply, hm.vector_eq_integral (hu.sub hv), hm.vector_eq_integral hu,
    hm.vector_eq_integral hv, ← integral_sub
    (integrable_smul_convolution hm.smooth_kernel.continuous hu x)
    (integrable_smul_convolution hm.smooth_kernel.continuous hv x)]
  simp_rw [Pi.sub_apply, smul_sub]

theorem FiniteSymbol.vector_weakPartial (hm : FiniteSymbol m)
    (hu : Integrable u dx) (hv : Integrable v dx) {j : Axis} (hd : WeakPartial j u v) :
    partialSlice j (vectorMultiplier m u) = vectorMultiplier m v := by
  ext x i
  apply congrFun (smooth_ext_of_mFourierCoeff
    (((hm.smooth_vector u) i).partialX j) ((hm.smooth_vector v) i) ?_) x
  intro k
  simp only [vectorMultiplier_apply]
  rw [mFourierCoeff_partialX (hm.smooth_scalar _), hm.coeff_scalar,
    hm.coeff_scalar, mFourierCoeff_weakPartial hu hv hd]
  exact mul_left_comm _ _ _

/-- 由弱导数关系得到同一低通逼近的全部经典偏导。 -/
theorem FiniteSymbol.vector_weakPartials {k : ℕ} {g : List Axis → Slice}
    (hm : FiniteSymbol m) (hg : ∀ l, l.length ≤ k → Integrable (g l) dx)
    (hd : ∀ l, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l)))
    (l : List Axis) (hl : l.length ≤ k) :
    partialsSlice l (vectorMultiplier m (g [])) = vectorMultiplier m (g l) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : l.length < k := hl
    rw [partialsSlice_cons, ih h.le]
    exact hm.vector_weakPartial (hg l h.le) (hg _ hl) (hd l h j)

theorem FiniteSymbol.eLpNorm_one_vector_le (hm : FiniteSymbol m) (hu : Integrable u dx) :
    eLpNorm (vectorMultiplier m u) 1 dx ≤
      ENNReal.ofReal (∫ z, |kernel m z| ∂dx) * eLpNorm u 1 dx := by
  have hi := (hm.smooth_vector u).integrable
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hu,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hm.integral_norm_vector_le hu)

theorem FiniteSymbol.eLpNorm_top_vector_le (hm : FiniteSymbol m) (hu : MemLp u ∞ dx) :
    eLpNorm (vectorMultiplier m u) ∞ dx ≤
      ENNReal.ofReal (∫ z, |kernel m z| ∂dx) * eLpNorm u ∞ dx := by
  have hb : ∀ᵐ x ∂dx, ‖u x‖ ≤ (eLpNorm u ∞ dx).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := dx)] with x hx
    rw [← eLpNorm_exponent_top hu.aestronglyMeasurable] at hx
    exact (toReal_eNorm _).symm.le.trans (ENNReal.toReal_mono hu.eLpNorm_ne_top hx)
  rw [eLpNorm_exponent_top (hm.smooth_vector u).integrable.aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound (ae_of_all _ (hm.norm_vector_le
    (hu.integrable le_top) hb))).trans_eq ?_
  rw [ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_toReal hu.eLpNorm_ne_top]

theorem exists_flat_modulus (hu : Continuous u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L ≥ (0 : ℝ), ∀ x y, ‖u y - u x‖ ≤ δ + L * flatDist x y := by
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hu) δ hδ
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hb : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0 (mem_univ _))
  refine ⟨(B + B) / r, by positivity, fun x y ↦ ?_⟩
  rcases lt_or_ge (flatDist x y) r with hxy|hxy
  · have hd : dist y x < r := by
      rw [dist_comm]
      exact ((dist_pi_le_iff (flatDist_nonneg x y)).mpr (dist_le_flatDist x y)).trans_lt hxy
    have hi := h hd
    rw [dist_eq_norm] at hi
    exact hi.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (flatDist_nonneg x y)))
  · refine (norm_sub_le _ _).trans ((add_le_add (hB y (mem_univ _)) (hB x (mem_univ _))).trans ?_)
    apply le_add_of_nonneg_of_le hδ.le
    exact (div_mul_cancel₀ (B + B) hr.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hxy (by positivity))

/-- 低通误差只用一个带余项的一阶连续模。 -/
theorem norm_low_sub_le_modulus {r δ L : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hl : ∀ x y, ‖u y - u x‖ ≤ δ + L * flatDist x y) (x : Torus) :
    ‖vectorMultiplier (lowSymbol r) u x - u x‖ ≤
      (∫ y, ‖𝓕⁻ lowProfile y‖) * δ + (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
  let K := kernel (lowSymbol r)
  have hK : Continuous K := (finite_lowSymbol hr).smooth_kernel.continuous
  have ht : (∫ y, K (x-y) • u x ∂dx) = u x := by
    rw [integral_smul_const, integral_reflect K x, integral_kernel_low hr, one_smul]
  have hc : Continuous (fun y ↦ K (x-y)) := hK.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y ↦ K (x-y) • u x) dx :=
    (hc.smul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 : Integrable (fun y ↦ |K (x-y)|) dx :=
    hc.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : Integrable (fun y ↦ |K (x-y)| * flatDist (x-y) 0) dx :=
    (hc.abs.mul ((continuous_flatDist 0).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hm : (∫ y, |K (x-y)| * δ + (|K (x-y)| * flatDist (x-y) 0) * L ∂dx) ≤
      (∫ y, ‖𝓕⁻ lowProfile y‖) * δ + (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
    rw [integral_add (h0.mul_const δ) (h1.mul_const L), integral_mul_const, integral_mul_const,
      integral_reflect (fun z ↦ |K z|) x, integral_reflect (fun z ↦ |K z| * flatDist z 0) x]
    exact add_le_add (mul_le_mul_of_nonneg_right (integral_abs_low hr) hδ)
      (mul_le_mul_of_nonneg_right (first_moment_low hr) hL)
  rw [(finite_lowSymbol hr).vector_eq_integral hu]
  rw [← ht]
  rw [← integral_sub (integrable_smul_convolution hK hu x) hi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) ((h0.mul_const δ).add (h1.mul_const L)) ?_).trans hm)
  filter_upwards with y
  have hdist : flatDist (x-y) 0 = flatDist x y := by simpa only [sub_self] using flatDist_sub x y y
  change ‖K (x-y) • u y - K (x-y) • u x‖ ≤ |K (x-y)| * δ + |K (x-y)| * flatDist (x-y) 0 * L
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, hdist, mul_assoc, mul_comm (flatDist x y),
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (hl x y) (abs_nonneg _)

/-- 逼近误差中单独保留数据误差、连续模和第一绝对矩。 -/
theorem integral_norm_low_sub_le {r δ L : ℝ} (hr : 0 < r)
    (hu : Integrable u dx) (hv : Integrable v dx) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hl : ∀ x y, ‖v y - v x‖ ≤ δ + L * flatDist x y) :
    (∫ x, ‖vectorMultiplier (lowSymbol r) u x - u x‖ ∂dx) ≤
      ((∫ y, ‖𝓕⁻ lowProfile y‖) + 1) * (∫ x, ‖u x - v x‖ ∂dx) +
      (∫ y, ‖𝓕⁻ lowProfile y‖) * δ + (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
  let M := ∫ y, ‖𝓕⁻ lowProfile y‖
  let J := ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖
  let e := M * δ + (2*π*r * J) * L
  let T := vectorMultiplier (lowSymbol r)
  have hm := finite_lowSymbol hr
  have hd : (∫ x, ‖T (u - v) x‖ ∂dx) ≤ M * (∫ x, ‖u x - v x‖ ∂dx) :=
    (hm.integral_norm_vector_le (hu.sub hv)).trans
      (mul_le_mul_of_nonneg_right (integral_abs_low hr) (integral_nonneg fun _ ↦ norm_nonneg _))
  have he (x : Torus) : ‖T u x - u x‖ ≤ ‖T (u - v) x‖ + ‖u x - v x‖ + e := by
    have h : ‖T v x - v x‖ ≤ e := norm_low_sub_le_modulus hr hv hδ hL hl x
    have hid : T u x - u x = (T (u - v) x - (u x - v x)) + (T v x - v x) := by
      unfold T
      rw [hm.vector_sub_integrable hu hv, Pi.sub_apply]
      abel
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) h)
  have h1 := (hm.smooth_vector (u - v)).integrable.norm
  have h2 := (hu.sub hv).norm
  have h3 : Integrable (fun _ : Torus ↦ e) dx := integrable_const _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    ((h1.add h2).add h3) (ae_of_all _ he)).trans ?_
  rw [integral_add' (h1.add h2) h3, integral_add' h1 h2, integral_const]
  simp only [probReal_univ, one_smul, Pi.sub_apply]
  change (∫ x, ‖T (u-v) x‖ ∂dx) + (∫ x, ‖u x - v x‖ ∂dx) + e ≤
    (M + 1) * (∫ x, ‖u x - v x‖ ∂dx) + M * δ + (2*π*r * J) * L
  rw [add_mul, one_mul, add_assoc (_ + _) (M * δ)]
  exact add_le_add_left (add_le_add_left hd _) _

theorem tendsto_integral_norm_low_sub (hu : Integrable u dx)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖vectorMultiplier (lowSymbol (r n)) u x - u x‖ ∂dx)
      atTop (𝓝 0) := by
  let _ : dx.Regular := by unfold dx; infer_instance
  let M := ∫ y, ‖𝓕⁻ lowProfile y‖
  let J := ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  apply tendsto_order.2
  refine ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le
    (integral_nonneg fun _ ↦ norm_nonneg _), fun ε hε ↦ ?_⟩
  let δ := ε / (4 * M + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨v,_,hv,hvc,hvi⟩ := hu.exists_hasCompactSupport_integral_sub_le hδ
  obtain ⟨L,hL,hl⟩ := exists_flat_modulus hvc hδ
  have hz : Tendsto (fun n ↦ 2*π*r n * J * L) atTop (𝓝 0) := by
    simpa using ((hlim.const_mul (2*π)).mul_const J).mul_const L
  filter_upwards [hz.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hδe : δ * (4*M + 2) = ε := div_mul_cancel₀ _ (by positivity)
  refine (integral_norm_low_sub_le (hr n) hu hvi hδ.le hL hl).trans_lt ?_
  have ht := mul_le_mul_of_nonneg_left hv (show 0 ≤ M + 1 from by positivity)
  change (M + 1) * _ + M * δ + 2 * π * r n * J * L < ε
  linarith

theorem strongLimit_low (hu : Integrable u dx) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hlim : Tendsto r atTop (𝓝 0)) :
    StrongLimit dx 1 (fun n ↦ vectorMultiplier (lowSymbol (r n)) u) u := by
  have hi n := ((finite_lowSymbol (hr n)).smooth_vector u).integrable
  refine ⟨fun n ↦ memLp_one_iff_integrable.mpr (hi n), memLp_one_iff_integrable.mpr hu, ?_⟩
  have h := ENNReal.tendsto_ofReal (tendsto_integral_norm_low_sub hu hr hlim)
  rw [ENNReal.ofReal_zero] at h
  exact h.congr' (.of_forall fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm
    ((hi n).sub hu)).trans (eLpNorm_one_eq_lintegral_eNorm
      ((hi n).sub hu).aestronglyMeasurable).symm)

/-- 同一列光滑场逼近所有导数。端点算子界中的常数只依赖既定低通截断。 -/
theorem exists_smooth_weakPartials {k : ℕ} {g : List Axis → Slice}
    (hg : ∀ l, l.length ≤ k → Integrable (g l) dx)
    (hd : ∀ l, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ Y : ℕ → Slice, (∀ n, SmoothSlice (Y n)) ∧
      ∀ l : List Axis, l.length ≤ k →
        StrongLimit dx 1 (fun n ↦ partialsSlice l (Y n)) (g l) ∧
        ∀ p : ℝ≥0∞, (p = 1 ∨ p = ∞) → MemLp (g l) p dx → ∀ n,
          eLpNorm (partialsSlice l (Y n)) p dx ≤
            ENNReal.ofReal (∫ y, ‖𝓕⁻ lowProfile y‖) * eLpNorm (g l) p dx := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by unfold r; positivity
  have hm n := finite_lowSymbol (hr n)
  refine ⟨fun n ↦ vectorMultiplier (lowSymbol (r n)) (g []),
    fun n ↦ (hm n).smooth_vector _, fun l hl ↦ ?_⟩
  have he n := (hm n).vector_weakPartials hg hd l hl
  simp_rw [he]
  refine ⟨strongLimit_low (hg l hl) hr tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro p hp hmem n
  have h := ENNReal.ofReal_le_ofReal (integral_abs_low (hr n))
  rcases hp with rfl|rfl
  · exact ((hm n).eLpNorm_one_vector_le (hg l hl)).trans (mul_le_mul_left h _)
  · exact ((hm n).eLpNorm_top_vector_le hmem).trans (mul_le_mul_left h _)

/-- 强收敛的目标指数上，不损失低通核的范数因子。 -/
theorem weighted_limit_bound {ι : Type*} {s : Finset ι}
    {f g : ι → ℕ → Slice} {u v : ι → Slice} {w : ι → ℝ≥0∞} {C p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hw : ∀ i ∈ s, w i ≠ ∞) (hC : C ≠ ∞)
    (hf : ∀ i ∈ s, StrongLimit dx p (f i) (u i))
    (hg : ∀ i ∈ s, StrongLimit dx 1 (g i) (v i))
    (hb : ∀ᶠ n in atTop, (∑ i ∈ s, w i * eLpNorm (g i n) p dx) ≤
      C * ∑ i ∈ s, w i * eLpNorm (f i n) p dx) :
    (∑ i ∈ s, w i * eLpNorm (v i) p dx) ≤ C * ∑ i ∈ s, w i * eLpNorm (u i) p dx := by
  have ht : Tendsto (fun n ↦ ∑ i ∈ s, w i * eLpNorm (f i n) p dx) atTop
      (𝓝 (∑ i ∈ s, w i * eLpNorm (u i) p dx)) := by
    refine tendsto_finsetSum s fun i hi ↦ ?_
    have hi' := (hf i hi).tendsto.eNorm
    simp only [Lp.eNorm_toLp] at hi'
    exact ENNReal.Tendsto.const_mul hi' (.inr (hw i hi))
  have hle := (weighted_eLpNorm_le_liminf hg one_ne_zero p w).trans (liminf_le_liminf hb)
  exact hle.trans_eq (ENNReal.Tendsto.const_mul (a := C) ht (.inr hC)).liminf_eq

theorem partialsSlice_sub (hu : SmoothSlice u) (hv : SmoothSlice v) (l : List Axis) :
    partialsSlice l (u - v) = partialsSlice l u - partialsSlice l v := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [partialsSlice_cons, ih, partialsSlice_cons, partialsSlice_cons]
    ext x i
    exact congrFun (partialX_sub (smooth_partialsSlice hu l i)
      (smooth_partialsSlice hv l i) j) x

/-- 第 3.1 引理的非光滑初值。只要求同一带权估计对光滑场在 L¹ 和目标指数 p
成立。测度保持及阻尼模界负责识别零阶极限，其余各阶由弱导数闭性识别。 -/
theorem sobolev_pullback_of_smooth {k : ℕ} {p A C : ℝ≥0∞}
    {s : Finset (List Axis)} {w : List Axis → ℝ≥0∞}
    {F : Torus → Torus} {a : Torus → ℝ} {g : List Axis → Slice}
    (hs : ∀ l, l ∈ s ↔ l.length ≤ k) (hw : ∀ l ∈ s, w l ≠ 0 ∧ w l ≠ ∞)
    (hp : p = 1 ∨ p = ∞) (hA : A ≠ ∞) (hC : C ≠ ∞)
    (hF : MeasurePreserving F dx dx) (ha : AEStronglyMeasurable a dx)
    (ha' : ∀ᵐ x ∂dx, ‖a x‖ ≤ 1)
    (hsmooth : ∀ u : Slice, SmoothSlice u → SmoothSlice (a • (u ∘ F)))
    (h1 : ∀ u : Slice, SmoothSlice u →
      (∑ l ∈ s, w l * eLpNorm (partialsSlice l (a • (u ∘ F))) 1 dx) ≤
        A * ∑ l ∈ s, w l * eLpNorm (partialsSlice l u) 1 dx)
    (hbound : ∀ u : Slice, SmoothSlice u →
      (∑ l ∈ s, w l * eLpNorm (partialsSlice l (a • (u ∘ F))) p dx) ≤
        C * ∑ l ∈ s, w l * eLpNorm (partialsSlice l u) p dx)
    (hg : ∀ l, l.length ≤ k → MemLp (g l) p dx)
    (hd : ∀ l, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ G : List Axis → Slice, G [] = a • (g [] ∘ F) ∧
      (∀ l, l.length ≤ k → MemLp (G l) p dx) ∧
      (∀ l, l.length < k → ∀ j, WeakPartial j (G l) (G (j :: l))) ∧
      (∑ l ∈ s, w l * eLpNorm (G l) p dx) ≤
        C * ((if p = 1 then 1 else ENNReal.ofReal (∫ y, ‖𝓕⁻ lowProfile y‖)) *
          ∑ l ∈ s, w l * eLpNorm (g l) p dx) := by
  have hp' : 1 ≤ p := hp.elim (fun h ↦ h.ge) (fun h ↦ h ▸ le_top)
  obtain ⟨Y,hY,hy⟩ := exists_smooth_weakPartials
    (fun l hl ↦ (hg l hl).integrable hp') hd
  let T (u : Slice) := a • (u ∘ F)
  let M := ENNReal.ofReal (∫ y, ‖𝓕⁻ lowProfile y‖)
  let S := ∑ l ∈ s, w l * eLpNorm (g l) p dx
  have hfinite : C * (M * S) ≠ ∞ := by
    apply ENNReal.mul_ne_top hC
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.sum_ne_top.mpr fun l hl ↦
      ENNReal.mul_ne_top (hw l hl).2 (hg l ((hs l).mp hl)).eLpNorm_ne_top
  have hb (n : ℕ) :
      (∑ l ∈ s, w l * eLpNorm (partialsSlice l (T (Y n))) p dx) ≤ C * (M * S) := by
    apply (hbound _ (hY n)).trans
    apply mul_le_mul_right
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlen := (hs l).mp hl
    rw [mul_left_comm M]
    exact mul_le_mul_right ((hy _ hlen).2 p hp (hg l hlen) n) _
  have hdiff (m n : ℕ) :
      (∑ l ∈ s, w l * eLpNorm (partialsSlice l (T (Y m)) - partialsSlice l (T (Y n))) 1 dx) ≤
        A * ∑ l ∈ s, w l * eLpNorm (partialsSlice l (Y m) - partialsSlice l (Y n)) 1 dx := by
    have he : T (Y m - Y n) = T (Y m) - T (Y n) := smul_sub a _ _
    have hh := h1 _ ((hY m).sub (hY n))
    change (∑ l ∈ s, w l * eLpNorm (partialsSlice l (T (Y m - Y n))) 1 dx) ≤ _ at hh
    have hT (i : ℕ) : SmoothSlice (T (Y i)) := hsmooth _ (hY i)
    simp_rw [he, partialsSlice_sub (hT m) (hT n),
      partialsSlice_sub (hY m) (hY n)] at hh
    exact hh
  have hz : StrongLimit dx 1 Y (g []) := (hy [] (Nat.zero_le k)).1
  have hstrong (l : List Axis) (hl : l ∈ s) := (hy l ((hs l).mp hl)).1
  obtain ⟨G,h0,hG,hm,hd',hS⟩ := exists_weak_partials_of_smooth_estimate
    (Y := T ∘ Y) ((hs []).mpr (Nat.zero_le k)) hw hA hfinite hstrong
    (fun n ↦ hsmooth _ (hY n)) (hz.damped_pullback hF ha ha') hdiff (.of_forall hb)
  refine ⟨G,h0,fun l hl ↦ hm _ ((hs l).mpr hl),
    fun l hl j ↦ hd' _ ((hs l).mpr hl.le) j ((hs _).mpr hl), ?_⟩
  by_cases he : p = 1
  · subst p
    rw [ite_eq_left rfl, one_mul]
    exact weighted_limit_bound (fun i hi ↦ (hw i hi).2) hC hstrong hG
      (.of_forall fun n ↦ hbound _ (hY n))
  · rw [ite_eq_right he]
    exact hS

end CriticalNS.Fourier
