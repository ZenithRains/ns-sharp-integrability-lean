module

public import CriticalNS.Transport.DampedPeriodic
public import CriticalNS.Foundation.FiniteMultiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# 有限频谱族的时间正则性

时间上只要求各个保留 Fourier 系数连续。空间任意阶导数随时间联合连续
来自有限和。对漂移，先证有限乘子与散度交换，保留零频的情形也适用。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart Hill CriticalNS.Fourier Set MeasureTheory UnitAddTorus PDE.Analysis
open scoped ContDiff

variable {I : Set ℝ} {a b : ℝ} {m : (Axis → ℤ) → ℂ}

theorem smooth_time_only {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f I) : SpatiallySmooth (fun t _ => f t) I := by
  intro n
  have hc : ContinuousOn (fun z : ℝ × Vec => f z.1) (I ×ˢ univ) :=
    hf.comp continuousOn_fst (fun _ hz => hz.1)
  cases n with
  | zero => exact isSmoothFamilyOn_zero_iff.mpr hc
  | succ n =>
    rw [isSmoothFamilyOn_succ_iff]
    refine ⟨fun _ _ => differentiable_const _, hc, ?_⟩
    simp only [fderiv_fun_const]
    exact isSmoothFamilyOn_const contDiff_const

theorem smooth_finite_synthesis {c : ℝ → (Axis → ℤ) → ℂ} (J : Finset (Axis → ℤ))
    (h : ∀ t ∈ I, ∀ k ∉ J, c t k = 0)
    (hc : ∀ k ∈ J, ContinuousOn (fun t => c t k) I) :
    SpatiallySmooth (fun t => realSynthesis (c t) ∘ wrap) I := by
  let Z (k : Axis → ℤ) (t : ℝ) (x : Vec) := c t k * mFourier k (wrap x)
  have hZ (k : Axis → ℤ) (hk : k ∈ J) : SpatiallySmooth (Z k) I := by
    have hmode : ContDiff ℝ ∞ (fun x => mFourier k (wrap x)) :=
      (contDiff_mFourier_project k).comp PiLp.contDiff_ofLp
    exact fun n => IsSmoothFamilyOn.bilinear (ContinuousLinearMap.mul ℝ ℂ)
      (smooth_time_only (hc k hk) n) (isSmoothFamilyOn_const (contDiff_infty.mp hmode n))
  intro n
  refine (IsSmoothFamilyOn.clm_comp Complex.reCLM
    (smooth_family_sum (F := Z) hZ n)).congr (fun t ht => ?_)
  funext x
  change Complex.re ((∑ k ∈ J, Z k t) x) = realSynthesis (c t) (wrap x)
  simp only [Finset.sum_apply, realSynthesis, synthesis]
  rw [tsum_eq_sum (s := J) (fun k hk => by rw [h t ht k hk, zero_mul])]

theorem smooth_scalar_multiplier {f : ℝ → Torus → ℝ} (hm : FiniteSymbol m)
    (hf : ∀ k, m k ≠ 0 → ContinuousOn
      (fun t => mFourierCoeff (fun y => (f t y : ℂ)) k) I) :
    SpatiallySmooth (fun t => scalarMultiplier m (f t) ∘ wrap) I := by
  refine smooth_finite_synthesis (c := fun t k =>
    m k * mFourierCoeff (fun y => (f t y : ℂ)) k) hm.1.toFinset ?_ ?_
  · intro t ht k hk
    have hz : m k = 0 := by simpa [Function.mem_support] using hk
    rw [hz, zero_mul]
  · intro k hk
    exact continuousOn_const.mul (hf k (by simpa [Function.mem_support] using hk))

theorem smooth_vector_multiplier {v : Velocity} (hm : FiniteSymbol m)
    (hv : ∀ k, m k ≠ 0 → ∀ i, ContinuousOn
      (fun t => mFourierCoeff (fun y => (v t y i : ℂ)) k) I) :
    SpatiallySmooth (fun t => vectorMultiplier m (v t) ∘ wrap) I := by
  let Z (i : Axis) (t : ℝ) (x : Vec) := vectorMultiplier m (v t) (wrap x) i • axis i
  have hZ (i : Axis) (_ : i ∈ Finset.univ) : SpatiallySmooth (Z i) I :=
    fun n => IsSmoothFamilyOn.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (axis i))
      (smooth_scalar_multiplier (f := fun t y => v t y i) hm (fun k hk => hv _ hk i) n)
  intro n
  refine (smooth_family_sum (F := Z) hZ n).congr fun t _ => ?_
  funext x
  rw [Finset.sum_apply]
  exact axes_sum _

theorem divergence_multiplier {v : Slice} (hm : FiniteSymbol m) (hv : SmoothSlice v) :
    divergenceX (vectorMultiplier m v) = scalarMultiplier m (divergenceX v) := by
  refine smooth_ext_of_mFourierCoeff (smooth_divergenceX (hm.smooth_vector _))
    (hm.smooth_scalar _) (fun k => ?_)
  rw [hm.coeff_scalar]
  unfold divergenceX
  rw [mFourierCoeff_divergence (hm.smooth_vector v),
    mFourierCoeff_divergence hv]
  simp only [vectorMultiplier_apply, hm.coeff_scalar, mul_left_comm _ (m k), ← Finset.mul_sum]

theorem divergence_multiplier_zero {v : Slice} (hm : FiniteSymbol m) (hv : SmoothSlice v)
    (hdiv : divergenceX v = 0) : divergenceX (vectorMultiplier m v) = 0 := by
  rw [divergence_multiplier hm hv, hdiv]
  funext y
  rw [hm.scalar_eq_integral (show Integrable (0 : Torus → ℝ) dx from integrable_zero _ _ _)]
  simp

/-- 在闭时间区间上，由联合连续得到每个 Fourier 系数连续。 -/
theorem continuousOn_coeff {f : ℝ → Torus → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) (k : Axis → ℤ) :
    ContinuousOn (fun t => mFourierCoeff (fun y => (f t y : ℂ)) k) (Icc a b) := by
  let G (t : ℝ) (y : Torus) := (f t y : ℂ) * mFourier (-k) y
  have hc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).mul
      ((mFourier (-k)).continuous.comp continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  simp_rw [mFourierCoeff_eq_integral_dx]
  refine continuousOn_of_dominated (F := G) (bound := fun _ => C) ?_
    (fun t ht => .of_forall fun y => hC (t,y) ⟨ht, mem_univ _⟩) (integrable_const _) ?_
  · intro t ht
    have hct : Continuous (G t) := hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)
    exact hct.aestronglyMeasurable
  · exact .of_forall fun y => hc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht, mem_univ _⟩)

theorem continuousOn_coeff_vector {v : Velocity}
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (k : Axis → ℤ) (i : Axis) :
    ContinuousOn (fun t => mFourierCoeff (fun y => (v t y i : ℂ)) k) (Icc a b) :=
  continuousOn_coeff (f := fun t y => v t y i)
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp_continuousOn hv) k

theorem smooth_multiplier_of_continuous {v : Velocity} (hm : FiniteSymbol m)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    SpatiallySmooth (fun t => vectorMultiplier m (v t) ∘ wrap) (Icc a b) := by
  exact smooth_vector_multiplier hm (fun k _ i => continuousOn_coeff_vector hv k i)

/-- 低正则数据的系数连续即可使有限投影在环面上联合连续。 -/
theorem continuousOn_scalar_multiplier {f : ℝ → Torus → ℝ} (hm : FiniteSymbol m)
    (hf : ∀ k, m k ≠ 0 → ContinuousOn
      (fun t => mFourierCoeff (fun y => (f t y : ℂ)) k) I) :
    ContinuousOn (fun q : ℝ × Torus => scalarMultiplier m (f q.1) q.2) (I ×ˢ univ) := by
  let J := hm.1.toFinset
  let c (k : Axis → ℤ) (q : ℝ × Torus) :=
    m k * mFourierCoeff (fun y => (f q.1 y : ℂ)) k * mFourier k q.2
  have hc (k : Axis → ℤ) (hk : k ∈ J) : ContinuousOn (c k) (I ×ˢ univ) := by
    have hn : m k ≠ 0 := by simpa [J, Function.mem_support] using hk
    exact (continuousOn_const.mul ((hf k hn).comp (continuousOn_fst (s := I ×ˢ (univ : Set Torus)))
      (fun _ hq => hq.1))).mul
      ((mFourier k).continuous.comp continuous_snd).continuousOn
  refine (Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum J hc)).congr
    (fun q _ => ?_)
  symm
  change Complex.re (∑ k ∈ J, c k q) = scalarMultiplier m (f q.1) q.2
  unfold scalarMultiplier realSynthesis synthesis
  exact congrArg Complex.re (tsum_eq_sum (s := J) (fun k hk => by
    have he : m k = 0 := by simpa [J, Function.mem_support] using hk
    simp only [c, he, zero_mul])).symm

theorem continuousOn_vector_multiplier {v : Velocity} (hm : FiniteSymbol m)
    (hv : ∀ k, m k ≠ 0 → ∀ i, ContinuousOn
      (fun t => mFourierCoeff (fun y => (v t y i : ℂ)) k) I) :
    ContinuousOn (fun q : ℝ × Torus => vectorMultiplier m (v q.1) q.2) (I ×ˢ univ) := by
  let Z (i : Axis) (q : ℝ × Torus) := vectorMultiplier m (v q.1) q.2 i • axis i
  have hZ (i : Axis) (_ : i ∈ Finset.univ) : ContinuousOn (Z i) (I ×ˢ univ) :=
    (continuousOn_scalar_multiplier (f := fun t y => v t y i) hm
      (fun k hk => hv k hk i)).smul continuousOn_const
  exact (continuousOn_finsetSum _ hZ).congr fun q _ => (axes_sum _).symm

end CriticalNS.Damped
