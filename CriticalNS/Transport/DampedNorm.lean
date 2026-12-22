module

public import CriticalNS.Transport.DampedTorus

/-!
# 由点态控制同时得到各个 Lᵖ 范数估计

p 只须满足 1 ≤ p，包括无穷端点。先对每个具体偏导保留三角估计，
再给出所有有序偏导相加后的显式常数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart Flow Fourier Set MeasureTheory PDE.Analysis.ODE
open scoped ENNReal NNReal

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {m : ℝ → Vec → ℝ} {f : Slice} {p : ℝ≥0∞}

/-- 保测变换下的有限三角估计。 -/
theorem transfer_bound {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → X}
    {ι : Type*} {J : Finset ι} {h : X → E} {g : ι → X → E}
    {A B : ℝ} {C : ι → ℝ} (hp : 1 ≤ p) (hF : MeasurePreserving F μ μ)
    (hh : AEStronglyMeasurable h μ) (hg : ∀ i ∈ J, AEStronglyMeasurable (g i) μ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : ∀ i ∈ J, 0 ≤ C i)
    (hb : ∀ᵐ x ∂μ, A * ‖h (F x)‖ ≤ B * ∑ i ∈ J, C i * ‖g i x‖) :
    ENNReal.ofReal A * eLpNorm h p μ ≤
      ENNReal.ofReal B * ∑ i ∈ J, ENNReal.ofReal (C i) * eLpNorm (g i) p μ := by
  let Z (i : ι) := C i • (fun x => ‖g i x‖)
  have h : eLpNorm (A • (h ∘ F)) p μ ≤ eLpNorm (B • ∑ i ∈ J, Z i) p μ := by
    refine eLpNorm_mono_ae_real ((hh.comp_measurePreserving hF).const_smul A) ?_
    filter_upwards [hb] with x hx
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hA,
      Function.comp_apply, smul_eq_mul, Finset.sum_apply, Z] using hx
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg hA,
    Real.eNorm_of_nonneg hB, eLpNorm_comp_measurePreserving hh hF] at h
  refine h.trans (mul_le_mul_right ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum ?_)) _)
  intro i hi
  unfold Z
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (hC i hi),
    eLpNorm_norm _ (hg i hi)]

/-- 所有阶数相加时的显式常数。只由 θ 和 k 决定。 -/
def factor (θ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal (θ⁻¹) ^ l.length

theorem factor_ne_top (θ : ℝ) (k : ℕ) : factor θ k ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- 有序偏导逐项求范数后按 d 的对应次幂相加。 -/
def weightedNorm (d : ℝ) (k : ℕ) (p : ℝ≥0∞) (g : List Axis → Slice) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal d ^ l.length * eLpNorm (g l) p dx

theorem weightedNorm_mono {g : List Axis → Slice} {d' : ℝ} {k' : ℕ}
    (hd : d' ≤ d) (hk : k' ≤ k) : weightedNorm d' k' p g ≤ weightedNorm d k p g := by
  unfold weightedNorm
  refine (Finset.sum_le_sum (fun l hl => mul_le_mul_left (pow_le_pow_left'
    (ENNReal.ofReal_le_ofReal hd) l.length) (eLpNorm (g l) p dx))).trans ?_
  exact Finset.sum_le_sum_of_subset fun l hl => mem_words.mpr ((mem_words.mp hl).trans hk)

/-- 同一阶与各低阶的真实权重，未在 p 或迭代参数上引入附加常数。 -/
theorem order_bound {F : Torus → Torus} {g : List Axis → Slice} {h : Slice}
    {l : List Axis} (hp : 1 ≤ p) (hF : MeasurePreserving F dx dx)
    (hh : AEStronglyMeasurable h dx)
    (hg : ∀ j : List Axis, j.length ≤ l.length → AEStronglyMeasurable (g j) dx)
    (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (hb : ∀ᵐ x ∂dx, d ^ l.length * ‖h (F x)‖ ≤
      θ⁻¹ ^ l.length * ∑ j ∈ words l.length, (θ * d) ^ j.length * ‖g j x‖) :
    ENNReal.ofReal d ^ l.length * eLpNorm h p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g := by
  have hbound := transfer_bound hp hF hh (J := words l.length)
    (g := g) (C := fun j => (θ * d) ^ j.length)
    (fun j hj => hg _ (mem_words.mp hj)) (pow_nonneg hd l.length)
    (pow_nonneg (inv_nonneg.mpr hθ) l.length)
    (fun _ _ => pow_nonneg (mul_nonneg hθ hd) _) hb
  simpa only [ENNReal.ofReal_pow hd, ENNReal.ofReal_pow (inv_nonneg.mpr hθ),
    ENNReal.ofReal_pow (mul_nonneg hθ hd), weightedNorm] using hbound

theorem weightedNorm_le_of_orders {g h : List Axis → Slice}
    (hd : 0 ≤ d) (hθ : θ ≤ 1)
    (hb : ∀ l : List Axis, l.length ≤ k → ENNReal.ofReal d ^ l.length * eLpNorm (h l) p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g) :
    weightedNorm d k p h ≤ factor θ k * weightedNorm d k p g := by
  rw [weightedNorm, factor, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => (hb l (mem_words.mp hl)).trans ?_
  exact mul_le_mul_right (weightedNorm_mono (mul_le_of_le_one_left hd hθ) (mem_words.mp hl)) _

theorem advect_order_bound (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b))
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Du r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hf : SmoothSlice f)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 < θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hcost : cost c θ S V k ≤ c)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x)
    {l : List Axis} (hl : l.length ≤ k) (hp' : 1 ≤ p) :
    ENNReal.ofReal d ^ l.length *
      eLpNorm (partialsSlice l (advect u (fun r z => c * m r z) a b t s f)) p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length *
        weightedNorm (θ * d) l.length p (fun j => partialsSlice j f) := by
  have hY := smooth_advect hv hu (hm.scaled c) hp (hq.scaled c) hs ht hf
  refine order_bound (l := l) hp' (measurePreserving_torusFlow hv hp htr hs ht)
    (smooth_partialsSlice hY l).continuous.aestronglyMeasurable
    (fun j _ => (smooth_partialsSlice hf j).continuous.aestronglyMeasurable) hd hθ.le ?_
  exact .of_forall (advect_pointwise hv hu hm hp hq hs ht hst hf hd hc hθ hS hV hcost hmaj hl)

/-- 光滑数据的加权输运界。反向流的存在性只用来定义解，定量常数中不含
时间窗、频带长度或全局 Lipschitz 常数。 -/
theorem advect_bound (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b))
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Du r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hf : SmoothSlice f)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (hcost : cost c θ S V k ≤ c)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x) (hp' : 1 ≤ p) :
    weightedNorm d k p (fun l => partialsSlice l (advect u (fun r z => c * m r z) a b t s f)) ≤
      factor θ k * weightedNorm d k p (fun l => partialsSlice l f) :=
  weightedNorm_le_of_orders hd hθ1 fun _ hl =>
    advect_order_bound hv hu hm hp hq htr hs ht hst hf hd hc hθ hS hV hcost hmaj hl hp'

end CriticalNS.Damped
