module

public import CriticalNS.Transport.DampedTransport
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-! 第三节。阻尼输运双时刻导数，时间区间保留两端。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set Filter PDE.Analysis PDE.Analysis.ODE
open scoped ContDiff NNReal Topology

variable {I : Set ℝ} {a b r s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec} {κ : ℝ → Vec → ℝ}

section Chain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 标量值空间平均值定理，显式保留中间点与基点的距离。 -/
private theorem exists_spatial_slope {f : E → ℝ} (hf : Differentiable ℝ f) (x y : E) :
    ∃ z : E, ‖z - x‖ ≤ ‖y - x‖ ∧ f y - f x = fderiv ℝ f z (y - x) := by
  let g (r : ℝ) := x + r • (y - x)
  have hg (r : ℝ) : HasDerivAt g (y - x) r := by
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const (y - x)).const_add x)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun r => f (g r))
    (fun r => fderiv ℝ f (g r) (y - x)) zero_lt_one
    (hf.continuous.comp (show Continuous g by unfold g; fun_prop)).continuousOn
    (fun r _ => (hf (g r)).hasFDerivAt.comp_hasDerivAt r (hg r))
  refine ⟨g c, ?_, ?_⟩
  · rw [show g c - x = c • (y - x) by simp [g], norm_smul, Real.norm_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hc.2.le
  · simpa only [g, one_smul, zero_smul, add_sub_cancel, add_zero, sub_zero, div_one] using he.symm

/-- 仅对空间作一次微分，时间参数可只连续。 -/
theorem spatial_motion {Y : ℝ → E → ℝ} (hY : IsSmoothFamilyOn 1 Y I)
    {γ : ℝ → E} {v : E} (hγ : HasDerivWithinAt γ v I t) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => Y r (γ r) - Y r (γ t))
      (fderiv ℝ (Y t) (γ t) v) I t := by
  have h₁ := isSmoothFamilyOn_succ_iff.mp hY
  have hex (r : ℝ) : ∃ z : E, r ∈ I → ‖z - γ t‖ ≤ ‖γ r - γ t‖ ∧
      Y r (γ r) - Y r (γ t) = fderiv ℝ (Y r) z (γ r - γ t) := by
    by_cases hr : r ∈ I
    · obtain ⟨z, h⟩ := exists_spatial_slope (h₁.1 r hr) (γ t) (γ r)
      exact ⟨z, fun _ => h⟩
    · exact ⟨γ t, fun h => (hr h).elim⟩
  choose z hz using hex
  have hlim : Tendsto z (𝓝[I] t) (𝓝 (γ t)) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun r hr => (hz r hr).1) ?_
    simpa only [sub_self, norm_zero] using
      (hγ.continuousWithinAt.tendsto.sub (tendsto_const_nhds (x := γ t))).norm
  have hp : Tendsto (fun r => (r, z r)) (𝓝[I] t) (𝓝[I ×ˢ univ] (t, γ t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim,
        eventually_mem_nhdsWithin.mono fun _ hr => ⟨hr, mem_univ _⟩⟩
  have hd := (h₁.2.2.continuousOn (t, γ t) ⟨ht, mem_univ _⟩).tendsto.comp hp
  have hA : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  rw [hasDerivWithinAt_iff_tendsto_slope] at hγ ⊢
  refine ((hA.tendsto _).comp
    ((hd.mono_left (nhdsWithin_mono t sdiff_subset)).prodMk_nhds hγ)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  change fderiv ℝ (Y r) (z r) (slope γ t r) = _
  simp only [slope_def_module, sub_self, sub_zero, (hz r hr.1).2, map_smul]

end Chain

/-- 终点时刻固定后的回溯表达。积分下限固定为 t，便于对 s 求导。 -/
theorem transport_backward (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (f : Vec → ℝ) (x : Vec) :
    transport u κ a b t s f x =
      Real.exp (∫ z in t..s, κ z (flowOn u a b z t x)) * f (flowOn u a b s t x) := by
  unfold transport attenuation
  dsimp only
  rw [← intervalIntegral.integral_symm]
  congr 2
  exact intervalIntegral.integral_congr fun z hz => by
    rw [hv.flowOn_flowOn (uIcc_subset_Icc ht hs hz) hs ht]

/-- 从 s 经 r 到 t。无需对三个时刻排序。 -/
theorem transport_comp (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (f : Vec → ℝ) :
    transport u κ a b t r (transport u κ a b r s f) = transport u κ a b t s f := by
  funext x
  have hc : ContinuousOn (fun z => κ z (flowOn u a b z t x)) (Icc a b) :=
    hκ.comp (continuousOn_id.prodMk (hv.continuousOn_flowOn_time ht x))
      fun _ hz => ⟨hz, mem_univ _⟩
  have hi : (∫ z in r..s, κ z (flowOn u a b z r (flowOn u a b r t x))) =
      ∫ z in r..s, κ z (flowOn u a b z t x) :=
    intervalIntegral.integral_congr fun z hz => by
      rw [hv.flowOn_flowOn (uIcc_subset_Icc hr hs hz) hr ht]
  rw [transport_backward hv κ ht hr, transport_backward hv κ hr hs,
    transport_backward hv κ ht hs, hv.flowOn_flowOn hs hr ht, hi, ← mul_assoc, ← Real.exp_add,
    intervalIntegral.integral_add_adjacent_intervals
      (hc.mono (uIcc_subset_Icc ht hr)).intervalIntegrable
      (hc.mono (uIcc_subset_Icc hr hs)).intervalIntegrable]

/-- 生成元 B(t)f = Df[u] + κf。 -/
def generator (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (t : ℝ) (f : Vec → ℝ) (x : Vec) : ℝ :=
  fderiv ℝ f x (u t x) + κ t x * f x

/-- 固定终点，允许输入随起点时刻变化。时间可导性只在所考察的时刻需要。 -/
theorem transport_initial_varying (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) {Y : ℝ → Vec → ℝ} {G : Vec → ℝ}
    (hY : IsSmoothFamilyOn 1 Y (Icc a b))
    (heq : ∀ x, HasDerivWithinAt (fun r => Y r x) (G x) (Icc a b) s) (x : Vec) :
    HasDerivWithinAt (fun r => transport u κ a b t r (Y r) x)
      (transport u κ a b t s (generator u κ s (Y s) + G) x) (Icc a b) s := by
  have hc : ContinuousOn (fun z => κ z (flowOn u a b z t x)) (Icc a b) :=
    hκ.comp (continuousOn_id.prodMk (hv.continuousOn_flowOn_time ht x))
      fun _ hz => ⟨hz, mem_univ _⟩
  have h := (spatial_motion hY (hv.hasDerivWithinAt_flowOn hs ht x) hs).add
    (heq (flowOn u a b s t x))
  have hd := ((primitive_deriv hc ht hs).exp).mul h
  refine (hd.congr_of_mem (fun r hr => ?_) hs).congr_deriv ?_
  · rw [transport_backward hv κ ht hr]
    simp only [Pi.mul_apply, Pi.add_apply, sub_add_cancel]
  · rw [transport_backward hv κ ht hs]
    simp only [generator, Pi.add_apply, sub_add_cancel]
    ring

theorem transport_initial (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ 1 f) (x : Vec) :
    HasDerivWithinAt (fun r => transport u κ a b t r f x)
      (transport u κ a b t s (generator u κ s f) x) (Icc a b) s := by
  have hY : IsSmoothFamilyOn 1 (fun _ => f) (Icc a b) := isSmoothFamilyOn_const hf
  simpa only [add_zero] using transport_initial_varying hv hκ ht hs (G := 0) hY
    (fun y => hasDerivWithinAt_const s _ (f y)) x

/-- 将轨道导数移回固定点。空间只用一阶联合连续导数。 -/
theorem fixed_deriv_of_material (hv : IsLipschitzFieldOn u a b K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {Y : ℝ → Vec → ℝ} {G : Vec → ℝ}
    (hY : IsSmoothFamilyOn 1 Y (Icc a b))
    (heq : ∀ y, HasDerivWithinAt (fun r => Y r (flowOn u a b r s y))
      (G (flowOn u a b t s y)) (Icc a b) t) (x : Vec) :
    HasDerivWithinAt (fun r => Y r x) (G x - fderiv ℝ (Y t) x (u t x)) (Icc a b) t := by
  have h := (heq (flowOn u a b s t x)).sub
    (spatial_motion hY (hv.hasDerivWithinAt_flowOn ht hs (flowOn u a b s t x)) ht)
  rw [hv.flowOn_flowOn_self hs ht] at h
  exact h.congr_of_mem (fun _ _ => by simp) ht

/-- 固定起点的欧拉时间导数，由物质方程和一阶空间正则性推出。 -/
theorem transport_final (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) (x : Vec) :
    HasDerivWithinAt (fun r => transport u κ a b r s f x)
      (-(generator u κ t (transport u κ a b t s f) x)) (Icc a b) t := by
  have h := fixed_deriv_of_material hv.isLipschitzFieldOn hs ht
    (G := fun y => -(κ t y * transport u κ a b t s f y))
    (smooth_transport hv hu hκ hs hf 1)
    (fun y => transport_deriv hv.isLipschitzFieldOn (hκ 0).continuousOn hs f y ht) x
  exact h.congr_deriv (by unfold generator; ring)

variable {Y G : ℝ → Vec → ℝ}

theorem SpatiallySmooth.generator (hu : SpatiallySmooth u I) (hκ : SpatiallySmooth κ I)
    (hY : SpatiallySmooth Y I) :
    SpatiallySmooth (fun r => Damped.generator u κ r (Y r)) I := by
  intro n
  have hD := (isSmoothFamilyOn_succ_iff.mp (hY (n + 1))).2.2
  exact (IsSmoothFamilyOn.bilinear (ContinuousLinearMap.apply ℝ ℝ) (hu n) hD).add
    (hκ.mul hY n)

/-- 固定终点的回溯族。输入允许随初值时刻变化。 -/
theorem smooth_transport_initial (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hY : SpatiallySmooth Y (Icc a b)) :
    SpatiallySmooth (fun s => transport u κ a b t s (Y s)) (Icc a b) := by
  intro n
  have hX := hv.isSmoothFamilyOn_flowOn (hu n) ht
  have hI := smooth_primitive ((hκ n).comp hX) ht
  have hE : IsSmoothFamilyOn n (fun _ => Real.exp) (Icc a b) :=
    isSmoothFamilyOn_const Real.contDiff_exp
  refine (IsSmoothFamilyOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) (hE.comp hI)
    ((hY n).comp hX)).congr fun s hs => ?_
  exact funext fun x => (transport_backward hv.isLipschitzFieldOn κ ht hs (Y s) x).symm

/-- 固定点时间导数与任意有序加权偏导交换。 -/
theorem time_deriv_jet (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r)
    (w : ℝ) (l : List Axis) (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => jet w l (Y r) x) (jet w l (G t) x) (Icc a b) t := by
  induction l generalizing t x with
  | nil => exact heq x t ht
  | cons i l ih =>
    have hd := time_deriv_fderiv (H := fun r => jet w l (Y r)) (hG.jet w l 1)
      (fun _ hr => ((hY.jet w l).slice hr).differentiable (by simp))
      (fun y _ hr => ih y hr) ht x
    have h := (hd.clm_apply (hasDerivWithinAt_const t (Icc a b) (Hill.axis i))).const_mul w
    exact h.congr_deriv (by rw [map_zero, add_zero]; rfl)

/-- 每个有序空间偏导的时间差商，在任意空间紧集和整个时间区间上一致收敛。
取有限组空间偏导时只需取各自 δ 的最小值。 -/
def UniformTimeDerivativeOn (Y G : ℝ → Vec → ℝ) (I : Set ℝ) : Prop :=
  ∀ (w : ℝ) (l : List Axis) (S : Set Vec), IsCompact S → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ I, ∀ t ∈ I, |r - t| < δ → ∀ x ∈ S,
      |jet w l (Y r) x - jet w l (Y t) x - (r - t) * jet w l (G t) x| ≤ ε * |r - t|

theorem uniform_time_derivative (hY : SpatiallySmooth Y (Icc a b))
    (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r) :
    UniformTimeDerivativeOn Y G (Icc a b) := by
  intro w l S hS ε hε
  have hc := (isCompact_Icc (a := a) (b := b)).prod hS
  have hU := hc.uniformContinuousOn_of_continuous
    ((hG.jet w l 0).continuousOn.mono (Set.prod_mono subset_rfl (subset_univ S)))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  refine ⟨δ, hδ, fun r hr t ht hrt x hx => ?_⟩
  let F (z : ℝ) := jet w l (Y z) x - jet w l (Y t) x - (z - t) * jet w l (G t) x
  let D (z : ℝ) := jet w l (G z) x - jet w l (G t) x
  have hD (z : ℝ) (hz : z ∈ uIcc r t) : HasDerivWithinAt F (D z) (uIcc r t) z := by
    have h₁ := ((time_deriv_jet hY hG heq w l x (uIcc_subset_Icc hr ht hz)).mono
      (uIcc_subset_Icc hr ht)).sub_const (jet w l (Y t) x)
    have h₂ := (((hasDerivAt_id' z).sub_const t).mul_const
      (jet w l (G t) x)).hasDerivWithinAt (s := uIcc r t)
    rw [one_mul] at h₂
    exact h₁.sub h₂
  have hb (z : ℝ) (hz : z ∈ uIcc r t) : ‖D z‖ ≤ ε := by
    have hzt : dist z t < δ := (Real.dist_le_of_mem_uIcc hz right_mem_uIcc).trans_lt
      (by rwa [Real.dist_eq])
    have hh := h (z, x) ⟨uIcc_subset_Icc hr ht hz, hx⟩ (t, x) ⟨ht, hx⟩
      (by simpa only [Prod.dist_eq, dist_self] using (max_lt hzt hδ))
    exact le_of_lt (by rw [← dist_eq_norm]; exact hh)
  have hB := (convex_uIcc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hb right_mem_uIcc left_mem_uIcc
  simpa only [F, sub_self, zero_mul, sub_zero, Real.norm_eq_abs] using hB

/-- 作用于随时间变化的光滑初值，在每个空间 Cᵏ 范数下有 ∂ₛU = UB。 -/
theorem transport_initial_uniform (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r) :
    UniformTimeDerivativeOn (fun s => transport u κ a b t s (Y s))
      (fun s => transport u κ a b t s (generator u κ s (Y s) + G s)) (Icc a b) := by
  have h₁ := smooth_transport_initial hv hu hκ ht hY
  have h₂ := smooth_transport_initial hv hu hκ ht
    (Y := fun s => generator u κ s (Y s) + G s)
    (fun n => (hu.generator hκ hY n).add (hG n))
  exact uniform_time_derivative h₁ h₂ fun x _ hs =>
    transport_initial_varying hv.isLipschitzFieldOn (hκ 0).continuousOn ht hs
      (hY 1) (fun y => heq y _ hs) x

/-- 在每个空间 Cᵏ 范数下有 ∂ₜU = −BU。 -/
theorem transport_final_uniform (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) :
    UniformTimeDerivativeOn (fun t => transport u κ a b t s f)
      (fun t => -(generator u κ t (transport u κ a b t s f))) (Icc a b) := by
  have hY := smooth_transport hv hu hκ hs hf
  refine uniform_time_derivative hY ?_ fun x _ ht => transport_final hv hu hκ ht hs hf x
  intro n
  refine ((hu.generator hκ hY).scaled (-1) n).congr fun _ _ => ?_
  funext x
  simp

end CriticalNS.Damped
