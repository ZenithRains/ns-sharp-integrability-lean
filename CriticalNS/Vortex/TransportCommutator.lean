module

public import CriticalNS.Vortex.TransportTime

/-! 第三节。任意加权空间偏导下的 Duhamel 公式和扩散交换子。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set Filter PDE.Analysis PDE.Analysis.ODE
open scoped ContDiff NNReal Topology

variable {a b r s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {κ Y G : ℝ → Vec → ℝ}

/-- 直接对空间偏导后的中间时刻恒等式积分。三个时刻可处于闭区间的端点。 -/
theorem transport_duhamel (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r)
    (w : ℝ) (l : List Axis) (x : Vec) :
    jet w l (Y t) x - jet w l (transport u κ a b t s (Y s)) x =
      ∫ r in s..t, jet w l (transport u κ a b t r (generator u κ r (Y r) + G r)) x := by
  let Z (r : ℝ) := transport u κ a b t r (Y r)
  let H (r : ℝ) := transport u κ a b t r (generator u κ r (Y r) + G r)
  have hZ : SpatiallySmooth Z (Icc a b) := smooth_transport_initial hv hu hκ ht hY
  have hH : SpatiallySmooth H (Icc a b) :=
    smooth_transport_initial hv hu hκ ht (fun n => (hu.generator hκ hY n).add (hG n))
  have he (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun z => jet w l (Z z) x) (jet w l (H r) x) (Icc a b) r :=
    time_deriv_jet hZ hH (fun y _ hq =>
      transport_initial_varying hv.isLipschitzFieldOn (hκ 0).continuousOn ht hq
        (hY 1) (fun p => heq p _ hq) y) w l x hr
  have hsub := uIcc_subset_Icc hs ht
  have hint : IntervalIntegrable (fun r => jet w l (H r) x) MeasureTheory.volume s t :=
    ((continuousOn_slice (hH.jet w l 0) x).mono hsub).intervalIntegrable
  have hf := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((continuousOn_slice (hZ.jet w l 0) x).mono hsub) (f' := fun r => jet w l (H r) x)
    (fun r hr => (((he r (hsub (mem_Icc_of_Ioo hr))).mono hsub).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt) hint
  simpa only [Z, H, transport_self hv.isLipschitzFieldOn κ ht] using hf.symm

/-- 三维欧氏拉普拉斯，用已有有序偏导表示。 -/
def laplace (f : Vec → ℝ) : Vec → ℝ :=
  ∑ i : Axis, jet 1 [i, i] f

theorem SpatiallySmooth.laplace (hY : SpatiallySmooth Y (Icc a b)) :
    SpatiallySmooth (fun r => Damped.laplace (Y r)) (Icc a b) :=
  SpatiallySmooth.sum (S := Finset.univ)
    (Z := fun i r => Damped.jet 1 [i, i] (Y r)) fun i _ => hY.jet 1 [i, i]

theorem time_deriv_laplace (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r)
    (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => laplace (Y r) x) (laplace (G t) x) (Icc a b) t := by
  simp only [laplace, Finset.sum_apply]
  exact HasDerivWithinAt.fun_sum fun i _ => time_deriv_jet hY hG heq 1 [i, i] x ht

theorem laplace_neg {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) : laplace (-f) = -laplace f := by
  unfold laplace
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [Pi.neg_def] using jet_const_mul hf 1 [i, i] (-1)

/-- 空间有序偏导作用于 [Δ, U(t,s)] 的精确积分公式。
右端使用 [B, Δ]，保留初值和终值时刻。 -/
theorem transport_laplace_commutator (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : ℝ) (l : List Axis) (x : Vec) :
    jet w l (laplace (transport u κ a b t s f)) x -
        jet w l (transport u κ a b t s (laplace f)) x =
      ∫ r in s..t, jet w l (transport u κ a b t r
        (generator u κ r (laplace (transport u κ a b r s f)) -
          laplace (generator u κ r (transport u κ a b r s f)))) x := by
  let Z (r : ℝ) := transport u κ a b r s f
  let H (r : ℝ) := generator u κ r (Z r)
  have hZ : SpatiallySmooth Z (Icc a b) := smooth_transport hv hu hκ hs hf
  have hH : SpatiallySmooth H (Icc a b) := hu.generator hκ hZ
  have hn {F : ℝ → Vec → ℝ} (h : SpatiallySmooth F (Icc a b)) :
      SpatiallySmooth (fun r => -(F r)) (Icc a b) := by
    intro n
    refine (h.scaled (-1) n).congr fun _ _ => ?_
    funext y
    simp
  have hd (y : Vec) (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun z => laplace (Z z) y) (-(laplace (H r)) y) (Icc a b) r := by
    have h := time_deriv_laplace hZ (hn hH) (fun q _ hq =>
      transport_final hv hu hκ hq hs hf q) y hr
    rwa [laplace_neg (hH.slice hr)] at h
  have he := transport_duhamel hv hu hκ ht hs hZ.laplace (hn hH.laplace) hd w l x
  simpa only [Z, H, transport_self hv.isLipschitzFieldOn κ hs, sub_eq_add_neg] using he

end CriticalNS.Damped
