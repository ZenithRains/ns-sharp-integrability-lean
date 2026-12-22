module

public import CriticalNS.Transport.DampedTorus

/-!
# 单位环面上的周期漂移

物理空间周期记为 L。将位置除以 L 时，漂移同时除以 L，时间和阻尼不变。
空间光滑族的导数在一个周期胞上有界，由此得到流存在性所需的有限常数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart Hill CriticalNS.Fourier Set PDE.Analysis PDE.Analysis.ODE
open scoped NNReal ContDiff

variable {a b : ℝ} {I : Set ℝ} {u : ℝ → Vec → Vec}

theorem PeriodicOn.fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hF : PeriodicOn F I) :
    PeriodicOn (fun r => _root_.fderiv ℝ (F r)) I := by
  intro r hr x k
  change _root_.fderiv ℝ (F r) (x + lattice k) = _
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext fun y => hF r hr y k

/-- 这个 K 只用于生成流。最终的带权估计不依赖 K。 -/
theorem exists_C1_periodic (hu : SpatiallySmooth u (Icc a b))
    (hp : PeriodicOn u (Icc a b)) :
    ∃ K : ℝ≥0, IsC1FieldOn u (fun r => fderiv ℝ (u r)) a b K := by
  obtain ⟨M, hM, hbound⟩ := (hu 1).exists_norm_fderiv_le isCompact_Icc subset_rfl
    (isCompact_closedBall (0 : Vec) 1)
  refine ⟨⟨M, hM⟩, (hu 1).continuousOn,
    (isSmoothFamilyOn_succ_iff.mp (hu 1)).2.2.continuousOn,
    fun _ hr x => ((hu.slice hr).differentiable (by simp) x).hasFDerivAt, ?_⟩
  intro r hr x
  change ‖fderiv ℝ (u r) x‖ ≤ M
  rw [← periodic_rep (f := fderiv ℝ (u r)) (hp.fderiv r hr) x]
  exact hbound r hr _ (by simpa [Metric.mem_closedBall] using cube_norm_le (rep_mem (wrap x)))

theorem trace_coord (D : Vec →L[ℝ] Vec) :
    LinearMap.trace ℝ Vec D.toLinearMap = ∑ i, D (axis i) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (PiLp.basisFun 2 ℝ Axis), Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
    rfl

theorem trace_wrap {v : Slice} (hv : SmoothSlice v) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (v ∘ wrap) x).toLinearMap =
      divergenceX v (wrap x) := by
  have hV : ContDiff ℝ ∞ (v ∘ wrap) :=
    ContDiff.comp (g := fun y => v (project y)) hv.contDiff PiLp.contDiff_ofLp
  rw [trace_coord, divergenceX]
  refine Finset.sum_congr rfl fun i _ => ?_
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [partialX_lift (v := P ∘ (v ∘ wrap)) (fun _ => rfl)
      (P.differentiable.comp (hV.differentiable (by simp))),
    (P.hasFDerivAt.comp x (hV.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

/-- 物理漂移对单位位置坐标的作用。 -/
def drift (L : ℝ) (v : Velocity) (r : ℝ) (x : Vec) : Vec :=
  L⁻¹ • v r (wrap x)

theorem periodic_drift (L : ℝ) (v : Velocity) (I : Set ℝ) :
    PeriodicOn (drift L v) I := by
  intro r hr x j
  rw [drift, drift, wrap_shift]

theorem smooth_drift {v : Velocity} (L : ℝ)
    (hv : SpatiallySmooth (fun r => v r ∘ wrap) I) :
    SpatiallySmooth (drift L v) I :=
  fun n => (hv n).const_smul L⁻¹

theorem trace_drift {v : Velocity} {r : ℝ} (L : ℝ) (hv : SmoothSlice (v r)) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (drift L v r) x).toLinearMap =
      L⁻¹ * divergenceX (v r) (wrap x) := by
  have hV : ContDiff ℝ ∞ (v r ∘ wrap) :=
    ContDiff.comp (g := fun y => v r (project y)) hv.contDiff PiLp.contDiff_ofLp
  change LinearMap.trace ℝ Vec (fderiv ℝ (L⁻¹ • (v r ∘ wrap)) x).toLinearMap = _
  rw [fderiv_const_smul (hV.differentiable (by simp) x), ← trace_wrap hv]
  exact (LinearMap.trace ℝ Vec).map_smul L⁻¹ _

theorem C1_drift {v : Velocity} (L : ℝ)
    (hv : SpatiallySmooth (fun r => v r ∘ wrap) (Icc a b))
    (hdiv : ∀ r ∈ Icc a b, ∀ y, divergenceX (v r) y = 0) :
    ∃ K : ℝ≥0, IsC1FieldOn (drift L v) (fun r => fderiv ℝ (drift L v r)) a b K ∧
      ∀ r ∈ Icc a b, ∀ x,
        LinearMap.trace ℝ Vec (fderiv ℝ (drift L v r) x).toLinearMap = 0 := by
  obtain ⟨K, hK⟩ := exists_C1_periodic (smooth_drift L hv) (periodic_drift L v _)
  refine ⟨K, hK, fun r hr x => ?_⟩
  have hsm : SmoothSlice (v r) := fun i =>
    contDiff_of_lift (f := fun y => v r y i) (fun _ => rfl) ((hv.coord i).slice hr)
  rw [trace_drift L hsm, hdiv r hr, mul_zero]


section Sum

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Finset ι}
  {F : ι → ℝ → Vec → E}

/-- 有限和允许空集，故同一接口适用于没有可用长波时的零漂移。 -/
theorem smooth_family_sum (hF : ∀ j ∈ J, SpatiallySmooth (F j) I) :
    SpatiallySmooth (fun r => ∑ j ∈ J, F j r) I := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => isSmoothFamilyOn_const contDiff_const
  | @insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact fun n => (hF j (Finset.mem_insert_self _ _) n).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) n)

omit [NormedSpace ℝ E] in
theorem periodic_family_sum (hF : ∀ j ∈ J, PeriodicOn (F j) I) :
    PeriodicOn (fun r => ∑ j ∈ J, F j r) I := by
  intro r hr x k
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => hF j hj r hr x k

theorem trace_family_sum {v : ι → ℝ → Vec → Vec}
    (hv : ∀ j ∈ J, SpatiallySmooth (v j) I)
    (htr : ∀ j ∈ J, ∀ r ∈ I, ∀ x, LinearMap.trace ℝ Vec
      (fderiv ℝ (v j r) x).toLinearMap = 0)
    (r : ℝ) (hr : r ∈ I) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (∑ j ∈ J, v j r) x).toLinearMap = 0 := by
  rw [fderiv_sum (fun j hj => ((hv j hj).slice hr).differentiable (by simp) x),
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  exact Finset.sum_eq_zero fun j hj => htr j hj r hr x

end Sum

end CriticalNS.Damped
