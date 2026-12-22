module

public import CriticalNS.Transport.DampedFamily
public import CriticalNS.Transport.DampedBounds
import Mathlib.Tactic.Ring

/-!
# 特征公式与阻尼输运的全阶交换方程

先对特征公式证明联合连续的空间光滑性，再沿轨道逐次交换空间偏导。
不要求时间方向上的二阶导数，漂移和阻尼系数也不必有时间导数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Hill Set PDE.Analysis PDE.Analysis.ODE
open scoped ContDiff NNReal

/-- 每个空间偏导与时间、空间变量联合连续。 -/
def SpatiallySmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Vec → E) (I : Set ℝ) : Prop :=
  ∀ n : ℕ, IsSmoothFamilyOn n F I

variable {I : Set ℝ} {a b s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {κ Y G : ℝ → Vec → ℝ}

namespace SpatiallySmooth

theorem slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hF : SpatiallySmooth F I) (ht : t ∈ I) :
    ContDiff ℝ ∞ (F t) :=
  contDiff_infty.mpr fun n => (hF n).contDiff ht

theorem scaled (hY : SpatiallySmooth Y I) (c : ℝ) :
    SpatiallySmooth (fun r x => c * Y r x) I :=
  fun n => (hY n).const_smul c

theorem mul (hY : SpatiallySmooth Y I) (hG : SpatiallySmooth G I) :
    SpatiallySmooth (fun r => Y r * G r) I :=
  fun n => IsSmoothFamilyOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) (hY n) (hG n)

theorem sub (hY : SpatiallySmooth Y I) (hG : SpatiallySmooth G I) :
    SpatiallySmooth (fun r => Y r - G r) I :=
  fun n => (hY n).sub (hG n)

theorem sum {ι : Type} {S : Finset ι} {Z : ι → ℝ → Vec → ℝ}
    (hZ : ∀ j ∈ S, SpatiallySmooth (Z j) I) :
    SpatiallySmooth (fun r => ∑ j ∈ S, Z j r) I := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => isSmoothFamilyOn_const contDiff_const
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact fun n => (hZ j (Finset.mem_insert_self _ _) n).add
      (ih (fun i hi => hZ i (Finset.mem_insert_of_mem hi)) n)

theorem coord (hu : SpatiallySmooth u I) (j : Axis) :
    SpatiallySmooth (fun r x => u r x j) I :=
  fun n => IsSmoothFamilyOn.clm_comp (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (hu n)

theorem step (hY : SpatiallySmooth Y I) (w : ℝ) (i : Axis) :
    SpatiallySmooth (fun r => Damped.step w i (Y r)) I := by
  intro n
  have hF := (isSmoothFamilyOn_succ_iff.mp (hY (n+1))).2.2
  exact (IsSmoothFamilyOn.clm_comp (ContinuousLinearMap.apply ℝ ℝ (axis i)) hF).const_smul w

theorem jet (hY : SpatiallySmooth Y I) (w : ℝ) (l : List Axis) :
    SpatiallySmooth (fun r => Damped.jet w l (Y r)) I := by
  induction l with
  | nil => exact hY
  | cons i l ih => exact ih.step w i

theorem remainder (hu : SpatiallySmooth u I) (hκ : SpatiallySmooth κ I)
    (hY : SpatiallySmooth Y I) (w : ℝ) (l : List Axis) :
    SpatiallySmooth (fun r => Damped.remainder w (u r) (κ r) (Y r) l) I := by
  induction l with
  | nil => exact fun _ => isSmoothFamilyOn_const contDiff_const
  | cons i l ih =>
    refine ((ih.step w i).sub ((hκ.step w i).mul (hY.jet w l))).sub ?_
    exact sum (S := Finset.univ)
      (Z := fun j r => Damped.step 1 i (fun y => u r y j) * Damped.jet w (j :: l) (Y r))
      fun j _ => ((hu.coord j).step 1 i).mul (hY.jet w (j :: l))

end SpatiallySmooth


/-- 轨道从时刻 s 的 x 出发，t 为终点。 -/
def attenuation (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (x : Vec) : ℝ :=
  Real.exp (-(∫ r in s..t, κ r (flowOn u a b r s x)))

/-- 欧氏空间的特征公式，与 flowOn 采用相同的时刻顺序。 -/
def transport (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ)
    (f : Vec → ℝ) (x : Vec) : ℝ :=
  let y := flowOn u a b s t x
  attenuation u κ a b t s y * f y

theorem transport_flow (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (f : Vec → ℝ) (x : Vec) :
    transport u κ a b t s f (flowOn u a b t s x) = attenuation u κ a b t s x * f x := by
  simp only [transport, hv.flowOn_flowOn_self ht hs]

theorem transport_self (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (hs : s ∈ Icc a b) (f : Vec → ℝ) : transport u κ a b s s f = f := by
  funext x
  simp [transport, attenuation, hv.flowOn_self hs]

theorem smooth_attenuation (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) :
    SpatiallySmooth (fun t => attenuation u κ a b t s) (Icc a b) := by
  intro n
  have hI := smooth_primitive ((hκ n).comp (hv.isSmoothFamilyOn_flowOn (hu n) hs)) hs
  have hE : IsSmoothFamilyOn n (fun _ => Real.exp) (Icc a b) :=
    isSmoothFamilyOn_const Real.contDiff_exp
  exact (hE.comp (hI.const_smul (-1))).congr fun t _ => by
    funext x
    simp only [attenuation, neg_smul, one_smul]

theorem smooth_transport (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) :
    SpatiallySmooth (fun t => transport u κ a b t s f) (Icc a b) := by
  have hF : SpatiallySmooth (fun _ => f) (Icc a b) :=
    fun n => isSmoothFamilyOn_const (contDiff_infty.mp hf n)
  have h := (smooth_attenuation hv hu hκ hs).mul hF
  exact fun n => (h n).comp (smooth_flow_initial hv (hu n) hs)

theorem transport_deriv (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (hs : s ∈ Icc a b) (f : Vec → ℝ) (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => transport u κ a b r s f (flowOn u a b r s x))
      (-(κ t (flowOn u a b t s x) * transport u κ a b t s f (flowOn u a b t s x)))
      (Icc a b) t := by
  have h : ContinuousOn (fun r => κ r (flowOn u a b r s x)) (Icc a b) :=
    hκ.comp (continuousOn_id.prodMk (hv.continuousOn_flowOn_time hs x))
      fun r hr => ⟨hr, mem_univ _⟩
  have hd := (((primitive_deriv h hs ht).neg).exp).mul_const (f x)
  refine (hd.congr_of_mem (fun r hr => transport_flow hv κ hr hs f x) ht).congr_deriv ?_
  rw [transport_flow hv κ ht hs, attenuation, Pi.neg_apply]
  ring

theorem axes_sum (v : Vec) : (∑ i, v i • axis i) = v := by
  ext i
  change (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (∑ j, v j • axis j) = v i
  rw [map_sum]
  change ∑ j, (v j • axis j) i = v i
  simp [PiLp.smul_apply, axis_apply]

theorem coordinate_contraction {v : Vec → Vec} {D : Vec →L[ℝ] Vec}
    {x : Vec} (hv : HasFDerivAt v D x) (g : Vec → ℝ) (w : ℝ) (i : Axis) :
    w * fderiv ℝ g x (D (axis i)) =
      ∑ j, step 1 i (fun y => v y j) x * step w j g x := by
  have hcoord (j : Axis) : step 1 i (fun y => v y j) x = D (axis i) j := by
    change 1 * fderiv ℝ ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ) ∘ v) x (axis i) = _
    rw [one_mul, (((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).hasFDerivAt).comp x hv).fderiv]
    rfl
  conv_lhs => rw [← axes_sum (D (axis i)), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hcoord, map_smul, smul_eq_mul, step]
  ring

/-- 单次物质交换。选择缩放偏导后，漂移只出现无权重的一阶导数。 -/
theorem material_step (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (hs : s ∈ Icc a b)
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt
      (fun z => Y z (flowOn u a b z s x)) (G r (flowOn u a b r s x)) (Icc a b) r)
    (w : ℝ) (i : Axis) (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => step w i (Y r) (flowOn u a b r s x))
      (step w i (G t) (flowOn u a b t s x) -
        ∑ j, step 1 i (fun y => u t y j) (flowOn u a b t s x) *
          step w j (Y t) (flowOn u a b t s x)) (Icc a b) t := by
  have hd := material_fderiv hv (hu 1) hs (hG 1)
    (fun _ hr => (hY.slice hr).differentiable (by simp)) heq x ht
  have h := (hd.clm_apply (hasDerivWithinAt_const t (Icc a b) (axis i))).const_mul w
  refine h.congr_deriv ?_
  rw [map_zero, add_zero, sub_apply, ContinuousLinearMap.comp_apply, mul_sub,
    coordinate_contraction (hv.hasFDerivAt _ ht _)]
  rfl


/-- 零阶的特征方程蕴含每一个有序偏导的显式方程。 -/
theorem jet_equation (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hY : SpatiallySmooth Y (Icc a b))
    (hs : s ∈ Icc a b)
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt
      (fun z => Y z (flowOn u a b z s x))
      (-(κ r (flowOn u a b r s x) * Y r (flowOn u a b r s x))) (Icc a b) r)
    (w : ℝ) (l : List Axis) (x : Vec) :
    JetEquation u κ Y (fun r => flowOn u a b r s x) w l (Icc a b) := by
  induction l generalizing x with
  | nil =>
    intro t ht
    simp only [remainder, jet_nil, Pi.zero_apply, zero_sub]
    exact heq _ _ ht
  | cons i l ih =>
    intro t ht
    let R (r : ℝ) := remainder w (u r) (κ r) (Y r) l
    let Z (r : ℝ) := jet w l (Y r)
    have hR : SpatiallySmooth R (Icc a b) := hu.remainder hκ hY w l
    have hZ : SpatiallySmooth Z (Icc a b) := hY.jet w l
    have hd := material_step hv hu hZ (hR.sub (hκ.mul hZ)) hs ih w i x ht
    refine hd.congr_deriv ?_
    have hK : ContDiff ℝ ∞ (κ t * Z t) := (hκ.slice ht).mul (hZ.slice ht)
    have hsub : step w i (R t - κ t * Z t) =
        step w i (R t) - step w i (κ t * Z t) := jet_sub (hR.slice ht) hK w [i]
    rw [hsub, step_mul (hκ.slice ht) (hZ.slice ht), remainder]
    simp only [jet_cons, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, R, Z]
    ring

/-- 对特征公式直接获得全阶方程，无须另外假定解的时空可微性。 -/
theorem transport_jet_equation (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : ℝ) (l : List Axis) (x : Vec) :
    JetEquation u κ (fun r => transport u κ a b r s f) (fun r => flowOn u a b r s x)
      w l (Icc a b) :=
  jet_equation hv hu hκ (smooth_transport hv hu hκ hs hf) hs
    (fun x _ ht => transport_deriv hv.isLipschitzFieldOn (hκ 0).continuousOn hs f x ht) w l x


/-- 由显式特征公式得到加权局部估计。右侧只需初值在起点的各阶偏导上界。
保留原时间区间，允许在其内部的任意两个时刻间作比较。 -/
theorem transport_estimate {c θ d A : ℝ} {S V : ℕ → ℝ} {k : ℕ} {m : ℝ → Vec → ℝ}
    {f : Vec → ℝ} (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hf : ContDiff ℝ ∞ f)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (x : Vec)
    (hmaj : ∀ r ∈ Icc s t, MajorizedAt d k S V (u r) (m r) (flowOn u a b r s x))
    (hA : ∀ p : List Axis, p.length ≤ k → |jet (θ * d) p f x| ≤ A)
    {l : List Axis} (hl : l.length ≤ k) :
    Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (flowOn u a b r s x)) *
      |jet (θ * d) l (transport u (fun r y => c * m r y) a b t s f) (flowOn u a b t s x)| ≤ A := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hY := smooth_transport hv hu (hm.scaled c) hs hf
  have hX := (hm 0).comp (hv.isSmoothFamilyOn_flowOn (hu 0) hs)
  refine characteristic_estimate (u := u) (X := fun r => flowOn u a b r s x)
    (Y := fun r => transport u (fun r y => c * m r y) a b r s f)
    hst hc hθ hS hV (fun _ hr => hu.slice (hsub hr)) (fun _ hr => hm.slice (hsub hr))
    (fun _ hr => hY.slice (hsub hr)) ((continuousOn_slice hX x).mono hsub) hmaj ?_ ?_ hl
  · intro p _ r hr
    exact (transport_jet_equation hv hu (hm.scaled c) hs hf (θ * d) p x r
      (hsub hr)).mono hsub
  · intro p hp
    rw [transport_self hv.isLipschitzFieldOn _ hs, hv.isLipschitzFieldOn.flowOn_self hs]
    exact hA p hp

end CriticalNS.Damped
