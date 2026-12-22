module

public import CriticalNS.Transport.DampedTransport
public import CriticalNS.Transport.AtlasFlow
public import CriticalNS.Foundation.ListPartials
public import CriticalNS.Transport.ScaledAverage
import Mathlib.Tactic.Ring

/-!
# 周期阻尼输运

算子定义于所有给定代表元的速度切片。周期漂移和包络保证提升到欧氏空间
以后特征公式成立，故每个环面偏导都能应用单轨道估计。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart Flow Fourier Set PDE.Analysis PDE.Analysis.ODE
open scoped ContDiff NNReal

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {κ m : ℝ → Vec → ℝ} {f : Slice}

/-- 在给定时间集合内具有整数平移周期。 -/
def PeriodicOn {E : Type} (F : ℝ → Vec → E) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, ∀ x j, F r (x + lattice j) = F r x

theorem PeriodicOn.scaled (hm : PeriodicOn m (Icc a b)) (c : ℝ) :
    PeriodicOn (fun r x => c * m r x) (Icc a b) := by
  intro r hr x j
  exact congrArg (c * ·) (hm r hr x j)

/-- 时刻 t 的位置所对应的阻尼乘子，回溯至时刻 s 计算。 -/
def weight (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (y : Torus) : ℝ :=
  attenuation u κ a b t s (rep (torusFlow u a b s t y))

/-- 逐分量定义的正向解算子。 -/
def advect (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (f : Slice) : Slice :=
  weight u κ a b t s • (f ∘ torusFlow u a b s t)

theorem advect_apply (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ)
    (a b t s : ℝ) (f : Slice) (x : Torus) :
    advect u κ a b t s f x = weight u κ a b t s x • f (torusFlow u a b s t x) := rfl

theorem advect_sub (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (f g : Slice) :
    advect u κ a b t s (f - g) = advect u κ a b t s f - advect u κ a b t s g := by
  funext x
  rw [advect_apply, Pi.sub_apply, Pi.sub_apply, advect_apply, advect_apply, smul_sub]

theorem advect_self (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (hs : s ∈ Icc a b) (f : Slice) : advect u κ a b s s f = f := by
  funext x
  simp [advect, weight, attenuation, torusFlow_self hv hs]

theorem weight_le_one (hst : s ≤ t) (hn : ∀ r ∈ Icc s t, ∀ x, 0 ≤ κ r x)
    (u : ℝ → Vec → Vec) (a b : ℝ) (y : Torus) :
    ‖weight u κ a b t s y‖ ≤ 1 := by
  rw [weight, attenuation, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hst fun r hr => hn r hr _

theorem periodic_attenuation (hv : IsLipschitzFieldOn u a b K)
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Vec) (j : Index) :
    attenuation u κ a b t s (x + lattice j) = attenuation u κ a b t s x := by
  unfold attenuation
  congr 2
  refine intervalIntegral.integral_congr (fun r hr => ?_)
  have hr' := uIcc_subset_Icc hs ht hr
  rw [flowOn_add_of_periodic hv (fun z hz y => hp z hz y j) hs hr', hq r hr']

theorem weight_wrap (hv : IsLipschitzFieldOn u a b K)
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Vec) :
    weight u κ a b t s (wrap x) = attenuation u κ a b t s (flowOn u a b s t x) := by
  rw [weight, torusFlow_wrap hv hp ht hs, periodic_rep (periodic_attenuation hv hp hq hs ht)]

theorem smooth_weight (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn κ (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    SmoothScalar (weight u κ a b t s) :=
  contDiff_of_lift (weight_wrap hv.isLipschitzFieldOn hp hq hs ht)
    (((smooth_attenuation hv hu hκ hs).slice ht).comp
      (contDiff_infty.mpr fun n => hv.contDiff_flowOn_of_family (hu n) hs ht))

theorem advect_wrap (hv : IsLipschitzFieldOn u a b K)
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (f : Slice) (i : Axis) (x : Vec) :
    advect u κ a b t s f (wrap x) i =
      transport u κ a b t s (fun y => f (wrap y) i) x := by
  simp only [advect_apply, PiLp.smul_apply, smul_eq_mul,
    weight_wrap hv hp hq hs ht, torusFlow_wrap hv hp ht hs, transport]

theorem smooth_wrap {f : Torus → ℝ} (hf : SmoothScalar f) : ContDiff ℝ ∞ (f ∘ wrap) :=
  ContDiff.comp (g := fun y => f (project y)) hf PiLp.contDiff_ofLp

theorem smooth_advect (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn κ (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) : SmoothSlice (advect u κ a b t s f) := by
  intro i
  exact contDiff_of_lift (f := fun y => advect u κ a b t s f y i)
    (advect_wrap hv.isLipschitzFieldOn hp hq hs ht f i)
    ((smooth_transport hv hu hκ hs (smooth_wrap (hf i))).slice ht)

/-- 有序偏导与周期提升交换。 -/
theorem jet_wrap {g : Torus → ℝ} {G : Vec → ℝ} (h : ∀ x, g (wrap x) = G x)
    (hG : ContDiff ℝ ∞ G) (w : ℝ) (l : List Axis) (x : Vec) :
    jet w l G x = w ^ l.length * partials l g (wrap x) := by
  have h₁ (p : List Axis) (y : Vec) : partials p g (wrap y) = jet 1 p G y := by
    induction p generalizing y with
    | nil => exact h y
    | cons i p ih =>
      rw [partials_cons, partialX_lift ih ((smooth_jet hG 1 p).differentiable (by simp)),
        jet_cons, step, one_mul]
  rw [h₁]
  simpa only [mul_one] using congrFun (jet_scale hG w 1 l) x

/-- 把逐分量的三角估计提升为向量估计，不损失维数常数。 -/
theorem norm_le_sum_of_coords {ι : Type*} {p : Finset ι} {U : ι → Vec} {z : Vec}
    (h : ∀ i, |z i| ≤ ∑ j ∈ p, |U j i|) : ‖z‖ ≤ ∑ j ∈ p, ‖U j‖ := by
  let B (j : ι) : Vec := WithLp.toLp 2 fun i => |U j i|
  have hB (j : ι) : ‖B j‖ = ‖U j‖ := by
    simp [EuclideanSpace.norm_eq, B]
  have hs (i : Axis) : (∑ j ∈ p, B j) i = ∑ j ∈ p, |U j i| :=
    map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) B p
  calc
    ‖z‖ ≤ ‖∑ j ∈ p, B j‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => ?_))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_le_sq, hs]
      exact (h i).trans (le_abs_self _)
    _ ≤ ∑ j ∈ p, ‖B j‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun j _ => hB j

theorem advect_decay (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (x : Vec)
    (hmaj : ∀ r ∈ Icc s t, MajorizedAt d k S V (u r) (m r) (flowOn u a b r s x))
    {l : List Axis} (hl : l.length ≤ k) :
    Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (flowOn u a b r s x)) *
      (θ * d) ^ l.length * ‖partialsSlice l (advect u (fun r y => c * m r y) a b t s f)
        (torusFlow u a b t s (wrap x))‖ ≤
      ∑ p ∈ words k, (θ * d) ^ p.length * ‖partialsSlice p f (wrap x)‖ := by
  let κ (r : ℝ) (y : Vec) := c * m r y
  let Z := advect u κ a b t s f
  let J := Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (flowOn u a b r s x))
  have hJ : 0 < J := Real.exp_pos _
  let U (p : List Axis) := (θ * d) ^ p.length • partialsSlice p f (wrap x)
  let z := (J * (θ * d) ^ l.length) • partialsSlice l Z (wrap (flowOn u a b t s x))
  have h (i : Axis) : |z i| ≤ ∑ p ∈ words k, |U p i| := by
    let F (y : Vec) := f (wrap y) i
    have hF : ContDiff ℝ ∞ F := smooth_wrap (hf i)
    have hA (p : List Axis) (hpk : p.length ≤ k) :
        |jet (θ * d) p F x| ≤ ∑ j ∈ words k, |U j i| := by
      rw [jet_wrap (g := fun y => f y i) (fun _ => rfl) hF]
      refine le_trans (b := |U p i|) ?_
        (Finset.single_le_sum (fun j _ => abs_nonneg (U j i)) (mem_words.mpr hpk))
      simp only [U, PiLp.smul_apply, smul_eq_mul, partialsSlice_apply]
      exact le_rfl
    have hY := (smooth_transport hv hu (hm.scaled c) hs hF).slice ht
    have hb := transport_estimate hv hu hm hF hs ht hst hc hθ hS hV x hmaj hA hl
    rw [jet_wrap (g := fun y => Z y i)
      (advect_wrap hv.isLipschitzFieldOn hp (hq.scaled c) hs ht f i) hY] at hb
    change |((J * (θ * d) ^ l.length) • partialsSlice l Z (wrap (flowOn u a b t s x))) i| ≤ _
    rw [PiLp.smul_apply, smul_eq_mul, partialsSlice_apply, mul_assoc, abs_mul,
      abs_of_pos hJ]
    exact hb
  have hbound := norm_le_sum_of_coords (U := U) (z := z) h
  rw [torusFlow_wrap hv.isLipschitzFieldOn hp hs ht]
  simpa only [U, z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (mul_nonneg hθ hd) _),
    abs_of_nonneg (mul_nonneg hJ.le (pow_nonneg (mul_nonneg hθ hd) _))] using hbound


theorem MajorizedAt.mono {v : Vec → Vec} {M : Vec → ℝ} {x : Vec}
    (h : MajorizedAt d k S V v M x) {n : ℕ} (hn : n ≤ k) :
    MajorizedAt d n S V v M x :=
  ⟨h.nonneg, fun i p hp => h.envelope i p (hp.trans_le hn),
    fun i j p hp => h.drift i j p (hp.trans_le hn)⟩

/-- 还原长度权重 d。每一阶只使用初值相同或更低阶的导数，零阶常数恰为一。 -/
theorem advect_pointwise (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 < θ)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (hcost : cost c θ S V k ≤ c)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x)
    {l : List Axis} (hl : l.length ≤ k) (y : Torus) :
    d ^ l.length * ‖partialsSlice l (advect u (fun r z => c * m r z) a b t s f)
      (torusFlow u a b t s y)‖ ≤
    θ⁻¹ ^ l.length * ∑ p ∈ words l.length, (θ * d) ^ p.length * ‖partialsSlice p f y‖ := by
  have hdec := advect_decay hv hu hm hp hq hs ht hst hf hd hc hθ.le hS hV (rep y)
    (fun r hr => (hmaj r hr _).mono hl) (l := l) le_rfl
  rw [wrap_rep, mul_assoc] at hdec
  have hc' := (cost_mono hc hθ.le hS hV hl).trans hcost
  have hM : 0 ≤ ∫ r in s..t, m r (flowOn u a b r s (rep y)) :=
    intervalIntegral.integral_nonneg hst fun r hr => (hmaj r hr _).nonneg
  have h' := (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (mul_nonneg hθ.le hd) _)
    (norm_nonneg _)) (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hc') hM))).trans hdec
  have h := mul_le_mul_of_nonneg_left h' (pow_nonneg (inv_pos.mpr hθ).le l.length)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hθ.ne'] at h

end CriticalNS.Damped
