module

public import Hexagon.DampedKernel
public import Hexagon.DampedSobolev

/-!
# 引理 3.1 在实际粗漂移与卷积包络上的应用

一个欧氏核确定所有常数。有限波长集合允许为空，各个保留波长只需不小于 d。
旧速度只要求在闭时间区间上时空连续、每个切片光滑且散度为零。
含物理长度 d 的导数和在单位环面上取权重 d/L，L¹ 的体积因子为 L³。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Chart Hexagon.Fourier Set MeasureTheory PDE.Analysis.ODE
open scoped ENNReal NNReal

def envelopeCosts (p : ℕ) (R : ℝ) : ℕ → ℝ :=
  bernsteinCosts p (envelopeRadius R) 1

def velocityCosts (p : ℕ) (c : ℝ) : ℕ → ℝ :=
  bernsteinCosts p 2 (comparisonCost p c)

def dampingCoeff (p : ℕ) (c R : ℝ) : ℝ :=
  star (throughSix (envelopeCosts p R)) (throughSix (velocityCosts p c))

theorem envelopeCosts_nonneg (p : ℕ) (R : ℝ) : ∀ j, 0 ≤ envelopeCosts p R j :=
  bernsteinCosts_nonneg p (zero_le_one.trans (one_le_radius R)) zero_le_one

theorem velocityCosts_nonneg (p : ℕ) {c : ℝ} (hc : 0 ≤ c) : ∀ j, 0 ≤ velocityCosts p c j :=
  bernsteinCosts_nonneg p (by norm_num) (comparisonCost_nonneg p hc)

theorem dampingCoeff_ge (p : ℕ) (c R : ℝ) : 1 ≤ dampingCoeff p c R :=
  one_le_star _ _

variable {ι : Type} {L d R c a b s t : ℝ} {p k : ℕ} {W : Vec → ℝ}
  {v : Velocity} {J : Finset ι} {ρ : ι → ℝ}

theorem dampingCoeff_reserve (p : ℕ) (R : ℝ) (hc : 0 ≤ c) (hk : k ≤ 6) :
    dampingCoeff p c R / 2 ≤ dampingCoeff p c R -
      cost (dampingCoeff p c R) (dampingCoeff p c R)⁻¹
        (envelopeCosts p R) (velocityCosts p c) k :=
  star_reserve hk (throughSix_nonneg (envelopeCosts_nonneg p R))
    (throughSix_nonneg (velocityCosts_nonneg p hc))
    (fun _ hj => le_throughSix _ (hj.trans_le hk))
    (fun _ hj => le_throughSix _ (hj.trans_le hk))

/-- 物理速度除以空间周期，以产生单位环面的位置轨道。 -/
def coarseDrift (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) : ℝ → Vec → Vec :=
  bandDrift L J (fun j => velocityBand L (ρ j) v)

def totalEnvelope (W : Vec → ℝ) (L : ℝ) (J : Finset ι) (ρ : ι → ℝ)
    (v : Velocity) : ℝ → Vec → ℝ :=
  bandEnvelope J (fun j => physicalEnvelope W L (ρ j) v)

/-- 使用同一组参数的特征解。参数 d 通过保留波长集合 J 进入。 -/
def evolve (W : Vec → ℝ) (p : ℕ) (c R L : ℝ) (J : Finset ι) (ρ : ι → ℝ)
    (v : Velocity) (a b t s : ℝ) (f : Slice) : Slice :=
  advect (coarseDrift L J ρ v)
    (fun r x => dampingCoeff p c R * totalEnvelope W L J ρ v r x) a b t s f

namespace EuclideanEnvelope

theorem majorized (hw : EuclideanEnvelope W p c R) (hL : 0 < L)
    (hd : 0 < d) (hρ : ∀ j ∈ J, d ≤ ρ j) (v : Velocity) (k : ℕ) (t : ℝ) (x : Vec) :
    MajorizedAt (d / L) k (envelopeCosts p R) (velocityCosts p c)
      (coarseDrift L J ρ v t) (totalEnvelope W L J ρ v t) x := by
  have hr (j : ι) (hj : j ∈ J) := hd.trans_le (hρ j hj)
  have hh (j : ι) (hj : j ∈ J) := div_pos (hr j hj) hL
  let M (j : ι) := physicalEnvelope W L (ρ j) v
  have h := majorized_of_envelopes (M := M) (v := v) (t := t) (p := p)
    hL hd hρ (one_le_radius R) zero_le_one (comparisonCost_nonneg p hw.pos.le)
    (fun j hj => envelope_smooth (hw.finite (hh j hj)) _ _)
    (fun j hj => hw.band_nonneg hL (hr j hj) v t)
    (fun j hj => envelope_band (hw.finite (hh j hj)) (hw.support _) _ _)
    (fun j hj => envelope_slow (hw.finite (hh j hj)) (hr j hj)
      ((finite_bandSymbol (hh j hj)).smooth_vector _).integrable (hw.kernel_slow (hh j hj)))
    (fun j hj => envelope_dominates (hw.finite (hh j hj)) (hr j hj)
      (hh j hj) (hw.kernel_comparison (hh j hj)) (v t)) x k
  rw [one_mul] at h
  exact h

theorem regular (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (hρ : ∀ j ∈ J, 0 < ρ j)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0) :
    SpatiallySmooth (coarseDrift L J ρ v) (Icc a b) ∧
    SpatiallySmooth (totalEnvelope W L J ρ v) (Icc a b) ∧
    PeriodicOn (coarseDrift L J ρ v) (Icc a b) ∧
    PeriodicOn (totalEnvelope W L J ρ v) (Icc a b) ∧
    ∃ K : ℝ≥0, IsC1FieldOn (coarseDrift L J ρ v)
      (fun r => fderiv ℝ (coarseDrift L J ρ v r)) a b K ∧
      ∀ r ∈ Icc a b, ∀ x,
        LinearMap.trace ℝ Vec (fderiv ℝ (coarseDrift L J ρ v r) x).toLinearMap = 0 := by
  refine regular_bands (v := fun j => velocityBand L (ρ j) v)
    (M := fun j => physicalEnvelope W L (ρ j) v) ?_ ?_ ?_ L
  · exact fun j hj => smooth_multiplier_of_continuous
      (finite_bandSymbol (div_pos (hρ j hj) hL)) hv
  · exact fun j hj => hw.band_smooth hL (hρ j hj) hv
  · intro j hj r hr y
    exact congrFun (divergence_multiplier_zero
      (finite_bandSymbol (div_pos (hρ j hj) hL)) (hvsm r hr) (hdiv r hr)) y


/-- 引理 3.1 对实际速度带的一次性实例。常数只依赖正核的三个固定参数和 k，
无需对频带数、区间长度或旧速度的全局 Lipschitz 常数取上界。 -/
theorem evolve_bound (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (hd : 0 < d) (hρ : ∀ j ∈ J, d ≤ ρ j)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hk : k ≤ 6) {q : ℝ≥0∞} (hq : 1 ≤ q) {g : List Axis → Slice}
    (hg : ∀ l : List Axis, l.length ≤ k → MemLp (g l) q dx)
    (hweak : ∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ G : List Axis → Slice, G [] = evolve W p c R L J ρ v a b t s (g []) ∧
      (∀ l : List Axis, l.length ≤ k → MemLp (G l) q dx) ∧
      (∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (G l) (G (j :: l))) ∧
      weightedNorm (d/L) k q G ≤
        (∑ j ∈ Finset.range (k + 1), (3 * ENNReal.ofReal (dampingCoeff p c R)) ^ j) *
          weightedNorm (d/L) k q g := by
  obtain ⟨hu, hm, hpu, hpm, _, hfield, htr⟩ :=
    hw.regular (J := J) (ρ := ρ) hL (fun j hj => hd.trans_le (hρ j hj)) hv hvsm hdiv
  have hS := envelopeCosts_nonneg p R
  have hV := velocityCosts_nonneg p hw.pos.le
  exact damped_transport hfield hu hm hpu hpm htr hs ht hst (div_pos hd hL) hk
    (throughSix_nonneg hS) (throughSix_nonneg hV) hS hV
    (fun j hj => le_throughSix _ (hj.trans_le hk))
    (fun j hj => le_throughSix _ (hj.trans_le hk))
    (fun r _ x => hw.majorized hL hd hρ v k r x) hq hg hweak

/-- 光滑应用保留点态指数衰减和全部逐阶常数。 -/
theorem evolve_decay (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (hd : 0 < d) (hρ : ∀ j ∈ J, d ≤ ρ j)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {f : Slice} (hf : SmoothSlice f) (l : List Axis) (x : Vec) :
    let C := dampingCoeff p c R
    let u := coarseDrift L J ρ v
    let M := totalEnvelope W L J ρ v
    let w := C⁻¹ * (d/L)
    let lossRate := cost C C⁻¹ (envelopeCosts p R) (velocityCosts p c) l.length
    Real.exp ((C - lossRate) * ∫ r in s..t, M r (flowOn u a b r s x)) *
      w ^ l.length *
      ‖partialsSlice l (evolve W p c R L J ρ v a b t s f)
        (Flow.torusFlow u a b t s (wrap x))‖ ≤
    ∑ j ∈ words l.length, w ^ j.length * ‖partialsSlice j f (wrap x)‖ := by
  obtain ⟨hu, hm, hpu, hpm, _, hfield, _⟩ :=
    hw.regular (J := J) (ρ := ρ) hL (fun j hj => hd.trans_le (hρ j hj)) hv hvsm hdiv
  have hc := zero_le_one.trans (dampingCoeff_ge p c R)
  exact advect_decay hfield hu hm hpu hpm hs ht hst hf (div_pos hd hL).le hc
    (inv_nonneg.mpr hc) (envelopeCosts_nonneg p R) (velocityCosts_nonneg p hw.pos.le) x
    (fun r _ => hw.majorized hL hd hρ v l.length r _) le_rfl

end EuclideanEnvelope

end Hexagon.Damped
