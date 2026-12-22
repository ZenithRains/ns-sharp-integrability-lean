module

public import CriticalNS.Correction.DampedAge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 压缩热龄后的实际输入及各阶估计

在每个有序偏导上先积分热时间变化，再按物理权重相加。
整个过程的空间阶始终是 k，不引入 k+2 阶输运估计。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d ν c p s t u R x y : ℝ} {μ η : Measure Torus} {G : Slice} {M : TensorField}
  {Y : ℝ → Slice}

def ageOrder (hc : c < 1/4) (j : ℕ) : ℝ :=
  (mixed_order_estimates hc 1 j).choose

theorem ageOrder_pos (hc : c < 1/4) (j : ℕ) : 0 < ageOrder hc j :=
  (mixed_order_estimates hc 1 j).choose_spec.1

def ageConstant (hc : c < 1/4) (k : ℕ) := ∑ l ∈ words k, ageOrder hc l.length

theorem ageConstant_pos (hc : c < 1/4) (k : ℕ) : 0 < ageConstant hc k :=
  Finset.sum_pos (fun _ _ => ageOrder_pos hc _) ⟨[], by simp⟩

def weightedMixed (L d : ℝ) (i : ℕ) (l : List Axis) (U : ℝ → Slice) (t : ℝ) : Slice :=
  d ^ l.length • physicalMixed L i l U t

theorem weightedMixed_zero (L d : ℝ) (l : List Axis) (U : ℝ → Slice) (t : ℝ) :
    weightedMixed L d 0 l U t = d ^ l.length • physicalPartial L l (U t) := by
  funext x
  simp only [weightedMixed, physicalMixed, physicalPartial, Pi.smul_apply, iteratedDeriv_zero]

theorem physicalL1_smul_eq (L a : ℝ) (f : Slice) :
    physicalL1 L (a • f) = |a| * physicalL1 L f := by
  rw [physicalL1_smul, physicalL1]
  ring

theorem weightedMixed_size [SFinite μ] [SFinite η] (hd : 0 < d) (hL : 0 < L)
    (hν : 0 < ν) (ht : 0 ≤ t) (hc : c < 1/4) {i : ℕ} (hi : i ≤ 1) (l : List Axis)
    (hG : Integrable G μ) (hM : Integrable (tensorValue M) η)
    (he : physicalPotential L d ν μ G = physicalStressPotential L d ν η M)
    (hG' : (∫ x, ‖G x‖ ∂μ) ≤ R) (hM' : tensorMass η M ≤ R) :
    BandSize L d (ageOrder hc l.length * R * d * sigma d * (bandTime d ν)⁻¹ ^ i *
      Real.exp (-(c / bandTime d ν * t)))
      (weightedMixed L d i l (physicalPotential L d ν μ G) t) := by
  obtain ⟨hb,hb'⟩ := (mixed_order_estimates hc 1 l.length).choose_spec.2 i hi l rfl
    hd hL (mul_nonneg hν.le ht) hG hM he
  have hm := impulseSize_le hd hG' hM'
  have hh := heatFactor_nonneg hd.le (ν/d^2) t c i 0
  have hC := (ageOrder_pos hc l.length).le
  have he' : c / bandTime d ν * t = c * (t / bandTime d ν) := by ring
  refine ⟨(smooth_physicalMixed_potential hd hL ν t hG i l).smul _, ?_, ?_⟩
  · rw [weightedMixed, physicalL1_smul_eq, abs_of_pos (pow_pos hd _)]
    refine hb.trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm hh) hC).trans_eq ?_
    rw [heatFactor_bandTime _ _ _ _ hν.le, pow_zero, div_one, he']
    ring
  · intro a
    rw [weightedMixed, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_pos hd _).le]
    refine (hb' a).trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
      (div_nonneg hh (pow_pos hd _).le)) hC).trans_eq ?_
    rw [heatFactor_bandTime _ _ _ _ hν.le, pow_zero, div_one, he']
    ring


theorem weightedMixed_hasDerivAt (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) (hG : Integrable G μ)
    (i : ℕ) (l : List Axis) (a : Torus) :
    HasDerivAt (fun r => weightedMixed L d i l (physicalPotential L d ν μ G) r a)
      (weightedMixed L d (i+1) l (physicalPotential L d ν μ G) t a) t :=
  (hasDerivAt_physicalMixed_potential hd hL ν t hG i l a).const_smul _

theorem physicalPartial_ageProfile {U : ℝ → Slice} (hU : ∀ t, SmoothSlice (U t))
    (L d T p s u z : ℝ) (l : List Axis) :
    d^l.length • physicalPartial L l (ageProfile T p u (fun t => U (t-s)) z) =
      ageProfile T p (u-s) (weightedMixed L d 0 l U) z := by
  have he : age T p u z - s = age T p (u-s) z := by unfold age; ring
  rw [ageProfile, he, ageProfile, weightedMixed_zero, physicalPartial,
    partialsSlice_smul (hU _), smul_comm _ z⁻¹, smul_comm _ z⁻¹]
  rfl

theorem HeatImpulse.age_order (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (hν : 0 < ν) (hR : 0 ≤ R)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4) (hu : s ≤ u)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (l : List Axis) :
    BandSize L d ((y-x) * ((1+p⁻¹) * (ageOrder hc' l.length * R * d * sigma d *
      Real.exp (-(c / bandTime d ν * (u-s))))))
      (d^l.length • physicalPartial L l
        (ageProfile (bandTime d ν) p u Y y - ageProfile (bandTime d ν) p u Y x)) := by
  obtain ⟨μ,η,G,M,_,_,hG,hM,he,hG',hM',rfl⟩ := h
  have hU (t : ℝ) := smooth_physicalPotential hd hL ν t hG
  have hs (z : ℝ) : SmoothSlice (ageProfile (bandTime d ν) p u
      (fun t => physicalPotential L d ν μ G (t-s)) z) := (hU (age (bandTime d ν) p u z - s)).smul z⁻¹
  rw [physicalPartial_sub (hs y) (hs x), smul_sub,
    physicalPartial_ageProfile hU, physicalPartial_ageProfile hU]
  have hsig := sigma_pos hd
  have hC := ageOrder_pos hc' l.length
  have hm (i : ℕ) (t : ℝ) := (smooth_physicalMixed_potential hd hL ν t hG i l).smul (d^l.length)
  refine ageProfile_diff (G := weightedMixed L d 1 l (physicalPotential L d ν μ G))
    hL hd (bandTime_pos hd hν) hp hc (by positivity) (sub_nonneg.mpr hu) hx hxy hy
    (hm 0) (hm 1) (fun t a => weightedMixed_hasDerivAt hd hL ν t hG 0 l a)
    (fun a => continuous_iff_continuousAt.mpr fun t =>
      (weightedMixed_hasDerivAt hd hL ν t hG 1 l a).continuousAt) ?_ ?_
  · intro t ht
    simpa only [pow_zero, mul_one] using
      weightedMixed_size hd hL hν ht hc' (i := 0) (by decide) l hG hM he hG' hM'
  · intro t ht
    simpa only [pow_one, div_eq_mul_inv] using
      weightedMixed_size hd hL hν ht hc' (i := 1) le_rfl l hG hM he hG' hM'

/-- 两个端点在压缩热龄、输运及归一化下保持 d³ 的比例。 -/
structure SliceSize (L d : ℝ) (k : ℕ) (C : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  one : sliceNorm L d k 1 f ≤ ENNReal.ofReal C
  top : sliceNorm L d k ∞ f ≤ ENNReal.ofReal (C / d^3)

variable {k : ℕ} {C D : ℝ} {f : Slice}

theorem SliceSize.of_orders (hL : 0 < L) (hd : 0 < d) (hf : SmoothSlice f)
    {A : List Axis → ℝ}
    (hb : ∀ l ∈ words k, BandSize L d (A l) (d^l.length • physicalPartial L l f)) :
    SliceSize L d k (∑ l ∈ words k, A l) f := by
  refine ⟨hf, sliceNorm_one_of_orders hL hd.le hf ?_, ?_⟩
  · intro l hl
    have h := (hb l hl).one
    rw [physicalL1_smul_eq, abs_of_pos (pow_pos hd _)] at h
    exact h
  · rw [Finset.sum_div]
    refine sliceNorm_top_of_orders L hd.le hf fun l hl x => ?_
    have h := (hb l hl).top x
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_pos hd _).le] at h
    exact h

theorem SliceSize.mono (h : SliceSize L d k C f) (hd : 0 ≤ d) (he : C ≤ D) :
    SliceSize L d k D f :=
  ⟨h.smooth, h.one.trans (ENNReal.ofReal_le_ofReal he),
    h.top.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right he (pow_nonneg hd _)))⟩

theorem SliceSize.smul (h : SliceSize L d k C f) (a : ℝ) :
    SliceSize L d k (|a| * C) (a • f) := by
  refine ⟨h.smooth.smul _, ?_, ?_⟩
  · rw [sliceNorm_smul _ _ _ _ h.smooth, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right h.one _
  · rw [sliceNorm_smul _ _ _ _ h.smooth, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right h.top _

theorem SliceSize.transport {v : Velocity} {a b r₀ : ℝ} (h : SliceSize L d k C f)
    (hv : TransportOn v a b) (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    SliceSize L d k ((normCost k).toReal * C)
      (solution L (retained L r₀) (wavelength L) v a b t s f) := by
  have h₁ := sliceNorm_solution hL hd hr hv.continuous hv.smooth hv.div hs ht hst
    hk (q := 1) le_rfl h.smooth
  have h₂ := sliceNorm_solution hL hd hr hv.continuous hv.smooth hv.div hs ht hst
    hk le_top h.smooth
  refine ⟨h₁.1, ?_, ?_⟩
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (normCost_finite k)]
    exact h₁.2.trans (mul_le_mul_right h.one _)
  · rw [mul_div_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (normCost_finite k)]
    exact h₂.2.trans (mul_le_mul_right h.top _)

theorem HeatImpulse.age_diff (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (hν : 0 < ν) (hR : 0 ≤ R)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4) (hu : s ≤ u)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (k : ℕ) :
    SliceSize L d k ((y-x) * ((1+p⁻¹) * (ageConstant hc' k * R * d * sigma d *
      Real.exp (-(c / bandTime d ν * (u-s))))))
      (ageProfile (bandTime d ν) p u Y y - ageProfile (bandTime d ν) p u Y x) := by
  have hs (z : ℝ) : SmoothSlice (ageProfile (bandTime d ν) p u Y z) :=
    (h.smooth hd hL _).smul _
  unfold ageConstant
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact SliceSize.of_orders hL hd ((hs y).sub (hs x)) fun l _ =>
    h.age_order hd hL hν hR hp hc hc' hu hx hxy hy l

end CriticalNS.Damped
