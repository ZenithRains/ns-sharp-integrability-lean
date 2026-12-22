module

public import CriticalNS.Correction.DampedPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith

/-!
# 从零初值积分等式到逐点及分布方程

任意 Banach 空间值的原函数在每个时刻取真实积分值。由此传递连续性、
几乎处处的时间导数与带右端点项的分部积分，不需要右端连续。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {P H Q K : ℝ → E}

structure TimePrimitive (P H : ℝ → E) (a b : ℝ) : Prop where
  integrable : IntegrableOn H (Icc a b)
  value : ∀ t ∈ Icc a b, P t = ∫ r in Ioc a t, H r

namespace TimePrimitive

theorem start (h : TimePrimitive P H a b) (hab : a ≤ b) : P a = 0 := by
  rw [h.value a ⟨le_rfl,hab⟩]
  simp

theorem continuous (h : TimePrimitive P H a b) : ContinuousOn P (Icc a b) :=
  (intervalIntegral.continuousOn_primitive h.integrable).congr h.value

theorem integrableOn (h : TimePrimitive P H a b) : IntegrableOn P (Icc a b) :=
  h.continuous.integrableOn_Icc

theorem part (h : TimePrimitive P H a b) {t : ℝ} (ht : t ∈ Icc a b) :
    IntegrableOn H (Ioc a t) :=
  h.integrable.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))

theorem interval (h : TimePrimitive P H a b) (hab : a ≤ b) :
    IntervalIntegrable H volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (h.part ⟨hab,le_rfl⟩)

theorem sub (h : TimePrimitive P H a b) (g : TimePrimitive Q K a b) :
    TimePrimitive (fun t => P t - Q t) (fun t => H t - K t) a b := by
  refine ⟨h.integrable.sub g.integrable,fun t ht => ?_⟩
  rw [h.value t ht, g.value t ht, integral_sub (h.part ht) (g.part ht)]

theorem add (h : TimePrimitive P H a b) (g : TimePrimitive Q K a b) :
    TimePrimitive (fun t => P t + Q t) (fun t => H t + K t) a b := by
  refine ⟨h.integrable.add g.integrable,fun t ht => ?_⟩
  rw [h.value t ht, g.value t ht, integral_add (h.part ht) (g.part ht)]

theorem sum {ι : Type*} {I : Finset ι} {P H : ι → ℝ → E}
    (h : ∀ j ∈ I, TimePrimitive (P j) (H j) a b) :
    TimePrimitive (fun t => ∑ j ∈ I, P j t) (fun t => ∑ j ∈ I, H j t) a b := by
  refine ⟨integrable_finsetSum _ (fun j hj => (h j hj).integrable),fun t ht => ?_⟩
  rw [integral_finsetSum _ (fun j hj => (h j hj).part ht)]
  exact Finset.sum_congr rfl fun j hj => (h j hj).value t ht

theorem map [CompleteSpace E] [CompleteSpace F] (h : TimePrimitive P H a b) (L : E →L[ℝ] F) :
    TimePrimitive (fun t => L (P t)) (fun t => L (H t)) a b := by
  refine ⟨L.integrable_comp h.integrable,fun t ht => ?_⟩
  rw [h.value t ht, L.integral_comp_comm (h.part ht)]

theorem congr (h : TimePrimitive P H a b) (he : EqOn P Q (Icc a b))
    (hf : H =ᵐ[volume.restrict (Icc a b)] K) : TimePrimitive Q K a b := by
  refine ⟨h.integrable.congr hf,fun t ht => ?_⟩
  rw [← he ht,h.value t ht]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl) hf)

theorem derivative [CompleteSpace E] (h : TimePrimitive P H a b) (hab : a ≤ b) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivAt P (H t) t := by
  have hne : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b := by
    exact Eventually.and (by simp [ae_iff]) (by simp [ae_iff])
  filter_upwards [(h.interval hab).ae_hasDerivAt_integral,hne] with t hd ht hmem
  rw [uIcc_of_le hab] at hd
  apply (hd hmem a ⟨le_rfl,hab⟩).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hmem.1 ht.1.symm)
    (lt_of_le_of_ne hmem.2 ht.2)] with u hu
  rw [h.value u hu, intervalIntegral.integral_of_le hu.1]

theorem ac_real {P H : ℝ → ℝ} (h : TimePrimitive P H a b) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval P a b := by
  refine ((h.interval hab).absolutelyContinuousOnInterval_intervalIntegral
    (c := a) (by simp)).congr ?_
  rw [uIcc_of_le hab]
  intro t ht
  dsimp only
  rw [h.value t ht, intervalIntegral.integral_of_le ht.1]

theorem parts_real {P H : ℝ → ℝ} (h : TimePrimitive P H a b) (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ t in Icc a b, φ t * H t + deriv φ t * P t) = φ b * P b := by
  have hp := (hφ.contDiffOn.absolutelyContinuousOnInterval).integral_deriv_mul_eq_sub (h.ac_real hab)
  rw [h.start hab, mul_zero, sub_zero] at hp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, ← hp]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h.derivative hab] with t hd ht
  rw [(hd (by rw [← uIcc_of_le hab]; exact uIoc_subset_uIcc ht)).deriv,add_comm]

theorem parts {P H : ℝ → Vec} (h : TimePrimitive P H a b) (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ t in Icc a b, φ t • H t + deriv φ t • P t) = φ b • P b := by
  have hi : IntegrableOn (fun t => φ t • H t + deriv φ t • P t) (Icc a b) :=
    (h.integrable.continuousOn_smul hφ.continuous.continuousOn isCompact_Icc).add
    (h.integrableOn.continuousOn_smul hφ.continuous_deriv_one.continuousOn isCompact_Icc)
  ext i
  let L := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  change L (∫ t in Icc a b, φ t • H t + deriv φ t • P t) = L (φ b • P b)
  rw [← L.integral_comp_comm hi]
  simp only [map_add, map_smul, smul_eq_mul]
  exact (h.map L).parts_real hab hφ

theorem increment (h : TimePrimitive P H a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hle : s ≤ t) :
    P t - P s = ∫ r in Ioc s t, H r := by
  rw [h.value t ht,h.value s hs,← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_of_le hs.1, ← intervalIntegral.integral_of_le hle]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (h.part hs))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      ((h.part ht).mono_set (Ioc_subset_Ioc hs.1 le_rfl)))).symm

theorem lipschitz (h : TimePrimitive P H a b) {C : ℝ≥0}
    (hC : ∀ᵐ t ∂volume.restrict (Icc a b), ‖H t‖ ≤ C) :
    LipschitzOnWith C P (Icc a b) := by
  have hd (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hle : s ≤ t) :
      dist (P t) (P s) ≤ C * dist t s := by
    rw [dist_eq_norm_sub, h.increment hs ht hle, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    have sub : Ioc s t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
    have hC' := ae_mono (Measure.restrict_mono sub le_rfl) hC
    refine (norm_setIntegral_le_of_norm_le_const_ae (by simp) hC').trans_eq ?_
    rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hle)]
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro s hs t ht
  rcases le_total t s with hle|hle
  · exact hd _ _ ht hs hle
  rw [dist_comm,dist_comm s]
  exact hd _ _ hs ht hle

end TimePrimitive
end CriticalNS.Damped
