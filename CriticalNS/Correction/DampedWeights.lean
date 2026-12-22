module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import CriticalNS.Foundation.TorusFourier
public import CriticalNS.Scales.Exponents
public import CriticalNS.Vortex.DampedHeat
public import CriticalNS.Vortex.PrimaryWindows
public import CriticalNS.Vortex.TransportCommutator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abel Summation Weights, Age-Indexed Inputs, and Dyadic Axis Sampling

Monograph chapter `CriticalNS.Correction.DampedWeights` consolidating 8 topological layer sections.
-/

public section
noncomputable section

section Shard_DampedAbel

/-!
# Abel Summation for Signed Prefixes

Weights may be specified after selection. The constant uses the absolute value of the final weight plus the discrete total variation,
with zero cost on an empty prefix; norms are taken solely on merged prefixes throughout.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Finset
open scoped ENNReal

variable {p q : ℤ} {ω : ℤ → ℝ}

private theorem sum_Ico_diff {E : Type*} [AddCommGroup E] (f : ℤ → E) (hpq : p ≤ q) :
    ∑ i ∈ Ico p q, (f i - f (i+1)) = f p - f q := by
  have h : f q + ∑ i ∈ Ico p q, f i = f p + ∑ i ∈ Ioc p q, f i := by
    rw [← sum_insert (by simp), ← sum_insert (by simp), insert_right_Ico hpq,
      insert_left_Ioc hpq]
  rw [sum_sub_distrib, sum_Ico_add' f p q 1, Ico_add_one_add_one_eq_Ioc]
  rw [sub_eq_sub_iff_add_eq_add, add_comm _ (f q)]
  exact h

@[expose] def abelWeight (q : ℤ) (ω : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i + 1 < q then ω i - ω (i+1) else ω i

@[expose] def abelMass (p q : ℤ) (ω : ℤ → ℝ) : ℝ := ∑ i ∈ Ico p q, |abelWeight q ω i|

theorem abelMass_nonneg (p q : ℤ) (ω : ℤ → ℝ) : 0 ≤ abelMass p q ω :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abelMass_eq (hpq : p < q) (ω : ℤ → ℝ) :
    abelMass p q ω = |ω (q-1)| + ∑ i ∈ Ico p (q-1), |ω (i+1) - ω i| := by
  have h : Ico p q = insert (q-1) (Ico p (q-1)) := by
    rw [insert_right_Ico (by omega), ← Ico_add_one_right_eq_Icc, sub_add_cancel]
  rw [abelMass, h, sum_insert (by simp)]
  simp only [abelWeight, sub_add_cancel, lt_self_iff_false, ite_false]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ico.mp hi).2
  rw [ite_eq_left (by omega), abs_sub_comm]

theorem abelMass_le {W : ℝ} (hpq : p < q) (hw : ∀ i ∈ Ico p q, |ω i| ≤ W) :
    abelMass p q ω ≤ W + ∑ i ∈ Ico p (q-1), |ω (i+1) - ω i| := by
  rw [abelMass_eq hpq]
  exact add_le_add (hw _ (mem_Ico.mpr (by omega))) le_rfl

private theorem sum_abelWeight (hpq : p < q) (ω : ℤ → ℝ) :
    ∑ i ∈ Ico p q, abelWeight q ω i = ω p := by
  let f (i : ℤ) := if i < q then ω i else 0
  refine (sum_congr (s₂ := Ico p q) (g := fun i => f i - f (i+1)) rfl ?_).trans
    ((sum_Ico_diff f hpq.le).trans ?_)
  · intro i hi
    simp only [f, ite_eq_left (mem_Ico.mp hi).2, abelWeight]
    split <;> simp
  · simp [f, hpq]

private theorem abel_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p q : ℤ) (ω : ℤ → ℝ) (Z : ℤ → E) :
    ∑ j ∈ Ico p q, ω j • Z j =
      ∑ i ∈ Ico p q, abelWeight q ω i • (∑ j ∈ Ico p (i+1), Z j) := by
  have he (i : ℤ) (hi : i ∈ Ico p q) :
      Ico p (i+1) = (Ico p q).filter (fun j => j ≤ i) := by
    obtain ⟨_,hi'⟩ := mem_Ico.mp hi
    ext j; simp only [mem_Ico, mem_filter]; omega
  calc
    _ = ∑ j ∈ Ico p q, ∑ i ∈ Ico p q, if j ≤ i then abelWeight q ω i • Z j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hp,hq⟩ := mem_Ico.mp hj
      rw [← sum_filter, Ico_filter_le, max_eq_right hp, ← sum_smul, sum_abelWeight hq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [he i hi, smul_sum, sum_filter]

/-! When differences are dominated by increments of an increasing control function, only the two endpoints enter. -/
private theorem abelMass_le_control (hpq : p < q) {F : ℤ → ℝ}
    (h : ∀ i ∈ Ico p (q-1), |ω (i+1) - ω i| ≤ F (i+1) - F i) :
    abelMass p q ω ≤ |ω (q-1)| + (F (q-1) - F p) := by
  rw [abelMass_eq hpq]
  apply add_le_add le_rfl
  refine (sum_le_sum h).trans_eq ?_
  rw [← neg_sub (F p), ← sum_Ico_diff F (by omega), ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => (neg_sub _ _).symm

theorem sliceNorm_abel {Z : ℤ → Slice} {L d C : ℝ} {k : ℕ} {r : ℝ≥0∞}
    (hr : 1 ≤ r) (hC : 0 ≤ C) (ω : ℤ → ℝ)
    (hZ : ∀ j ∈ Ico p q, SmoothSlice (Z j))
    (hb : ∀ i ∈ Ico p q, sliceNorm L d k r (∑ j ∈ Ico p (i+1), Z j) ≤
      ENNReal.ofReal C) :
    sliceNorm L d k r (∑ j ∈ Ico p q, ω j • Z j) ≤
      ENNReal.ofReal (abelMass p q ω * C) := by
  have hs (i : ℤ) (hi : i ∈ Ico p q) : SmoothSlice (∑ j ∈ Ico p (i+1), Z j) := by
    have hi' := (mem_Ico.mp hi).2
    exact smoothSlice_sum _ fun j hj => hZ j (Ico_subset_Ico le_rfl (by omega) hj)
  rw [abel_sum, abelMass, sum_mul]
  refine sliceNorm_sum_of_bounds L d k hr
    (fun i hi => (hs i hi).smul (abelWeight q ω i)) (fun _ _ => mul_nonneg (abs_nonneg _) hC)
    (fun i hi => ?_)
  rw [sliceNorm_smul _ _ _ _ (hs i hi), ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right (hb i hi) _

end CriticalNS.Damped

end Shard_DampedAbel

section Shard_DampedAge

/-!
# Compressing Unbounded Heat Age onto a Closed Interval

Let w be the additional physical heat age, T the physical heat time, and z = exp(−p w / T).
Divide the heat response by z, setting it to zero at z = 0. The transformed first derivative comprises the T/p heat-equation term
and the denominator derivative term, requiring precisely the decay margin 2p ≤ c.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory

variable {L d C D A p c T u x y z : ℝ} {f g : Slice} {F G : ℝ → Slice}

/-! Ratio between the two endpoints on the same heat band is d³. -/
structure BandSize (L d C : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  one : physicalL1 L f ≤ C
  top : ∀ x, ‖f x‖ ≤ C / d^3

theorem BandSize.mono (h : BandSize L d C f) (hd : 0 ≤ d) (hC : C ≤ D) :
    BandSize L d D f :=
  ⟨h.smooth, h.one.trans hC,
    fun x => (h.top x).trans (div_le_div_of_nonneg_right hC (pow_nonneg hd _))⟩

theorem BandSize.add (hf : BandSize L d C f) (hg : BandSize L d D g) (hL : 0 ≤ L) :
    BandSize L d (C+D) (f+g) := by
  refine ⟨hf.smooth.add hg.smooth, ?_, ?_⟩
  · refine le_trans ?_ (add_le_add hf.one hg.one)
    rw [physicalL1, physicalL1, physicalL1, ← mul_add,
      ← integral_add hf.smooth.integrable.norm hg.smooth.integrable.norm]
    exact mul_le_mul_of_nonneg_left
      (integral_mono (hf.smooth.add hg.smooth).integrable.norm
        (hf.smooth.integrable.norm.add hg.smooth.integrable.norm) (fun _ => norm_add_le _ _))
      (pow_nonneg hL _)
  · intro a
    rw [add_div]
    exact (norm_add_le _ _).trans (add_le_add (hf.top a) (hg.top a))

theorem BandSize.smul (hf : BandSize L d C f) (a : ℝ) : BandSize L d (|a| * C) (a • f) := by
  refine ⟨hf.smooth.smul a, ?_, ?_⟩
  · simp only [physicalL1, Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hf.one (abs_nonneg _)
  · intro x
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hf.top x) (abs_nonneg _)

private theorem BandSize.integrate (hL : 0 < L) (hxy : x ≤ y)
    (hF : ∀ z, SmoothSlice (F z)) (hG : Measurable (Function.uncurry G))
    (hdiff : ∀ z ∈ Icc x y, ∀ a, HasDerivAt (fun r => F r a) (G z a) z)
    (hb : ∀ z ∈ Ioc x y, BandSize L d C (G z)) :
    BandSize L d ((y-x)*C) (F y - F x) := by
  let μ := volume.restrict (Ioc x y)
  have hi : ∀ᵐ z ∂μ, z ∈ Ioc x y := ae_restrict_mem measurableSet_Ioc
  have hg : Integrable (Function.uncurry G) (μ.prod dx) := by
    refine Integrable.of_bound hG.aestronglyMeasurable (C / d^3) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi] with p hp
    exact (hb _ hp).top _
  have hi' (a : Torus) : Integrable (fun z => G z a) μ :=
    Integrable.of_bound (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (C / d^3) (hi.mono fun _ hz => (hb _ hz).top a)
  have he (a : Torus) : (F y - F x) a = ∫ z, G z a ∂μ := by
    rw [Pi.sub_apply]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := x) (b := y) (f := fun r => F r a) (f' := fun r => G r a)
      (fun z hz => hdiff z (by rwa [uIcc_of_le hxy] at hz) a)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hi' a))
    rw [intervalIntegral.integral_of_le hxy] at h
    exact h.symm
  have hconst (b : ℝ) : (∫ _z, b ∂μ) = (y-x)*b := by
    rw [show μ = volume.restrict (Ioc x y) from rfl, setIntegral_const,
      Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hxy), smul_eq_mul]
  have hpt (a : Torus) : ‖(F y - F x) a‖ ≤ ∫ z, ‖G z a‖ ∂μ := by
    rw [he]
    exact norm_integral_le_integral_norm _
  have hsm := (hF y).sub (hF x)
  refine ⟨hsm, ?_, ?_⟩
  · have h₁ := integral_mono hsm.integrable.norm hg.norm.integral_prod_right hpt
    have hh : Integrable (Function.uncurry fun z a => ‖G z a‖) (μ.prod dx) := hg.norm
    change (∫ a, ‖(F y - F x) a‖ ∂dx) ≤ ∫ a, ∫ z, ‖G z a‖ ∂μ ∂dx at h₁
    rw [← integral_integral_swap hh] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ (pow_pos hL 3).le).trans ?_
    rw [← integral_const_mul, ← hconst C]
    exact integral_mono_ae (hh.integral_prod_left.const_mul _) (integrable_const _)
      (hi.mono fun _ hz => (hb _ hz).one)
  · intro a
    rw [mul_div_assoc, ← hconst (C / d^3)]
    exact (hpt a).trans (integral_mono_ae (hi' a).norm (integrable_const _)
      (hi.mono fun _ hz => (hb _ hz).top a))

/-- Here u is the time difference between the final cell and the current cell, or equivalently shifted to the final cell time. -/
@[expose] def age (T p u z : ℝ) : ℝ := u - T / p * Real.log z

@[expose] def ageProfile (T p u : ℝ) (F : ℝ → Slice) (z : ℝ) : Slice :=
  z⁻¹ • F (age T p u z)

@[expose] def ageSlope (T p u : ℝ) (F G : ℝ → Slice) (z : ℝ) : Slice :=
  (-(z^2)⁻¹) • (F (age T p u z) + (T/p) • G (age T p u z))

private theorem age_eq (hT : 0 < T) (hp : 0 < p) (u w : ℝ) :
    age T p u (Real.exp (-(p/T*w))) = u+w := by
  rw [age, Real.log_exp]
  field_simp
  ring

private theorem age_ge (hT : 0 < T) (hp : 0 < p) (u : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) :
    u ≤ age T p u z :=
  by
    unfold age
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_pos hT hp).le (Real.log_nonpos hz.1.le hz.2)]

theorem ageProfile_decode (hT : 0 < T) (hp : 0 < p) (u w : ℝ) (F : ℝ → Slice) :
    ageProfile T p u F (Real.exp (-(p/T*w))) = Real.exp (p/T*w) • F (u+w) := by
  rw [ageProfile, age_eq hT hp, Real.exp_neg, inv_inv]

@[simp] theorem ageProfile_zero (T p u : ℝ) (F : ℝ → Slice) : ageProfile T p u F 0 = 0 := by
  rw [ageProfile, inv_zero, zero_smul]

private theorem hasDerivAt_ageProfile (hf : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (T p u : ℝ) (hz : 0 < z) (a : Torus) :
    HasDerivAt (fun r => ageProfile T p u F r a) (ageSlope T p u F G z a) z := by
  have ht := ((Real.hasDerivAt_log hz.ne').const_mul (T/p)).const_sub u
  have h := ((hasDerivAt_id' z).inv hz.ne').smul ((hf (age T p u z) a).scomp z ht)
  refine h.congr_deriv ?_
  simp only [ageSlope, Function.comp_apply, Pi.smul_apply, Pi.add_apply, Pi.inv_apply,
    smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> ring

private theorem measurable_ageSlope (hf : Measurable (Function.uncurry F))
    (hg : Measurable (Function.uncurry G)) (T p u : ℝ) :
    Measurable (Function.uncurry (ageSlope T p u F G)) := by
  have hm : Measurable (fun q : ℝ × Torus => (age T p u q.1, q.2)) :=
    (measurable_const.sub (measurable_const.mul (Real.measurable_log.comp measurable_fst))).prodMk
      measurable_snd
  exact (measurable_fst.pow_const (2 : ℕ)).inv.neg.smul
    ((hf.comp hm).add (measurable_const.smul (hg.comp hm)))

/-- The exact margin c/p − 2 is used only for the power estimate on z ≤ 1. -/
private theorem age_decay_eq (hT : 0 < T) (hp : 0 < p) (c u : ℝ) (hz : 0 < z) :
    Real.exp (-(c/T * age T p u z)) = Real.exp (-(c/T * u)) * z ^ (c/p) := by
  rw [age, Real.rpow_def_of_pos hz, ← Real.exp_add]
  congr 1
  field_simp
  ring

private theorem age_decay_le (hT : 0 < T) (hp : 0 < p) (hc : 2*p ≤ c) (u : ℝ)
    (hz : z ∈ Ioc (0:ℝ) 1) :
    Real.exp (-(c/T * age T p u z)) ≤ Real.exp (-(c/T * u)) * z ^ 2 := by
  rw [age_decay_eq hT hp _ _ hz.1, ← Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 ((le_div_iff₀ hp).mpr hc))
    (Real.exp_pos _).le

private theorem ageProfile_size (hd : 0 < d) (hT : 0 < T) (hp : 0 < p) (hc : 2*p ≤ c)
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hz : z ∈ Ioc (0:ℝ) 1)
    (hf : ∀ t, 0 ≤ t → BandSize L d (A * Real.exp (-(c/T * t))) (F t)) :
    BandSize L d (z * (A * Real.exp (-(c/T * u)))) (ageProfile T p u F z) := by
  have hz' := hz.1
  refine ((hf _ (hu.trans (age_ge hT hp u hz))).smul z⁻¹).mono hd.le ?_
  rw [abs_of_pos (inv_pos.mpr hz')]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (age_decay_le hT hp hc u hz) hA)
    (inv_pos.mpr hz').le).trans_eq ?_
  field_simp

private theorem ageSlope_size (hL : 0 < L) (hd : 0 < d) (hT : 0 < T) (hp : 0 < p) (hc : 2*p ≤ c)
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hz : z ∈ Ioc (0:ℝ) 1)
    (hf : ∀ t, 0 ≤ t → BandSize L d (A * Real.exp (-(c/T * t))) (F t))
    (hg : ∀ t, 0 ≤ t → BandSize L d (A / T * Real.exp (-(c/T * t))) (G t)) :
    BandSize L d ((1+p⁻¹) * (A * Real.exp (-(c/T * u)))) (ageSlope T p u F G z) := by
  have hz' := hz.1
  have ht := hu.trans (age_ge hT hp u hz)
  refine (((hf _ ht).add ((hg _ ht).smul (T/p)) hL.le).smul (-(z^2)⁻¹)).mono hd.le ?_
  rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hz' 2)), abs_of_pos (div_pos hT hp),
    ← mul_assoc (T/p), ← add_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (age_decay_le hT hp hc u hz) (by positivity)) (by positivity)).trans_eq ?_
  field_simp

/-- The zero heat-age coordinate z = 0 corresponds to w → ∞. This endpoint is handled directly via z-decay,
and positive coordinates are integrated using the compressed derivative without differentiating at the endpoint. -/
private theorem ageProfile_diff (hL : 0 < L) (hd : 0 < d) (hT : 0 < T) (hp : 0 < p) (hc : 2*p ≤ c)
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hfs : ∀ t, SmoothSlice (F t)) (hgs : ∀ t, SmoothSlice (G t))
    (hderiv : ∀ t a, HasDerivAt (fun r => F r a) (G t a) t)
    (hgc : ∀ a, Continuous (fun t => G t a))
    (hf : ∀ t, 0 ≤ t → BandSize L d (A * Real.exp (-(c/T * t))) (F t))
    (hg : ∀ t, 0 ≤ t → BandSize L d (A / T * Real.exp (-(c/T * t))) (G t)) :
    BandSize L d ((y-x) * ((1+p⁻¹) * (A * Real.exp (-(c/T * u)))))
      (ageProfile T p u F y - ageProfile T p u F x) := by
  rcases hx.eq_or_lt with he | hx'
  · subst x
    rw [ageProfile_zero, sub_zero, sub_zero]
    rcases hxy.eq_or_lt with he | hy'
    · subst y
      rw [ageProfile_zero, zero_mul]
      refine ⟨fun _ => contDiff_const, ?_, ?_⟩
      · simp [physicalL1]
      · simp
    refine (ageProfile_size hd hT hp hc hA hu ⟨hy',hy⟩ hf).mono hd.le ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (inv_pos.mpr hp).le)) hy'.le
  · have hmF := measurable_uncurry_of_continuous_of_measurable (u := F)
      (fun a => continuous_iff_continuousAt.mpr fun t => (hderiv t a).continuousAt)
      (fun t => (hfs t).continuous.measurable)
    have hmG := measurable_uncurry_of_continuous_of_measurable (u := G) hgc
      (fun t => (hgs t).continuous.measurable)
    exact BandSize.integrate hL hxy (fun z => (hfs _).smul z⁻¹)
      (measurable_ageSlope hmF hmG T p u)
      (fun z hz => hasDerivAt_ageProfile hderiv T p u (hx'.trans_le hz.1))
      (fun z hz => ageSlope_size hL hd hT hp hc hA hu
        ⟨hx.trans_lt hz.1,hz.2.trans hy⟩ hf hg)

end CriticalNS.Damped

end Shard_DampedAge

section Shard_DampedGain

/-!
# Damped Pairing Gain from a Free Splitting Scale

The two endpoint bounds multiply with exponents 2/3 and 1/3. The splitting parameter drops out of the scaling formula,
retaining the long-wave factor and the cost per additional spatial derivative; only the damped pairing term is improved here.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory

variable {B d L r₀ t P Q s γ z : ℝ} {v : Velocity}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Torus → E}

@[expose] def balancedCost (B d β s : ℝ) : ℝ :=
  B ^ ((2 - 2 * β) / 3) * d ^ (-(1/3 : ℝ)) * s ^ (1/3 : ℝ)

@[expose] def balancedConstant (z P Q : ℝ) : ℝ :=
  (midConstant * z + farConstant * (z ^ 2)⁻¹) * (P ^ (2/3 : ℝ) * Q ^ (1/3 : ℝ))

theorem balancedConstant_nonneg (hz : 0 ≤ z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ balancedConstant z P Q := by
  unfold balancedConstant
  have hmid := midConstant_nonneg
  have hfar := farConstant_nonneg
  positivity

theorem balanced_scale (hB : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hs : 0 ≤ s) (β : ℝ) :
    Real.sqrt B * ((P * B ^ (-β) * (d ^ 2)⁻¹) ^ (2/3 : ℝ) *
      (Q * Real.sqrt B * d ^ 3 * s) ^ (1/3 : ℝ)) =
    (P ^ (2/3 : ℝ) * Q ^ (1/3 : ℝ)) * balancedCost B d β s := by
  have hd₂ : (d ^ 2)⁻¹ = d ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hd.le]; norm_num
  have hd₃ : d ^ 3 = d ^ (3 : ℝ) := by norm_num
  have h₁ : B ^ ((2 - 2*β) / 3) =
      (B ^ (1/2 : ℝ) * B ^ (-β * (2/3))) * B ^ ((1/2 : ℝ) * (1/3)) := by
    rw [← Real.rpow_add hB, ← Real.rpow_add hB]
    congr 1
    ring
  have h₂ : d ^ (-(1/3 : ℝ)) = d ^ (-(2 : ℝ) * (2/3)) * d ^ ((3 : ℝ) * (1/3)) := by
    rw [← Real.rpow_add hd]
    norm_num
  rw [hd₂, hd₃, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hP (by positivity), Real.mul_rpow (by positivity) hs,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hQ (by positivity),
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hd.le, ← Real.rpow_mul hB.le,
    ← Real.rpow_mul hd.le, balancedCost, h₁, h₂]
  ring

theorem pairing_balanced {β : ℝ} (hL : 0 < L) (h₀ : 0 < r₀)
    (hB : 0 < B) (hd : 0 < d) (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hs : 0 ≤ s)
    (hv : SmoothSlice (v t)) (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * B ^ (-β) * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * s) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      balancedConstant z P Q * balancedCost B d β s := by
  refine (pairing_interpolation hz hL h₀ hv hΔ hY hU hA).trans_eq ?_
  rw [mul_assoc, balanced_scale hB hd hP hQ hs, balancedConstant]
  ring


/-! For each fixed splitting scale, the balanced cost is the weighted geometric mean of the two original scale bounds. -/
private theorem balanced_eq_geometric (hB : 0 < B) (hd : 0 < d) (hs : 0 ≤ s) (α β : ℝ) :
    balancedCost B d β s =
      (B ^ (1/2 + α - β) * d⁻¹) ^ (2/3 : ℝ) *
      (B ^ (1 - 2 * α) * (d * s)) ^ (1/3 : ℝ) := by
  have h₁ : B ^ ((2 - 2*β) / 3) =
      B ^ ((1/2 + α - β) * (2/3)) * B ^ ((1 - 2*α) * (1/3)) := by
    rw [← Real.rpow_add hB]
    congr 1
    ring
  have h₂ : d ^ (-(1/3 : ℝ)) = (d⁻¹) ^ (2/3 : ℝ) * d ^ (1/3 : ℝ) := by
    rw [Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    norm_num
  rw [balancedCost, h₁, h₂, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hd.le hs,
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hB.le]
  ring

private theorem geometric_le_max {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (2/3 : ℝ) * y ^ (1/3 : ℝ) ≤ max x y := by
  have hm : 0 ≤ max x y := hx.trans (le_max_left _ _)
  rcases hm.eq_or_lt with hzero | hpos
  · have h₀ : x = 0 := le_antisymm ((le_max_left _ _).trans hzero.ge) hx
    rw [h₀, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0), zero_mul]
    exact le_max_left _ _
  calc
    _ ≤ (max x y) ^ (2/3 : ℝ) * (max x y) ^ (1/3 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow hx (le_max_left _ _) (by norm_num))
        (Real.rpow_le_rpow hy (le_max_right _ _) (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hpos]; norm_num

private theorem balanced_le_bCost (hB : 0 < B) (hd : 0 < d) :
    balancedCost B d (3 / 2) (sigma d) ≤ bCost Scale.α B d := by
  have hs := (sigma_pos hd).le
  rw [balanced_eq_geometric hB hd hs Scale.α,
    show (1 / 2 + Scale.α - 3 / 2 : ℝ) = Scale.α - 1 by ring, bCost]
  exact (geometric_le_max (by positivity) (by positivity)).trans
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))

/-- Recover the loss for spatial derivatives of arbitrary order using d ≥ B^(−γ). -/
private theorem balanced_uniform (hB : 0 < B) (hd : B ^ (-γ) ≤ d) (β : ℝ) (j : ℕ) :
    (d⁻¹) ^ j * balancedCost B d β (sigma d) ≤
      B ^ ((2 - 2 * β) / 3 + ((j : ℝ) + 1/3) * γ) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have h₁ : (d⁻¹) ^ j * d ^ (-(1/3 : ℝ)) = d ^ (-((j : ℝ) + 1/3)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd'.le, ← Real.rpow_add hd']
    congr 1
    ring
  have h₂ : d ^ (-((j : ℝ) + 1/3)) ≤ B ^ (((j : ℝ) + 1/3) * γ) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hB _) hd
      (by exact neg_nonpos.mpr (by positivity))).trans_eq ?_
    rw [← Real.rpow_mul hB.le]
    congr 1
    ring
  calc
    _ = B ^ ((2 - 2 * β) / 3) *
        (((d⁻¹) ^ j * d ^ (-(1/3 : ℝ))) * sigma d ^ (1/3 : ℝ)) := by
      unfold balancedCost
      ring
    _ ≤ B ^ ((2 - 2 * β) / 3) * B ^ (((j : ℝ) + 1/3) * γ) := by
      rw [h₁]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one (sigma_pos hd').le (sigma_le_one d) (by norm_num))).trans h₂)
        (by positivity)
    _ = _ := (Real.rpow_add hB _ _).symm

private theorem balanced_constraint (β γ η : ℝ) (j : ℕ) :
    ((2 - 2*β)/3 + ((j : ℝ) + 1/3) * γ ≤ -η) ↔
      2 + (3*(j : ℝ) + 1) * γ + 3*η ≤ 2*β := by
  constructor <;> intro h <;> linarith

theorem balanced_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) :
    balancedCost B d (3 / 2) (sigma d) ≤ B ^ (-Scale.commutatorDecay) ∧
    d⁻¹ * balancedCost B d (3 / 2) (sigma d) ≤ B ^ (-Scale.commutatorForceDecay) := by
  have h₀ := balanced_uniform hB hd (3 / 2) 0
  have h₁ := balanced_uniform hB hd (3 / 2) 1
  rw [pow_zero, one_mul, show (2 - 2 * (3 / 2 : ℝ)) / 3 + ((↑(0 : ℕ) : ℝ) + 1 / 3) * Scale.γ₂ =
      -Scale.commutatorDecay by unfold Scale.commutatorDecay; push_cast; ring] at h₀
  rw [pow_one, show (2 - 2 * (3 / 2 : ℝ)) / 3 + ((↑(1 : ℕ) : ℝ) + 1 / 3) * Scale.γ₂ =
      -Scale.commutatorForceDecay by unfold Scale.commutatorForceDecay; push_cast; ring] at h₁
  exact ⟨h₀, h₁⟩

/-- Single pairing estimate in the public parameters, with all coefficients and exponents given explicitly. -/
private theorem pairing_public (hL : 0 < L) (h₀ : 0 < r₀)
    (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * Scale.τ B * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * sigma d) :
    let T := L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx)
    T ≤ balancedConstant z P Q * B ^ (-Scale.commutatorDecay) ∧
    d⁻¹ * T ≤ balancedConstant z P Q * B ^ (-Scale.commutatorForceDecay) := by
  rw [Scale.τ_rpow hB] at hU
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have h := pairing_balanced (β := 3/2) hL h₀ hB hd' hz hP hQ (sigma_pos hd').le hv hΔ hY hU hA
  have hc := balancedConstant_nonneg hz.le hP hQ
  obtain ⟨h₁, h₂⟩ := balanced_public hB hd
  refine ⟨h.trans (mul_le_mul_of_nonneg_left h₁ hc), ?_⟩
  have h' := mul_le_mul_of_nonneg_left h (inv_pos.mpr hd').le
  rw [mul_left_comm d⁻¹ (balancedConstant z P Q)] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left h₂ hc)

end CriticalNS.Damped

end Shard_DampedGain

section Shard_DyadicIntervals

/-!
# Dyadic Intervals on the Integer Lattice

An index (h, m) denotes the m-th block of length 2^h shifted from origin o, which may be negative.
These intervals index both pulses and the four sampling axes; each lattice point belongs to at most one block at each level.
-/

namespace CriticalNS.DyadicIntervals

open Finset

abbrev Index := ℕ × ℕ

@[expose] def indices (n : ℕ) : Finset Index :=
  ((range (n+1)) ×ˢ range (2^n)).filter fun z => z.2 < 2^(n-z.1)

@[simp] theorem mem_indices {n : ℕ} {z : Index} :
    z ∈ indices n ↔ z.1 ≤ n ∧ z.2 < 2^(n-z.1) := by
  simp only [indices, mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, h.2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩, h.2⟩⟩

@[expose] def start (o : ℤ) (h m : ℕ) : ℤ := o + m * 2^h

@[expose] def block (o : ℤ) (z : Index) : Finset ℤ :=
  Ico (start o z.1 z.2) (start o z.1 (z.2+1))

private theorem start_succ (o : ℤ) (h m : ℕ) : start o h (m+1) = start o h m + 2^h := by
  simp only [start, Nat.cast_add, Nat.cast_one]
  ring

private theorem start_strictMono (o : ℤ) (h : ℕ) : StrictMono (start o h) :=
  strictMono_nat_of_lt_succ fun m => by rw [start_succ]; exact lt_add_of_pos_right _ (by positivity)

theorem block_nonempty (o : ℤ) (z : Index) : (block o z).Nonempty :=
  ⟨_, mem_Ico.mpr ⟨le_rfl, start_strictMono o z.1 (Nat.lt_succ_self _)⟩⟩

theorem block_last (o : ℤ) (z : Index) (j : ℤ) (hj : j ∈ block o z) :
    start o z.1 (z.2+1) - 1 ∈ block o z ∧ j ≤ start o z.1 (z.2+1) - 1 := by
  rw [block, mem_Ico] at hj ⊢
  omega

private theorem block_subset {n : ℕ} (o : ℤ) {z : Index} (hz : z ∈ indices n) :
    block o z ⊆ Ico o (o + 2^n) := by
  obtain ⟨h₁,h₂⟩ := mem_indices.mp hz
  refine Ico_subset_Ico (le_add_of_nonneg_right (by positivity)) ?_
  unfold start
  apply add_le_add_right
  have h : (z.2+1 : ℕ) * 2^z.1 ≤ 2^n := by
    rw [← Nat.sub_add_cancel h₁, pow_add]
    exact Nat.mul_le_mul_right _ h₂
  exact_mod_cast h

private theorem eq_of_mem_block {o j : ℤ} {z z' : Index} (hj : j ∈ block o z)
    (hj' : j ∈ block o z') (he : z.1 = z'.1) : z = z' := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  obtain ⟨hc,hd⟩ := mem_Ico.mp hj'
  rw [← he] at hc hd
  have h₁ := (start_strictMono o z.1).lt_iff_lt.mp (ha.trans_lt hd)
  have h₂ := (start_strictMono o z.1).lt_iff_lt.mp (hc.trans_lt hb)
  exact Prod.ext he (by omega)

/-! The block containing a lattice point is uniquely determined by its height, avoiding any bound in terms of the total number of cells. -/
private theorem card_containing_le (o j : ℤ) (n : ℕ) :
    ((indices n).filter (fun z => j ∈ block o z)).card ≤ n+1 := by
  refine (card_le_card_of_injOn (t := range (n+1)) Prod.fst ?_ ?_).trans_eq (card_range _)
  · intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_indices.mp (mem_filter.mp hz).1).1)
  · intro z hz z' hz' h
    exact eq_of_mem_block (mem_filter.mp hz).2 (mem_filter.mp hz').2 h

structure Covers (o : ℤ) (S : Finset Index) (I : Finset ℤ) : Prop where
  union_eq : S.biUnion (block o) = I
  disjoint : (↑S : Set Index).PairwiseDisjoint (block o)

variable {o p q r : ℤ} {S U : Finset Index} {I : Finset ℤ}

theorem Covers.subset (h : Covers o S I) {z : Index} (hz : z ∈ S) :
    block o z ⊆ I := h.union_eq ▸ subset_biUnion_of_mem (block o) hz

theorem Covers.sum_eq {E : Type*} [AddCommMonoid E] (h : Covers o S I) (f : ℤ → E) :
    ∑ j ∈ I, f j = ∑ z ∈ S, ∑ j ∈ block o z, f j := by
  rw [← h.union_eq, sum_biUnion h.disjoint]

theorem Covers.union (hs : Covers o S (Ico p r)) (hu : Covers o U (Ico r q))
    (hp : p ≤ r) (hq : r ≤ q) : Covers o (S ∪ U) (Ico p q) := by
  constructor
  · rw [union_biUnion, hs.union_eq, hu.union_eq, Ico_union_Ico_eq_Ico hp hq]
  · rw [coe_union]
    exact hs.disjoint.union hu.disjoint fun _ hz _ hz' _ =>
      (Ico_disjoint_Ico_consecutive p r q).mono (hs.subset hz) (hu.subset hz')


/-- Each match with the left or right endpoint of the parent block saves one height factor. -/
@[expose] def budget (h : ℕ) (a b p q : ℤ) : ℕ :=
  1 + (if a < p then h else 0) + (if q < b then h else 0)

private theorem budget_le (h : ℕ) (a b p q : ℤ) : budget h a b p q ≤ 2*h+1 := by
  unfold budget
  split_ifs <;> omega

private theorem budget_left (h : ℕ) (a m b p q : ℤ) (hm : m ≤ b) :
    budget h a m p q ≤ budget (h+1) a b p q := by
  unfold budget
  split_ifs <;> omega

private theorem budget_right (h : ℕ) (a m b p q : ℤ) (hm : a ≤ m) :
    budget h m b p q ≤ budget (h+1) a b p q := by
  unfold budget
  split_ifs <;> omega

private theorem budget_both (h : ℕ) (a m b p q : ℤ)
    (hn : a < p ∨ q < b) :
    budget h a m p m + budget h m b m q ≤ budget (h+1) a b p q := by
  simp only [budget, lt_self_iff_false, ite_false]
  split_ifs <;> omega

private theorem cover_full {n h m : ℕ} (o : ℤ) (hz : (h,m) ∈ indices n) :
    ∃ S ⊆ indices n, Covers o S (Ico (start o h m) (start o h (m+1))) ∧
      S.card ≤ budget h (start o h m) (start o h (m+1)) (start o h m) (start o h (m+1)) := by
  refine ⟨{(h,m)}, singleton_subset_iff.mpr hz, ⟨singleton_biUnion, ?_⟩, ?_⟩
  · rw [coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  · simp [budget]

private theorem cover_subinterval {n h m : ℕ} {o p q : ℤ}
    (hz : (h,m) ∈ indices n) (hp : start o h m ≤ p) (hq : q ≤ start o h (m+1)) :
    ∃ S ⊆ indices n, Covers o S (Ico p q) ∧
      S.card ≤ budget h (start o h m) (start o h (m+1)) p q := by
  induction h generalizing m p q with
  | zero =>
    rw [start_succ, pow_zero] at hq
    rcases le_or_gt q p with he | he
    · refine ⟨∅, empty_subset _, ⟨?_, ?_⟩, by simp⟩
      · simp [Ico_eq_empty_of_le he]
      · simp
    · have he₁ : p = start o 0 m := by omega
      have he₂ : q = start o 0 (m+1) := by rw [start_succ, pow_zero]; omega
      rw [he₁, he₂]
      exact cover_full o hz
  | succ h ih =>
    by_cases he : p = start o (h+1) m ∧ q = start o (h+1) (m+1)
    · rw [he.1, he.2]
      exact cover_full o hz
    have hn : start o (h+1) m < p ∨ q < start o (h+1) (m+1) := by omega
    have hl : start o (h+1) m = start o h (2*m) := by
      simp only [start, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hr : start o (h+1) (m+1) = start o h (2*m+1+1) := by
      simp only [start, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hl] at hp
    rw [hr] at hq
    rw [hl, hr] at hn ⊢
    obtain ⟨h₁,h₂⟩ := mem_indices.mp hz
    change h+1 ≤ n at h₁
    change m < 2^(n-(h+1)) at h₂
    have hpow : 2^(n-h) = 2^(n-(h+1))*2 := by
      rw [← pow_succ, show n-(h+1)+1 = n-h by omega]
    have hleft : (h,2*m) ∈ indices n :=
      mem_indices.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    have hright : (h,2*m+1) ∈ indices n :=
      mem_indices.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    have hm := start_strictMono o h
    rcases le_or_gt q (start o h (2*m+1)) with hq' | hq'
    · obtain ⟨S,hS,hs,hb⟩ := ih hleft hp hq'
      exact ⟨S,hS,hs,hb.trans (budget_left _ _ _ _ _ _ (hm.monotone (by omega)))⟩
    rcases le_or_gt (start o h (2*m+1)) p with hp' | hp'
    · obtain ⟨S,hS,hs,hb⟩ := ih hright hp' hq
      exact ⟨S,hS,hs,hb.trans (budget_right _ _ _ _ _ _ (hm.monotone (by omega)))⟩
    obtain ⟨S,hS,hs,hb⟩ := ih hleft hp le_rfl
    obtain ⟨U,hU,hu,hb'⟩ := ih hright le_rfl hq
    exact ⟨S ∪ U, union_subset hS hU, hs.union hu hp'.le hq'.le,
      (card_union_le S U).trans ((Nat.add_le_add hb hb').trans (budget_both _ _ _ _ _ _ hn))⟩

/-- Disjoint dyadic cover of an arbitrary half-open interval; empty intervals allow swapped endpoints. -/
theorem cover {n : ℕ} (hp : o ≤ p) (hq : q ≤ o + 2^n) :
    ∃ S ⊆ indices n, Covers o S (Ico p q) ∧ S.card ≤ budget n o (o+2^n) p q := by
  have hz : (n,0) ∈ indices n := by simp
  have he : start o n 0 = o := by simp [start]
  have he' : start o n (0+1) = o + 2^n := by rw [start_succ, he]
  simpa only [he, he'] using cover_subinterval (o := o) hz (he.trans_le hp) (hq.trans_eq he'.symm)

private theorem cover_card {n : ℕ} (hp : o ≤ p) (hq : q ≤ o + 2^n) :
    ∃ S ⊆ indices n, Covers o S (Ico p q) ∧ S.card ≤ 2*n+1 := by
  obtain ⟨S,hS,hc,hb⟩ := cover hp hq
  exact ⟨S,hS,hc,hb.trans (budget_le _ _ _ _ _)⟩

private theorem cover_prefix {n : ℕ} (hq : q ≤ o + 2^n) :
    ∃ S ⊆ indices n, Covers o S (Ico o q) ∧ S.card ≤ n+1 := by
  obtain ⟨S,hS,hc,hb⟩ := cover le_rfl hq
  refine ⟨S,hS,hc,hb.trans ?_⟩
  unfold budget
  split_ifs <;> omega

private theorem cover_suffix {n : ℕ} (hp : o ≤ p) :
    ∃ S ⊆ indices n, Covers o S (Ico p (o+2^n)) ∧ S.card ≤ n+1 := by
  obtain ⟨S,hS,hc,hb⟩ := cover (n := n) hp le_rfl
  refine ⟨S,hS,hc,hb.trans ?_⟩
  unfold budget
  split_ifs <;> omega

/-- Rectangular axes at the same height are pairwise disjoint. -/
private theorem disjoint_at_level (o : ℤ) (n h : ℕ) :
    (↑((indices n).filter (fun z => z.1 = h)) : Set Index).PairwiseDisjoint (block o) := by
  intro z hz z' hz' hne
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  exact hne (eq_of_mem_block hj hj' ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm))

/-- The column-mass cost over indexed blocks equals the number of heights, independent of the total cell count. -/
theorem sum_containing_le {n : ℕ} {F : Index → ℝ} {C : ℝ} (o j : ℤ)
    (hC : 0 ≤ C) (h : ∀ z ∈ indices n, j ∈ block o z → F z ≤ C)
    (hz : ∀ z ∈ indices n, j ∉ block o z → F z = 0) :
    ∑ z ∈ indices n, F z ≤ (n+1 : ℝ) * C := by
  let S := (indices n).filter (fun z => j ∈ block o z)
  have he : S ⊆ indices n := filter_subset _ _
  rw [← sum_subset he (fun z hzn hzs => hz z hzn
    (fun hj => hzs (mem_filter.mpr ⟨hzn,hj⟩)))]
  refine (sum_le_sum (fun z hz => h z (he hz) (mem_filter.mp hz).2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_containing_le o j n) hC

end CriticalNS.DyadicIntervals

end Shard_DyadicIntervals

section Shard_DampedWeight

/-!
# Time Cutoffs and Free Weights

The same error operator accepts an arbitrary time weight. The truncated version uses a monotone smooth transition whose derivatives
vanish at both endpoints of the window; the untruncated version simply uses the constant 1, introducing no artificial time scale.
-/

namespace CriticalNS.Damped

open Set Filter
open scoped ContDiff Topology

variable {ι : Type} {T t x : ℝ}

@[expose] def timeCutoff (x : ℝ) : ℝ := Real.smoothTransition (2-2*x)

@[expose] def timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) (t : ℝ) : ℝ :=
  timeCutoff ((t-s j)/T)

@[expose] def cutoffError (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι) (s : ι → ℝ)
    (weightFn : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t : ℝ) : Slice :=
  prefixSolution L r₀ v a b I s (fun j => deriv (weightFn j)) Y t t

theorem cutoffError_free (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι) (s : ι → ℝ)
    (Y : ι → ℝ → Slice) (t : ℝ) :
    cutoffError L r₀ v a b I s (fun _ _ => 1) Y t = 0 := by
  simp [cutoffError, prefixSolution]

private theorem smooth_timeCutoff : ContDiff ℝ ∞ timeCutoff := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ => 2-2*x) := contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact Real.smoothTransition.contDiff.comp hc

private theorem timeCutoff_nonneg (x : ℝ) : 0 ≤ timeCutoff x := Real.smoothTransition.nonneg _

private theorem timeCutoff_le_one (x : ℝ) : timeCutoff x ≤ 1 := Real.smoothTransition.le_one _

private theorem timeCutoff_one (hx : x ≤ 1/2) : timeCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem timeCutoff_zero (hx : 1 ≤ x) : timeCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem timeCutoff_antitone : Antitone timeCutoff :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

private theorem timeCutoff_deriv_left (hx : x ≤ 1/2) : deriv timeCutoff x = 0 :=
  IsLocalMax.deriv_eq_zero (f := timeCutoff)
    (.of_forall fun y => (timeCutoff_le_one y).trans_eq (timeCutoff_one hx).symm)

private theorem timeCutoff_deriv_right (hx : 1 ≤ x) : deriv timeCutoff x = 0 :=
  IsLocalMin.deriv_eq_zero (f := timeCutoff)
    (.of_forall fun y => (timeCutoff_zero hx).trans_le (timeCutoff_nonneg y))

private theorem timeCutoff_deriv_support : Function.support (deriv timeCutoff) ⊆ Ioo (1/2) 1 := by
  intro y hy
  exact ⟨lt_of_not_ge (fun h => hy (timeCutoff_deriv_left h)),
    lt_of_not_ge (fun h => hy (timeCutoff_deriv_right h))⟩

private theorem compact_timeCutoff_deriv : HasCompactSupport (deriv timeCutoff) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (timeCutoff_deriv_support.trans Ioo_subset_Icc_self)

private theorem smooth_timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) :
    ContDiff ℝ ∞ (timeWeight T s j) :=
  smooth_timeCutoff.comp ((contDiff_id.sub contDiff_const).div_const T)

theorem contDiff_timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) :
    ContDiff ℝ 1 (timeWeight T s j) :=
  (smooth_timeWeight T s j).of_le (by simp)

theorem timeWeight_self (T : ℝ) (s : ι → ℝ) (j : ι) : timeWeight T s j (s j) = 1 :=
  timeCutoff_one (by simp)

theorem abs_timeWeight_le (T : ℝ) (s : ι → ℝ) (j : ι) (t : ℝ) :
    |timeWeight T s j t| ≤ 1 := by
  rw [timeWeight, abs_of_nonneg (timeCutoff_nonneg _)]
  exact timeCutoff_le_one _

private theorem timeWeight_one (hT : 0 < T) {s : ι → ℝ} {j : ι} (h : t - s j ≤ T/2) :
    timeWeight T s j t = 1 :=
  timeCutoff_one ((div_le_iff₀ hT).mpr (by linarith))

private theorem timeWeight_zero (hT : 0 < T) {s : ι → ℝ} {j : ι} (h : T ≤ t - s j) :
    timeWeight T s j t = 0 :=
  timeCutoff_zero ((le_div_iff₀ hT).mpr (by linarith))

private theorem deriv_timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) (t : ℝ) :
    deriv (timeWeight T s j) t = deriv timeCutoff ((t-s j)/T) / T := by
  have h := (smooth_timeCutoff.differentiable (by simp) ((t-s j)/T)).hasDerivAt
  unfold timeWeight
  simpa only [Function.comp_def, mul_one_div] using
    (h.comp t (((hasDerivAt_id' t).sub_const (s j)).div_const T)).deriv

private theorem deriv_timeWeight_support (hT : 0 < T) {s : ι → ℝ} {j : ι}
    (h : deriv (timeWeight T s j) t ≠ 0) : T/2 < t-s j ∧ t-s j < T := by
  rw [deriv_timeWeight] at h
  have hh := timeCutoff_deriv_support (show (t-s j)/T ∈ Function.support (deriv timeCutoff)
    from fun he => h (by rw [he, zero_div]))
  exact ⟨by linarith [(lt_div_iff₀ hT).mp hh.1], by linarith [(div_lt_iff₀ hT).mp hh.2]⟩

private theorem deriv_timeWeight_self (T : ℝ) (s : ι → ℝ) (j : ι) :
    deriv (timeWeight T s j) (s j) = 0 := by
  rw [deriv_timeWeight, timeCutoff_deriv_left (by simp), zero_div]

variable {p q : ℤ}

theorem abelMass_free (p q : ℤ) : abelMass p q (fun _ => 1) ≤ 1 := by
  rcases lt_or_ge p q with h | h
  · simp [abelMass_eq h]
  · simp [abelMass, Finset.Ico_eq_empty_of_le h]

private theorem abelMass_mono_weight (hpq : p < q) {f : ℤ → ℝ}
    (h : MonotoneOn f (↑(Finset.Ico p q) : Set ℤ)) (hpos : 0 ≤ f (q-1)) :
    abelMass p q f = 2 * f (q-1) - f p := by
  rw [abelMass_eq hpq, abs_of_nonneg hpos]
  have he : (∑ i ∈ Finset.Ico p (q-1), |f (i+1) - f i|) = f (q-1) - f p := by
    rw [← neg_sub (f p), ← sum_Ico_diff f (by omega), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    have hi' : f i ≤ f (i+1) := h (Finset.mem_Ico.mpr (by omega))
      (Finset.mem_Ico.mpr (by omega)) (by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hi'), neg_sub]
  rw [he]
  ring

theorem abelMass_timeWeight (hT : 0 < T) {s : ℤ → ℝ}
    (hs : MonotoneOn s (↑(Finset.Ico p q) : Set ℤ)) (t : ℝ) :
    abelMass p q (fun j => timeWeight T s j t) ≤ 2 := by
  rcases lt_or_ge p q with hpq | hpq
  · have hm : MonotoneOn (fun j => timeWeight T s j t) (↑(Finset.Ico p q) : Set ℤ) :=
      fun _ hi _ hj hij => timeCutoff_antitone
        (div_le_div_of_nonneg_right (sub_le_sub_left (hs hi hj hij) t) hT.le)
    rw [abelMass_mono_weight hpq hm (timeCutoff_nonneg _)]
    exact (sub_le_self _ (timeCutoff_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (timeCutoff_le_one _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (mul_one _))
  · simp [abelMass, Finset.Ico_eq_empty_of_le hpq]

end CriticalNS.Damped

end Shard_DampedWeight

section Shard_DampedAgeInput

/-!
# Compressed-Heat-Age Inputs and Order-by-Order Bounds

Integrate the heat-time variation on each ordered partial derivative first, then sum with physical weights.
The spatial order remains k throughout, without introducing order-(k+2) transport estimates.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d ν c p s t u R x y : ℝ} {μ η : Measure Torus} {G : Slice} {M : TensorField}
  {Y : ℝ → Slice}

@[expose] def ageOrder (hc : c < 1/4) (j : ℕ) : ℝ :=
  (mixed_order_estimates hc 1 j).choose

private theorem ageOrder_pos (hc : c < 1/4) (j : ℕ) : 0 < ageOrder hc j :=
  (mixed_order_estimates hc 1 j).choose_spec.1

@[expose] def ageConstant (hc : c < 1/4) (k : ℕ) := ∑ l ∈ words k, ageOrder hc l.length

theorem ageConstant_pos (hc : c < 1/4) (k : ℕ) : 0 < ageConstant hc k :=
  Finset.sum_pos (fun _ _ => ageOrder_pos hc _) ⟨[], by simp⟩

@[expose] def weightedMixed (L d : ℝ) (i : ℕ) (l : List Axis) (U : ℝ → Slice) (t : ℝ) : Slice :=
  d ^ l.length • physicalMixed L i l U t

private theorem weightedMixed_zero (L d : ℝ) (l : List Axis) (U : ℝ → Slice) (t : ℝ) :
    weightedMixed L d 0 l U t = d ^ l.length • physicalPartial L l (U t) := by
  funext x
  simp only [weightedMixed, physicalMixed, physicalPartial, Pi.smul_apply, iteratedDeriv_zero]

theorem physicalL1_smul_eq (L a : ℝ) (f : Slice) :
    physicalL1 L (a • f) = |a| * physicalL1 L f := by
  rw [physicalL1_smul, physicalL1]
  ring

private theorem weightedMixed_size [SFinite μ] [SFinite η] (hd : 0 < d) (hL : 0 < L)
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


private theorem weightedMixed_hasDerivAt (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) (hG : Integrable G μ)
    (i : ℕ) (l : List Axis) (a : Torus) :
    HasDerivAt (fun r => weightedMixed L d i l (physicalPotential L d ν μ G) r a)
      (weightedMixed L d (i+1) l (physicalPotential L d ν μ G) t a) t :=
  (hasDerivAt_physicalMixed_potential hd hL ν t hG i l a).const_smul _

private theorem physicalPartial_ageProfile {U : ℝ → Slice} (hU : ∀ t, SmoothSlice (U t))
    (L d T p s u z : ℝ) (l : List Axis) :
    d^l.length • physicalPartial L l (ageProfile T p u (fun t => U (t-s)) z) =
      ageProfile T p (u-s) (weightedMixed L d 0 l U) z := by
  have he : age T p u z - s = age T p (u-s) z := by unfold age; ring
  rw [ageProfile, he, ageProfile, weightedMixed_zero, physicalPartial,
    partialsSlice_smul (hU _), smul_comm _ z⁻¹, smul_comm _ z⁻¹]
  rfl

private theorem HeatImpulse.age_order (h : HeatImpulse L d ν s R Y)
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

/-! Both endpoints preserve the d³ ratio under compressed heat age, transport, and normalization. -/
structure SliceSize (L d : ℝ) (k : ℕ) (C : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  one : sliceNorm L d k 1 f ≤ ENNReal.ofReal C
  top : sliceNorm L d k ∞ f ≤ ENNReal.ofReal (C / d^3)

variable {k : ℕ} {C D : ℝ} {f : Slice}

private theorem SliceSize.of_orders (hL : 0 < L) (hd : 0 < d) (hf : SmoothSlice f)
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

end Shard_DampedAgeInput

section Shard_DyadicSampling

/-!
# Finite Differences and Variation on Dyadic Grids

The total cost over all blocks along one axis is (n+1) times the uniaxial variation, and recovering a prefix requires only n+1 blocks.
Multiplying the spatial axis by a linear coordinate kills the left-face contribution while retaining lower-order terms in integral bounds.
-/

namespace CriticalNS.DyadicIntervals

open MeasureTheory

variable {n : ℕ} {z : Index} {a x C : ℝ} {i : ℤ}

@[expose] def left (z : Index) := start 0 z.1 z.2
@[expose] def right (z : Index) := start 0 z.1 (z.2+1)

private theorem left_le_right (z : Index) : left z ≤ right z :=
  (start_strictMono 0 z.1).monotone (Nat.le_succ z.2)

private theorem left_nonneg (z : Index) : 0 ≤ left z := by
  unfold left start; positivity

private theorem right_le (hz : z ∈ indices n) : right z ≤ 2^n := by
  have hi := block_subset 0 hz
  have he : right z - 1 ∈ block 0 z := by
    obtain ⟨j,hj⟩ := block_nonempty 0 z
    exact (block_last 0 z j hj).1
  have h := (Finset.mem_Ico.mp (hi he)).2
  omega

private theorem sum_steps (F : ℤ → ℝ) {l r : ℤ} (h : l ≤ r) :
    ∑ j ∈ Finset.Ico l r, (F (j+1) - F j) = F r - F l := by
  rw [← neg_sub (F l), ← Damped.sum_Ico_diff F h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (neg_sub _ _).symm

private theorem sum_differences_le (F : ℤ → ℝ)
    (h : ∀ i ∈ Finset.Ico 0 (2^n : ℤ), F i ≤ F (i+1)) :
    (∑ z ∈ indices n, (F (right z) - F (left z))) ≤
      (n+1 : ℝ) * (F (2^n) - F 0) := by
  let I := Finset.Ico 0 (2^n : ℤ)
  let d (i : ℤ) := F (i+1) - F i
  have he (z : Index) (hz : z ∈ indices n) :
      F (right z) - F (left z) = ∑ j ∈ I, if j ∈ block 0 z then d j else 0 := by
    rw [← sum_steps F (left_le_right z), ← Finset.sum_filter]
    have hEq : I.filter (fun j => j ∈ block 0 z) = block 0 z := by
      ext i
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp fun hi => by
        simpa only [I, zero_add] using block_subset 0 hz hi
    rw [hEq]
    rfl
  rw [Finset.sum_congr rfl he, Finset.sum_comm, ← sum_steps F (by positivity : (0:ℤ) ≤ 2^n),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => sum_containing_le 0 j (sub_nonneg.mpr (h j hj)) ?_ ?_
  · intro z _ hz
    rw [ite_eq_left hz]
  · intro z _ hz
    rw [ite_eq_right hz]

@[expose] def point (a : ℝ) (n : ℕ) (i : ℤ) : ℝ := a * i / 2^n
@[expose] def lo (a : ℝ) (n : ℕ) (z : Index) : ℝ := point a n (left z)
@[expose] def hi (a : ℝ) (n : ℕ) (z : Index) : ℝ := point a n (right z)
@[expose] def difference (a : ℝ) (n : ℕ) (z : Index) (f : ℝ → ℝ) : ℝ :=
  f (hi a n z) - f (lo a n z)

@[expose] def rampDiff (n : ℕ) (z : Index) (f : ℝ → ℝ) : ℝ :=
  difference 2 n z (fun t => t * f t)

@[simp] theorem point_zero (a : ℝ) (n : ℕ) : point a n 0 = 0 := by simp [point]
@[simp] theorem point_last (a : ℝ) (n : ℕ) : point a n (2^n) = a := by simp [point]

theorem point_mono (ha : 0 ≤ a) (n : ℕ) : Monotone (point a n) :=
  fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha)
    (by positivity)

theorem lo_nonneg (ha : 0 ≤ a) (n : ℕ) (z : Index) : 0 ≤ lo a n z :=
  (point_zero a n).symm.trans_le (point_mono ha n (left_nonneg z))

theorem lo_le_hi (ha : 0 ≤ a) (n : ℕ) (z : Index) : lo a n z ≤ hi a n z :=
  point_mono ha n (left_le_right z)

theorem hi_le (ha : 0 ≤ a) (hz : z ∈ indices n) : hi a n z ≤ a :=
  (point_mono ha n (right_le hz)).trans_eq (point_last a n)

theorem sum_length_le (ha : 0 ≤ a) (n : ℕ) :
    (∑ z ∈ indices n, (hi a n z - lo a n z)) ≤ (n+1 : ℝ) * a := by
  simpa only [hi, lo, point_last, point_zero, sub_zero] using
    sum_differences_le (n := n) (point a n) (fun _ _ => point_mono ha n (by omega))

theorem reconstruct {f : ℝ → ℝ} (h0 : f 0 = 0) (hC : 0 ≤ C)
    (hf : ∀ z ∈ indices n, |difference a n z f| ≤ C) (hi : i ∈ Finset.Icc 0 (2^n : ℤ)) :
    |f (point a n i)| ≤ (n+1 : ℝ) * C := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  obtain ⟨S,hS,hcov,hcard⟩ := cover_prefix (o := 0) (n := n)
    (q := i) (by rwa [zero_add])
  let F := fun j => f (point a n j)
  have he : f (point a n i) = ∑ z ∈ S, difference a n z f := by
    have h := sum_steps F h₁
    rw [hcov.sum_eq] at h
    have hzero : F 0 = 0 := by simp [F, h0]
    rw [hzero, sub_zero] at h
    refine h.symm.trans (Finset.sum_congr rfl fun z _ => ?_)
    exact sum_steps F (left_le_right z)
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ C fun z hz => hf z (hS hz)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

theorem reconstruct_ramp {f : ℝ → ℝ} (hC : 0 ≤ C)
    (hf : ∀ z ∈ indices n, |rampDiff n z f| ≤ C) (hi : i ∈ Finset.Icc 0 (2^n : ℤ))
    (hi' : 1 ≤ point 2 n i) : |f (point 2 n i)| ≤ (n+1 : ℝ) * C := by
  have h := reconstruct (a := 2) (f := fun t => t * f t) (zero_mul _) hC hf hi
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hi')] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) hi').trans h


private theorem sum_rampDiff_le {f g : ℝ → ℝ} (n : ℕ)
    (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    (∑ z ∈ indices n, |rampDiff n z f|) ≤
      (n+1 : ℝ) * ∫ t in (0:ℝ)..2, (|f t| + 2 * |g t|) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  let H (t : ℝ) := |f t| + 2 * |g t|
  have hc : Continuous H := hf.abs.add (continuous_const.mul hg.abs)
  let F (j : ℤ) := ∫ t in (0:ℝ)..point 2 n j, H t
  have he (i j : ℤ) : F j - F i = ∫ t in point 2 n i..point 2 n j, H t := by
    have h' := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (point 2 n i))
      (hc.intervalIntegrable _ (point 2 n j))
    unfold F
    linarith
  have hm (i : ℤ) (_ : i ∈ Finset.Ico 0 (2^n : ℤ)) : F i ≤ F (i+1) := by
    rw [← sub_nonneg, he]
    exact intervalIntegral.integral_nonneg (point_mono zero_le_two n (by omega))
      fun _ _ => add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))
  have hsum := sum_differences_le F hm
  rw [he, point_last, point_zero] at hsum
  refine (Finset.sum_le_sum ?_).trans hsum
  intro z hz
  have hder (t : ℝ) : HasDerivAt (fun t => t * f t) (f t + t * g t) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).fun_mul (h t)
  have hcont : Continuous (fun t => f t + t*g t) := hf.add (continuous_id.mul hg)
  have hle := lo_le_hi zero_le_two n z
  rw [rampDiff, difference, he]
  refine (le_of_eq (congrArg abs (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := lo 2 n z) (b := hi 2 n z) (fun t _ => hder t)
    (hcont.intervalIntegrable _ _)).symm)).trans ?_
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans
    (intervalIntegral.integral_mono_on hle (hcont.abs.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) ?_)
  intro t ht
  have ht' := (lo_nonneg zero_le_two n z).trans ht.1
  have ht'' := ht.2.trans (hi_le zero_le_two hz)
  exact (abs_add_le _ _).trans (add_le_add le_rfl (by
    rw [abs_mul, abs_of_nonneg ht']; exact mul_le_mul_of_nonneg_right ht'' (abs_nonneg _)))

theorem point_below (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (n : ℕ) :
    ∃ i ∈ Finset.Icc 0 (2^n : ℤ), point a n i ≤ x ∧ x - point a n i ≤ a/2^n := by
  let t := x * 2^n / a
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hx.1 (by positivity)) ha.le
  have ht' : t ≤ 2^n := (div_le_iff₀ ha).mpr (by
    rw [mul_comm (2^n : ℝ)]
    exact mul_le_mul_of_nonneg_right hx.2 (by positivity))
  have hu : (⌊t⌋ : ℝ) ≤ 2^n := (Int.floor_le t).trans ht'
  refine ⟨⌊t⌋, Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr ht, by exact_mod_cast hu⟩, ?_, ?_⟩
  · rw [point, div_le_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ ha).mp (Int.floor_le t)
  · have h := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one t)
    unfold point
    field_simp
    linarith

theorem point_above (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (n : ℕ) :
    ∃ i ∈ Finset.Icc 0 (2^n : ℤ), x ≤ point a n i ∧ point a n i - x ≤ a/2^n := by
  let t := x * 2^n / a
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hx.1 (by positivity)) ha.le
  have ht' : t ≤ 2^n := (div_le_iff₀ ha).mpr (by
    rw [mul_comm (2^n : ℝ)]
    exact mul_le_mul_of_nonneg_right hx.2 (by positivity))
  refine ⟨⌈t⌉, Finset.mem_Icc.mpr ⟨Int.ceil_nonneg ht, Int.ceil_le.mpr
    (by push_cast; exact ht')⟩, ?_, ?_⟩
  · rw [point, le_div_iff₀ (by positivity), mul_comm a]
    exact (div_le_iff₀ ha).mp (Int.le_ceil t)
  · have h := Int.ceil_lt_add_one t
    have h' := (lt_div_iff₀ ha).mp (show (⌈t⌉ : ℝ) - 1 < x * 2^n/a from
      sub_lt_iff_lt_add.mpr h)
    unfold point
    field_simp
    linarith

end CriticalNS.DyadicIntervals

end Shard_DyadicSampling

section Shard_DampedAxis

/-!
# Axis-Wise Weighted Dyadic Differences on the Torus

Multiplying the function by the shifted coordinate automatically kills the left face. The two-period integral along one axis
is converted via Haar translation averaging into an integral over the whole torus, yielding an exact factor of 2.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set MeasureTheory
open scoped ContDiff

variable {n : ℕ} {f g : Torus → ℝ} {i j : Axis} {t : ℝ}

@[expose] def axisDiff (j : Axis) (n : ℕ) (z : Index) (f : Torus → ℝ) (x : Torus) : ℝ :=
  rampDiff n z (fun t => f (axisSet j x t))

theorem smooth_axisDiff (hf : SmoothScalar f) (j : Axis) (n : ℕ) (z : Index) :
    SmoothScalar (axisDiff j n z f) :=
  (contDiff_const.mul (smooth_axisSet hf j (hi 2 n z))).sub
    (contDiff_const.mul (smooth_axisSet hf j (lo 2 n z)))

theorem partialX_axisDiff (hf : SmoothScalar f) (hij : i ≠ j) (n : ℕ) (z : Index) :
    partialX i (axisDiff j n z f) = axisDiff j n z (partialX i f) := by
  funext x
  have hd (t : ℝ) : HasDerivAt (fun r => f (axisSet j (x + project (Pi.single i r)) t))
      (partialX i f (axisSet j x t)) 0 := by
    simp_rw [axisSet_shift hij]
    simpa [show project 0 = 0 by ext j; simp [project]] using hasDerivAt_shift hf i (axisSet j x t) 0
  exact (((hd (hi 2 n z)).const_mul _).sub ((hd (lo 2 n z)).const_mul _)).deriv

private theorem integral_two_circle {F : UnitAddCircle → ℝ} (hF : Continuous F) :
    (∫ t in (0:ℝ)..2, F (t : UnitAddCircle)) = 2 * ∫ y, F y := by
  have hf : Continuous (fun t : ℝ => F (t : UnitAddCircle)) :=
    hF.comp (AddCircle.continuous_mk' 1)
  have ha := UnitAddCircle.intervalIntegral_preimage 0 F
  have hb := UnitAddCircle.intervalIntegral_preimage 1 F
  rw [zero_add] at ha
  rw [one_add_one_eq_two] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 1) (hf.intervalIntegrable _ 2), ha, hb, two_mul]

private theorem axisSet_circle (j : Axis) (x : Torus) (y : UnitAddCircle) :
    Function.update x j (x j + y) = x + Pi.single j y := by
  funext k
  by_cases h : k = j
  · subst k; simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

private theorem integral_two_axis (hf : Continuous f) (j : Axis) (x : Torus) :
    (∫ t in (0:ℝ)..2, f (axisSet j x t)) =
      2 * ∫ y : UnitAddCircle, f (x + Pi.single j y) := by
  let F (y : UnitAddCircle) := f (Function.update x j y)
  have hc : Continuous F := hf.comp (continuous_const.update j continuous_id)
  rw [show (∫ t in (0:ℝ)..2, f (axisSet j x t)) = 2 * ∫ y, F y from
      integral_two_circle hc, ← integral_add_left_eq_self F (x j)]
  simp only [F, axisSet_circle]

private theorem integral_axis_average (hf : Continuous f) (j : Axis) :
    (∫ x, (∫ y : UnitAddCircle, f (x + Pi.single j y)) ∂dx) = ∫ x, f x ∂dx := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  have hc : Continuous (fun p : Torus × UnitAddCircle => f (p.1 + Pi.single j p.2)) :=
    hf.comp (continuous_fst.add ((continuous_single j).comp continuous_snd))
  have h := hc.integrable_of_hasCompactSupport (μ := dx.prod volume) (.of_compactSpace _)
  rw [integral_integral_swap h]
  simp_rw [integral_add_right_eq_self f]
  simp [integral_const, Measure.real_def]

private theorem integrable_axis_average (hf : Continuous f) (j : Axis) :
    Integrable (fun x => ∫ y : UnitAddCircle, f (x + Pi.single j y)) dx := by
  have hc : Continuous (fun p : Torus × UnitAddCircle => f (p.1 + Pi.single j p.2)) :=
    hf.comp (continuous_fst.add ((continuous_single j).comp continuous_snd))
  exact (hc.integrable_of_hasCompactSupport (μ := dx.prod volume)
    (.of_compactSpace _)).integral_prod_left

@[expose] def mass (f : Torus → ℝ) : ℝ := ∫ x, |f x| ∂dx

theorem mass_nonneg (f : Torus → ℝ) : 0 ≤ mass f :=
  integral_nonneg fun _ => abs_nonneg _

theorem sum_axisDiff_mass (hf : SmoothScalar f) (j : Axis) (n : ℕ) :
    (∑ z ∈ indices n, mass (axisDiff j n z f)) ≤
      ((n+1 : ℝ)*2) * (mass f + 2 * mass (partialX j f)) := by
  let H (x : Torus) := |f x| + 2 * |partialX j f x|
  have hc : Continuous H := hf.continuous.abs.add (continuous_const.mul
    (hf.partialX j).continuous.abs)
  have he (x : Torus) : (∑ z ∈ indices n, |axisDiff j n z f x|) ≤
      ((n+1 : ℝ)*2) * ∫ y : UnitAddCircle, H (x + Pi.single j y) := by
    rw [mul_assoc, ← integral_two_axis hc]
    exact sum_rampDiff_le n (hasDerivAt_axisSet hf j x)
      ((hf.partialX j).continuous.comp (continuous_const.update j (AddCircle.continuous_mk' 1)))
  have hi (z : Index) (_ : z ∈ indices n) :
      Integrable (fun x => |axisDiff j n z f x|) dx :=
    (smooth_axisDiff hf j n z).continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb := integral_mono (integrable_finsetSum _ hi)
    ((integrable_axis_average hc j).const_mul ((n+1 : ℝ)*2)) he
  rw [integral_finsetSum _ hi, integral_const_mul, integral_axis_average hc j] at hb
  refine hb.trans_eq ?_
  unfold H mass
  rw [integral_add (hf.continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hf.partialX j).continuous.abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul 2), integral_const_mul]

@[expose] def axisDiffLinear (j : Axis) (n : ℕ) (z : Index) : (Torus → ℝ) →ₗ[ℝ] (Torus → ℝ) where
  toFun := axisDiff j n z
  map_add' f g := by
    funext x
    simp only [axisDiff, rampDiff, difference, Pi.add_apply]; ring
  map_smul' c f := by
    funext x
    simp only [axisDiff, rampDiff, difference, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem axisDiff_sum {ι : Type*} (j : Axis) (n : ℕ) (z : Index) (S : Finset ι)
    (F : ι → Torus → ℝ) :
    axisDiff j n z (∑ a ∈ S, F a) = ∑ a ∈ S, axisDiff j n z (F a) :=
  map_sum (axisDiffLinear j n z) _ _

private theorem axisDiff_smul (j : Axis) (n : ℕ) (z : Index) (c : ℝ) (f : Torus → ℝ) :
    axisDiff j n z (c • f) = c • axisDiff j n z f :=
  (axisDiffLinear j n z).map_smul c f

private theorem axisDiff_ignore (i : Axis) (n : ℕ) (z : Index) (f : Torus → ℝ) (x : Torus) (t : ℝ) :
    axisDiff i n z f (axisSet i x t) = axisDiff i n z f x := by
  simp only [axisDiff, rampDiff, difference, axisSet_idem]

private theorem axisDiff_ignore_of_ignore (hij : i ≠ j)
    (hf : ∀ x t, f (axisSet i x t) = f x) (n : ℕ) (z : Index) (x : Torus) (t : ℝ) :
    axisDiff j n z f (axisSet i x t) = axisDiff j n z f x := by
  simp only [axisDiff, rampDiff, difference, axisSet_comm hij.symm, hf]

end CriticalNS.Damped

end Shard_DampedAxis
