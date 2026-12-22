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

open CriticalNS.Fourier MeasureTheory

namespace CriticalNS.Damped

/-!
## Abel Summation for Signed Prefixes

Weights may be specified after selection. The constant uses the absolute value of the final weight plus the discrete total variation,
with zero cost on an empty prefix; norms are taken solely on merged prefixes throughout.
-/

section

open Finset
open scoped ENNReal

variable {p q : ℤ} {ω : ℤ → ℝ}

private theorem sum_Ico_diff {E : Type*} [AddCommGroup E] (f : ℤ → E) (hpq : p ≤ q) :
    ∑ i ∈ Ico p q, (f i - f (i + 1)) = f p - f q := by
  rw [sum_sub_distrib, sum_Ico_add' f p q 1, Ico_add_one_add_one_eq_Ioc, sub_eq_sub_iff_add_eq_add,
    add_comm _ (f q), ← sum_insert (by simp), ← sum_insert (by simp), insert_right_Ico hpq, insert_left_Ioc hpq]

@[expose] def abelWeight (q : ℤ) (ω : ℤ → ℝ) (i : ℤ) : ℝ := if i + 1 < q then ω i - ω (i + 1) else ω i
@[expose] def abelMass (p q : ℤ) (ω : ℤ → ℝ) : ℝ := ∑ i ∈ Ico p q, |abelWeight q ω i|

theorem abelMass_nonneg (p q : ℤ) (ω : ℤ → ℝ) : 0 ≤ abelMass p q ω := sum_nonneg fun _ _ => abs_nonneg _

theorem abelMass_eq (hpq : p < q) (ω : ℤ → ℝ) :
    abelMass p q ω = |ω (q - 1)| + ∑ i ∈ Ico p (q - 1), |ω (i + 1) - ω i| := by
  rw [abelMass, show Ico p q = insert (q - 1) (Ico p (q - 1)) by
      rw [insert_right_Ico (by omega), ← Ico_add_one_right_eq_Icc, sub_add_cancel],
    sum_insert (by simp)]
  simp only [abelWeight, sub_add_cancel, lt_self_iff_false, ite_false]
  exact congrArg _ (sum_congr rfl fun i hi => by rw [ite_eq_left (by have := (mem_Ico.mp hi).2; omega), abs_sub_comm])

theorem abelMass_le {W : ℝ} (hpq : p < q) (hw : ∀ i ∈ Ico p q, |ω i| ≤ W) :
    abelMass p q ω ≤ W + ∑ i ∈ Ico p (q - 1), |ω (i + 1) - ω i| := by
  rw [abelMass_eq hpq]; exact add_le_add (hw _ (mem_Ico.mpr (by omega))) le_rfl

/-! When differences are dominated by increments of an increasing control function, only the two endpoints enter. -/
theorem sliceNorm_abel {Z : ℤ → Slice} {L d C : ℝ} {k : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r) (hC : 0 ≤ C) (ω : ℤ → ℝ)
    (hZ : ∀ j ∈ Ico p q, SmoothSlice (Z j))
    (hb : ∀ i ∈ Ico p q, sliceNorm L d k r (∑ j ∈ Ico p (i + 1), Z j) ≤ ENNReal.ofReal C) :
    sliceNorm L d k r (∑ j ∈ Ico p q, ω j • Z j) ≤ ENNReal.ofReal (abelMass p q ω * C) := by
  have hsum_w {a : ℤ} (ha : a < q) : ∑ i ∈ Ico a q, abelWeight q ω i = ω a := by
    let f (i : ℤ) := if i < q then ω i else 0
    refine (sum_congr (s₂ := Ico a q) (g := fun i => f i - f (i + 1)) rfl fun i hi => ?_).trans
      ((sum_Ico_diff f ha.le).trans (by simp [f, ha]))
    simp only [f, ite_eq_left (mem_Ico.mp hi).2, abelWeight]; split <;> simp
  have habel : ∑ j ∈ Ico p q, ω j • Z j = ∑ i ∈ Ico p q, abelWeight q ω i • (∑ j ∈ Ico p (i + 1), Z j) := by
    calc _ = ∑ j ∈ Ico p q, ∑ i ∈ Ico p q, if j ≤ i then abelWeight q ω i • Z j else 0 :=
          sum_congr rfl fun j hj => by
            obtain ⟨hp, hq⟩ := mem_Ico.mp hj
            rw [← sum_filter, Ico_filter_le, max_eq_right hp, ← sum_smul, hsum_w hq]
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun i hi => by
            rw [show Ico p (i + 1) = (Ico p q).filter (fun j => j ≤ i) by
                have := (mem_Ico.mp hi).2; ext j; simp only [mem_Ico, mem_filter]; omega,
              smul_sum, sum_filter]
  have hs (i : ℤ) (hi : i ∈ Ico p q) : SmoothSlice (∑ j ∈ Ico p (i + 1), Z j) :=
    smoothSlice_sum _ fun j hj => hZ j (Ico_subset_Ico le_rfl (by have := (mem_Ico.mp hi).2; omega) hj)
  rw [habel, abelMass, sum_mul]
  refine sliceNorm_sum_of_bounds L d k hr (fun i hi => (hs i hi).smul _)
    (fun _ _ => mul_nonneg (abs_nonneg _) hC) fun i hi => ?_
  rw [sliceNorm_smul _ _ _ _ (hs i hi), ENNReal.ofReal_mul (abs_nonneg _)]; exact mul_le_mul_right (hb i hi) _

end

/-!
## Compressing Unbounded Heat Age onto a Closed Interval

Let w be the additional physical heat age, T the physical heat time, and z = exp(−p w / T).
Divide the heat response by z, setting it to zero at z = 0. The transformed first derivative comprises the T/p heat-equation term
and the denominator derivative term, requiring precisely the decay margin 2p ≤ c.
-/

section

open Set

variable {L d C D A p c T u x y z : ℝ} {f g : Slice} {F G : ℝ → Slice}

/-! Ratio between the two endpoints on the same heat band is d³. -/
structure BandSize (L d C : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  one : physicalL1 L f ≤ C
  top : ∀ x, ‖f x‖ ≤ C / d ^ 3

theorem BandSize.mono (h : BandSize L d C f) (hd : 0 ≤ d) (hC : C ≤ D) : BandSize L d D f :=
  ⟨h.smooth, h.one.trans hC, fun x => (h.top x).trans (div_le_div_of_nonneg_right hC (pow_nonneg hd _))⟩

theorem BandSize.add (hf : BandSize L d C f) (hg : BandSize L d D g) (hL : 0 ≤ L) :
    BandSize L d (C + D) (f + g) := by
  refine ⟨hf.smooth.add hg.smooth, le_trans ?_ (add_le_add hf.one hg.one), fun a => ?_⟩
  · rw [physicalL1, physicalL1, physicalL1, ← mul_add, ← integral_add hf.smooth.integrable.norm hg.smooth.integrable.norm]
    exact mul_le_mul_of_nonneg_left (integral_mono (hf.smooth.add hg.smooth).integrable.norm
      (hf.smooth.integrable.norm.add hg.smooth.integrable.norm) fun _ => norm_add_le _ _) (pow_nonneg hL _)
  · rw [add_div]; exact (norm_add_le _ _).trans (add_le_add (hf.top a) (hg.top a))

theorem BandSize.smul (hf : BandSize L d C f) (a : ℝ) : BandSize L d (|a| * C) (a • f) :=
  ⟨hf.smooth.smul a,
    by simp only [physicalL1, Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul]
       rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hf.one (abs_nonneg _),
    fun x => by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hf.top x) (abs_nonneg _)⟩

/-- Here u is the time difference between the final cell and the current cell, or equivalently shifted to the final cell time. -/
@[expose] def age (T p u z : ℝ) : ℝ := u - T / p * Real.log z
@[expose] def ageProfile (T p u : ℝ) (F : ℝ → Slice) (z : ℝ) : Slice := z⁻¹ • F (age T p u z)
def ageSlope (T p u : ℝ) (F G : ℝ → Slice) (z : ℝ) : Slice :=
  (-(z ^ 2)⁻¹) • (F (age T p u z) + (T / p) • G (age T p u z))

theorem ageProfile_decode (hT : 0 < T) (hp : 0 < p) (u w : ℝ) (F : ℝ → Slice) :
    ageProfile T p u F (Real.exp (-(p / T * w))) = Real.exp (p / T * w) • F (u + w) := by
  rw [ageProfile, age, Real.log_exp, Real.exp_neg, inv_inv]; congr 2; field_simp; ring

@[simp] theorem ageProfile_zero (T p u : ℝ) (F : ℝ → Slice) : ageProfile T p u F 0 = 0 := by
  rw [ageProfile, inv_zero, zero_smul]

/-- The zero heat-age coordinate z = 0 corresponds to w → ∞. This endpoint is handled directly via z-decay,
and positive coordinates are integrated using the compressed derivative without differentiating at the endpoint. -/
private theorem ageProfile_diff (hL : 0 < L) (hd : 0 < d) (hT : 0 < T) (hp : 0 < p) (hc : 2 * p ≤ c)
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hfs : ∀ t, SmoothSlice (F t)) (hgs : ∀ t, SmoothSlice (G t))
    (hderiv : ∀ t a, HasDerivAt (fun r => F r a) (G t a) t) (hgc : ∀ a, Continuous (fun t => G t a))
    (hf : ∀ t, 0 ≤ t → BandSize L d (A * Real.exp (-(c / T * t))) (F t))
    (hg : ∀ t, 0 ≤ t → BandSize L d (A / T * Real.exp (-(c / T * t))) (G t)) :
    BandSize L d ((y - x) * ((1 + p⁻¹) * (A * Real.exp (-(c / T * u)))))
      (ageProfile T p u F y - ageProfile T p u F x) := by
  have hge {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) : 0 ≤ age T p u z := by
    unfold age; linarith [mul_nonpos_of_nonneg_of_nonpos (div_pos hT hp).le (Real.log_nonpos hz.1.le hz.2)]
  have hdec {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
      Real.exp (-(c / T * age T p u z)) ≤ Real.exp (-(c / T * u)) * z ^ 2 := by
    rw [show Real.exp (-(c / T * age T p u z)) = Real.exp (-(c / T * u)) * z ^ (c / p) by
        rw [age, Real.rpow_def_of_pos hz.1, ← Real.exp_add]; congr 1; field_simp; ring, ← Real.rpow_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 ((le_div_iff₀ hp).mpr hc)) (Real.exp_pos _).le
  rcases hx.eq_or_lt with rfl | hx'
  · rw [ageProfile_zero, sub_zero, sub_zero]
    rcases hxy.eq_or_lt with rfl | hy'
    · rw [ageProfile_zero, zero_mul]; exact ⟨fun _ => contDiff_const, by simp [physicalL1], by simp⟩
    refine ((hf _ (hge ⟨hy', hy⟩)).smul y⁻¹).mono hd.le ?_
    rw [abs_of_pos (inv_pos.mpr hy')]
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdec ⟨hy', hy⟩) hA) (inv_pos.mpr hy').le).trans_eq
      (by field_simp)).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (inv_pos.mpr hp).le)) hy'.le)
  · set C := (1 + p⁻¹) * (A * Real.exp (-(c / T * u)))
    let μ := volume.restrict (Ioc x y)
    have hIoc : ∀ᵐ z ∂μ, z ∈ Ioc x y := ae_restrict_mem measurableSet_Ioc
    have hslope (z : ℝ) (hz : z ∈ Ioc x y) : BandSize L d C (ageSlope T p u F G z) := by
      have hz' : z ∈ Ioc (0 : ℝ) 1 := ⟨hx.trans_lt hz.1, hz.2.trans hy⟩
      refine (((hf _ (hge hz')).add ((hg _ (hge hz')).smul (T / p)) hL.le).smul (-(z ^ 2)⁻¹)).mono hd.le ?_
      rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hz'.1 2)), abs_of_pos (div_pos hT hp), ← mul_assoc (T / p), ← add_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdec hz') (by positivity))
        (by positivity)).trans_eq (by have := hz'.1.ne'; unfold C; field_simp)
    have hmeas : Measurable (Function.uncurry (ageSlope T p u F G)) := by
      have hmF := measurable_uncurry_of_continuous_of_measurable (u := F)
        (fun a => continuous_iff_continuousAt.mpr fun t => (hderiv t a).continuousAt) (fun t => (hfs t).continuous.measurable)
      have hmG := measurable_uncurry_of_continuous_of_measurable (u := G) hgc (fun t => (hgs t).continuous.measurable)
      have hm : Measurable (fun q : ℝ × Torus => (age T p u q.1, q.2)) :=
        (measurable_const.sub (measurable_const.mul (Real.measurable_log.comp measurable_fst))).prodMk measurable_snd
      exact (measurable_fst.pow_const (2 : ℕ)).inv.neg.smul ((hmF.comp hm).add (measurable_const.smul (hmG.comp hm)))
    have hg_prod : Integrable (Function.uncurry (ageSlope T p u F G)) (μ.prod dx) :=
      Integrable.of_bound hmeas.aestronglyMeasurable (C / d ^ 3)
        ((Measure.quasiMeasurePreserving_fst.ae hIoc).mono fun _ hp => (hslope _ hp).top _)
    have hg_pt (a : Torus) : Integrable (fun z => ageSlope T p u F G z a) μ :=
      Integrable.of_bound (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (C / d ^ 3) (hIoc.mono fun _ hz => (hslope _ hz).top a)
    have hconst (b : ℝ) : (∫ _z, b ∂μ) = (y - x) * b := by
      rw [show μ = volume.restrict (Ioc x y) from rfl, setIntegral_const, Real.volume_real_Ioc,
        max_eq_left (sub_nonneg.mpr hxy), smul_eq_mul]
    have hpt (a : Torus) : ‖(ageProfile T p u F y - ageProfile T p u F x) a‖ ≤ ∫ z, ‖ageSlope T p u F G z a‖ ∂μ := by
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => ageProfile T p u F r a) (fun z hz => by
        have hz0 : 0 < z := hx'.trans_le (uIcc_of_le hxy ▸ hz).1
        refine (((hasDerivAt_id' z).inv hz0.ne').smul
          ((hderiv (age T p u z) a).scomp z (((Real.hasDerivAt_log hz0.ne').const_mul (T / p)).const_sub u))).congr_deriv ?_
        simp only [ageSlope, Function.comp_apply, Pi.smul_apply, Pi.add_apply, Pi.inv_apply, smul_add, smul_smul]
        rw [add_comm]; congr 2 <;> ring) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hg_pt a))
      rw [intervalIntegral.integral_of_le hxy] at he; rw [Pi.sub_apply, ← he]; exact norm_integral_le_integral_norm _
    have hsm : SmoothSlice (ageProfile T p u F y - ageProfile T p u F x) := ((hfs _).smul y⁻¹).sub ((hfs _).smul x⁻¹)
    refine ⟨hsm, ?_, fun a => ?_⟩
    · refine (mul_le_mul_of_nonneg_left ((integral_mono hsm.integrable.norm hg_prod.norm.integral_prod_right hpt).trans_eq
        (integral_integral_swap hg_prod.norm).symm) (pow_pos hL 3).le).trans ?_
      rw [← integral_const_mul, ← hconst C]
      exact integral_mono_ae (hg_prod.norm.integral_prod_left.const_mul _) (integrable_const _) (hIoc.mono fun _ hz => (hslope _ hz).one)
    · rw [mul_div_assoc, ← hconst (C / d ^ 3)]
      exact (hpt a).trans (integral_mono_ae (hg_pt a).norm (integrable_const _) (hIoc.mono fun _ hz => (hslope _ hz).top a))

end

/-!
## Damped Pairing Gain from a Free Splitting Scale

The two endpoint bounds multiply with exponents 2/3 and 1/3. The splitting parameter drops out of the scaling formula,
retaining the long-wave factor and the cost per additional spatial derivative; only the damped pairing term is improved here.
-/

section

variable {B d L r₀ t P Q s γ z : ℝ} {v : Velocity}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Torus → E}

@[expose] def balancedCost (B d β s : ℝ) : ℝ := B ^ ((2 - 2 * β) / 3) * d ^ (-(1 / 3 : ℝ)) * s ^ (1 / 3 : ℝ)
@[expose] def balancedConstant (z P Q : ℝ) : ℝ :=
  (midConstant * z + farConstant * (z ^ 2)⁻¹) * (P ^ (2 / 3 : ℝ) * Q ^ (1 / 3 : ℝ))

theorem balancedConstant_nonneg (hz : 0 ≤ z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ balancedConstant z P Q := by
  have := midConstant_nonneg; have := farConstant_nonneg; unfold balancedConstant; positivity

theorem balanced_scale (hB : 0 < B) (hd : 0 < d) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hs : 0 ≤ s) (β : ℝ) :
    Real.sqrt B * ((P * B ^ (-β) * (d ^ 2)⁻¹) ^ (2 / 3 : ℝ) * (Q * Real.sqrt B * d ^ 3 * s) ^ (1 / 3 : ℝ)) =
    (P ^ (2 / 3 : ℝ) * Q ^ (1 / 3 : ℝ)) * balancedCost B d β s := by
  have h₁ : B ^ ((2 - 2 * β) / 3) = (B ^ (1 / 2 : ℝ) * B ^ (-β * (2 / 3))) * B ^ ((1 / 2 : ℝ) * (1 / 3)) := by
    rw [← Real.rpow_add hB, ← Real.rpow_add hB]; congr 1; ring
  have h₂ : d ^ (-(1 / 3 : ℝ)) = d ^ (-(2 : ℝ) * (2 / 3)) * d ^ ((3 : ℝ) * (1 / 3)) := by rw [← Real.rpow_add hd]; norm_num
  rw [show (d ^ 2)⁻¹ = d ^ (-(2 : ℝ)) by rw [Real.rpow_neg hd.le]; norm_num,
    show d ^ 3 = d ^ (3 : ℝ) by norm_num, Real.sqrt_eq_rpow,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hP (by positivity),
    Real.mul_rpow (by positivity) hs, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hQ (by positivity), ← Real.rpow_mul hB.le, ← Real.rpow_mul hd.le,
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hd.le, balancedCost, h₁, h₂]; ring

theorem pairing_balanced {β : ℝ} (hL : 0 < L) (h₀ : 0 < r₀) (hB : 0 < B) (hd : 0 < d) (hz : 0 < z)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hs : 0 ≤ s) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B) (hY : Integrable Y dx)
    (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * B ^ (-β) * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * s) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤ balancedConstant z P Q * balancedCost B d β s := by
  refine (pairing_interpolation hz hL h₀ hv hΔ hY hU hA).trans_eq ?_
  rw [mul_assoc, balanced_scale hB hd hP hQ hs, balancedConstant]; ring

variable [CriticalNS.Scale.Exponents]

theorem balanced_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) :
    balancedCost B d (3 / 2) (sigma d) ≤ B ^ (-Scale.commutatorDecay) ∧
    d⁻¹ * balancedCost B d (3 / 2) (sigma d) ≤ B ^ (-Scale.commutatorForceDecay) := by
  have hunif (j : ℕ) : (d⁻¹) ^ j * balancedCost B d (3 / 2) (sigma d) ≤
      B ^ ((2 - 2 * (3 / 2 : ℝ)) / 3 + ((j : ℝ) + 1 / 3) * Scale.γ₂) := by
    have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
    calc _ = B ^ ((2 - 2 * (3 / 2 : ℝ)) / 3) * (((d⁻¹) ^ j * d ^ (-(1 / 3 : ℝ))) * sigma d ^ (1 / 3 : ℝ)) := by
          unfold balancedCost; ring
      _ ≤ B ^ ((2 - 2 * (3 / 2 : ℝ)) / 3) * B ^ (((j : ℝ) + 1 / 3) * Scale.γ₂) := by
          rw [show (d⁻¹) ^ j * d ^ (-(1 / 3 : ℝ)) = d ^ (-((j : ℝ) + 1 / 3)) by
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd'.le, ← Real.rpow_add hd']; congr 1; ring]
          refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity)
            (Real.rpow_le_one (sigma_pos hd').le (sigma_le_one d) (by norm_num))).trans ?_) (by positivity)
          exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hB _) hd (neg_nonpos.mpr (by positivity))).trans_eq
            (by rw [← Real.rpow_mul hB.le]; congr 1; ring)
      _ = _ := (Real.rpow_add hB _ _).symm
  exact ⟨by simpa only [pow_zero, one_mul, show (2 - 2 * (3 / 2 : ℝ)) / 3 + ((↑(0 : ℕ) : ℝ) + 1 / 3) * Scale.γ₂ =
        -Scale.commutatorDecay by unfold Scale.commutatorDecay; push_cast; ring] using hunif 0,
    by simpa only [pow_one, show (2 - 2 * (3 / 2 : ℝ)) / 3 + ((↑(1 : ℕ) : ℝ) + 1 / 3) * Scale.γ₂ =
        -Scale.commutatorForceDecay by unfold Scale.commutatorForceDecay; push_cast; ring] using hunif 1⟩

end

end CriticalNS.Damped

namespace CriticalNS.DyadicIntervals

/-!
## Dyadic Intervals on the Integer Lattice

An index (h, m) denotes the m-th block of length 2^h shifted from origin o, which may be negative.
These intervals index both pulses and the four sampling axes; each lattice point belongs to at most one block at each level.
-/

open Finset

abbrev Index := ℕ × ℕ

@[expose] def indices (n : ℕ) : Finset Index := ((range (n + 1)) ×ˢ range (2 ^ n)).filter fun z => z.2 < 2 ^ (n - z.1)

@[simp] theorem mem_indices {n : ℕ} {z : Index} : z ∈ indices n ↔ z.1 ≤ n ∧ z.2 < 2 ^ (n - z.1) := by
  simp only [indices, mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩, h.2⟩⟩

@[expose] def start (o : ℤ) (h m : ℕ) : ℤ := o + m * 2 ^ h
@[expose] def block (o : ℤ) (z : Index) : Finset ℤ := Ico (start o z.1 z.2) (start o z.1 (z.2 + 1))

private theorem start_succ (o : ℤ) (h m : ℕ) : start o h (m + 1) = start o h m + 2 ^ h := by
  simp only [start, Nat.cast_add, Nat.cast_one]; ring
private theorem start_strictMono (o : ℤ) (h : ℕ) : StrictMono (start o h) :=
  strictMono_nat_of_lt_succ fun m => by rw [start_succ]; exact lt_add_of_pos_right _ (by positivity)

theorem block_nonempty (o : ℤ) (z : Index) : (block o z).Nonempty :=
  ⟨_, mem_Ico.mpr ⟨le_rfl, start_strictMono o z.1 (Nat.lt_succ_self _)⟩⟩
theorem block_last (o : ℤ) (z : Index) (j : ℤ) (hj : j ∈ block o z) :
    start o z.1 (z.2 + 1) - 1 ∈ block o z ∧ j ≤ start o z.1 (z.2 + 1) - 1 := by rw [block, mem_Ico] at hj ⊢; omega

private theorem block_subset {n : ℕ} (o : ℤ) {z : Index} (hz : z ∈ indices n) : block o z ⊆ Ico o (o + 2 ^ n) := by
  obtain ⟨h₁, h₂⟩ := mem_indices.mp hz
  refine Ico_subset_Ico (le_add_of_nonneg_right (by positivity)) (add_le_add_right ?_ o)
  exact_mod_cast (show (z.2 + 1 : ℕ) * 2 ^ z.1 ≤ 2 ^ n by rw [← Nat.sub_add_cancel h₁, pow_add]; exact Nat.mul_le_mul_right _ h₂)

structure Covers (o : ℤ) (S : Finset Index) (I : Finset ℤ) : Prop where
  union_eq : S.biUnion (block o) = I
  disjoint : (↑S : Set Index).PairwiseDisjoint (block o)

variable {o p q r : ℤ} {S U : Finset Index} {I : Finset ℤ}

theorem Covers.subset (h : Covers o S I) {z : Index} (hz : z ∈ S) : block o z ⊆ I :=
  h.union_eq ▸ subset_biUnion_of_mem (block o) hz
theorem Covers.sum_eq {E : Type*} [AddCommMonoid E] (h : Covers o S I) (f : ℤ → E) :
    ∑ j ∈ I, f j = ∑ z ∈ S, ∑ j ∈ block o z, f j := by rw [← h.union_eq, sum_biUnion h.disjoint]
theorem Covers.union (hs : Covers o S (Ico p r)) (hu : Covers o U (Ico r q)) (hp : p ≤ r) (hq : r ≤ q) :
    Covers o (S ∪ U) (Ico p q) :=
  ⟨by rw [union_biUnion, hs.union_eq, hu.union_eq, Ico_union_Ico_eq_Ico hp hq],
    by rw [coe_union]; exact hs.disjoint.union hu.disjoint fun _ hz _ hz' _ =>
      (Ico_disjoint_Ico_consecutive p r q).mono (hs.subset hz) (hu.subset hz')⟩

/-- Each match with the left or right endpoint of the parent block saves one height factor. -/
@[expose] def budget (h : ℕ) (a b p q : ℤ) : ℕ := 1 + (if a < p then h else 0) + (if q < b then h else 0)

private theorem cover_subinterval {n h m : ℕ} {o p q : ℤ}
    (hz : (h, m) ∈ indices n) (hp : start o h m ≤ p) (hq : q ≤ start o h (m + 1)) :
    ∃ S ⊆ indices n, Covers o S (Ico p q) ∧ S.card ≤ budget h (start o h m) (start o h (m + 1)) p q := by
  have hfull {k i : ℕ} (hk : (k, i) ∈ indices n) :
      ∃ S ⊆ indices n, Covers o S (Ico (start o k i) (start o k (i + 1))) ∧
        S.card ≤ budget k (start o k i) (start o k (i + 1)) (start o k i) (start o k (i + 1)) :=
    ⟨{(k, i)}, singleton_subset_iff.mpr hk, ⟨singleton_biUnion, by rw [coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _⟩, by simp [budget]⟩
  induction h generalizing m p q with
  | zero =>
    rw [start_succ, pow_zero] at hq
    rcases le_or_gt q p with he | he
    · exact ⟨∅, empty_subset _, ⟨by simp [Ico_eq_empty_of_le he], by simp⟩, by simp⟩
    · rw [show p = start o 0 m by omega, show q = start o 0 (m + 1) by rw [start_succ, pow_zero]; omega]; exact hfull hz
  | succ h ih =>
    by_cases he : p = start o (h + 1) m ∧ q = start o (h + 1) (m + 1)
    · rw [he.1, he.2]; exact hfull hz
    have hl : start o (h + 1) m = start o h (2 * m) := by simp only [start, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hr : start o (h + 1) (m + 1) = start o h (2 * m + 1 + 1) := by
      simp only [start, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hl] at hp; rw [hr] at hq; rw [hl, hr] at he ⊢
    obtain ⟨h₁, h₂⟩ := mem_indices.mp hz
    have hpow : 2 ^ (n - h) = 2 ^ (n - (h + 1)) * 2 := by rw [← pow_succ, show n - (h + 1) + 1 = n - h by omega]
    have hleft : (h, 2 * m) ∈ indices n := mem_indices.mpr ⟨by dsimp at h₁ ⊢; omega, by dsimp at h₂ ⊢; omega⟩
    have hright : (h, 2 * m + 1) ∈ indices n := mem_indices.mpr ⟨by dsimp at h₁ ⊢; omega, by dsimp at h₂ ⊢; omega⟩
    have hm := start_strictMono o h
    rcases le_or_gt q (start o h (2 * m + 1)) with hq' | hq'
    · obtain ⟨S, hS, hs, hb⟩ := ih hleft hp hq'
      have := hm.monotone (show 2 * m + 1 ≤ 2 * m + 1 + 1 by omega)
      exact ⟨S, hS, hs, hb.trans (by unfold budget; split_ifs <;> omega)⟩
    rcases le_or_gt (start o h (2 * m + 1)) p with hp' | hp'
    · obtain ⟨S, hS, hs, hb⟩ := ih hright hp' hq
      have := hm.monotone (show 2 * m ≤ 2 * m + 1 by omega)
      exact ⟨S, hS, hs, hb.trans (by unfold budget; split_ifs <;> omega)⟩
    obtain ⟨S, hS, hs, hb⟩ := ih hleft hp le_rfl; obtain ⟨U, hU, hu, hb'⟩ := ih hright le_rfl hq
    exact ⟨S ∪ U, union_subset hS hU, hs.union hu hp'.le hq'.le,
      (card_union_le S U).trans ((Nat.add_le_add hb hb').trans (by simp only [budget, lt_self_iff_false, ite_false]; split_ifs <;> omega))⟩

/-- Disjoint dyadic cover of an arbitrary half-open interval; empty intervals allow swapped endpoints. -/
theorem cover {n : ℕ} (hp : o ≤ p) (hq : q ≤ o + 2 ^ n) :
    ∃ S ⊆ indices n, Covers o S (Ico p q) ∧ S.card ≤ budget n o (o + 2 ^ n) p q := by
  have he : start o n 0 = o := by simp [start]
  have he' : start o n (0 + 1) = o + 2 ^ n := by rw [start_succ, he]
  simpa only [he, he'] using cover_subinterval (o := o) (by simp : (n, 0) ∈ indices n) (he.trans_le hp) (hq.trans_eq he'.symm)

/-- The column-mass cost over indexed blocks equals the number of heights, independent of the total cell count. -/
theorem sum_containing_le {n : ℕ} {F : Index → ℝ} {C : ℝ} (o j : ℤ) (hC : 0 ≤ C)
    (h : ∀ z ∈ indices n, j ∈ block o z → F z ≤ C) (hz : ∀ z ∈ indices n, j ∉ block o z → F z = 0) :
    ∑ z ∈ indices n, F z ≤ (n + 1 : ℝ) * C := by
  let S := (indices n).filter (fun z => j ∈ block o z)
  have hcard : S.card ≤ n + 1 := (card_le_card_of_injOn (t := range (n + 1)) Prod.fst
    (fun z hzs => mem_range.mpr (Nat.lt_succ_of_le (mem_indices.mp (mem_filter.mp hzs).1).1))
    fun z hzs z' hzs' he => by
      obtain ⟨ha, hb⟩ := mem_Ico.mp (mem_filter.mp hzs).2; obtain ⟨hc, hd⟩ := mem_Ico.mp (mem_filter.mp hzs').2
      rw [← he] at hc hd
      have := (start_strictMono o z.1).lt_iff_lt.mp (ha.trans_lt hd)
      have := (start_strictMono o z.1).lt_iff_lt.mp (hc.trans_lt hb)
      exact Prod.ext he (by omega)).trans_eq (card_range _)
  rw [← sum_subset (filter_subset _ _) fun z hzn hzs => hz z hzn fun hj => hzs (mem_filter.mpr ⟨hzn, hj⟩)]
  exact (sum_le_sum fun z hzs => h z (filter_subset _ _ hzs) (mem_filter.mp hzs).2).trans
    (by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC)

end CriticalNS.DyadicIntervals

namespace CriticalNS.Damped

/-!
## Time Cutoffs and Free Weights

The same error operator accepts an arbitrary time weight. The truncated version uses a monotone smooth transition whose derivatives
vanish at both endpoints of the window; the untruncated version simply uses the constant 1, introducing no artificial time scale.
-/

section

open Set Filter
open scoped ContDiff Topology

variable {ι : Type} {T t x : ℝ}

@[expose] def timeCutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - 2 * x)
@[expose] def timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) (t : ℝ) : ℝ := timeCutoff ((t - s j) / T)
@[expose] def cutoffError (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι) (s : ι → ℝ)
    (weightFn : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t : ℝ) : Slice :=
  prefixSolution L r₀ v a b I s (fun j => deriv (weightFn j)) Y t t

theorem cutoffError_free (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι) (s : ι → ℝ)
    (Y : ι → ℝ → Slice) (t : ℝ) : cutoffError L r₀ v a b I s (fun _ _ => 1) Y t = 0 := by
  simp [cutoffError, prefixSolution]

theorem contDiff_timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) : ContDiff ℝ 1 (timeWeight T s j) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).comp
    ((contDiff_id.sub contDiff_const).div_const T)

theorem timeWeight_self (T : ℝ) (s : ι → ℝ) (j : ι) : timeWeight T s j (s j) = 1 := by
  rw [timeWeight, timeCutoff]; exact Real.smoothTransition.one_of_one_le (by simp)

theorem abs_timeWeight_le (T : ℝ) (s : ι → ℝ) (j : ι) (t : ℝ) : |timeWeight T s j t| ≤ 1 := by
  rw [timeWeight, timeCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

variable {p q : ℤ}

theorem abelMass_free (p q : ℤ) : abelMass p q (fun _ => 1) ≤ 1 := by
  rcases lt_or_ge p q with h | h
  · simp [abelMass_eq h]
  · simp [abelMass, Finset.Ico_eq_empty_of_le h]

theorem abelMass_timeWeight (hT : 0 < T) {s : ℤ → ℝ} (hs : MonotoneOn s (↑(Finset.Ico p q) : Set ℤ)) (t : ℝ) :
    abelMass p q (fun j => timeWeight T s j t) ≤ 2 := by
  rcases lt_or_ge p q with hpq | hpq
  · let f (j : ℤ) := timeWeight T s j t
    have hm : MonotoneOn f (↑(Finset.Ico p q) : Set ℤ) := fun _ hi _ hj hij =>
      Real.smoothTransition.monotone (by have := div_le_div_of_nonneg_right (sub_le_sub_left (hs hi hj hij) t) hT.le; linarith)
    have hnn (j : ℤ) : 0 ≤ f j := Real.smoothTransition.nonneg _
    rw [abelMass_eq hpq, abs_of_nonneg (hnn _),
      show (∑ i ∈ Finset.Ico p (q - 1), |f (i + 1) - f i|) = f (q - 1) - f p by
        rw [← neg_sub (f p), ← sum_Ico_diff f (by omega), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi => by
          obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hi
          rw [abs_of_nonneg (sub_nonneg.mpr (hm (Finset.mem_Ico.mpr (by omega)) (Finset.mem_Ico.mpr (by omega)) (by omega))), neg_sub]]
    linarith [hnn p, show f (q - 1) ≤ 1 from Real.smoothTransition.le_one _]
  · simp [abelMass, Finset.Ico_eq_empty_of_le hpq]

end

/-!
## Compressed-Heat-Age Inputs and Order-by-Order Bounds

Integrate the heat-time variation on each ordered partial derivative first, then sum with physical weights.
The spatial order remains k throughout, without introducing order-(k+2) transport estimates.
-/

section

open Set
open scoped ENNReal

variable {L d ν c p s t u R x y : ℝ} {μ η : Measure Torus} {G : Slice} {M : TensorField} {Y : ℝ → Slice}

@[expose] def ageOrder (hc : c < 1 / 4) (j : ℕ) : ℝ := (mixed_order_estimates hc 1 j).choose
@[expose] def ageConstant (hc : c < 1 / 4) (k : ℕ) := ∑ l ∈ words k, ageOrder hc l.length
theorem ageConstant_pos (hc : c < 1 / 4) (k : ℕ) : 0 < ageConstant hc k :=
  Finset.sum_pos (fun _ _ => (mixed_order_estimates hc 1 _).choose_spec.1) ⟨[], by simp⟩
def weightedMixed (L d : ℝ) (i : ℕ) (l : List Axis) (U : ℝ → Slice) (t : ℝ) : Slice :=
  d ^ l.length • physicalMixed L i l U t
theorem physicalL1_smul_eq (L a : ℝ) (f : Slice) : physicalL1 L (a • f) = |a| * physicalL1 L f := by
  rw [physicalL1_smul, physicalL1]; ring

/-! Both endpoints preserve the d³ ratio under compressed heat age, transport, and normalization. -/
structure SliceSize (L d : ℝ) (k : ℕ) (C : ℝ) (f : Slice) : Prop where
  smooth : SmoothSlice f
  one : sliceNorm L d k 1 f ≤ ENNReal.ofReal C
  top : sliceNorm L d k ∞ f ≤ ENNReal.ofReal (C / d ^ 3)

variable {k : ℕ} {C D : ℝ} {f : Slice}

theorem SliceSize.mono (h : SliceSize L d k C f) (hd : 0 ≤ d) (he : C ≤ D) : SliceSize L d k D f :=
  ⟨h.smooth, h.one.trans (ENNReal.ofReal_le_ofReal he),
    h.top.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right he (pow_nonneg hd _)))⟩

theorem SliceSize.smul (h : SliceSize L d k C f) (a : ℝ) : SliceSize L d k (|a| * C) (a • f) :=
  ⟨h.smooth.smul _,
    by rw [sliceNorm_smul _ _ _ _ h.smooth, ENNReal.ofReal_mul (abs_nonneg _)]; exact mul_le_mul_right h.one _,
    by rw [sliceNorm_smul _ _ _ _ h.smooth, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg _)]; exact mul_le_mul_right h.top _⟩

theorem SliceSize.transport {v : Velocity} {a b r₀ : ℝ} (h : SliceSize L d k C f) (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    SliceSize L d k ((normCost k).toReal * C) (solution L (retained L r₀) (wavelength L) v a b t s f) := by
  have hsol {q : ℝ≥0∞} (hq : 1 ≤ q) := sliceNorm_solution hL hd hr hv.continuous hv.smooth hv.div hs ht hst hk hq h.smooth
  have hstep {q : ℝ≥0∞} {B : ℝ} (hq : 1 ≤ q) (hB : sliceNorm L d k q f ≤ ENNReal.ofReal B) :
      sliceNorm L d k q (solution L (retained L r₀) (wavelength L) v a b t s f) ≤ ENNReal.ofReal ((normCost k).toReal * B) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (normCost_finite k)]
    exact (hsol hq).2.trans (mul_le_mul_right hB _)
  exact ⟨(hsol (q := 1) le_rfl).1, hstep le_rfl h.one, by rw [mul_div_assoc]; exact hstep le_top h.top⟩

theorem HeatImpulse.age_diff (h : HeatImpulse L d ν s R Y) (hd : 0 < d) (hL : 0 < L) (hν : 0 < ν) (hR : 0 ≤ R)
    (hp : 0 < p) (hc : 2 * p ≤ c) (hc' : c < 1 / 4) (hu : s ≤ u) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (k : ℕ) :
    SliceSize L d k ((y - x) * ((1 + p⁻¹) * (ageConstant hc' k * R * d * sigma d *
      Real.exp (-(c / bandTime d ν * (u - s))))))
      (ageProfile (bandTime d ν) p u Y y - ageProfile (bandTime d ν) p u Y x) := by
  obtain ⟨μ, η, G, M, _, _, hG, hM, he, hG', hM', rfl⟩ := h
  have hU (t : ℝ) := smooth_physicalPotential hd hL ν t hG
  have hdiff_s : SmoothSlice (ageProfile (bandTime d ν) p u (fun t => physicalPotential L d ν μ G (t - s)) y -
      ageProfile (bandTime d ν) p u (fun t => physicalPotential L d ν μ G (t - s)) x) := ((hU _).smul _).sub ((hU _).smul _)
  have hord (l : List Axis) : BandSize L d ((y - x) * ((1 + p⁻¹) * (ageOrder hc' l.length * R * d * sigma d *
      Real.exp (-(c / bandTime d ν * (u - s))))))
      (d ^ l.length • physicalPartial L l (ageProfile (bandTime d ν) p u
        (fun t => physicalPotential L d ν μ G (t - s)) y -
        ageProfile (bandTime d ν) p u (fun t => physicalPotential L d ν μ G (t - s)) x)) := by
    have hcomm (z : ℝ) : d ^ l.length • physicalPartial L l
        (ageProfile (bandTime d ν) p u (fun t => physicalPotential L d ν μ G (t - s)) z) =
        ageProfile (bandTime d ν) p (u - s) (weightedMixed L d 0 l (physicalPotential L d ν μ G)) z := by
      rw [ageProfile, show age (bandTime d ν) p u z - s = age (bandTime d ν) p (u - s) z by unfold age; ring,
        ageProfile, show weightedMixed L d 0 l (physicalPotential L d ν μ G) (age (bandTime d ν) p (u - s) z) =
          d ^ l.length • physicalPartial L l (physicalPotential L d ν μ G (age (bandTime d ν) p (u - s) z)) from
          funext fun _ => by simp only [weightedMixed, physicalMixed, physicalPartial, Pi.smul_apply, iteratedDeriv_zero],
        physicalPartial, partialsSlice_smul (hU _), smul_comm _ z⁻¹, smul_comm _ z⁻¹]; rfl
    have hsmz (z : ℝ) : SmoothSlice (ageProfile (bandTime d ν) p u (fun t => physicalPotential L d ν μ G (t - s)) z) := (hU _).smul _
    rw [physicalPartial_sub (hsmz y) (hsmz x), smul_sub, hcomm y, hcomm x]
    have hC : 0 < ageOrder hc' l.length := (mixed_order_estimates hc' 1 l.length).choose_spec.1
    have hsz (i : ℕ) (hi : i ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
        BandSize L d (ageOrder hc' l.length * R * d * sigma d * (bandTime d ν)⁻¹ ^ i * Real.exp (-(c / bandTime d ν * t)))
          (weightedMixed L d i l (physicalPotential L d ν μ G) t) := by
      obtain ⟨hb, hb'⟩ := (mixed_order_estimates hc' 1 l.length).choose_spec.2 i hi l rfl hd hL (mul_nonneg hν.le ht) hG hM he
      have hm := impulseSize_le hd hG' hM'; have hh := heatFactor_nonneg hd.le (ν / d ^ 2) t c i 0
      have hwrap {f X : ℝ} (hf : 0 ≤ f) (hX : X ≤ ageOrder hc' l.length * (f * impulseSize d μ G η M)) :
          X ≤ ageOrder hc' l.length * (f * (R * d * sigma d)) :=
        hX.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hf) hC.le)
      refine ⟨(smooth_physicalMixed_potential hd hL ν t hG i l).smul _, ?_, fun a => ?_⟩
      · rw [weightedMixed, physicalL1_smul_eq, abs_of_pos (pow_pos hd _)]
        exact (hwrap hh hb).trans_eq (by rw [heatFactor_bandTime _ _ _ _ hν.le, pow_zero, div_one, show c / bandTime d ν * t = c * (t / bandTime d ν) by ring]; ring)
      · rw [weightedMixed, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_pos hd _).le]
        exact (hwrap (div_nonneg hh (pow_pos hd _).le) (hb' a)).trans_eq
          (by rw [heatFactor_bandTime _ _ _ _ hν.le, pow_zero, div_one, show c / bandTime d ν * t = c * (t / bandTime d ν) by ring]; ring)
    exact ageProfile_diff (G := weightedMixed L d 1 l (physicalPotential L d ν μ G))
      hL hd (bandTime_pos hd hν) hp hc (by positivity) (sub_nonneg.mpr hu) hx hxy hy
      (fun t => (smooth_physicalMixed_potential hd hL ν t hG 0 l).smul _)
      (fun t => (smooth_physicalMixed_potential hd hL ν t hG 1 l).smul _)
      (fun t a => (hasDerivAt_physicalMixed_potential hd hL ν t hG 0 l a).const_smul _)
      (fun a => continuous_iff_continuousAt.mpr fun t => ((hasDerivAt_physicalMixed_potential hd hL ν t hG 1 l a).const_smul _).continuousAt)
      (fun t ht => by simpa only [pow_zero, mul_one] using hsz 0 (by decide) t ht)
      (fun t ht => by simpa only [pow_one, div_eq_mul_inv] using hsz 1 le_rfl t ht)
  unfold ageConstant; simp only [Finset.sum_mul, Finset.mul_sum]
  refine ⟨hdiff_s, sliceNorm_one_of_orders hL hd.le hdiff_s fun l _ => ?_, ?_⟩
  · have h1 := (hord l).one; rwa [physicalL1_smul_eq, abs_of_pos (pow_pos hd _)] at h1
  · rw [Finset.sum_div]
    exact sliceNorm_top_of_orders L hd.le hdiff_s fun l _ a => by
      have h2 := (hord l).top a; rwa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_pos hd _).le] at h2

end

end CriticalNS.Damped

namespace CriticalNS.DyadicIntervals

/-!
## Finite Differences and Variation on Dyadic Grids

The total cost over all blocks along one axis is (n+1) times the uniaxial variation, and recovering a prefix requires only n+1 blocks.
Multiplying the spatial axis by a linear coordinate kills the left-face contribution while retaining lower-order terms in integral bounds.
-/

variable {n : ℕ} {z : Index} {a x C : ℝ} {i : ℤ}

@[expose] def left (z : Index) := start 0 z.1 z.2
@[expose] def right (z : Index) := start 0 z.1 (z.2 + 1)

private theorem left_le_right (z : Index) : left z ≤ right z := (start_strictMono 0 z.1).monotone (Nat.le_succ z.2)

private theorem sum_steps (F : ℤ → ℝ) {l r : ℤ} (h : l ≤ r) : ∑ j ∈ Finset.Ico l r, (F (j + 1) - F j) = F r - F l := by
  rw [← neg_sub (F l), ← Damped.sum_Ico_diff F h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => (neg_sub _ _).symm

private theorem sum_differences_le (F : ℤ → ℝ) (h : ∀ i ∈ Finset.Ico 0 (2 ^ n : ℤ), F i ≤ F (i + 1)) :
    (∑ z ∈ indices n, (F (right z) - F (left z))) ≤ (n + 1 : ℝ) * (F (2 ^ n) - F 0) := by
  have he (z : Index) (hz : z ∈ indices n) :
      F (right z) - F (left z) = ∑ j ∈ Finset.Ico 0 (2 ^ n : ℤ), if j ∈ block 0 z then F (j + 1) - F j else 0 := by
    rw [← sum_steps F (left_le_right z), ← Finset.sum_filter,
      show (Finset.Ico 0 (2 ^ n : ℤ)).filter (fun j => j ∈ block 0 z) = block 0 z by
        ext i; rw [Finset.mem_filter]; exact and_iff_right_of_imp fun hi => by simpa only [zero_add] using block_subset 0 hz hi]; rfl
  rw [Finset.sum_congr rfl he, Finset.sum_comm, ← sum_steps F (by positivity : (0 : ℤ) ≤ 2 ^ n), Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => sum_containing_le 0 j (sub_nonneg.mpr (h j hj))
    (fun _ _ hz => by rw [ite_eq_left hz]) (fun _ _ hz => by rw [ite_eq_right hz])

@[expose] def point (a : ℝ) (n : ℕ) (i : ℤ) : ℝ := a * i / 2 ^ n
@[expose] def lo (a : ℝ) (n : ℕ) (z : Index) : ℝ := point a n (left z)
@[expose] def hi (a : ℝ) (n : ℕ) (z : Index) : ℝ := point a n (right z)
@[expose] def difference (a : ℝ) (n : ℕ) (z : Index) (f : ℝ → ℝ) : ℝ := f (hi a n z) - f (lo a n z)
@[expose] def rampDiff (n : ℕ) (z : Index) (f : ℝ → ℝ) : ℝ := difference 2 n z (fun t => t * f t)

@[simp] theorem point_zero (a : ℝ) (n : ℕ) : point a n 0 = 0 := by simp [point]
@[simp] theorem point_last (a : ℝ) (n : ℕ) : point a n (2 ^ n) = a := by simp [point]
theorem point_mono (ha : 0 ≤ a) (n : ℕ) : Monotone (point a n) :=
  fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha) (by positivity)
theorem lo_nonneg (ha : 0 ≤ a) (n : ℕ) (z : Index) : 0 ≤ lo a n z :=
  (point_zero a n).symm.trans_le (point_mono ha n (by unfold left start; positivity))
theorem lo_le_hi (ha : 0 ≤ a) (n : ℕ) (z : Index) : lo a n z ≤ hi a n z := point_mono ha n (left_le_right z)
theorem hi_le (ha : 0 ≤ a) (hz : z ∈ indices n) : hi a n z ≤ a := by
  obtain ⟨j, hj⟩ := block_nonempty 0 z
  have h := (Finset.mem_Ico.mp (block_subset 0 hz (block_last 0 z j hj).1)).2
  exact (point_mono ha n (show right z ≤ 2 ^ n by unfold right; omega)).trans_eq (point_last a n)
theorem sum_length_le (ha : 0 ≤ a) (n : ℕ) : (∑ z ∈ indices n, (hi a n z - lo a n z)) ≤ (n + 1 : ℝ) * a := by
  simpa only [hi, lo, point_last, point_zero, sub_zero] using
    sum_differences_le (n := n) (point a n) fun _ _ => point_mono ha n (by omega)

theorem reconstruct {f : ℝ → ℝ} (h0 : f 0 = 0) (hC : 0 ≤ C)
    (hf : ∀ z ∈ indices n, |difference a n z f| ≤ C) (hi : i ∈ Finset.Icc 0 (2 ^ n : ℤ)) :
    |f (point a n i)| ≤ (n + 1 : ℝ) * C := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
  obtain ⟨S, hS, hcov, hb⟩ := cover (o := 0) (n := n) (q := i) le_rfl (by rwa [zero_add])
  have hcard : S.card ≤ n + 1 := hb.trans (by unfold budget; split_ifs <;> omega)
  have he : f (point a n i) = ∑ z ∈ S, difference a n z f := by
    have h := sum_steps (fun j => f (point a n j)) h₁
    rw [hcov.sum_eq, point_zero, h0, sub_zero] at h
    exact h.symm.trans (Finset.sum_congr rfl fun _ _ => sum_steps (fun j => f (point a n j)) (left_le_right _))
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun z hz => hf z (hS hz)).trans <|
    by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC)

theorem reconstruct_ramp {f : ℝ → ℝ} (hC : 0 ≤ C) (hf : ∀ z ∈ indices n, |rampDiff n z f| ≤ C)
    (hi : i ∈ Finset.Icc 0 (2 ^ n : ℤ)) (hi' : 1 ≤ point 2 n i) : |f (point 2 n i)| ≤ (n + 1 : ℝ) * C := by
  have h := reconstruct (a := 2) (f := fun t => t * f t) (zero_mul _) hC hf hi
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hi')] at h; exact (le_mul_of_one_le_left (abs_nonneg _) hi').trans h

private theorem sum_rampDiff_le {f g : ℝ → ℝ} (n : ℕ) (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    (∑ z ∈ indices n, |rampDiff n z f|) ≤ (n + 1 : ℝ) * ∫ t in (0 : ℝ)..2, (|f t| + 2 * |g t|) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  let H (t : ℝ) := |f t| + 2 * |g t|
  have hc : Continuous H := hf.abs.add (continuous_const.mul hg.abs)
  let F (j : ℤ) := ∫ t in (0 : ℝ)..point 2 n j, H t
  have he (i j : ℤ) : F j - F i = ∫ t in point 2 n i..point 2 n j, H t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (point 2 n i)) (hc.intervalIntegrable _ (point 2 n j))]
  have hsum := sum_differences_le (n := n) F fun i _ => by
    rw [← sub_nonneg, he]
    exact intervalIntegral.integral_nonneg (point_mono zero_le_two n (by omega)) fun _ _ => by positivity
  rw [he, point_last, point_zero] at hsum
  refine (Finset.sum_le_sum fun z hz => ?_).trans hsum
  have hcont : Continuous (fun t => f t + t * g t) := hf.add (continuous_id.mul hg)
  have hle := lo_le_hi zero_le_two n z
  rw [rampDiff, difference, he]
  refine (le_of_eq (congrArg abs (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => by simpa only [one_mul] using (hasDerivAt_id' t).fun_mul (h t)) (hcont.intervalIntegrable _ _)).symm)).trans
    ((intervalIntegral.abs_integral_le_integral_abs hle).trans (intervalIntegral.integral_mono_on hle
      (hcont.abs.intervalIntegrable _ _) (hc.intervalIntegrable _ _) fun t ht => (abs_add_le _ _).trans
        (add_le_add le_rfl <| by
          rw [abs_mul, abs_of_nonneg ((lo_nonneg zero_le_two n z).trans ht.1)]
          exact mul_le_mul_of_nonneg_right (ht.2.trans (hi_le zero_le_two hz)) (abs_nonneg _))))

private theorem scaled_grid_mem (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (n : ℕ) :
    0 ≤ x * 2 ^ n / a ∧ x * 2 ^ n / a ≤ 2 ^ n :=
  ⟨div_nonneg (mul_nonneg hx.1 (by positivity)) ha.le,
    (div_le_iff₀ ha).mpr (by rw [mul_comm (2 ^ n : ℝ)]; exact mul_le_mul_of_nonneg_right hx.2 (by positivity))⟩

theorem point_below (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (n : ℕ) :
    ∃ i ∈ Finset.Icc 0 (2 ^ n : ℤ), point a n i ≤ x ∧ x - point a n i ≤ a / 2 ^ n := by
  obtain ⟨ht, ht'⟩ := scaled_grid_mem ha hx n
  refine ⟨⌊x * 2 ^ n / a⌋, Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr ht, by exact_mod_cast (Int.floor_le _).trans ht'⟩,
    by rw [point, div_le_iff₀ (by positivity), mul_comm]; exact (le_div_iff₀ ha).mp (Int.floor_le _),
    by have := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x * 2 ^ n / a)); unfold point; field_simp; linarith⟩

theorem point_above (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (n : ℕ) :
    ∃ i ∈ Finset.Icc 0 (2 ^ n : ℤ), x ≤ point a n i ∧ point a n i - x ≤ a / 2 ^ n := by
  obtain ⟨ht, ht'⟩ := scaled_grid_mem ha hx n
  refine ⟨⌈x * 2 ^ n / a⌉, Finset.mem_Icc.mpr ⟨Int.ceil_nonneg ht, Int.ceil_le.mpr (by push_cast; exact ht')⟩,
    by rw [point, le_div_iff₀ (by positivity), mul_comm a]; exact (div_le_iff₀ ha).mp (Int.le_ceil _),
    by have := (lt_div_iff₀ ha).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (x * 2 ^ n / a))); unfold point; field_simp; linarith⟩

end CriticalNS.DyadicIntervals

namespace CriticalNS.Damped

/-!
## Axis-Wise Weighted Dyadic Differences on the Torus

Multiplying the function by the shifted coordinate automatically kills the left face. The two-period integral along one axis
is converted via Haar translation averaging into an integral over the whole torus, yielding an exact factor of 2.
-/

open CriticalNS.DyadicIntervals Set
open scoped ContDiff

variable {n : ℕ} {f g : Torus → ℝ} {i j : Axis} {t : ℝ}

@[expose] def axisDiff (j : Axis) (n : ℕ) (z : Index) (f : Torus → ℝ) (x : Torus) : ℝ :=
  rampDiff n z (fun t => f (axisSet j x t))

theorem smooth_axisDiff (hf : SmoothScalar f) (j : Axis) (n : ℕ) (z : Index) : SmoothScalar (axisDiff j n z f) :=
  (contDiff_const.mul (smooth_axisSet hf j (hi 2 n z))).sub (contDiff_const.mul (smooth_axisSet hf j (lo 2 n z)))

theorem partialX_axisDiff (hf : SmoothScalar f) (hij : i ≠ j) (n : ℕ) (z : Index) :
    partialX i (axisDiff j n z f) = axisDiff j n z (partialX i f) := funext fun x => by
  have hd (t : ℝ) : HasDerivAt (fun r => f (axisSet j (x + project (Pi.single i r)) t)) (partialX i f (axisSet j x t)) 0 := by
    simp_rw [axisSet_shift hij]
    simpa [show project 0 = 0 by ext j; simp [project]] using hasDerivAt_shift hf i (axisSet j x t) 0
  exact (((hd (hi 2 n z)).const_mul _).sub ((hd (lo 2 n z)).const_mul _)).deriv

@[expose] def mass (f : Torus → ℝ) : ℝ := ∫ x, |f x| ∂dx
theorem mass_nonneg (f : Torus → ℝ) : 0 ≤ mass f := integral_nonneg fun _ => abs_nonneg _

theorem sum_axisDiff_mass (hf : SmoothScalar f) (j : Axis) (n : ℕ) :
    (∑ z ∈ indices n, mass (axisDiff j n z f)) ≤ ((n + 1 : ℝ) * 2) * (mass f + 2 * mass (partialX j f)) := by
  let H (x : Torus) := |f x| + 2 * |partialX j f x|
  have hc : Continuous H := hf.continuous.abs.add (continuous_const.mul (hf.partialX j).continuous.abs)
  have hprod : Integrable (fun p : Torus × UnitAddCircle => H (p.1 + Pi.single j p.2)) (dx.prod volume) :=
    (hc.comp (continuous_fst.add ((continuous_single j).comp continuous_snd))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have htwo (x : Torus) : (∫ t in (0 : ℝ)..2, H (axisSet j x t)) = 2 * ∫ y : UnitAddCircle, H (x + Pi.single j y) := by
    let F (y : UnitAddCircle) := H (Function.update x j y)
    have hFc : Continuous (fun t : ℝ => F (t : UnitAddCircle)) :=
      (hc.comp (continuous_const.update j continuous_id)).comp (AddCircle.continuous_mk' 1)
    have ha := UnitAddCircle.intervalIntegral_preimage 0 F; rw [zero_add] at ha
    have hb := UnitAddCircle.intervalIntegral_preimage 1 F; rw [one_add_one_eq_two] at hb
    rw [show (∫ t in (0 : ℝ)..2, H (axisSet j x t)) = 2 * ∫ y, F y by
        change (∫ t in (0 : ℝ)..2, F (t : UnitAddCircle)) = 2 * ∫ y, F y
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hFc.intervalIntegrable (μ := volume) 0 1) (hFc.intervalIntegrable _ 2), ha, hb, two_mul],
      ← integral_add_left_eq_self F (x j)]
    simp only [F, show ∀ y : UnitAddCircle, Function.update x j (x j + y) = x + Pi.single j y from
      fun y => funext fun k => by by_cases h : k = j <;> simp [h]]
  have hi (z : Index) (_ : z ∈ indices n) : Integrable (fun x => |axisDiff j n z f x|) dx :=
    (smooth_axisDiff hf j n z).continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb := integral_mono (integrable_finsetSum _ hi) (hprod.integral_prod_left.const_mul ((n + 1 : ℝ) * 2)) fun x => by
    rw [mul_assoc, ← htwo x]
    exact sum_rampDiff_le n (hasDerivAt_axisSet hf j x)
      ((hf.partialX j).continuous.comp (continuous_const.update j (AddCircle.continuous_mk' 1)))
  rw [integral_finsetSum _ hi, integral_const_mul, integral_integral_swap hprod] at hb
  simp_rw [integral_add_right_eq_self H] at hb
  simp [integral_const, Measure.real_def] at hb
  refine hb.trans_eq ?_
  unfold H mass
  rw [integral_add (hf.continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hf.partialX j).continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul 2), integral_const_mul]

@[expose] def axisDiffLinear (j : Axis) (n : ℕ) (z : Index) : (Torus → ℝ) →ₗ[ℝ] (Torus → ℝ) where
  toFun := axisDiff j n z
  map_add' _ _ := funext fun _ => by simp only [axisDiff, rampDiff, difference, Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ => by simp only [axisDiff, rampDiff, difference, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

end CriticalNS.Damped
