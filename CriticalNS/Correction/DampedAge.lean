module

public import CriticalNS.Vortex.DampedResidual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 把无界热龄换成闭区间上的坐标

w 是附加的物理热龄，T 是物理热时间，令 z = exp(−p w / T)。
热响应除以 z，z = 0 时取零。变换后的一阶导数包括热方程项的 T/p
及分母微分项，所需的衰减余量恰为 2p ≤ c。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory

variable {L d C D A p c T u x y z : ℝ} {f g : Slice} {F G : ℝ → Slice}

/-- 同一热带上两个端点的比为 d³。 -/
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

theorem BandSize.integrate (hL : 0 < L) (hxy : x ≤ y)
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

/-- u 是末格与当前格的时间差，也可整体平移为末格时刻。 -/
def age (T p u z : ℝ) : ℝ := u - T / p * Real.log z

def ageProfile (T p u : ℝ) (F : ℝ → Slice) (z : ℝ) : Slice :=
  z⁻¹ • F (age T p u z)

def ageSlope (T p u : ℝ) (F G : ℝ → Slice) (z : ℝ) : Slice :=
  (-(z^2)⁻¹) • (F (age T p u z) + (T/p) • G (age T p u z))

theorem age_eq (hT : 0 < T) (hp : 0 < p) (u w : ℝ) :
    age T p u (Real.exp (-(p/T*w))) = u+w := by
  rw [age, Real.log_exp]
  field_simp
  ring

theorem age_ge (hT : 0 < T) (hp : 0 < p) (u : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) :
    u ≤ age T p u z :=
  by
    unfold age
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_pos hT hp).le (Real.log_nonpos hz.1.le hz.2)]

theorem ageProfile_decode (hT : 0 < T) (hp : 0 < p) (u w : ℝ) (F : ℝ → Slice) :
    ageProfile T p u F (Real.exp (-(p/T*w))) = Real.exp (p/T*w) • F (u+w) := by
  rw [ageProfile, age_eq hT hp, Real.exp_neg, inv_inv]

@[simp] theorem ageProfile_zero (T p u : ℝ) (F : ℝ → Slice) : ageProfile T p u F 0 = 0 := by
  rw [ageProfile, inv_zero, zero_smul]

theorem hasDerivAt_ageProfile (hf : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (T p u : ℝ) (hz : 0 < z) (a : Torus) :
    HasDerivAt (fun r => ageProfile T p u F r a) (ageSlope T p u F G z a) z := by
  have ht := ((Real.hasDerivAt_log hz.ne').const_mul (T/p)).const_sub u
  have h := ((hasDerivAt_id' z).inv hz.ne').smul ((hf (age T p u z) a).scomp z ht)
  refine h.congr_deriv ?_
  simp only [ageSlope, Function.comp_apply, Pi.smul_apply, Pi.add_apply, Pi.inv_apply,
    smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> ring

theorem measurable_ageSlope (hf : Measurable (Function.uncurry F))
    (hg : Measurable (Function.uncurry G)) (T p u : ℝ) :
    Measurable (Function.uncurry (ageSlope T p u F G)) := by
  have hm : Measurable (fun q : ℝ × Torus => (age T p u q.1, q.2)) :=
    (measurable_const.sub (measurable_const.mul (Real.measurable_log.comp measurable_fst))).prodMk
      measurable_snd
  exact (measurable_fst.pow_const (2 : ℕ)).inv.neg.smul
    ((hf.comp hm).add (measurable_const.smul (hg.comp hm)))

/-- 精确余量 c/p−2 只用于 z ≤ 1 上的幂估计。 -/
theorem age_decay_eq (hT : 0 < T) (hp : 0 < p) (c u : ℝ) (hz : 0 < z) :
    Real.exp (-(c/T * age T p u z)) = Real.exp (-(c/T * u)) * z ^ (c/p) := by
  rw [age, Real.rpow_def_of_pos hz, ← Real.exp_add]
  congr 1
  field_simp
  ring

theorem age_decay_le (hT : 0 < T) (hp : 0 < p) (hc : 2*p ≤ c) (u : ℝ)
    (hz : z ∈ Ioc (0:ℝ) 1) :
    Real.exp (-(c/T * age T p u z)) ≤ Real.exp (-(c/T * u)) * z ^ 2 := by
  rw [age_decay_eq hT hp _ _ hz.1, ← Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 ((le_div_iff₀ hp).mpr hc))
    (Real.exp_pos _).le

theorem ageProfile_size (hd : 0 < d) (hT : 0 < T) (hp : 0 < p) (hc : 2*p ≤ c)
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

theorem ageSlope_size (hL : 0 < L) (hd : 0 < d) (hT : 0 < T) (hp : 0 < p) (hc : 2*p ≤ c)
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

/-- 热龄零坐标 z = 0 表示 w → ∞。直接用 z 衰减处理该端点，
正坐标之间用压缩后的导数积分，无需对端点求导。 -/
theorem ageProfile_diff (hL : 0 < L) (hd : 0 < d) (hT : 0 < T) (hp : 0 < p) (hc : 2*p ≤ c)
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
