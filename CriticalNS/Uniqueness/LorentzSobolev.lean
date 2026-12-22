module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.OpenPos
public import CriticalNS.Foundation.HeatSobolev
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.TorusFourier
public import CriticalNS.Foundation.VectorCalculus
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lorentz Layer-Cake Interpolation and Critical Three-Dimensional Torus Sobolev Embedding

Monograph chapter `CriticalNS.Uniqueness.LorentzSobolev` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_KernelYoungLp

/-! Finite-exponent Young inequality proved by applying measure-weighted exponent comparison with weight `|K|` and Fubini's theorem. -/
namespace CriticalNS.Fourier

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


section Weighted

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] {f : A → E}
  {μ : Measure A} {p : ℝ≥0∞}

private theorem eLpNorm_rpow_integral (hp : 1 ≤ p) (ht : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have h0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_eq_eLpNorm' h0 ht hf,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos h0 ht)]

private theorem weighted_jensen (hp : 1 ≤ p) (ht : p ≠ ∞) (hf : AEStronglyMeasurable f μ)
    {K : A → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ x, K x * ‖f x‖ₑ ∂μ) ^ p.toReal ≤
      (∫⁻ x, K x * ‖f x‖ₑ ^ p.toReal ∂μ) * (∫⁻ x, K x ∂μ) ^ (p.toReal - 1) := by
  have hfm := hf.mono_ac (withDensity_absolutelyContinuous μ K)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hfm
  have h0 := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  rw [eLpNorm_one_eq_lintegral_eNorm hfm, lintegral_withDensity_eq_lintegral_mul₀
      hK.aemeasurable hf.eNorm, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ENNReal.toReal_one, div_one] at h
  refine (ENNReal.rpow_le_rpow h h0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, eLpNorm_rpow_integral hp ht hfm,
    lintegral_withDensity_eq_lintegral_mul₀ hK.aemeasurable (hf.eNorm.pow_const _),
    ← ENNReal.rpow_mul, show (1 - 1 / p.toReal) * p.toReal = p.toReal - 1 by field_simp]
  rfl

end Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus → E}
  {K : Torus → ℝ} {p : ℝ≥0∞}

private theorem eLpNorm_convolution_le (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hK : Continuous K) (hu : Integrable u dx) :
    eLpNorm (fun x => ∫ y, K (x-y) • u y ∂dx) p dx ≤
      ENNReal.ofReal (∫ z, |K z| ∂dx) * eLpNorm u p dx := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  let _ : Measure.IsNegInvariant dx := Measure.IsAddHaarMeasure.isNegInvariant_of_regular dx
  have h0 := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hi : Integrable K dx := hK.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm := hu.aestronglyMeasurable
  let W (z : Torus) := ‖K z‖ₑ
  let M := ∫⁻ z, W z ∂dx
  have hW : Measurable W := hK.measurable.eNorm
  have hF : AEMeasurable
      (fun z : Torus × Torus => W (z.1-z.2) * ‖u z.2‖ₑ ^ p.toReal) (dx.prod dx) :=
    ((hW.comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
      ((hm.eNorm.pow_const _).comp_snd)
  have hb (x : Torus) : ‖∫ y, K (x-y) • u y ∂dx‖ₑ ^ p.toReal ≤
      (∫⁻ y, W (x-y) * ‖u y‖ₑ ^ p.toReal ∂dx) * M ^ (p.toReal - 1) := by
    refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) h0.le).trans ?_
    simp_rw [eNorm_smul]
    have hw : Measurable (fun y => W (x-y)) := hW.comp (measurable_const.sub measurable_id)
    simpa only [lintegral_sub_left_eq_self W] using weighted_jensen hp ht hm hw
  have hmass : ENNReal.ofReal (∫ z, |K z| ∂dx) = M := by
    simp_rw [← Real.norm_eq_abs]
    exact ofReal_integral_norm_eq_lintegral_eNorm hi
  rw [← ENNReal.rpow_le_rpow_iff h0,
    eLpNorm_rpow_integral hp ht (integrable_smul_prod hK hu).integral_prod_left.aestronglyMeasurable,
    hmass, ENNReal.mul_rpow_of_nonneg _ _ h0.le, eLpNorm_rpow_integral hp ht hm]
  refine (lintegral_mono hb).trans_eq ?_
  rw [lintegral_mul_const'' _ hF.lintegral_prod_right', lintegral_lintegral_swap hF]
  have he (y : Torus) : (∫⁻ x, W (x-y) * ‖u y‖ₑ ^ p.toReal ∂dx) =
      M * ‖u y‖ₑ ^ p.toReal := by
    rw [lintegral_mul_const _ (f := fun x => W (x-y)) (hW.comp (measurable_id.sub measurable_const)),
      lintegral_sub_right_eq_self]
  simp_rw [he]
  have hs := ENNReal.rpow_add_of_nonneg (x := M) 1 (p.toReal-1)
    zero_le_one (sub_nonneg.mpr h1)
  rw [show 1+(p.toReal-1) = p.toReal by ring, ENNReal.rpow_one] at hs
  rw [lintegral_const_mul'' M (hm.eNorm.pow_const p.toReal), mul_right_comm, ← hs]

private theorem FiniteSymbol.eLpNorm_vector_le {m : (Axis → ℤ) → ℂ} {v : Slice}
    (hm : FiniteSymbol m) (hp : 1 ≤ p) (ht : p ≠ ∞) (hv : Integrable v dx) :
    eLpNorm (vectorMultiplier m v) p dx ≤
      ENNReal.ofReal (∫ z, |kernel m z| ∂dx) * eLpNorm v p dx := by
  rw [funext (hm.vector_eq_integral hv)]
  exact eLpNorm_convolution_le hp ht hm.smooth_kernel.continuous hv

private theorem FiniteSymbol.eLpNorm_scalar_le {m : (Axis → ℤ) → ℂ} {v : Torus → ℝ}
    (hm : FiniteSymbol m) (hp : 1 ≤ p) (ht : p ≠ ∞) (hv : Integrable v dx) :
    eLpNorm (scalarMultiplier m v) p dx ≤
      ENNReal.ofReal (∫ z, |kernel m z| ∂dx) * eLpNorm v p dx := by
  rw [funext (hm.scalar_eq_integral hv)]
  exact eLpNorm_convolution_le hp ht hm.smooth_kernel.continuous hv

end CriticalNS.Fourier

end Shard_KernelYoungLp

section Shard_LayerPower

/-! Layer-cake integration of strict superlevel sets using two weak-type bounds below and above an arbitrary cutoff height. -/

namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} {p q R A B : ℝ}

/-! Explicit finiteness of positive-level distribution measures, avoiding loss when converting to `ℝ` on infinite-measure spaces. -/
@[expose] def FiniteLevels (μ : Measure X) (f : X → F) : Prop :=
  ∀ r : ℝ, 0 < r → μ {x | r < ‖f x‖} ≠ ∞

private theorem finiteLevels_of_memLp {P : ℝ≥0∞} (hf : MemLp f P μ) (hp : P ≠ 0) (hp' : P ≠ ∞) :
    FiniteLevels μ f := by
  intro r hr
  have h := hf.meas_ge_lt_top hp hp' (ε := ⟨r,hr.le⟩) (show 0 < (⟨r,hr.le⟩ : ℝ≥0) from hr).ne'
  refine ((measure_mono ?_).trans_lt h).ne
  intro x hx
  change r ≤ ‖f x‖
  exact le_of_lt hx

@[expose] def layer (μ : Measure X) (f : X → F) (q r : ℝ) :=
  μ {x | r < ‖f x‖} * ENNReal.ofReal (q * r^(q-1))

private theorem integral_power (hq : 0 < q) (x : ℝ) :
    (∫ t in (0:ℝ)..x, q * t^(q-1)) = x^q := by
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (show -1 < q-1 by linarith)),
    sub_add_cancel,Real.zero_rpow hq.ne',sub_zero,mul_div_cancel₀ _ hq.ne']

theorem layers (hf : AEStronglyMeasurable f μ) (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) μ ^ q = ∫⁻ r in Ioi (0:ℝ), layer μ f q r := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le,← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq]
  have h := lintegral_comp_eq_lintegral_meas_lt_mul (f := fun x => ‖f x‖)
    (g := fun r => q * r^(q-1)) μ (ae_of_all _ fun _ => norm_nonneg _)
    hf.norm.aemeasurable (fun t _ => (intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < q-1)).const_mul q)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact mul_nonneg hq.le (Real.rpow_nonneg hr.le _))
  refine Eq.trans (lintegral_congr (fun x => ?_)) h
  rw [integral_power hq,← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,ofReal_norm]

private theorem layer_le {r : ℝ} (hμ : FiniteLevels μ f) (hr : 0 < r) (hq : 0 < q)
    (h : r^p * μ.real {x | r < ‖f x‖} ≤ A) :
    layer μ f q r ≤ ENNReal.ofReal (q*A*r^(q-p-1)) := by
  unfold layer
  rw [← ofReal_measureReal (hμ r hr),← ENNReal.ofReal_mul measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hq.le) (Real.rpow_nonneg hr.le (q-p-1)))
  rw [show q-1 = p+(q-p-1) by ring,Real.rpow_add hr]
  ring

private theorem low_layers (hμ : FiniteLevels μ f) (hq : 0 < q) (hp : p < q) (hR : 0 < R) (hA : 0 ≤ A)
    (h : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ A) :
    (∫⁻ r in Ioc 0 R, layer μ f q r) ≤ ENNReal.ofReal (q*A*(R^(q-p)/(q-p))) := by
  have hd := sub_pos.mpr hp
  have he : -1 < q-p-1 := by linarith
  have hi : IntervalIntegrable (fun r : ℝ => q*A*r^(q-p-1)) volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' he).const_mul _
  refine (setLIntegral_mono' measurableSet_Ioc
    (fun r hr => layer_le hμ hr.1 hq (h r hr.1))).trans_eq ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] (fun r : ℝ => q*A*r^(q-p-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (mul_nonneg hq.le hA) (Real.rpow_nonneg hr.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl he),sub_add_cancel,
    Real.zero_rpow hd.ne',sub_zero]

private theorem high_layers (hμ : FiniteLevels μ f) (hq : 0 < q) (hp : q < p) (hR : 0 < R) (hB : 0 ≤ B)
    (h : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ B) :
    (∫⁻ r in Ioi R, layer μ f q r) ≤ ENNReal.ofReal (q*B*(R^(q-p)/(p-q))) := by
  have he : q-p-1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he hR).const_mul (q*B)
  refine (setLIntegral_mono' measurableSet_Ioi
    (fun r hr => layer_le hμ (hR.trans hr) hq (h r (hR.trans hr)))).trans_eq ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioi R)] (fun r : ℝ => q*B*r^(q-p-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg hq.le hB) (Real.rpow_nonneg (hR.trans hr).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,
    integral_Ioi_rpow_of_lt he hR,sub_add_cancel,neg_div,← div_neg,neg_sub]

theorem norm_of_power_le {K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (h : eLpNorm f (ENNReal.ofReal q) μ ^ q ≤ ENNReal.ofReal K) :
    MemLp f (ENNReal.ofReal q) μ ∧ (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤ K := by
  have hh := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq.le)
  rw [ENNReal.rpow_rpow_inv hq.ne'] at hh
  have ht := ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq.le)
    (ENNReal.ofReal_ne_top (r := K))
  refine ⟨hh.trans_lt ht,?_⟩
  rw [ENNReal.toReal_rpow]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hK)

private theorem split_power {s : ℝ} (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ) (hq : 0 < q) (hp : p < q)
    (hs : q < s) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r^s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        q*A*(R^(q-p)/(q-p)) + q*B*(R^(q-s)/(s-q)) := by
  have hl := sub_pos.mpr hp
  have hu := sub_pos.mpr hs
  apply norm_of_power_le hq (by positivity)
  rw [layers hf hq,← Ioc_union_Ioi_eq_Ioi hR.le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (low_layers hμ hq hp hR hA ha) (high_layers hμ hq hs hR hB hb)

private theorem quadratic_bound (hf : MemLp f 2 μ) (r : ℝ) (hr : 0 < r) :
    r^(2:ℝ) * μ.real {x | r < ‖f x‖} ≤ (eLpNorm f 2 μ).toReal ^ 2 := by
  have hm : MemLp f (ENNReal.ofReal 2) μ := by simpa
  have h := integral_norm_power zero_lt_two hm
  have he := lp_rpow_eq_integral zero_lt_two hm
  rw [Real.rpow_two] at he
  simp only [ENNReal.ofReal_ofNat] at he
  rw [he]
  have htop := h.measure_norm_ge_lt_top (ε := r^(2:ℝ)) (by positivity)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at htop
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ htop.ne) (by positivity))
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun x => Real.rpow_nonneg (norm_nonneg (f x)) _) h (r^(2:ℝ)))
  exact fun _ hx => Real.rpow_le_rpow hr.le (le_of_lt hx) zero_le_two

end CriticalNS.Distribution

end Shard_LayerPower

section Shard_SobolevGrid

/-! `W^{1,1}` Sobolev inequality on the unit 3-torus via midpoint integration by parts along one period (giving factor `1/2` per axis) and the Loomis–Whitney product-grid bound. -/
namespace CriticalNS.Sobolev

open MeasureTheory Set Filter CriticalNS.Damped
open scoped Real ENNReal RealInnerProductSpace Topology


variable {f g H : Torus → ℝ} {j : Axis}

/-! Periodic interval representation on `[a, a + 1]` by integration by parts around the midpoint. -/
private theorem interval_repr {F G : ℝ → ℝ} {a : ℝ} (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ t, HasDerivAt F (G t) t) (hp : F (a+1) = F a) :
    (∫ t in a..a+1, F t + (t-a-1/2) * G t) = F a := by
  have hder (t : ℝ) : HasDerivAt (fun s => (s-a-1/2)*F s) (F t + (t-a-1/2)*G t) t := by
    simpa only [one_mul] using
      (((hasDerivAt_id' t).sub_const a).sub_const (1/2)).fun_mul (hd t)
  have hc : Continuous (fun t => F t + (t-a-1/2) * G t) :=
    hF.add (((continuous_id.sub continuous_const).sub continuous_const).mul hG)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hc.intervalIntegrable _ _), hp]
  ring

private theorem line_bound (hf : Continuous f) (hg : Continuous g) (hH : Continuous H)
    (hd : ∀ x t, HasDerivAt (fun s => f (axisSet j x s)) (g (axisSet j x t)) t)
    (hm : ∀ x, |f x| + 1/2 * |g x| ≤ H x) (x : Torus) :
    |f x| ≤ ∫ y : UnitAddCircle, H (Function.update x j y) := by
  let a := (AddCircle.equivIoc (1:ℝ) 1 (x j)).val
  have hax : axisSet j x a = x := Function.update_eq_self_iff.mpr AddCircle.coe_equivIoc
  have hper : axisSet j x (a+1) = x := by
    unfold axisSet
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    exact hax
  have hc : Continuous (axisSet j x) :=
    continuous_const.update j (AddCircle.continuous_mk' 1)
  let F (t : ℝ) := f (axisSet j x t)
  let G (t : ℝ) := g (axisSet j x t)
  have hF : Continuous F := hf.comp hc
  have hG : Continuous G := hg.comp hc
  have hv : Continuous (fun t => F t + (t-a-1/2) * G t) :=
    hF.add (((continuous_id.sub continuous_const).sub continuous_const).mul hG)
  have hr : (∫ t in a..a+1, F t + (t-a-1/2) * G t) = f x := by
    rw [interval_repr hF hG (hd x) (by simp only [F, hax, hper])]
    simp only [F, hax]
  have hl : a ≤ a+1 := by linarith
  rw [← hr, ← UnitAddCircle.intervalIntegral_preimage a (fun y => H (Function.update x j y))]
  refine (intervalIntegral.abs_integral_le_integral_abs hl).trans
    (intervalIntegral.integral_mono_on hl (hv.abs.intervalIntegrable _ _)
      ((hH.comp hc).intervalIntegrable _ _) ?_)
  intro t ht
  refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (hm (axisSet j x t)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (abs_nonneg _)

/-- Axis-wise line-average bounds yield the `L^{3/2}` estimate on the 3-torus. -/
private theorem grid_bound {E : Type*} [NormedAddCommGroup E] {u : Torus → E}
    (hu : AEStronglyMeasurable u dx) (hH : Continuous H) (hpos : ∀ x, 0 ≤ H x)
    (hb : ∀ x j, ‖u x‖ ≤ ∫ y : UnitAddCircle, H (Function.update x j y)) :
    eLpNorm u (3 / 2) dx ≤ ENNReal.ofReal (∫ x, H x ∂dx) := by
  have hp : Real.HolderConjugate (Fintype.card Axis : ℝ) (3/2) := by
    norm_num [Axis, Real.holderConjugate_iff]
  have hg := lintegral_prod_lintegral_pow_le
    (fun _ : Axis => (volume : Measure UnitAddCircle)) hp hH.measurable.ennreal_ofReal
  have he : Measure.pi (fun _ : Axis => (volume : Measure UnitAddCircle)) = dx := by
    unfold dx
    simp_rw [haar_unit_eq_volume]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal
    (hH.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hpos)] at hg
  have hi : (∫⁻ x, ‖u x‖ₑ ^ (3 / 2 : ℝ) ∂dx) ≤
      ENNReal.ofReal (∫ x, H x ∂dx) ^ (3/2:ℝ) := by
    refine le_trans ?_ hg
    refine lintegral_mono fun x => ?_
    have hx : ‖u x‖ₑ ^ (3 / 2 : ℝ) =
        ∏ _i : Axis, ‖u x‖ₑ ^ (1 / ((Fintype.card Axis:ℝ) - 1)) := by
      rw [Finset.prod_const, Finset.card_univ, ← ENNReal.rpow_mul_natCast]
      norm_num [Axis]
    rw [hx]
    refine Finset.prod_le_prod fun i _ => ?_
    refine ENNReal.rpow_le_rpow ?_ (by norm_num [Axis])
    have hc : Continuous (fun y : UnitAddCircle => H (Function.update x i y)) :=
      hH.comp (continuous_const.update i continuous_id)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ (fun y => hpos (Function.update x i y))), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb x i)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) hu]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow hi (by norm_num : (0:ℝ) ≤ 2/3)).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- First-order `W^{1,1} ↪ L^{3/2}` inequality for periodic functions with continuous directional derivatives. -/
private theorem first_order {G : Axis → Torus → ℝ} (hf : Continuous f) (hg : ∀ j, Continuous (G j))
    (hd : ∀ j x t, HasDerivAt (fun s => f (axisSet j x s)) (G j (axisSet j x t)) t) :
    eLpNorm f (3 / 2) dx ≤ ENNReal.ofReal
      ((∫ x, |f x| ∂dx) + 1/2 * ∑ j, ∫ x, |G j x| ∂dx) := by
  let H (x : Torus) := |f x| + 1/2 * ∑ j, |G j x|
  have hsum : Continuous (fun x => ∑ j, |G j x|) :=
    continuous_finsetSum _ fun j _ => (hg j).abs
  have hc : Continuous H := hf.abs.add (continuous_const.mul hsum)
  have hp : ∀ x, 0 ≤ H x := by intro x; unfold H; positivity
  have he : (∫ x, H x ∂dx) = (∫ x, |f x| ∂dx) + 1/2 * ∑ j, ∫ x, |G j x| ∂dx := by
    unfold H
    rw [integral_add (g := fun x => 1/2 * ∑ j, |G j x|)
      (hf.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul hsum).integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const_mul, integral_finsetSum _ fun j _ =>
        (hg j).abs.integrable_of_hasCompactSupport (.of_compactSpace _)]
  rw [← he]
  refine grid_bound hf.aestronglyMeasurable hc hp fun x j => ?_
  rw [Real.norm_eq_abs]
  refine line_bound hf (hg j) hc (hd j) (fun y => ?_) x
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => |G i y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)) (by norm_num))

private theorem smooth_scalar (hf : SmoothScalar f) :
    eLpNorm f (3 / 2) dx ≤ ENNReal.ofReal
      ((∫ x, |f x| ∂dx) + 1/2 * ∑ j, ∫ x, |partialX j f x| ∂dx) :=
  first_order hf.continuous (fun j => (hf.partialX j).continuous) (hasDerivAt_axisSet hf)

end CriticalNS.Sobolev

end Shard_SobolevGrid

section Shard_SobolevLowLp

/-! Strong convergence of low-pass approximations across all finite `Lᵖ` exponents; the kernel mass and first moment enter only the error bound, not the final Sobolev constant. -/
namespace CriticalNS.Fourier

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology FourierTransform


variable {p : ℝ≥0∞} {u v : Slice}

private theorem eLpNorm_low_sub_le {r δ L : ℝ} (hp : 1 ≤ p) (ht : p ≠ ∞) (hr : 0 < r)
    (hu : Integrable u dx) (hv : Integrable v dx)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hl : ∀ x y, ‖v y - v x‖ ≤ δ + L * flatDist x y) :
    eLpNorm (vectorMultiplier (lowSymbol r) u - u) p dx ≤
      (ENNReal.ofReal (∫ y, ‖𝓕⁻ lowProfile y‖) + 1) * eLpNorm (u-v) p dx +
      ENNReal.ofReal ((∫ y, ‖𝓕⁻ lowProfile y‖) * δ +
        (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L) := by
  let T := vectorMultiplier (lowSymbol r)
  have hm := finite_lowSymbol hr
  have he : vectorMultiplier (lowSymbol r) u - u = (T (u - v) - (u-v)) + (T v - v) := by
    unfold T
    rw [hm.vector_sub_integrable hu hv]
    abel
  rw [he, add_mul, one_mul]
  refine (eLpNorm_add_le hp).trans (add_le_add ((eLpNorm_sub_le hp).trans
    (add_le_add ((hm.eLpNorm_vector_le hp ht (hu.sub hv)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (integral_abs_low hr)) _)) le_rfl)) ?_)
  have h := eLpNorm_le_of_ae_bound (p := p) (((hm.smooth_vector v).integrable.sub hv).aestronglyMeasurable)
    (ae_of_all _ (norm_low_sub_le_modulus hr hv hδ hL hl))
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using h

theorem strongLimit_low_lp (hp : 1 ≤ p) (ht : p ≠ ∞) (hu : MemLp u p dx)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    StrongLimit dx p (fun n => vectorMultiplier (lowSymbol (r n)) u) u := by
  let _ : dx.Regular := by unfold dx; infer_instance
  let M := ∫ y, ‖𝓕⁻ lowProfile y‖
  let J := ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  refine ⟨fun n => ((finite_lowSymbol (hr n)).smooth_vector u).memLp p, hu, ?_⟩
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun n => ha.trans_le bot_le, fun b hb => ?_⟩
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have hat := (hab.trans_le le_top).ne
  let ε := a.toReal
  have hε : 0 < ε := ENNReal.toReal_pos ha.ne' hat
  let δ := ε / (4*M + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨v,_,hv,hvc,hvi⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le ht (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨L,hL,hl⟩ := exists_flat_modulus hvc hδ
  have hz : Tendsto (fun n => 2*π*r n * J * L) atTop (𝓝 0) := by
    simpa using ((hlim.const_mul (2*π)).mul_const J).mul_const L
  filter_upwards [hz.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hδe : δ * (4*M + 2) = ε := div_mul_cancel₀ _ (by positivity)
  refine (eLpNorm_low_sub_le hp ht (hr n) (hu.integrable hp)
    (hvi.integrable hp) hδ.le hL hl).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_right hv _) le_rfl) (lt_of_le_of_lt ?_ hab)
  change (ENNReal.ofReal M + 1) * ENNReal.ofReal δ +
    ENNReal.ofReal (M*δ + 2*π*r n*J*L) ≤ a
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hM zero_le_one,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
      (by positivity) (by have := hr n; positivity)]
  exact (ENNReal.ofReal_le_ofReal (show (M+1)*δ + (M*δ + 2*π*r n*J*L) ≤ ε by linarith)).trans_eq
    (ENNReal.ofReal_toReal hat)

private theorem exists_smooth_weakPartials_lp {k : ℕ} {g : List Axis → Slice}
    (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hg : ∀ l, l.length ≤ k → MemLp (g l) p dx)
    (hd : ∀ l, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ Y : ℕ → Slice, (∀ n, SmoothSlice (Y n)) ∧
      ∀ l : List Axis, l.length ≤ k →
        StrongLimit dx p (fun n => partialsSlice l (Y n)) (g l) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by unfold r; positivity
  have hm n := finite_lowSymbol (hr n)
  refine ⟨fun n => vectorMultiplier (lowSymbol (r n)) (g []),
    fun n => (hm n).smooth_vector _, fun l hl => ?_⟩
  have he n := (hm n).vector_weakPartials (fun i hi => (hg i hi).integrable hp) hd l hl
  simp_rw [he]
  exact strongLimit_low_lp hp ht (hg l hl) hr tendsto_one_div_add_atTop_nhds_zero_nat

private theorem exists_smooth_gradient_lp {g : Axis → Slice}
    (hp : 1 ≤ p) (ht : p ≠ ∞) (hu : MemLp u p dx)
    (hg : ∀ j, MemLp (g j) p dx) (hd : ∀ j, WeakPartial j u (g j)) :
    ∃ Y : ℕ → Slice, (∀ n, SmoothSlice (Y n)) ∧ StrongLimit dx p Y u ∧
      ∀ j, StrongLimit dx p (fun n => partialSlice j (Y n)) (g j) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by unfold r; positivity
  have hm n := finite_lowSymbol (hr n)
  refine ⟨fun n => vectorMultiplier (lowSymbol (r n)) u, fun n => (hm n).smooth_vector _,
    strongLimit_low_lp hp ht hu hr tendsto_one_div_add_atTop_nhds_zero_nat, fun j => ?_⟩
  have he n := (hm n).vector_weakPartial (hu.integrable hp) ((hg j).integrable hp) (hd j)
  simp_rw [he]
  exact strongLimit_low_lp hp ht (hg j) hr tendsto_one_div_add_atTop_nhds_zero_nat

private theorem gradient_limit {q c : ℝ≥0∞} {g : Axis → Slice}
    (hp : 1 ≤ p) (ht : p ≠ ∞) (hc : c ≠ ∞) (hu : MemLp u p dx)
    (hg : ∀ j, MemLp (g j) p dx) (hd : ∀ j, WeakPartial j u (g j))
    (hs : ∀ v, SmoothSlice v → eLpNorm v q dx ≤
      eLpNorm v p dx + c * ∑ j, eLpNorm (partialSlice j v) p dx) :
    eLpNorm u q dx ≤ eLpNorm u p dx + c * ∑ j, eLpNorm (g j) p dx := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨Y,hY,hf,hg'⟩ := exists_smooth_gradient_lp hp ht hu hg hd
  have hf' := hf.tendsto.eNorm
  simp only [Lp.eNorm_toLp] at hf'
  have hl : Tendsto (fun n => ∑ j, eLpNorm (partialSlice j (Y n)) p dx)
      atTop (𝓝 (∑ j, eLpNorm (g j) p dx)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa only [Lp.eNorm_toLp] using (hg' j).tendsto.eNorm
  exact ((hf.eLpNorm_le_liminf (zero_lt_one.trans_le hp).ne' q).trans
    (liminf_le_liminf (.of_forall fun n => hs _ (hY n)))).trans_eq
      (hf'.add (ENNReal.Tendsto.const_mul (a := c) hl (.inr hc))).liminf_eq

end CriticalNS.Fourier

end Shard_SobolevLowLp

section Shard_WeakBalance

/-! Marcinkiewicz-style interpolation by splitting at the crossover threshold of two weak-type bounds, covering arbitrary endpoint exponents and zero-norm cases. -/

namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} {p q s A B : ℝ}

private theorem balance_low (hp : p < s) (hA : 0 < A) (hB : 0 < B) :
    A * ((B/A)^((s-p)⁻¹))^(q-p) = A^((s-q)/(s-p))*B^((q-p)/(s-p)) := by
  have h := (sub_pos.mpr hp).ne'
  rw [← Real.rpow_mul (by positivity),show (s-p)⁻¹ * (q-p) = (q-p)/(s-p) by ring,
    Real.div_rpow hB.le hA.le,
    show (s-q)/(s-p) = 1-(q-p)/(s-p) by field_simp; ring,
    Real.rpow_sub hA,Real.rpow_one]
  ring

private theorem balance_high (hp : p < s) (hA : 0 < A) (hB : 0 < B) :
    B * ((B/A)^((s-p)⁻¹))^(q-s) = A^((s-q)/(s-p))*B^((q-p)/(s-p)) := by
  have h := (sub_pos.mpr hp).ne'
  rw [← Real.rpow_mul (by positivity),show (s-p)⁻¹ * (q-s) = -((s-q)/(s-p)) by ring,
    Real.rpow_neg (by positivity),Real.div_rpow hB.le hA.le,
    show (q-p)/(s-p) = 1-(s-q)/(s-p) by field_simp; ring,
    Real.rpow_sub hB,Real.rpow_one, inv_div]
  ring

private theorem balanced_power (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ) (hq : 0 < q)
    (hp : p < q) (hs : q < s) (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r^s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        (q/(q-p)+q/(s-q))*A^((s-q)/(s-p))*B^((q-p)/(s-p)) := by
  let R := (B/A)^((s-p)⁻¹)
  obtain ⟨hm,hh⟩ := split_power hμ hf hq hp hs (R := R) (by unfold R; positivity) hA.le hB.le ha hb
  refine ⟨hm,hh.trans_eq ?_⟩
  calc
    _ = q/(q-p)*(A*R^(q-p)) + q/(s-q)*(B*R^(q-s)) := by ring
    _ = _ := by
      unfold R
      rw [balance_low (hp.trans hs) hA hB, balance_high (hp.trans hs) hA hB]
      ring

theorem weak_power (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ) (hq : 0 < q)
    (hp : p < q) (hs : q < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ r : ℝ, 0 < r → r^p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r^s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        (q/(q-p)+q/(s-q))*A^((s-q)/(s-p))*B^((q-p)/(s-p)) := by
  refine ⟨(split_power hμ hf hq hp hs zero_lt_one hA hB ha hb).1,?_⟩
  have h₁ := (div_pos (sub_pos.mpr hs) (sub_pos.mpr (hp.trans hs))).le
  have h₂ := (div_pos (sub_pos.mpr hp) (sub_pos.mpr (hp.trans hs))).le
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (((ht.const_add A).rpow_const (Or.inr h₁)).const_mul
    (q/(q-p)+q/(s-q))).mul ((ht.const_add B).rpow_const (Or.inr h₂))
  simp only [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht₀ : 0 < t := ht'
  exact (balanced_power hμ hf hq hp hs (add_pos_of_nonneg_of_pos hA ht₀)
    (add_pos_of_nonneg_of_pos hB ht₀)
    (fun r hr => (ha r hr).trans (le_add_of_nonneg_right ht₀.le))
    (fun r hr => (hb r hr).trans (le_add_of_nonneg_right ht₀.le))).2

end CriticalNS.Distribution

end Shard_WeakBalance

section Shard_SobolevVector

/-! Critical Sobolev inequality for periodic 3D vector fields, handling the `L¹` norm via support functionals and real powers via `C¹` regularity of `‖·‖^q` away from zero. -/
namespace CriticalNS.Sobolev

open MeasureTheory Set Filter CriticalNS.Damped CriticalNS.Fourier
open scoped Real ENNReal RealInnerProductSpace Topology


variable {u : Slice}

private theorem hasDerivAt_axis_slice (hu : SmoothSlice u) (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s => u (axisSet j x s)) (partialSlice j u (axisSet j x t)) t :=
  hasDerivAt_vec fun i => hasDerivAt_axisSet (hu i) j x t

private theorem vector_grid (hu : SmoothSlice u) :
    eLpNorm u (3 / 2) dx ≤ ENNReal.ofReal
      ((∫ x, ‖u x‖ ∂dx) + 1/2 * ∑ j, ∫ x, ‖partialSlice j u x‖ ∂dx) := by
  let H (x : Torus) := ‖u x‖ + 1/2 * ∑ j, ‖partialSlice j u x‖
  have hsum : Continuous (fun x => ∑ j, ‖partialSlice j u x‖) :=
    continuous_finsetSum _ fun j _ => (smooth_partialSlice hu j).continuous.norm
  have hc : Continuous H := hu.continuous.norm.add (continuous_const.mul hsum)
  have hp : ∀ x, 0 ≤ H x := by intro x; unfold H; positivity
  have he : (∫ x, H x ∂dx) = (∫ x, ‖u x‖ ∂dx) +
      1/2 * ∑ j, ∫ x, ‖partialSlice j u x‖ ∂dx := by
    unfold H
    rw [integral_add (g := fun x => 1/2 * ∑ j, ‖partialSlice j u x‖)
      hu.integrable.norm ((continuous_const.mul hsum).integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const_mul, integral_finsetSum _ fun j _ => (smooth_partialSlice hu j).integrable.norm]
  rw [← he]
  refine grid_bound hu.continuous.aestronglyMeasurable hc hp fun x j => ?_
  obtain ⟨ℓ,hℓ,heq⟩ := exists_dual_vector'' ℝ (u x)
  have hnorm (z : Vec) : |ℓ z| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact (ℓ.le_opNorm z).trans ((mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)).trans_eq
      (one_mul _))
  have hb : ∀ y, |ℓ (u y)| + 1/2 * |ℓ (partialSlice j u y)| ≤ H y := fun y =>
    add_le_add (hnorm _) (mul_le_mul_of_nonneg_left ((hnorm _).trans
      (Finset.single_le_sum (f := fun i => ‖partialSlice i u y‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j))) (by norm_num))
  have hl := line_bound (j := j) (ℓ.continuous.comp hu.continuous)
    (ℓ.continuous.comp (smooth_partialSlice hu j).continuous) hc
    (fun y t => ℓ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_axis_slice hu j y t)) hb x
  simpa [heq] using hl

private theorem smooth_one (hu : SmoothSlice u) :
    eLpNorm u (3 / 2) dx ≤ eLpNorm u 1 dx + (1/2) * ∑ j, eLpNorm (partialSlice j u) 1 dx := by
  refine (vector_grid hu).trans_eq ?_
  have h0 j : 0 ≤ ∫ x, ‖partialSlice j u x‖ ∂dx := integral_nonneg fun _ => norm_nonneg _
  have he j : ENNReal.ofReal (∫ x, ‖partialSlice j u x‖ ∂dx) = eLpNorm (partialSlice j u) 1 dx :=
    (ofReal_integral_norm_eq_lintegral_eNorm (smooth_partialSlice hu j).integrable).trans
      (eLpNorm_one_eq_lintegral_eNorm (smooth_partialSlice hu j).integrable.aestronglyMeasurable).symm
  rw [ENNReal.ofReal_add (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ => h0 j)), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => h0 j),
    ofReal_integral_norm_eq_lintegral_eNorm hu.integrable,
    ← eLpNorm_one_eq_lintegral_eNorm hu.integrable.aestronglyMeasurable]
  simp_rw [he]
  norm_num [ENNReal.ofReal_div_of_pos]

variable {p q a s c : ℝ}

private theorem power_holder {v : Slice} {g : Torus → ℝ}
    (ha : 1 < a) (hc : 0 ≤ c) (hsp : Real.HolderConjugate s p)
    (hsq : s * (a-1) = q) (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ c * ‖u x‖ ^ (a-1) * ‖v x‖) :
    ENNReal.ofReal (∫ x, |g x| ∂dx) ≤
      ENNReal.ofReal c * (eLpNorm u (ENNReal.ofReal q) dx ^ (a-1) *
        eLpNorm v (ENNReal.ofReal p) dx) := by
  have ha' : 0 < a-1 := sub_pos.mpr ha
  let F (x : Torus) := ‖u x‖ ^ (a-1)
  have hf : Continuous F := hu.continuous.norm.rpow_const fun _ => .inr ha'.le
  have hi : Integrable g dx := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [← Real.norm_eq_abs]
  rw [ofReal_integral_norm_eq_lintegral_eNorm hi,
    ← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  refine (eLpNorm_mono (g := c • (F • v)) hi.aestronglyMeasurable ?_).trans ?_
  · intro x
    change ‖g x‖ ≤ ‖c • (F x • v x)‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc,
      Real.norm_of_nonneg (show 0 ≤ F x by unfold F; positivity), ← mul_assoc, Real.norm_eq_abs]
    exact hb x
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hc]
  have hp : ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal p) := by
    simpa using hsp.ennrealOfReal
  refine mul_le_mul_right ((eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal s)
    (q := ENNReal.ofReal p) hf.aestronglyMeasurable hv.continuous.aestronglyMeasurable).trans_eq ?_) _
  unfold F
  rw [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable ha',
    ← ENNReal.ofReal_mul hsp.pos.le, hsq]

@[expose] def powerDerivative (a : ℝ) (u : Slice) (j : Axis) (x : Torus) : ℝ :=
  fderiv ℝ (fun w : Vec => ‖w‖ ^ a) (u x) (partialSlice j u x)

private theorem powerDerivative_continuous (ha : 1 < a) (hu : SmoothSlice u) (j : Axis) :
    Continuous (powerDerivative a u j) :=
  (((contDiff_one_iff_fderiv.mp (contDiff_norm_rpow (E := Vec) ha)).2).comp
    hu.continuous).clm_apply (smooth_partialSlice hu j).continuous

private theorem powerDerivative_bound (ha : 1 < a) (u : Slice) (j : Axis) (x : Torus) :
    |powerDerivative a u j x| ≤ a * ‖u x‖ ^ (a-1) * ‖partialSlice j u x‖ := by
  rw [← norm_fderiv_norm_id_rpow (u x) ha, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

private theorem power_grid (ha : 1 < a) (hqa : 3/2*a=q) (hu : SmoothSlice u) :
    eLpNorm u (ENNReal.ofReal q) dx ^ a ≤ ENNReal.ofReal (∫ x, |‖u x‖ ^ a| ∂dx) +
      ENNReal.ofReal (1/2) * ∑ j, ENNReal.ofReal (∫ x, |powerDerivative a u j x| ∂dx) := by
  have ha' := zero_lt_one.trans ha
  have hf : Continuous (fun x => ‖u x‖ ^ a) := hu.continuous.norm.rpow_const fun _ => .inr ha'.le
  have hd (j : Axis) (x : Torus) (t : ℝ) :
      HasDerivAt (fun s => ‖u (axisSet j x s)‖ ^ a) (powerDerivative a u j (axisSet j x t)) t :=
    ((differentiable_norm_rpow ha _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_axis_slice hu j x t)
  have hg := first_order hf (powerDerivative_continuous ha hu) hd
  have h0 j : 0 ≤ ∫ x, |powerDerivative a u j x| ∂dx := integral_nonneg fun _ => abs_nonneg _
  have h3 : (3/2 : ℝ≥0∞) = ENNReal.ofReal (3/2) := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable ha', h3,
    ← ENNReal.ofReal_mul (by norm_num), hqa, ENNReal.ofReal_add
      (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun j _ => h0 j)), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => h0 j)] at hg
  exact hg

private theorem smooth_power (ha : 1 < a) (hsp : Real.HolderConjugate s p)
    (hsq : s * (a-1) = q) (hqa : 3/2*a = q) (hu : SmoothSlice u) :
    eLpNorm u (ENNReal.ofReal q) dx ≤ eLpNorm u (ENNReal.ofReal p) dx +
      ENNReal.ofReal (a/2) * ∑ j, eLpNorm (partialSlice j u) (ENNReal.ofReal p) dx := by
  let U := eLpNorm u (ENNReal.ofReal q) dx
  by_cases hz : U = 0
  · rw [show eLpNorm u (ENNReal.ofReal q) dx = 0 from hz]
    exact bot_le
  have ha' := zero_lt_one.trans ha
  have h1 : 0 < a-1 := sub_pos.mpr ha
  have h₀ : U ^ (a-1) ≠ 0 := (ENNReal.rpow_pos_of_nonneg (pos_of_ne_zero hz) h1.le).ne'
  have htop : U ^ (a-1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg h1.le (hu.memLp _).eLpNorm_ne_top
  have hlow := power_holder (c := 1) ha zero_le_one hsp hsq hu hu
    (hu.continuous.norm.rpow_const fun _ => .inr ha'.le)
    (fun x => by
      rw [abs_of_nonneg (by positivity), one_mul, ← Real.rpow_add_one' (by positivity)
        (by linarith : a-1+1 ≠ 0), sub_add_cancel])
  rw [ENNReal.ofReal_one, one_mul] at hlow
  have hg j := power_holder ha ha'.le hsp hsq hu (smooth_partialSlice hu j)
    (powerDerivative_continuous ha hu j) (powerDerivative_bound ha u j)
  refine (ENNReal.mul_le_mul_iff_right h₀ htop).mp ?_
  change U ^ (a-1) * U ≤ _
  have he : U ^ (a-1) * U = U ^ a := by
    simpa only [sub_add_cancel, ENNReal.rpow_one] using
      (ENNReal.rpow_add_of_nonneg (x := U) (a-1) 1 h1.le zero_le_one).symm
  rw [he, mul_add]
  refine ((power_grid ha hqa hu).trans (add_le_add hlow
    (mul_le_mul_right (Finset.sum_le_sum (fun j _ => hg j)) _))).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc (ENNReal.ofReal (1/2)), ← ENNReal.ofReal_mul (by norm_num)]
  rw [show 1/2*a = a/2 by ring]
  exact congrArg (_ + ·) (mul_left_comm _ _ _)

private theorem smooth_embedding (hp : 1 ≤ p) (ht : p < 3) (hu : SmoothSlice u) :
    eLpNorm u (ENNReal.ofReal (3*p/(3-p))) dx ≤ eLpNorm u (ENNReal.ofReal p) dx +
      ENNReal.ofReal (p/(3-p)) * ∑ j, eLpNorm (partialSlice j u) (ENNReal.ofReal p) dx := by
  rcases hp.eq_or_lt with rfl | hp'
  · simpa only [one_mul, mul_one, show (3:ℝ)-1 = 2 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_one] using smooth_one hu
  have h₀ := sub_pos.mpr ht
  have h₁ := sub_pos.mpr hp'
  have hsp := (Real.holderConjugate_iff_eq_conjExponent hp').mpr
      (rfl : p/(p-1) = _)
  have ha : 1 < 2*p/(3-p) := by rw [lt_div_iff₀ h₀]; linarith
  have hsq : p/(p-1) * (2*p/(3-p)-1) = 3*p/(3-p) := by field_simp; ring
  have hqa : 3/2 * (2*p/(3-p)) = 3*p/(3-p) := by ring
  simpa only [show 2*p/(3-p)/2 = p/(3-p) by ring] using
    smooth_power ha hsp.symm hsq hqa hu

end CriticalNS.Sobolev

end Shard_SobolevVector

section Shard_WeakInterpolation

/-! Interpolation between an `L²` bound and a weak-`L³` bound on finite-measure spaces, where `C` denotes the cube of the weak-`L³` quasinorm. -/

namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f g : X → F} {q C D r : ℝ}

structure Cubic (μ : Measure X) (f : X → F) (C : ℝ) : Prop where
  finite : FiniteLevels μ f
  bound : ∀ r : ℝ, 0 < r → r^3 * μ.real {x | r < ‖f x‖} ≤ C

theorem torus_cubic {v : Slice} : Cubic dx v C ↔ WeakThreeBound v C :=
  ⟨fun h => h.bound,fun h => ⟨fun _ _ => measure_ne_top _ _,h⟩⟩

theorem cube_nonneg (hf : Cubic μ f C) : 0 ≤ C :=
  le_trans (mul_nonneg (by positivity) measureReal_nonneg) (hf.bound 1 zero_lt_one)

private theorem cubic_bound (hf : Cubic μ f C) (r : ℝ) (hr : 0 < r) :
    r^(3:ℝ) * μ.real {x | r < ‖f x‖} ≤ C := by
  simpa only [Real.rpow_ofNat] using hf.bound r hr

theorem finite_volume_power [IsProbabilityMeasure μ] (hm : AEStronglyMeasurable f μ)
    (hf : Cubic μ f C) (hq : 0 < q) (hs : q < 3) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤ 3/(3-q) * C^(q/3) := by
  obtain ⟨h1,h2⟩ := weak_power hf.finite hm hq hq hs zero_le_one (cube_nonneg hf)
    (fun _ _ => by rw [Real.rpow_zero,one_mul]; exact measureReal_le_one)
    (cubic_bound hf)
  rw [sub_zero,sub_zero,Real.one_rpow,mul_one,div_self hq.ne'] at h2
  have h : 1+q/(3-q) = 3/(3-q) := by
    have := (sub_pos.mpr hs).ne'
    field_simp
    ring
  rw [h] at h2
  exact ⟨h1,h2⟩

theorem weak_memLp {v : Slice} (hf : WeakThree v) (hq : 0 < q) (hs : q < 3) :
    MemLp v (ENNReal.ofReal q) dx := by
  obtain ⟨hm,_,hc⟩ := hf
  exact (finite_volume_power hm (torus_cubic.mpr hc) hq hs).1

private theorem interpolation_power (hm : MemLp f 2 μ) (hf : Cubic μ f C)
    (hp : 2 < q) (hs : q < 3) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        (q/(q-2)+q/(3-q)) * (eLpNorm f 2 μ).toReal ^ (6-2*q) * C^(q-2) := by
  obtain ⟨h1,h2⟩ := weak_power hf.finite hm.aestronglyMeasurable (zero_lt_two.trans hp) hp hs
    (sq_nonneg _) (cube_nonneg hf) (quadratic_bound hm) (cubic_bound hf)
  norm_num only [show (3:ℝ)-2 = 1 by norm_num,div_one] at h2
  rw [← Real.rpow_two,← Real.rpow_mul ENNReal.toReal_nonneg,
    show 2*(3-q)=6-2*q by ring] at h2
  exact ⟨h1,h2⟩

/-! The exponent `(q - 2) / q` on `C` corresponds to `3(1 - λ)` for the weak-`L³` quasinorm. -/
private theorem interpolation (hm : MemLp f 2 μ) (hf : Cubic μ f C)
    (hp : 2 < q) (hs : q < 3) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤
      (q/(q-2)+q/(3-q))^(1/q) * (eLpNorm f 2 μ).toReal^(6/q-2) * C^((q-2)/q) := by
  have hq := zero_lt_two.trans hp
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr hs
  have hC := cube_nonneg hf
  have hh := Real.rpow_le_rpow (by positivity) (interpolation_power hm hf hp hs).2
    (inv_nonneg.mpr hq.le)
  rw [Real.rpow_rpow_inv (by positivity) hq.ne',
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg,← Real.rpow_mul hC,
    show (6-2*q)*q⁻¹=6/q-2 by field_simp,
    show (q-2)*q⁻¹=(q-2)/q by ring,← one_div q] at hh
  exact hh

private theorem cubic_interpolation (hm : MemLp f 2 μ) {K : ℝ} (hK : 0 ≤ K)
    (hf : Cubic μ f (K^3)) (hp : 2 < q) (hs : q < 3) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤
      (q/(q-2)+q/(3-q))^(1/q) * (eLpNorm f 2 μ).toReal^(6/q-2) * K^(1-(6/q-2)) := by
  have hq := zero_lt_two.trans hp
  have h := interpolation hm hf hp hs
  rw [← Real.rpow_ofNat,← Real.rpow_mul hK,
    show 3*((q-2)/q)=1-(6/q-2) by field_simp; ring] at h
  exact h

end CriticalNS.Distribution

end Shard_WeakInterpolation

section Shard_SobolevTorus

/-! Critical Sobolev embedding `W^{1,p}(𝕋³) ↪ L^{3p/(3-p)}(𝕋³)` for weak partial derivatives, with sharp exponent `3p/(3-p)` and coefficient `p/(3-p)`. -/
namespace CriticalNS.Sobolev

open CriticalNS.Fourier MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {u : Slice} {g : Axis → Slice} {p : ℝ}

theorem embedding (hp : 1 ≤ p) (ht : p < 3) (hu : MemLp u (ENNReal.ofReal p) dx)
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) dx) (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u (ENNReal.ofReal (3*p/(3-p))) dx ≤ eLpNorm u (ENNReal.ofReal p) dx +
      ENNReal.ofReal (p/(3-p)) * ∑ j, eLpNorm (g j) (ENNReal.ofReal p) dx :=
  gradient_limit (by simpa using ENNReal.ofReal_le_ofReal hp) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hu hg hd fun _ => smooth_embedding hp ht

theorem embedded_memLp (hp : 1 ≤ p) (ht : p < 3) (hu : MemLp u (ENNReal.ofReal p) dx)
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) dx) (hd : ∀ j, WeakPartial j u (g j)) :
    MemLp u (ENNReal.ofReal (3*p/(3-p))) dx := by
  have hsum : (∑ j, eLpNorm (g j) (ENNReal.ofReal p) dx) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun j _ => (hg j).eLpNorm_ne_top
  exact (embedding hp ht hu hg hd).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hu.eLpNorm_lt_top,
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum).lt_top⟩)

private theorem one_to_three_halves (hu : MemLp u 1 dx) (hg : ∀ j, MemLp (g j) 1 dx)
    (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u (3/2) dx ≤ eLpNorm u 1 dx + (1/2) * ∑ j, eLpNorm (g j) 1 dx :=
  gradient_limit le_rfl ENNReal.one_ne_top
    (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) hu hg hd fun _ => smooth_one

private theorem three_halves_to_three (hu : MemLp u (3/2) dx) (hg : ∀ j, MemLp (g j) (3/2) dx)
    (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u 3 dx ≤ eLpNorm u (3/2) dx + ∑ j, eLpNorm (g j) (3/2) dx := by
  have he : ENNReal.ofReal (3/2) = 3/2 := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [← he] at hu hg
  have h := embedding (p := 3/2) (by norm_num) (by norm_num) hu hg hd
  rw [he, show (3:ℝ)*(3/2)/(3-3/2)=3 by norm_num, show (3/2:ℝ)/(3-3/2)=1 by norm_num,
    ENNReal.ofReal_one, one_mul, ENNReal.ofReal_ofNat] at h
  exact h

theorem two_to_six (hu : MemLp u 2 dx) (hg : ∀ j, MemLp (g j) 2 dx)
    (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u 6 dx ≤ eLpNorm u 2 dx + 2 * ∑ j, eLpNorm (g j) 2 dx := by
  simpa only [show (3:ℝ)*2/(3-2)=6 by norm_num, show (2:ℝ)/(3-2)=2 by norm_num,
    ENNReal.ofReal_ofNat] using embedding (p := 2) (g := g) (by norm_num) (by norm_num)
    (by simpa using hu) (by simpa using hg) hd

end CriticalNS.Sobolev

end Shard_SobolevTorus

section Shard_WeakSize

/-! Weak-`L³` quasinorm via strict superlevel sets in `ℝ≥0∞`, accommodating infinite-measure spaces and agreeing pointwise with the cubic distribution budget. -/
namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {f g : X → F} {C : ℝ}

@[expose] def weakSize (μ : Measure X) (f : X → F) :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, ENNReal.ofReal r * μ {x | r < ‖f x‖} ^ (1/3 : ℝ)

private theorem weakSize_cube (μ : Measure X) (f : X → F) :
    weakSize μ f ^ 3 =
      ⨆ r : ℝ, ⨆ _ : 0 < r, ENNReal.ofReal (r^3) * μ {x | r < ‖f x‖} := by
  rw [weakSize, ← ENNReal.rpow_natCast, ENNReal.iSup_rpow_of_pos (by norm_num)]
  refine iSup_congr fun r => ?_
  rw [ENNReal.iSup_rpow_of_pos (by norm_num)]
  refine iSup_congr fun hr => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_mul]
  norm_num

theorem weakSize_cube_le (hC : 0 ≤ C) :
    weakSize μ f ^ 3 ≤ ENNReal.ofReal C ↔ Cubic μ f C := by
  rw [weakSize_cube]
  simp only [iSup_le_iff]
  constructor
  · intro h
    have hfin (r : ℝ) (hr : 0 < r) : μ {x | r < ‖f x‖} ≠ ∞ :=
      (ENNReal.lt_top_of_mul_ne_top_right
        ((h r hr).trans_lt ENNReal.ofReal_lt_top).ne (by positivity)).ne
    refine ⟨hfin, fun r hr => ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_mul (by positivity),
      Measure.real_def, ENNReal.ofReal_toReal (hfin r hr)]
    exact h r hr
  · intro h r hr
    have hb := ENNReal.ofReal_le_ofReal (h.bound r hr)
    rwa [ENNReal.ofReal_mul (by positivity), Measure.real_def,
      ENNReal.ofReal_toReal (h.finite r hr)] at hb

private theorem weakSize_ne_top :
    weakSize μ f ≠ ∞ ↔ ∃ C : ℝ, Cubic μ f C := by
  constructor
  · intro h
    refine ⟨(weakSize μ f ^ 3).toReal,(weakSize_cube_le ENNReal.toReal_nonneg).mp ?_⟩
    rw [ENNReal.ofReal_toReal (by simp [h])]
  · rintro ⟨C, h⟩
    have hb := (weakSize_cube_le (cube_nonneg h)).mpr h
    intro he
    rw [he, ENNReal.top_pow (by decide)] at hb
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hb)

theorem weakSize_congr (he : f =ᵐ[μ] g) : weakSize μ f = weakSize μ g := by
  unfold weakSize
  refine iSup_congr fun r => iSup_congr fun _ => ?_
  have hs : {x | r < ‖f x‖} =ᵐ[μ] {x | r < ‖g x‖} := by
    filter_upwards [he] with x hx
    simp [hx]
  rw [measure_congr hs]

private theorem torus_weakSize {v : Slice} :
    WeakThree v ↔ AEStronglyMeasurable v dx ∧ weakSize dx v ≠ ∞ := by
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, weakSize_ne_top.mpr (by simpa only [torus_cubic] using h)⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, by simpa only [← torus_cubic] using weakSize_ne_top.mp h⟩

private theorem tendsto_weakSize_iff {T : Type*} {l : Filter T} {v : T → X → F} :
    Tendsto (fun t => weakSize μ (v t)) l (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, Cubic μ (v t) ε := by
  constructor
  · intro h ε hε
    have hc : Tendsto (fun t => weakSize μ (v t) ^ 3) l (𝓝 0) := by
      simpa only [ENNReal.rpow_natCast, zero_pow (by decide : (3:ℕ) ≠ 0)] using
        h.ennrpow_const ((3:ℕ):ℝ)
    exact (hc.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).mono
      fun t ht => (weakSize_cube_le hε.le).mp (le_of_lt ht)
  · intro h
    have hc : Tendsto (fun t => weakSize μ (v t) ^ 3) l (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun a ha => .of_forall fun t => ha.trans_le bot_le, ?_⟩
      intro b hb
      obtain ⟨a,ha,hab⟩ := exists_between hb
      have ht := (hab.trans_le le_top).ne
      have hp := ENNReal.toReal_pos ha.ne' ht
      filter_upwards [h a.toReal hp] with t hbound
      exact ((weakSize_cube_le hp.le).mpr hbound).trans_lt
        (lt_of_eq_of_lt (ENNReal.ofReal_toReal ht) hab)
    have hr := hc.ennrpow_const (1/3 : ℝ)
    simp_rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
    norm_num at hr
    exact hr

private theorem torus_continuous_weakSize {J : Set ℝ} {u : Velocity} :
    ContinuousWeakThreeOn J u ↔
      (∀ t ∈ J, AEStronglyMeasurable (u t) dx ∧ weakSize dx (u t) ≠ ∞) ∧
      ∀ t ∈ J, Tendsto (fun s => weakSize dx (u s - u t)) (𝓝[J] t) (𝓝 0) := by
  constructor
  · rintro ⟨hw, ht⟩
    exact ⟨fun t h => torus_weakSize.mp (hw t h),
      fun t h => tendsto_weakSize_iff.mpr fun ε hε =>
        (ht t h ε hε).mono fun s hs => torus_cubic.mpr hs⟩
  · rintro ⟨hw, ht⟩
    exact ⟨fun t h => torus_weakSize.mpr (hw t h),
      fun t h ε hε => (tendsto_weakSize_iff.mp (ht t h) ε hε).mono fun s hs => torus_cubic.mp hs⟩

end CriticalNS.Distribution

end Shard_WeakSize

section Shard_WeakTime

/-! Extension of essential-supremum time bounds to the closed endpoints `[a, b]` for both Euclidean and torus spaces. -/

namespace CriticalNS.Distribution

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f g : X → F} {q C D r : ℝ}
variable {u : ℝ → X → F} {J : Set ℝ} {t : ℝ}

private theorem frequent_of_ae {P : ℝ → Prop} (hJ : J ⊆ closure (interior J))
    (hp : ∀ᵐ s ∂volume.restrict J, P s) (ht : t ∈ J) : ∃ᶠ s in 𝓝[J] t, P s := by
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict hp)
  have h : interior J ⊆ closure {s | P s ∧ s ∈ J} := by
    intro x hx
    apply mem_closure_iff_frequently.mpr
    have h₁ := mem_closure_iff_frequently.mp (hd x)
    have h₂ : ∀ᶠ y in 𝓝 x, y ∈ J := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    exact (h₁.and_eventually h₂).mono fun y hy => ⟨hy.1 hy.2,hy.2⟩
  exact frequently_nhdsWithin_iff.mpr
    (mem_closure_iff_frequently.mp (closure_minimal h isClosed_closure (hJ ht)))

@[expose] def StrongOn (μ : Measure X) (J : Set ℝ) (u : ℝ → X → F) (p : ℝ≥0∞) : Prop :=
  (∀ t ∈ J, MemLp (u t) p μ) ∧
  ∀ t ∈ J, Tendsto (fun s => eLpNorm (u s-u t) p μ) (𝓝[J] t) (𝓝 0)

private theorem tendsto_interpolation {ι : Type*} {l : Filter ι} {v : ι → X → F}
    (hp : 2 < q) (hs : q < 3) (hm : ∀ᶠ i in l, MemLp (v i) 2 μ)
    (ht : Tendsto (fun i => eLpNorm (v i) 2 μ) l (𝓝 0))
    (hc : ∀ᶠ i in l, Cubic μ (v i) C) :
    Tendsto (fun i => eLpNorm (v i) (ENNReal.ofReal q) μ) l (𝓝 0) := by
  have hq := zero_lt_two.trans hp
  have hweight : 0 < 6/q-2 := sub_pos.mpr ((lt_div_iff₀ hq).mpr (by linarith))
  have he : Tendsto (fun i => (eLpNorm (v i) 2 μ).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hlim := ((he.rpow_const_nhds_zero hweight).const_mul ((q/(q-2)+q/(3-q))^(1/q))).mul_const
    (C^((q-2)/q))
  simp only [mul_zero,zero_mul] at hlim
  have hr : Tendsto (fun i => (eLpNorm (v i) (ENNReal.ofReal q) μ).toReal) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      ((hm.and hc).mono fun _ h => interpolation h.1 h.2 hp hs) hlim
  have h' := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hm,hc] with i hmi hci
  exact ENNReal.ofReal_toReal (interpolation_power hmi hci hp hs).1.eLpNorm_ne_top

end CriticalNS.Distribution

end Shard_WeakTime
