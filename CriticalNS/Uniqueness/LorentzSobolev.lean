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
import Mathlib.Tactic.GCongr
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

open MeasureTheory Set Filter CriticalNS.Damped CriticalNS.Fourier
open scoped Real ENNReal RealInnerProductSpace Topology NNReal

open scoped CriticalNS

namespace CriticalNS.Fourier

/-!
## Kernel Young L^p

Finite-exponent Young inequality proved by applying measure-weighted exponent comparison with weight `|K|` and Fubini's theorem.
-/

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
    eLpNorm (fun x => ∫𝕋 y, K (x - y) • u y) p dx ≤
      ENNReal.ofReal (∫𝕋 z, |K z|) * eLpNorm u p dx := by
  have h0 := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hm := hu.aestronglyMeasurable
  let W (z : Torus) := ‖K z‖ₑ
  let M := ∫⁻ z, W z ∂dx
  have hW : Measurable W := hK.measurable.eNorm
  have hF : AEMeasurable
      (fun z : Torus × Torus => W (z.1 - z.2) * ‖u z.2‖ₑ ^ p.toReal) (dx.prod dx) :=
    (hW.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul ((hm.eNorm.pow_const _).comp_snd)
  have hb (x : Torus) : ‖∫𝕋 y, K (x - y) • u y‖ₑ ^ p.toReal ≤
      (∫⁻ y, W (x - y) * ‖u y‖ₑ ^ p.toReal ∂dx) * M ^ (p.toReal - 1) := by
    refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) h0.le).trans ?_
    simp_rw [eNorm_smul]
    simpa only [lintegral_sub_left_eq_self W] using
      weighted_jensen hp ht hm (K := fun y => W (x - y)) (hW.comp (measurable_const.sub measurable_id))
  have hmass : ENNReal.ofReal (∫𝕋 z, |K z|) = M := by
    simpa only [Real.norm_eq_abs] using
      ofReal_integral_norm_eq_lintegral_eNorm (hK.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [← ENNReal.rpow_le_rpow_iff h0,
    eLpNorm_rpow_integral hp ht (integrable_smul_prod hK hu).integral_prod_left.aestronglyMeasurable,
    hmass, ENNReal.mul_rpow_of_nonneg _ _ h0.le, eLpNorm_rpow_integral hp ht hm]
  refine (lintegral_mono hb).trans_eq ?_
  rw [lintegral_mul_const'' _ hF.lintegral_prod_right', lintegral_lintegral_swap hF]
  simp_rw [show ∀ y : Torus, (∫⁻ x, W (x - y) * ‖u y‖ₑ ^ p.toReal ∂dx) = M * ‖u y‖ₑ ^ p.toReal from
    fun y => by rw [lintegral_mul_const _ (f := fun x => W (x - y))
      (hW.comp (measurable_id.sub measurable_const)), lintegral_sub_right_eq_self]]
  have hs : M * M ^ (p.toReal - 1) = M ^ p.toReal := by
    simpa only [ENNReal.rpow_one, add_sub_cancel] using
      (ENNReal.rpow_add_of_nonneg (x := M) 1 (p.toReal - 1) zero_le_one (sub_nonneg.mpr h1)).symm
  rw [lintegral_const_mul'' M (hm.eNorm.pow_const p.toReal), mul_right_comm, hs]

private theorem FiniteSymbol.eLpNorm_toReal_vector_le {m : (Axis → ℤ) → ℂ} {v : Slice}
    (hm : FiniteSymbol m) (hp : 1 ≤ p) (ht : p ≠ ∞) (hv : MemLp v p dx) :
    ‖vectorMultiplier m v‖_{L[p]} ≤ (∫𝕋 z, |kernel m z|) * ‖v‖_{L[p]} := by
  rw [funext (hm.vector_eq_integral (hv.integrable hp))]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top)
    (eLpNorm_convolution_le hp ht hm.smooth_kernel.continuous (hv.integrable hp))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at h

end CriticalNS.Fourier

namespace CriticalNS.Distribution

/-!
## Layer Power

Layer-cake integration of strict superlevel sets using two weak-type bounds below and above an arbitrary cutoff height.
-/

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} {p q R A B : ℝ}

/-! Explicit finiteness of positive-level distribution measures, avoiding loss when converting to `ℝ` on infinite-measure spaces. -/
@[expose] def FiniteLevels (μ : Measure X) (f : X → F) : Prop :=
  ∀ r : ℝ, 0 < r → μ {x | r < ‖f x‖} ≠ ∞

def layer (μ : Measure X) (f : X → F) (q r : ℝ) :=
  μ {x | r < ‖f x‖} * ENNReal.ofReal (q * r^(q-1))

theorem layers (hf : AEStronglyMeasurable f μ) (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) μ ^ q = ∫⁻ r in Ioi (0 : ℝ), layer μ f q r := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq]
  have h := lintegral_comp_eq_lintegral_meas_lt_mul (f := fun x => ‖f x‖)
    (g := fun r => q * r ^ (q - 1)) μ (ae_of_all _ fun _ => norm_nonneg _)
    hf.norm.aemeasurable (fun _ _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r); positivity)
  refine (lintegral_congr fun x => ?_).trans h
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hq.ne', sub_zero, mul_div_cancel₀ _ hq.ne',
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]

private theorem layer_le {r : ℝ} (hμ : FiniteLevels μ f) (hr : 0 < r) (hq : 0 < q)
    (h : r^p * μ.real {x | r < ‖f x‖} ≤ A) :
    layer μ f q r ≤ ENNReal.ofReal (q*A*r^(q-p-1)) := by
  unfold layer
  rw [← ofReal_measureReal (hμ r hr), ← ENNReal.ofReal_mul measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  calc
    μ.real {x | r < ‖f x‖} * (q * r ^ (q - 1))
      = q * (r ^ p * μ.real {x | r < ‖f x‖}) * r ^ (q - p - 1) := by
        rw [show q - 1 = p + (q - p - 1) by ring, Real.rpow_add hr]
        ring
    _ ≤ q * A * r ^ (q - p - 1) := by gcongr

private theorem low_layers (hμ : FiniteLevels μ f) (hq : 0 < q) (hp : p < q) (hR : 0 < R) (hA : 0 ≤ A)
    (h : ∀ r : ℝ, 0 < r → r ^ p * μ.real {x | r < ‖f x‖} ≤ A) :
    (∫⁻ r in Ioc 0 R, layer μ f q r) ≤ ENNReal.ofReal (q * A * (R ^ (q - p) / (q - p))) := by
  have he : -1 < q - p - 1 := by linarith
  have hi := (intervalIntegral.intervalIntegrable_rpow' he (a := 0) (b := R)).const_mul (q * A)
  refine (setLIntegral_mono' measurableSet_Ioc fun r hr => layer_le hμ hr.1 hq (h r hr.1)).trans_eq ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun r : ℝ => q * A * r ^ (q - p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; have := hr.1; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl he), sub_add_cancel,
    Real.zero_rpow (sub_pos.mpr hp).ne', sub_zero]

private theorem high_layers (hμ : FiniteLevels μ f) (hq : 0 < q) (hp : q < p) (hR : 0 < R) (hB : 0 ≤ B)
    (h : ∀ r : ℝ, 0 < r → r ^ p * μ.real {x | r < ‖f x‖} ≤ B) :
    (∫⁻ r in Ioi R, layer μ f q r) ≤ ENNReal.ofReal (q * B * (R ^ (q - p) / (p - q))) := by
  have he : q - p - 1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he hR).const_mul (q * B)
  refine (setLIntegral_mono' measurableSet_Ioi
    fun r hr => layer_le hμ (hR.trans hr) hq (h r (hR.trans hr))).trans_eq ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioi R)] fun r : ℝ => q * B * r ^ (q - p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; have := hR.trans hr; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
    integral_Ioi_rpow_of_lt he hR, sub_add_cancel, neg_div, ← div_neg, neg_sub]

theorem norm_of_power_le {K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (h : eLpNorm f (ENNReal.ofReal q) μ ^ q ≤ ENNReal.ofReal K) :
    MemLp f (ENNReal.ofReal q) μ ∧ (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤ K := by
  have hh := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq.le)
  rw [ENNReal.rpow_rpow_inv hq.ne'] at hh
  refine ⟨hh.trans_lt (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq.le) ENNReal.ofReal_ne_top), ?_⟩
  rw [ENNReal.toReal_rpow]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hK)

private theorem split_power {s : ℝ} (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ)
    (hq : 0 < q) (hp : p < q) (hs : q < s) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ r : ℝ, 0 < r → r ^ p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r ^ s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        q * A * (R ^ (q - p) / (q - p)) + q * B * (R ^ (q - s) / (s - q)) := by
  have hl := sub_pos.mpr hp
  have hu := sub_pos.mpr hs
  apply norm_of_power_le hq (by positivity)
  rw [layers hf hq, ← Ioc_union_Ioi_eq_Ioi hR.le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (low_layers hμ hq hp hR hA ha) (high_layers hμ hq hs hR hB hb)

end CriticalNS.Distribution

namespace CriticalNS.Sobolev

/-!
## Sobolev Grid

`W^{1,1}` Sobolev inequality on the unit 3-torus via midpoint integration by parts along one period (giving factor `1/2` per axis) and the Loomis–Whitney product-grid bound.
-/

variable {f g H : Torus → ℝ} {j : Axis}

/-! Periodic interval representation on `[a, a + 1]` via midpoint integration by parts. -/
private theorem line_bound (hf : Continuous f) (hg : Continuous g) (hH : Continuous H)
    (hd : ∀ x t, HasDerivAt (fun s => f (axisSet j x s)) (g (axisSet j x t)) t)
    (hm : ∀ x, |f x| + 1 / 2 * |g x| ≤ H x) (x : Torus) :
    |f x| ≤ ∫ y : UnitAddCircle, H (Function.update x j y) := by
  let a := (AddCircle.equivIoc (1 : ℝ) 1 (x j)).val
  have hax : axisSet j x a = x := Function.update_eq_self_iff.mpr AddCircle.coe_equivIoc
  have hper : axisSet j x (a + 1) = x := by
    unfold axisSet; rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]; exact hax
  have hc : Continuous (axisSet j x) := continuous_const.update j (AddCircle.continuous_mk' 1)
  have hv : Continuous (fun t => f (axisSet j x t) + (t - a - 1 / 2) * g (axisSet j x t)) :=
    (hf.comp hc).add (((continuous_id.sub continuous_const).sub continuous_const).mul (hg.comp hc))
  have hr : (∫ t in a..a + 1, f (axisSet j x t) + (t - a - 1 / 2) * g (axisSet j x t)) = f x := by
    have hder (t : ℝ) : HasDerivAt (fun s => (s - a - 1 / 2) * f (axisSet j x s))
        (f (axisSet j x t) + (t - a - 1 / 2) * g (axisSet j x t)) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).sub_const a).sub_const (1 / 2)).fun_mul (hd x t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hv.intervalIntegrable _ _), hper, hax]; ring
  have hl : a ≤ a + 1 := by linarith
  rw [← hr, ← UnitAddCircle.intervalIntegral_preimage a (fun y => H (Function.update x j y))]
  refine (intervalIntegral.abs_integral_le_integral_abs hl).trans
    (intervalIntegral.integral_mono_on hl (hv.abs.intervalIntegrable _ _)
      ((hH.comp hc).intervalIntegrable _ _) fun t ht => (abs_add_le _ _).trans <|
        (add_le_add le_rfl (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (abs_nonneg _))).trans
        (hm (axisSet j x t)))

/-- Axis-wise line-average bounds yield the `L^{3/2}` estimate on the 3-torus. -/
private theorem grid_bound {E : Type*} [NormedAddCommGroup E] {u : Torus → E}
    (hu : Continuous u) (hH : Continuous H) (hpos : ∀ x, 0 ≤ H x)
    (hb : ∀ x j, ‖u x‖ ≤ ∫ y : UnitAddCircle, H (Function.update x j y)) :
    ‖u‖_{L[3 / 2]} ≤ ∫𝕋 x, H x := by
  have hp : Real.HolderConjugate (Fintype.card Axis : ℝ) (3 / 2) := by
    norm_num [Axis, Real.holderConjugate_iff]
  have hg := lintegral_prod_lintegral_pow_le
    (fun _ : Axis => (volume : Measure UnitAddCircle)) hp hH.measurable.ennreal_ofReal
  have he : Measure.pi (fun _ : Axis => (volume : Measure UnitAddCircle)) = dx := by
    unfold dx; simp_rw [haar_unit_eq_volume]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal
    (hH.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hpos)] at hg
  have hi : (∫⁻ x, ‖u x‖ₑ ^ (3 / 2 : ℝ) ∂dx) ≤ ENNReal.ofReal (∫𝕋 x, H x) ^ (3 / 2 : ℝ) := by
    refine le_trans (lintegral_mono fun x => ?_) hg
    have hx : ‖u x‖ₑ ^ (3 / 2 : ℝ) = ∏ _i : Axis, ‖u x‖ₑ ^ (1 / ((Fintype.card Axis : ℝ) - 1)) := by
      rw [Finset.prod_const, Finset.card_univ, ← ENNReal.rpow_mul_natCast]; norm_num [Axis]
    rw [hx]
    refine Finset.prod_le_prod fun i _ => ENNReal.rpow_le_rpow ?_ (by norm_num [Axis])
    have hc : Continuous (fun y : UnitAddCircle => H (Function.update x i y)) :=
      hH.comp (continuous_const.update i continuous_id)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun y => hpos _), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb x i)
  refine (eLpNorm_toReal_le_iff (hu.memLp_of_hasCompactSupport (.of_compactSpace _))
    (integral_nonneg hpos)).mpr ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) hu.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow hi (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans_eq ?_
  rw [← ENNReal.rpow_mul]; norm_num

/-- Shared `W^{1,1} ↪ L^{3/2}` reduction from an axis-wise line average of `a + ½ ∑ b_j`. -/
private theorem grid_sum_bound {E : Type*} [NormedAddCommGroup E] {u : Torus → E}
    {a : Torus → ℝ} {b : Axis → Torus → ℝ}
    (hu : Continuous u) (ha : Continuous a) (hb : ∀ j, Continuous (b j))
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ j x, 0 ≤ b j x)
    (hline : Continuous (fun x => a x + 1 / 2 * ∑ i, b i x) → ∀ x j,
      ‖u x‖ ≤ ∫ y : UnitAddCircle,
        (a (Function.update x j y) + 1 / 2 * ∑ i, b i (Function.update x j y))) :
    ‖u‖_{L[3 / 2]} ≤ (∫𝕋 x, a x) + 1 / 2 * ∑ j, ∫𝕋 x, b j x := by
  let H (x : Torus) := a x + 1 / 2 * ∑ j, b j x
  have hsum : Continuous (fun x => ∑ j, b j x) := continuous_finsetSum _ fun j _ => hb j
  have hH : Continuous H := ha.add (continuous_const.mul hsum)
  have hH0 : ∀ x, 0 ≤ H x := fun x => add_nonneg (ha0 x)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hb0 j x))
  have he : (∫𝕋 x, H x) = (∫𝕋 x, a x) + 1 / 2 * ∑ j, ∫𝕋 x, b j x := by
    unfold H
    rw [integral_add (g := fun x => 1 / 2 * ∑ j, b j x)
      (ha.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul hsum).integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const_mul, integral_finsetSum _ fun j _ =>
        (hb j).integrable_of_hasCompactSupport (.of_compactSpace _)]
  rw [← he]
  exact grid_bound hu hH hH0 (hline hH)

/-- First-order `W^{1,1} ↪ L^{3/2}` inequality for periodic functions with continuous directional derivatives. -/
private theorem first_order {G : Axis → Torus → ℝ} (hf : Continuous f) (hg : ∀ j, Continuous (G j))
    (hd : ∀ j x t, HasDerivAt (fun s => f (axisSet j x s)) (G j (axisSet j x t)) t) :
    ‖f‖_{L[3 / 2]} ≤ (∫𝕋 x, |f x|) + 1 / 2 * ∑ j, ∫𝕋 x, |G j x| := by
  refine grid_sum_bound hf hf.abs (fun j => (hg j).abs) (fun _ => abs_nonneg _)
    (fun _ _ => abs_nonneg _) fun hH x j => ?_
  rw [Real.norm_eq_abs]
  refine line_bound hf (hg j) hH (hd j) (fun y => ?_) x
  gcongr
  exact Finset.single_le_sum (f := fun i => |G i y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

end CriticalNS.Sobolev

namespace CriticalNS.Fourier

/-!
## Sobolev Low L^p

Strong convergence of low-pass approximations across all finite `Lᵖ` exponents; the kernel mass and first moment enter only the error bound, not the final Sobolev constant.
-/

open scoped FourierTransform

variable {p : ℝ≥0∞} {u v : Slice}

theorem strongLimit_low_lp (hp : 1 ≤ p) (ht : p ≠ ∞) (hu : MemLp u p dx)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    StrongLimit dx p (fun n => vectorMultiplier (lowSymbol (r n)) u) u := by
  let M := ∫ y, ‖𝓕⁻ lowProfile y‖
  let J := ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hmem (n : ℕ) : MemLp (vectorMultiplier (lowSymbol (r n)) u) p dx :=
    ((finite_lowSymbol (hr n)).smooth_vector u).memLp p
  refine ⟨hmem, hu, ?_⟩
  suffices hreal : Tendsto (fun n => ‖vectorMultiplier (lowSymbol (r n)) u - u‖_{L[p]}) atTop (𝓝 0) by
    simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_toReal ((hmem _).sub hu).eLpNorm_ne_top] using
      ENNReal.tendsto_ofReal hreal
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * M + 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨v, _, hv, hvc, hvi⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le ht (ENNReal.ofReal_pos.mpr hδ).ne'
  have hv' : ‖u - v‖_{L[p]} ≤ δ := (eLpNorm_toReal_le_iff (hu.sub hvi) hδ.le).mpr hv
  obtain ⟨L, hL, hl⟩ := exists_flat_modulus hvc hδ
  have hz : Tendsto (fun n => 2 * π * r n * J * L) atTop (𝓝 0) := by
    simpa using ((hlim.const_mul (2 * π)).mul_const J).mul_const L
  filter_upwards [hz.eventually (gt_mem_nhds (half_pos hε))] with n hn
  let T := vectorMultiplier (lowSymbol (r n))
  have hm := finite_lowSymbol (hr n)
  have hTuv : MemLp (T (u - v)) p dx := (hm.smooth_vector _).memLp p
  have hTv : MemLp (T v) p dx := (hm.smooth_vector _).memLp p
  have he : T u - u = (T (u - v) - (u - v)) + (T v - v) := by
    unfold T; rw [hm.vector_sub_integrable (hu.integrable hp) (hvi.integrable hp)]; abel
  have hrn := hr n
  have htail : ‖T v - v‖_{L[p]} ≤ M * δ + 2 * π * r n * J * L :=
    eLpNorm_toReal_le_of_ae_bound (by positivity) (hTv.sub hvi).aestronglyMeasurable
      (ae_of_all _ fun x => by
        simpa only [T, M, J, Pi.sub_apply, mul_assoc] using
          norm_low_sub_le_modulus hrn (hvi.integrable hp) hδ.le hL hl x)
  have hconv : ‖T (u - v)‖_{L[p]} ≤ M * ‖u - v‖_{L[p]} :=
    (hm.eLpNorm_toReal_vector_le hp ht (hu.sub hvi)).trans (by gcongr; exact integral_abs_low (hr n))
  have hbound : ‖T u - u‖_{L[p]} ≤ (M + 1) * ‖u - v‖_{L[p]} + (M * δ + 2 * π * r n * J * L) :=
    calc
      ‖T u - u‖_{L[p]} = ‖(T (u - v) - (u - v)) + (T v - v)‖_{L[p]} := by rw [he]
      _ ≤ ‖T (u - v) - (u - v)‖_{L[p]} + ‖T v - v‖_{L[p]} :=
          eLpNorm_toReal_add_le (hTuv.sub (hu.sub hvi)) (hTv.sub hvi) hp
      _ ≤ (‖T (u - v)‖_{L[p]} + ‖u - v‖_{L[p]}) + ‖T v - v‖_{L[p]} := by
          gcongr; exact eLpNorm_toReal_sub_le hTuv (hu.sub hvi) hp
      _ ≤ (M * ‖u - v‖_{L[p]} + ‖u - v‖_{L[p]}) + (M * δ + 2 * π * r n * J * L) := by gcongr
      _ = _ := by ring
  have hδe : δ * (4 * M + 2) = ε := div_mul_cancel₀ _ (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg eLpNorm_toReal_nonneg]
  nlinarith

private theorem gradient_limit {q c : ℝ≥0∞} {g : Axis → Slice}
    (hp : 1 ≤ p) (ht : p ≠ ∞) (hc : c ≠ ∞) (hu : MemLp u p dx)
    (hg : ∀ j, MemLp (g j) p dx) (hd : ∀ j, WeakPartial j u (g j))
    (hs : ∀ v, SmoothSlice v → eLpNorm v q dx ≤
      eLpNorm v p dx + c * ∑ j, eLpNorm (partialSlice j v) p dx) :
    eLpNorm u q dx ≤ eLpNorm u p dx + c * ∑ j, eLpNorm (g j) p dx := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by unfold r; positivity
  have hm n := finite_lowSymbol (hr n)
  let Y (n : ℕ) : Slice := vectorMultiplier (lowSymbol (r n)) u
  have hf : StrongLimit dx p Y u :=
    strongLimit_low_lp hp ht hu hr tendsto_one_div_add_atTop_nhds_zero_nat
  have hg' (j : Axis) : StrongLimit dx p (fun n => partialSlice j (Y n)) (g j) := by
    simp_rw [show ∀ n, partialSlice j (Y n) = vectorMultiplier (lowSymbol (r n)) (g j) from fun n =>
      (hm n).vector_weakPartial (hu.integrable hp) ((hg j).integrable hp) (hd j)]
    exact strongLimit_low_lp hp ht (hg j) hr tendsto_one_div_add_atTop_nhds_zero_nat
  have hf' : Tendsto (fun n => eLpNorm (Y n) p dx) atTop (𝓝 (eLpNorm u p dx)) := by
    simpa only [Lp.eNorm_toLp] using hf.tendsto.eNorm
  have hl : Tendsto (fun n => ∑ j, eLpNorm (partialSlice j (Y n)) p dx)
      atTop (𝓝 (∑ j, eLpNorm (g j) p dx)) :=
    tendsto_finsetSum _ fun j _ => by simpa only [Lp.eNorm_toLp] using (hg' j).tendsto.eNorm
  exact ((hf.eLpNorm_le_liminf (zero_lt_one.trans_le hp).ne' q).trans
    (liminf_le_liminf (.of_forall fun n => hs _ ((hm n).smooth_vector _)))).trans_eq
      (hf'.add (ENNReal.Tendsto.const_mul (a := c) hl (.inr hc))).liminf_eq

end CriticalNS.Fourier

namespace CriticalNS.Distribution

/-!
## Weak Balance

Marcinkiewicz-style interpolation by splitting at the crossover threshold of two weak-type bounds, covering arbitrary endpoint exponents and zero-norm cases.
-/

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} {p q s A B : ℝ}

private theorem balance_pow {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hxy : x + y = 1) :
    a * (b / a) ^ y = a ^ x * b ^ y := by
  rw [Real.div_rpow hb.le ha.le, show x = 1 - y by linarith, Real.rpow_sub ha, Real.rpow_one]; ring

private theorem balanced_power (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ) (hq : 0 < q)
    (hp : p < q) (hs : q < s) (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ r : ℝ, 0 < r → r ^ p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r ^ s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        (q / (q - p) + q / (s - q)) * A ^ ((s - q) / (s - p)) * B ^ ((q - p) / (s - p)) := by
  have hps : s - p ≠ 0 := (sub_pos.mpr (hp.trans hs)).ne'
  have hsum : (s - q) / (s - p) + (q - p) / (s - p) = 1 := by field_simp; ring
  let R := (B / A) ^ ((s - p)⁻¹)
  obtain ⟨hm, hh⟩ := split_power hμ hf hq hp hs (R := R) (by positivity) hA.le hB.le ha hb
  refine ⟨hm, hh.trans_eq ?_⟩
  have hlow : A * R ^ (q - p) = A ^ ((s - q) / (s - p)) * B ^ ((q - p) / (s - p)) := by
    rw [show R ^ (q - p) = (B / A) ^ ((q - p) / (s - p)) by
      rw [← Real.rpow_mul (by positivity)]; ring_nf]
    exact balance_pow hA hB hsum
  have hhigh : B * R ^ (q - s) = A ^ ((s - q) / (s - p)) * B ^ ((q - p) / (s - p)) := by
    rw [show R ^ (q - s) = (A / B) ^ ((s - q) / (s - p)) by
      rw [← Real.rpow_mul (by positivity), show (s - p)⁻¹ * (q - s) = -((s - q) / (s - p)) by ring,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]]
    rw [balance_pow hB hA (x := (q - p) / (s - p)) (by linarith), mul_comm]
  calc
    _ = q / (q - p) * (A * R ^ (q - p)) + q / (s - q) * (B * R ^ (q - s)) := by ring
    _ = _ := by rw [hlow, hhigh]; ring

theorem weak_power (hμ : FiniteLevels μ f) (hf : AEStronglyMeasurable f μ) (hq : 0 < q)
    (hp : p < q) (hs : q < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ r : ℝ, 0 < r → r ^ p * μ.real {x | r < ‖f x‖} ≤ A)
    (hb : ∀ r : ℝ, 0 < r → r ^ s * μ.real {x | r < ‖f x‖} ≤ B) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤
        (q / (q - p) + q / (s - q)) * A ^ ((s - q) / (s - p)) * B ^ ((q - p) / (s - p)) := by
  refine ⟨(split_power hμ hf hq hp hs zero_lt_one hA hB ha hb).1, ?_⟩
  have h₁ := (div_pos (sub_pos.mpr hs) (sub_pos.mpr (hp.trans hs))).le
  have h₂ := (div_pos (sub_pos.mpr hp) (sub_pos.mpr (hp.trans hs))).le
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (((ht.const_add A).rpow_const (Or.inr h₁)).const_mul
    (q / (q - p) + q / (s - q))).mul ((ht.const_add B).rpow_const (Or.inr h₂))
  simp only [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t (ht₀ : 0 < t)
  exact (balanced_power hμ hf hq hp hs (by linarith) (by linarith)
    (fun r hr => (ha r hr).trans (le_add_of_nonneg_right ht₀.le))
    (fun r hr => (hb r hr).trans (le_add_of_nonneg_right ht₀.le))).2

end CriticalNS.Distribution

namespace CriticalNS.Sobolev

/-!
## Sobolev Vector

Critical Sobolev inequality for periodic 3D vector fields, handling the `L¹` norm via support functionals and real powers via `C¹` regularity of `‖·‖^q` away from zero.
-/

variable {u : Slice}

private theorem hasDerivAt_axis_slice (hu : SmoothSlice u) (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s => u (axisSet j x s)) (partialSlice j u (axisSet j x t)) t :=
  hasDerivAt_vec fun i => hasDerivAt_axisSet (hu i) j x t

private theorem smooth_one (hu : SmoothSlice u) :
    ‖u‖_{L[3 / 2]} ≤ ‖u‖_{L[1]} + 1 / 2 * ∑ j, ‖partialSlice j u‖_{L[1]} := by
  rw [eLpNorm_one_toReal_eq_integral hu.integrable]
  simp_rw [eLpNorm_one_toReal_eq_integral (smooth_partialSlice hu _).integrable]
  refine grid_sum_bound hu.continuous hu.continuous.norm
    (fun j => (smooth_partialSlice hu j).continuous.norm) (fun _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) fun hH x j => ?_
  obtain ⟨ℓ, hℓ, heq⟩ := exists_dual_vector'' ℝ (u x)
  have hnorm (z : Vec) : |ℓ z| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]; exact (ℓ.le_opNorm z).trans (by nlinarith [norm_nonneg z])
  simpa [heq] using line_bound (j := j) (ℓ.continuous.comp hu.continuous)
    (ℓ.continuous.comp (smooth_partialSlice hu j).continuous) hH
    (fun y t => ℓ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_axis_slice hu j y t))
    (fun y => by
      gcongr
      · exact hnorm _
      · exact (hnorm _).trans (Finset.single_le_sum (f := fun i => ‖partialSlice i u y‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j))) x

variable {p q a s c : ℝ}

private theorem power_holder {v : Slice} {g : Torus → ℝ}
    (ha : 1 < a) (hc : 0 ≤ c) (hsp : Real.HolderConjugate s p)
    (hsq : s * (a - 1) = q) (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ c * ‖u x‖ ^ (a - 1) * ‖v x‖) :
    (∫𝕋 x, |g x|) ≤ c * (‖u‖_{L[ENNReal.ofReal q]} ^ (a - 1) * ‖v‖_{L[ENNReal.ofReal p]}) := by
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal p) := by
    simpa using hsp.ennrealOfReal
  let F (x : Torus) := ‖u x‖ ^ (a - 1)
  have hF : MemLp F (ENNReal.ofReal s) dx :=
    (hu.continuous.norm.rpow_const fun _ => .inr ha'.le).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hF_norm : ‖F‖_{L[ENNReal.ofReal s]} = ‖u‖_{L[ENNReal.ofReal q]} ^ (a - 1) := by
    rw [show eLpNorm F (ENNReal.ofReal s) dx = eLpNorm u (ENNReal.ofReal q) dx ^ (a - 1) by
      rw [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable ha',
        ← ENNReal.ofReal_mul hsp.pos.le, hsq], ENNReal.toReal_rpow]
  calc
    (∫𝕋 x, |g x|) ≤ ∫𝕋 x, c * (‖F x‖ * ‖v x‖) :=
      integral_mono (hg.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hF.norm.integrable_mul (hv.memLp (ENNReal.ofReal p)).norm).const_mul c) fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← mul_assoc]; exact hb x
    _ = c * ∫𝕋 x, ‖F x‖ * ‖v x‖ := integral_const_mul c _
    _ ≤ c * (‖F‖_{L[ENNReal.ofReal s]} * ‖v‖_{L[ENNReal.ofReal p]}) := by
        gcongr; exact integral_norm_mul_le_eLpNorm_holder hF (hv.memLp (ENNReal.ofReal p))
    _ = c * (‖u‖_{L[ENNReal.ofReal q]} ^ (a - 1) * ‖v‖_{L[ENNReal.ofReal p]}) := by rw [hF_norm]

private def powerDerivative (a : ℝ) (u : Slice) (j : Axis) (x : Torus) : ℝ :=
  fderiv ℝ (fun w : Vec => ‖w‖ ^ a) (u x) (partialSlice j u x)

private theorem powerDerivative_continuous (ha : 1 < a) (hu : SmoothSlice u) (j : Axis) :
    Continuous (powerDerivative a u j) :=
  (((contDiff_one_iff_fderiv.mp (contDiff_norm_rpow (E := Vec) ha)).2).comp
    hu.continuous).clm_apply (smooth_partialSlice hu j).continuous

private theorem powerDerivative_bound (ha : 1 < a) (u : Slice) (j : Axis) (x : Torus) :
    |powerDerivative a u j x| ≤ a * ‖u x‖ ^ (a - 1) * ‖partialSlice j u x‖ := by
  rw [← norm_fderiv_norm_id_rpow (u x) ha, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

private theorem power_grid (ha : 1 < a) (hqa : 3 / 2 * a = q) (hu : SmoothSlice u) :
    ‖u‖_{L[ENNReal.ofReal q]} ^ a ≤
      (∫𝕋 x, |‖u x‖ ^ a|) + 1 / 2 * ∑ j, ∫𝕋 x, |powerDerivative a u j x| := by
  have ha' := zero_lt_one.trans ha
  have hf : Continuous (fun x => ‖u x‖ ^ a) := hu.continuous.norm.rpow_const fun _ => .inr ha'.le
  have h := first_order hf (powerDerivative_continuous ha hu) fun j x t =>
    ((differentiable_norm_rpow ha _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_axis_slice hu j x t)
  have h3 : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by norm_num [ENNReal.ofReal_div_of_pos]
  rwa [eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable ha', h3,
    ← ENNReal.ofReal_mul (by norm_num), hqa, ← ENNReal.toReal_rpow] at h

private theorem smooth_power (ha : 1 < a) (hsp : Real.HolderConjugate s p)
    (hsq : s * (a - 1) = q) (hqa : 3 / 2 * a = q) (hu : SmoothSlice u) :
    ‖u‖_{L[ENNReal.ofReal q]} ≤ ‖u‖_{L[ENNReal.ofReal p]} +
      (a / 2) * ∑ j, ‖partialSlice j u‖_{L[ENNReal.ofReal p]} := by
  let U := ‖u‖_{L[ENNReal.ofReal q]}
  rcases (eLpNorm_toReal_nonneg : 0 ≤ U).eq_or_lt with hz | hpos
  · rw [← hz]; positivity
  have ha' := zero_lt_one.trans ha
  have hlow := power_holder (c := 1) ha zero_le_one hsp hsq hu hu
    (hu.continuous.norm.rpow_const fun _ => .inr ha'.le) fun x => by
      rw [abs_of_nonneg (by positivity), one_mul,
        ← Real.rpow_add_one' (by positivity) (by linarith : a - 1 + 1 ≠ 0), sub_add_cancel]
  have hg j := power_holder ha ha'.le hsp hsq hu (smooth_partialSlice hu j)
    (powerDerivative_continuous ha hu j) (powerDerivative_bound ha u j)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hpos (a - 1))
  calc
    U ^ (a - 1) * U = U ^ a := by rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    _ ≤ (∫𝕋 x, |‖u x‖ ^ a|) + 1 / 2 * ∑ j, ∫𝕋 x, |powerDerivative a u j x| :=
        power_grid ha hqa hu
    _ ≤ 1 * (U ^ (a - 1) * ‖u‖_{L[ENNReal.ofReal p]}) +
          1 / 2 * ∑ j, a * (U ^ (a - 1) * ‖partialSlice j u‖_{L[ENNReal.ofReal p]}) := by
        gcongr with j; exact hg j
    _ = U ^ (a - 1) * (‖u‖_{L[ENNReal.ofReal p]} +
          (a / 2) * ∑ j, ‖partialSlice j u‖_{L[ENNReal.ofReal p]}) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

private theorem smooth_embedding (hp : 1 ≤ p) (ht : p < 3) (hu : SmoothSlice u) :
    eLpNorm u (ENNReal.ofReal (3 * p / (3 - p))) dx ≤ eLpNorm u (ENNReal.ofReal p) dx +
      ENNReal.ofReal (p / (3 - p)) * ∑ j, eLpNorm (partialSlice j u) (ENNReal.ofReal p) dx := by
  have hreal : ‖u‖_{L[ENNReal.ofReal (3 * p / (3 - p))]} ≤ ‖u‖_{L[ENNReal.ofReal p]} +
      (p / (3 - p)) * ∑ j, ‖partialSlice j u‖_{L[ENNReal.ofReal p]} := by
    rcases hp.eq_or_lt with rfl | hp'
    · simpa only [one_mul, mul_one, show (3 : ℝ) - 1 = 2 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_one] using smooth_one hu
    have h₀ := sub_pos.mpr ht
    have h₁ := sub_pos.mpr hp'
    have hsp := (Real.holderConjugate_iff_eq_conjExponent hp').mpr (rfl : p / (p - 1) = _)
    have ha : 1 < 2 * p / (3 - p) := by rw [lt_div_iff₀ h₀]; linarith
    simpa only [show 2 * p / (3 - p) / 2 = p / (3 - p) by ring] using
      smooth_power ha hsp.symm (by field_simp; ring) (by ring) hu
  have hc : 0 ≤ p / (3 - p) := div_nonneg (zero_le_one.trans hp) (sub_pos.mpr ht).le
  rw [← ENNReal.ofReal_toReal (hu.memLp (ENNReal.ofReal (3 * p / (3 - p)))).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (hu.memLp (ENNReal.ofReal p)).eLpNorm_ne_top,
    show ∑ j, eLpNorm (partialSlice j u) (ENNReal.ofReal p) dx =
      ENNReal.ofReal (∑ j, ‖partialSlice j u‖_{L[ENNReal.ofReal p]}) by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => eLpNorm_toReal_nonneg]
        exact Finset.sum_congr rfl fun j _ =>
          (ENNReal.ofReal_toReal ((smooth_partialSlice hu j).memLp _).eLpNorm_ne_top).symm,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add eLpNorm_toReal_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end CriticalNS.Sobolev

namespace CriticalNS.Distribution

/-!
## Weak Interpolation

Interpolation between an `L²` bound and a weak-`L³` bound on finite-measure spaces, where `C` denotes the cube of the weak-`L³` quasinorm.
-/

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f g : X → F} {q C D r : ℝ}

structure Cubic (μ : Measure X) (f : X → F) (C : ℝ) : Prop where
  finite : FiniteLevels μ f
  bound : ∀ r : ℝ, 0 < r → r^3 * μ.real {x | r < ‖f x‖} ≤ C

theorem torus_cubic {v : Slice} : Cubic dx v C ↔ WeakThreeBound v C :=
  ⟨fun h => h.bound,fun h => ⟨fun _ _ => measure_ne_top _ _,h⟩⟩

theorem cube_nonneg (hf : Cubic μ f C) : 0 ≤ C :=
  le_trans (mul_nonneg (by positivity) measureReal_nonneg) (hf.bound 1 zero_lt_one)

theorem finite_volume_power [IsProbabilityMeasure μ] (hm : AEStronglyMeasurable f μ)
    (hf : Cubic μ f C) (hq : 0 < q) (hs : q < 3) :
    MemLp f (ENNReal.ofReal q) μ ∧
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q ≤ 3 / (3 - q) * C ^ (q / 3) := by
  obtain ⟨h1, h2⟩ := weak_power hf.finite hm hq hq hs zero_le_one (cube_nonneg hf)
    (fun _ _ => by rw [Real.rpow_zero, one_mul]; exact measureReal_le_one)
    (fun r hr => by simpa only [Real.rpow_ofNat] using hf.bound r hr)
  rw [sub_zero, sub_zero, Real.one_rpow, mul_one, div_self hq.ne',
    show 1 + q / (3 - q) = 3 / (3 - q) by have := (sub_pos.mpr hs).ne'; field_simp; ring] at h2
  exact ⟨h1, h2⟩

theorem weak_memLp {v : Slice} (hf : WeakThree v) (hq : 0 < q) (hs : q < 3) :
    MemLp v (ENNReal.ofReal q) dx := by
  obtain ⟨hm, _, hc⟩ := hf
  exact (finite_volume_power hm (torus_cubic.mpr hc) hq hs).1

/-! The exponent `(q - 2) / q` on `C` corresponds to `3(1 - λ)` for the weak-`L³` quasinorm. -/

end CriticalNS.Distribution

namespace CriticalNS.Sobolev

/-!
## Sobolev Torus

Critical Sobolev embedding `W^{1,p}(𝕋³) ↪ L^{3p/(3-p)}(𝕋³)` for weak partial derivatives, with sharp exponent `3p/(3-p)` and coefficient `p/(3-p)`.
-/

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

theorem two_to_six (hu : MemLp u 2 dx) (hg : ∀ j, MemLp (g j) 2 dx)
    (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u 6 dx ≤ eLpNorm u 2 dx + 2 * ∑ j, eLpNorm (g j) 2 dx := by
  simpa only [show (3:ℝ)*2/(3-2)=6 by norm_num, show (2:ℝ)/(3-2)=2 by norm_num,
    ENNReal.ofReal_ofNat] using embedding (p := 2) (g := g) (by norm_num) (by norm_num)
    (by simpa using hu) (by simpa using hg) hd

end CriticalNS.Sobolev

namespace CriticalNS.Distribution

/-!
## Weak Size

Weak-`L³` quasinorm via strict superlevel sets in `ℝ≥0∞`, accommodating infinite-measure spaces and agreeing pointwise with the cubic distribution budget.
-/

section

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {f g : X → F} {C : ℝ}

@[expose] def weakSize (μ : Measure X) (f : X → F) :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, ENNReal.ofReal r * μ {x | r < ‖f x‖} ^ (1/3 : ℝ)

private theorem weakSize_cube (μ : Measure X) (f : X → F) :
    weakSize μ f ^ 3 =
      ⨆ r : ℝ, ⨆ _ : 0 < r, ENNReal.ofReal (r ^ 3) * μ {x | r < ‖f x‖} := by
  rw [weakSize, ← ENNReal.rpow_natCast, ENNReal.iSup_rpow_of_pos (by norm_num)]
  refine iSup_congr fun r => ?_
  rw [ENNReal.iSup_rpow_of_pos (by norm_num)]
  refine iSup_congr fun hr => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_mul]; norm_num

theorem weakSize_cube_le (hC : 0 ≤ C) :
    weakSize μ f ^ 3 ≤ ENNReal.ofReal C ↔ Cubic μ f C := by
  rw [weakSize_cube]
  simp only [iSup_le_iff]
  refine ⟨fun h => ?_, fun h r hr => ?_⟩
  · have hfin (r : ℝ) (hr : 0 < r) : μ {x | r < ‖f x‖} ≠ ∞ :=
      (ENNReal.lt_top_of_mul_ne_top_right
        ((h r hr).trans_lt ENNReal.ofReal_lt_top).ne (by positivity)).ne
    refine ⟨hfin, fun r hr => ?_⟩
    rw [← ofReal_le_ofReal_pos_iff hC, ENNReal.ofReal_mul (by positivity),
      Measure.real_def, ENNReal.ofReal_toReal (hfin r hr)]
    exact h r hr
  · have hb := ENNReal.ofReal_le_ofReal (h.bound r hr)
    rwa [ENNReal.ofReal_mul (by positivity), Measure.real_def,
      ENNReal.ofReal_toReal (h.finite r hr)] at hb

theorem weakSize_congr (he : f =ᵐ[μ] g) : weakSize μ f = weakSize μ g :=
  iSup_congr fun r => iSup_congr fun _ => by
    rw [measure_congr (s := {x | r < ‖f x‖}) (t := {x | r < ‖g x‖})
      (he.mono fun x hx => by simp [hx])]

end

/-!
## Weak Time

Extension of essential-supremum time bounds to the closed endpoints `[a, b]` for both Euclidean and torus spaces.
-/

section

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]

@[expose] def StrongOn (μ : Measure X) (J : Set ℝ) (u : ℝ → X → F) (p : ℝ≥0∞) : Prop :=
  (∀ t ∈ J, MemLp (u t) p μ) ∧
  ∀ t ∈ J, Tendsto (fun s => eLpNorm (u s - u t) p μ) (𝓝[J] t) (𝓝 0)

end

end CriticalNS.Distribution
