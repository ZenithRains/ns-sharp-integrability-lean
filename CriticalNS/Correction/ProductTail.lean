module

public import CriticalNS.Transport.PositiveKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 乘积权的尾部质量。先一维积分，再按坐标切片，不用三维各向同性粗界。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

def powerWeight (x : ℝ) := ((1+x^2)^6)⁻¹

theorem powerWeight_pos (x : ℝ) : 0 < powerWeight x := by unfold powerWeight; positivity

theorem powerWeight_integrable : Integrable powerWeight := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (r := 12) (by norm_num)
  have he (x : ℝ) : ((1:ℝ) + ‖x‖ ^ 2) ^ (-(12:ℝ) / 2) = powerWeight x := by
    rw [Real.norm_eq_abs, sq_abs, show -(12:ℝ)/2 = -((6:ℕ):ℝ) by norm_num,
      Real.rpow_neg (by positivity),Real.rpow_natCast]
    rfl
  simp_rw [he] at h
  exact h

theorem powerWeight_tail {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : ℝ | r ≤ |x|}, powerWeight x) ≤ 2 / (11 * r^11) := by
  have hle : (∫ x in Ioi r, powerWeight x) ≤ 1/(11*r^11) := by
    have hg : IntegrableOn (fun x : ℝ => x ^ (-12:ℝ)) (Ioi r) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr
    calc
      _ ≤ ∫ x in Ioi r, x ^ (-12:ℝ) := by
        apply setIntegral_mono_on powerWeight_integrable.integrableOn hg measurableSet_Ioi
        intro x hx
        have h := hr.trans hx
        rw [show (-12:ℝ) = -((12:ℕ):ℝ) by norm_num,Real.rpow_neg h.le,Real.rpow_natCast]
        refine inv_anti₀ (by positivity) ?_
        rw [show x^12 = (x^2)^6 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) hr,show (-12:ℝ)+1 = -((11:ℕ):ℝ) by norm_num,
          Real.rpow_neg hr.le, Real.rpow_natCast]
        push_cast
        field_simp
  have he : {x : ℝ | r ≤ |x|} = Iic (-r) ∪ Ici r := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs, le_neg, or_comm]
  have hneg : (∫ x in Iic (-r), powerWeight x) = ∫ x in Ioi r, powerWeight x := by
    have h := integral_comp_neg_Iic (-r) powerWeight
    simpa [powerWeight] using h
  have hd : Disjoint (Iic (-r)) (Ici r) := Set.disjoint_left.mpr (fun x hx hy =>
    (show ¬ r ≤ -r by linarith) (le_trans hy hx))
  rw [he, setIntegral_union hd measurableSet_Ici powerWeight_integrable.integrableOn
    powerWeight_integrable.integrableOn,hneg,integral_Ici_eq_integral_Ioi]
  exact (add_le_add hle hle).trans_eq (by ring)

theorem slab_integral {w : ℝ → ℝ} (i : Axis) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ x in {x : Vec | x i ∈ S}, ∏ j, w (x j)) = (∫ t in S, w t) * (∫ t, w t)^2 := by
  let e : Vec ≃ᵐ (Axis → ℝ) := (PiLp.homeomorph 2 (fun _ : Axis => ℝ)).toMeasurableEquiv
  have h1 : (∫ x in {x : Vec | x i ∈ S}, ∏ j, w (x j)) =
      ∫ y : Axis → ℝ in {y | y i ∈ S}, ∏ j, w (y j) :=
    (PiLp.volume_preserving_ofLp (Axis)).setIntegral_preimage_emb e.measurableEmbedding
      (fun y : Axis → ℝ => ∏ j, w (y j)) {y : Axis → ℝ | y i ∈ S}
  have hms : MeasurableSet {y : Axis → ℝ | y i ∈ S} := hs.preimage (measurable_pi_apply i)
  rw [h1, ← integral_indicator hms]
  let f : Axis → ℝ → ℝ := fun j => if j = i then S.indicator w else w
  have h2 : ({y : Axis → ℝ | y i ∈ S}).indicator (fun y => ∏ j, w (y j)) =
      fun y => ∏ j, f j (y j) := by
    ext y
    by_cases hy : y i ∈ S
    · rw [indicator_of_mem (show y ∈ {y | y i ∈ S} from hy)]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [f]
      split_ifs with hji
      · subst hji
        exact (indicator_of_mem hy w).symm
      · rfl
    · rw [indicator_of_notMem (show y ∉ {y | y i ∈ S} from hy)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f, indicator_of_notMem hy]
  rw [h2, integral_fintype_prod_volume_eq_prod]
  rw [Fin.prod_univ_three]
  fin_cases i <;> simp [f, integral_indicator hs] <;> ring


theorem radial_union {r : ℝ} (hr : 0 < r) {f : Vec → ℝ} (hf : Integrable f)
    (hp : ∀ x, 0 ≤ f x) :
    (∫ x in {x : Vec | Real.sqrt 3 * r ≤ ‖x‖}, f x) ≤
      ∑ i : Axis, ∫ x in {x : Vec | r ≤ |x i|}, f x := by
  let A := {x : Vec | Real.sqrt 3 * r ≤ ‖x‖}
  let B (i : Axis) := {x : Vec | r ≤ |x i|}
  have hA : MeasurableSet A := (isClosed_le continuous_const continuous_norm).measurableSet
  have hB (i : Axis) : MeasurableSet (B i) :=
    (isClosed_le continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ i))).measurableSet
  have hcover (x : Vec) (hx : x ∈ A) : ∃ i, x ∈ B i := by
    by_contra! hn
    have ht : ∑ i, ‖x i‖^2 < ∑ _ : Axis, r^2 := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      exact pow_lt_pow_left₀ (by rw [Real.norm_eq_abs]; exact lt_of_not_ge (hn i)) (norm_nonneg _) two_ne_zero
    rw [← EuclideanSpace.norm_sq_eq, Finset.sum_const, Finset.card_univ] at ht
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt 3 * r) hx 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h
    exact ht.not_ge (by simpa [Axis] using h)
  change (∫ x in A, f x) ≤ ∑ i : Axis, ∫ x in B i, f x
  simp_rw [← integral_indicator hA, ← integral_indicator (hB _)]
  have hi (i) : Integrable ((B i).indicator f) := hf.indicator (hB i)
  rw [← integral_finsetSum _ fun i _ => hi i]
  apply integral_mono (hf.indicator hA) (integrable_finsetSum _ fun i _ => hi i)
  intro x
  have hn (i : Axis) (_ : i ∈ Finset.univ) : 0 ≤ (B i).indicator f x :=
    indicator_nonneg (fun y _ => hp y) x
  by_cases hx : x ∈ A
  · obtain ⟨i,hi'⟩ := hcover x hx
    rw [indicator_of_mem hx, ← indicator_of_mem hi' f]
    exact Finset.single_le_sum hn (Finset.mem_univ i)
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hn

def tailCost : ℝ := 3*(2/11)*(Real.sqrt 3)^11*(∫ t, powerWeight t)^2

theorem tailCost_nonneg : 0 ≤ tailCost := by unfold tailCost; positivity

theorem product_tail {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : Vec | r ≤ ‖x‖}, decayWeight x 6) ≤ tailCost/r^11 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h := radial_union (div_pos hr h3) (decayWeight_integrable (by decide : 3 < 2*6))
    (fun x => (decayWeight_pos x 6).le)
  rw [mul_div_cancel₀ _ h3.ne'] at h
  have hs : MeasurableSet {x : ℝ | r/Real.sqrt 3 ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have he (i : Axis) : (∫ x in {x : Vec | r/Real.sqrt 3 ≤ |x i|}, decayWeight x 6) =
      (∫ t in {x : ℝ | r/Real.sqrt 3 ≤ |x|}, powerWeight t) * (∫ t, powerWeight t)^2 := by
    simpa only [decayWeight,one_div,powerWeight] using! slab_integral (w := powerWeight) i hs
  apply h.trans
  simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (powerWeight_tail (div_pos hr h3)) (sq_nonneg _)) (Nat.cast_nonneg _)).trans_eq
  norm_num [Axis,tailCost]
  field_simp
  ring

theorem upperMass_nonneg : 0 ≤ upperMass := integral_nonneg fun y =>
  mul_nonneg (seed_nonneg y) (by positivity)

theorem positiveKernel_tail {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : Vec | r ≤ ‖x‖}, positiveKernel x) ≤ upperMass * tailCost/r^11 := by
  have h := decayWeight_integrable (by decide : 3 < 2*6)
  apply (integral_mono kernel_integrable.integrableOn (h.const_mul upperMass).integrableOn
    fun x => (kernel_comparison x).2.2.2).trans
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (product_tail hr) upperMass_nonneg

end CriticalNS.Scheme
