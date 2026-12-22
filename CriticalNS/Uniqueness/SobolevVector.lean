module

public import CriticalNS.Uniqueness.SobolevGrid
public import CriticalNS.Foundation.ProjectionSymmetry
public import CriticalNS.Foundation.VectorPotential
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! 三维周期向量场的临界指数。一次范数用支撑泛函，实次幂用范数幂在原点的连续可微性。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Sobolev

open MeasureTheory Set Filter CriticalNS.Damped CriticalNS.Fourier
open scoped Real ENNReal RealInnerProductSpace Topology


variable {u : Slice}

theorem hasDerivAt_axis_slice (hu : SmoothSlice u) (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s => u (axisSet j x s)) (partialSlice j u (axisSet j x t)) t :=
  hasDerivAt_vec fun i => hasDerivAt_axisSet (hu i) j x t

theorem vector_grid (hu : SmoothSlice u) :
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

theorem smooth_one (hu : SmoothSlice u) :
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

theorem power_holder {v : Slice} {g : Torus → ℝ}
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

def powerDerivative (a : ℝ) (u : Slice) (j : Axis) (x : Torus) : ℝ :=
  fderiv ℝ (fun w : Vec => ‖w‖ ^ a) (u x) (partialSlice j u x)

theorem powerDerivative_continuous (ha : 1 < a) (hu : SmoothSlice u) (j : Axis) :
    Continuous (powerDerivative a u j) :=
  (((contDiff_one_iff_fderiv.mp (contDiff_norm_rpow (E := Vec) ha)).2).comp
    hu.continuous).clm_apply (smooth_partialSlice hu j).continuous

theorem powerDerivative_bound (ha : 1 < a) (u : Slice) (j : Axis) (x : Torus) :
    |powerDerivative a u j x| ≤ a * ‖u x‖ ^ (a-1) * ‖partialSlice j u x‖ := by
  rw [← norm_fderiv_norm_id_rpow (u x) ha, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

theorem power_grid (ha : 1 < a) (hqa : 3/2*a=q) (hu : SmoothSlice u) :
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

theorem smooth_power (ha : 1 < a) (hsp : Real.HolderConjugate s p)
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

theorem smooth_embedding (hp : 1 ≤ p) (ht : p < 3) (hu : SmoothSlice u) :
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
