module

public import CriticalNS.Vortex.DampedFine
public import CriticalNS.Vortex.DampedPrefix
public import CriticalNS.Vortex.PhysicalCommutator
import Mathlib.Tactic.Positivity

/-!
# 物理带权空间范数的有限和运算

在取绝对值前按需要合并有符号块。求和不等式也适用于 L∞，
但在该端点仅用于合并不同块，保留块内抵消。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal NNReal

variable {ι : Type} {J : Finset ι} {L d : ℝ} {k : ℕ} {q : ℝ≥0∞} {f : Slice}

/-- 对光滑切片使用其实际偏导。 -/
def sliceNorm (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (f : Slice) : ℝ≥0∞ :=
  physicalNorm L d k q (fun l => partialsSlice l f)

theorem sliceNorm_eq (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (f : Slice) :
    sliceNorm L d k q f =
      ∑ l ∈ words k, ENNReal.ofReal d ^ l.length * eLpNorm (physicalPartial L l f) q
        (boxVolume L⁻¹) := by
  simp only [sliceNorm, physicalNorm, physicalPartial, inv_pow]

theorem sliceNorm_smul (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (hf : SmoothSlice f) (z : ℝ) :
    sliceNorm L d k q (z • f) = ENNReal.ofReal |z| * sliceNorm L d k q f := by
  rw [sliceNorm, sliceNorm, physicalNorm, physicalNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialsSlice_smul hf, smul_comm _ z, eLpNorm_const_smul z, ← ofReal_norm,
    Real.norm_eq_abs, mul_left_comm]

theorem sliceNorm_neg (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (hf : SmoothSlice f) :
    sliceNorm L d k q (-f) = sliceNorm L d k q f := by
  rw [← neg_one_smul ℝ, sliceNorm_smul _ _ _ _ hf]
  simp

theorem smooth_negative (hf : SmoothSlice f) : SmoothSlice (-f) := by
  rw [← neg_one_smul ℝ]
  exact hf.smul _

theorem sliceNorm_sum_le (L d : ℝ) (k : ℕ) (hq : 1 ≤ q)
    {Z : ι → Slice} (hZ : ∀ i ∈ J, SmoothSlice (Z i)) :
    sliceNorm L d k q (∑ i ∈ J, Z i) ≤ ∑ i ∈ J, sliceNorm L d k q (Z i) := by
  simp only [sliceNorm, physicalNorm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [← Finset.sum_coe_sort J, partialsSlice_sum (V := fun i : J => Z i)
    (fun i => hZ i i.property), Finset.smul_sum, ← Finset.sum_coe_sort J]
  exact eLpNorm_sum_le hq

theorem sliceNorm_sum_of_bounds (L d : ℝ) (k : ℕ) (hq : 1 ≤ q)
    {Z : ι → Slice} {A : ι → ℝ} (hZ : ∀ i ∈ J, SmoothSlice (Z i))
    (hA : ∀ i ∈ J, 0 ≤ A i)
    (hb : ∀ i ∈ J, sliceNorm L d k q (Z i) ≤ ENNReal.ofReal (A i)) :
    sliceNorm L d k q (∑ i ∈ J, Z i) ≤ ENNReal.ofReal (∑ i ∈ J, A i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hA]
  exact (sliceNorm_sum_le L d k hq hZ).trans (Finset.sum_le_sum hb)

theorem sliceNorm_one_eq (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (hf : SmoothSlice f) :
    sliceNorm L d k 1 f =
      ENNReal.ofReal (∑ l ∈ words k, d ^ l.length * physicalL1 L (physicalPartial L l f)) := by
  have hnn (l : List Axis) (_ : l ∈ words k) :
      0 ≤ d ^ l.length * physicalL1 L (physicalPartial L l f) :=
    mul_nonneg (pow_nonneg hd _) (mul_nonneg (pow_pos hL _).le
      (integral_nonneg fun _ => norm_nonneg _))
  rw [sliceNorm_eq L, ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hi : Integrable (physicalPartial L l f) (boxVolume L⁻¹) :=
    smooth_integrable_finite ((smooth_partialsSlice hf l).smul _)
  rw [physicalL1_boxVolume hL, ENNReal.ofReal_mul (pow_nonneg hd _),
    ENNReal.ofReal_pow hd, eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hi]

theorem sliceNorm_one_of_orders (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    {A : List Axis → ℝ}
    (hb : ∀ l ∈ words k, d ^ l.length * physicalL1 L (physicalPartial L l f) ≤ A l) :
    sliceNorm L d k 1 f ≤ ENNReal.ofReal (∑ l ∈ words k, A l) := by
  rw [sliceNorm_one_eq hL hd k hf]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum hb)

theorem sliceNorm_top_of_orders (L : ℝ) (hd : 0 ≤ d) (hf : SmoothSlice f)
    {A : List Axis → ℝ}
    (hb : ∀ l ∈ words k, ∀ x, d ^ l.length * ‖physicalPartial L l f x‖ ≤ A l) :
    sliceNorm L d k ∞ f ≤ ENNReal.ofReal (∑ l ∈ words k, A l) := by
  have hnn (l : List Axis) (hl : l ∈ words k) : 0 ≤ A l :=
    (mul_nonneg (pow_nonneg hd _) (norm_nonneg _)).trans (hb l hl 0)
  rw [sliceNorm_eq L, ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_le_sum fun l hl => ?_
  have hi : AEStronglyMeasurable (d ^ l.length • physicalPartial L l f) (boxVolume L⁻¹) :=
    (((smooth_partialsSlice hf l).smul _).smul _).continuous.aestronglyMeasurable
  rw [← ENNReal.ofReal_pow hd, ← Real.eNorm_of_nonneg (pow_nonneg hd _),
    ← eLpNorm_const_smul, eLpNorm_exponent_top hi]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x => ?_)
  rw [← ofReal_norm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hd _)]
  exact ENNReal.ofReal_le_ofReal (hb l hl x)

theorem sliceNorm_one_le_top (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (f : Slice) :
    sliceNorm L d k 1 f ≤ ENNReal.ofReal (L ^ 3) * sliceNorm L d k ∞ f := by
  rw [sliceNorm, physicalNorm_one hL hd, sliceNorm, physicalNorm_top hL hd]
  apply mul_le_mul_right
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le le_top) _

theorem sliceNorm_mono (L : ℝ) {d' : ℝ} {k' : ℕ} (hd : d' ≤ d) (hk : k' ≤ k)
    (q : ℝ≥0∞) (f : Slice) : sliceNorm L d' k' q f ≤ sliceNorm L d k q f := by
  simp only [sliceNorm, physicalNorm]
  refine (Finset.sum_le_sum fun l _ => mul_le_mul_left
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hd) l.length) _).trans ?_
  exact Finset.sum_le_sum_of_subset fun l hl => mem_words.mpr ((mem_words.mp hl).trans hk)

variable {r₀ a b s t : ℝ} {v : Velocity}

theorem sliceNorm_solution (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hk : k ≤ 6) (hq : 1 ≤ q) (hf : SmoothSlice f) :
    SmoothSlice (solution L (retained L r₀) (wavelength L) v a b t s f) ∧
    sliceNorm L d k q (solution L (retained L r₀) (wavelength L) v a b t s f) ≤
      normCost k * sliceNorm L d k q f :=
  solution_smooth_bound hL hd (fun _ hj => hr.trans ((mem_retained (hd.trans_le hr)).mp hj))
    hv hvsm hdiv hs ht hst hk hq hf

end CriticalNS.Damped
