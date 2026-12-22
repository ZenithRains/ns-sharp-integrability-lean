module

public import CriticalNS.Foundation.FiniteMultiplier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
第 2.2 节的径向截止与有限二进分解。单位环面上的尺度 r 是原稿的 d / D。
lowSymbol 保留均值，可再生带限函数。lowPassSymbol 对应原稿的低通，删除均值。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations Set
open scoped Real ContDiff ComplexConjugate

def cutoff (x : Vec) : ℝ := (ContDiffBumpBase.ofInnerProductSpace Vec).toFun 2 x

theorem cutoff_eq (x : Vec) : cutoff x = Real.smoothTransition (2 - ‖x‖) := by
  norm_num [cutoff, ContDiffBumpBase.ofInnerProductSpace]

theorem smooth_cutoff : ContDiff ℝ ∞ cutoff := by
  have h := (ContDiffBumpBase.ofInnerProductSpace Vec).smooth
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hg : ContDiff ℝ ∞ (fun z : Vec => ((2:ℝ), z)) := contDiff_const.prodMk contDiff_id
  exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show ((2:ℝ), x) ∈ Ioi 1 ×ˢ (univ : Set Vec) from
      ⟨by norm_num, mem_univ _⟩))).comp (f := fun z : Vec => ((2:ℝ), z)) x hg.contDiffAt

theorem support_cutoff : Function.support cutoff = Metric.ball 0 2 :=
  (ContDiffBumpBase.ofInnerProductSpace Vec).support 2 (by norm_num)

theorem compactSupport_cutoff : HasCompactSupport cutoff := by
  rw [HasCompactSupport, tsupport, support_cutoff, closure_ball _ (by norm_num)]
  exact isCompact_closedBall _ _

theorem cutoff_nonneg (x : Vec) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (x : Vec) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_one_iff (x : Vec) : cutoff x = 1 ↔ ‖x‖ ≤ 1 := by
  rw [cutoff_eq, Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

theorem cutoff_eq_zero_iff (x : Vec) : cutoff x = 0 ↔ 2 ≤ ‖x‖ := by
  rw [cutoff_eq, Real.smoothTransition.zero_iff_nonpos, sub_nonpos]

theorem cutoff_antitone {x y : Vec} (h : ‖x‖ ≤ ‖y‖) : cutoff y ≤ cutoff x := by
  rw [cutoff_eq, cutoff_eq]
  exact Real.smoothTransition.monotone (sub_le_sub_left h _)

def annular (x : Vec) : ℝ := cutoff x - cutoff ((2 : ℝ) • x)

theorem smooth_annular : ContDiff ℝ ∞ annular :=
  smooth_cutoff.sub (smooth_cutoff.comp (contDiff_id.const_smul (2 : ℝ)))

theorem norm_two_smul_vec (x : Vec) : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

theorem annular_nonneg (x : Vec) : 0 ≤ annular x := by
  refine sub_nonneg.mpr (cutoff_antitone ?_)
  rw [norm_two_smul_vec]
  linarith [norm_nonneg x]

theorem annular_le_one (x : Vec) : annular x ≤ 1 :=
  (sub_le_self _ (cutoff_nonneg _)).trans (cutoff_le_one x)

theorem annular_ne_zero_iff (x : Vec) : annular x ≠ 0 ↔ 1/2 < ‖x‖ ∧ ‖x‖ < 2 := by
  unfold annular
  by_cases h : ‖x‖ ≤ 1
  · rw [(cutoff_eq_one_iff x).mpr h, Ne, sub_eq_zero, eq_comm, cutoff_eq_one_iff,
      norm_two_smul_vec, not_le]
    constructor
    · intro h₁
      constructor <;> linarith
    · intro h₁
      linarith [h₁.1]
  · rw [(cutoff_eq_zero_iff ((2:ℝ) • x)).mpr (by rw [norm_two_smul_vec]; linarith), sub_zero,
      Ne, cutoff_eq_zero_iff, not_le]
    exact ⟨fun h₂ => ⟨by linarith, h₂⟩, And.right⟩

theorem compactSupport_annular : HasCompactSupport annular := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Vec) 2)
  intro x hx
  exact not_ne_iff.mp (fun h => hx (mem_closedBall_zero_iff.mpr
    ((annular_ne_zero_iff x).mp h).2.le))

theorem frequency_neg (k : Axis → ℤ) : frequency (-k) = -frequency k := by
  ext i
  simp [frequency]

theorem frequency_zero : frequency 0 = 0 := by
  ext i
  simp [frequency]

theorem norm_le_frequency (k : Axis → ℤ) : ‖k‖ ≤ ‖frequency k‖ := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
  rw [← Int.norm_cast_real]
  exact PiLp.norm_apply_le (frequency k) i

theorem frequencySquare_norm (k : Axis → ℤ) :
    frequencySquare k = (2 * π * ‖frequency k‖) ^ 2 := by
  rw [frequencySquare_eq, mul_pow (2*π) ‖frequency k‖, EuclideanSpace.norm_sq_eq]
  simp only [frequency, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

def scaledFrequency (r : ℝ) (k : Axis → ℤ) : Vec := (2 * π * r) • frequency k

theorem scaledFrequency_zero (r : ℝ) : scaledFrequency r 0 = 0 := by
  rw [scaledFrequency, frequency_zero, smul_zero]

theorem scaledFrequency_neg (r : ℝ) (k : Axis → ℤ) :
    scaledFrequency r (-k) = -scaledFrequency r k := by
  rw [scaledFrequency, frequency_neg, smul_neg]; rfl

theorem scaledFrequency_double (r : ℝ) (k : Axis → ℤ) :
    scaledFrequency (2*r) k = (2 : ℝ) • scaledFrequency r k := by
  rw [scaledFrequency, scaledFrequency, smul_smul]
  congr 1
  ring

theorem scaledFrequency_act (r : ℝ) (g : Gamma) (k : Axis → ℤ) :
    scaledFrequency r (act g k) = rotate g (scaledFrequency r k) := by
  rw [scaledFrequency, frequency_act, scaledFrequency, map_smul]

theorem norm_scaledFrequency {r : ℝ} (hr : 0 ≤ r) (k : Axis → ℤ) :
    ‖scaledFrequency r k‖ = 2 * π * r * ‖frequency k‖ := by
  rw [scaledFrequency, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π * r)]

theorem norm_scaledFrequency_sq (r : ℝ) (k : Axis → ℤ) :
    ‖scaledFrequency r k‖ ^ 2 = r ^ 2 * frequencySquare k := by
  rw [scaledFrequency, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, frequencySquare_norm]
  ring


theorem mem_frequencyCube_floor {k : Axis → ℤ} {R : ℝ} (h : ‖k‖ ≤ R) :
    k ∈ frequencyCube ⌊R⌋₊ := by
  refine mem_frequencyCube.mpr ((pi_norm_le_iff_of_nonempty k).mpr fun i => ?_)
  have hi : ‖k i‖ ≤ R := (norm_le_pi_norm k i).trans h
  have he : ‖k i‖ = ((k i).natAbs : ℝ) := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [he] at hi ⊢
  exact Nat.cast_le.mpr (Nat.le_floor hi)

theorem cube_of_radius {k : Axis → ℤ} {r R : ℝ} (hr : 0 < r)
    (h : ‖scaledFrequency r k‖ ≤ R) :
    k ∈ frequencyCube ⌊R / (2 * π * r)⌋₊ := by
  rw [norm_scaledFrequency hr.le, mul_comm] at h
  exact mem_frequencyCube_floor ((norm_le_frequency k).trans
    ((le_div_iff₀ (by positivity : 0 < 2*π*r)).mpr h))

theorem FiniteSymbol.of_radius {m : (Axis → ℤ) → ℂ} {r R : ℝ} (hr : 0 < r)
    (h : ∀ k, m k ≠ 0 → ‖scaledFrequency r k‖ ≤ R)
    (hsym : ∀ k, m (-k) = conj (m k)) : FiniteSymbol m :=
  ⟨(frequencyCube ⌊R / (2 * π * r)⌋₊).finite_toSet.subset
    (fun k hk => cube_of_radius hr (h k hk)), hsym⟩

def lowSymbol (r : ℝ) (k : Axis → ℤ) : ℂ := cutoff (scaledFrequency r k)

def bandSymbol (r : ℝ) (k : Axis → ℤ) : ℂ := lowSymbol r k - lowSymbol (2*r) k

def lowPassSymbol (r : ℝ) (k : Axis → ℤ) : ℂ := if k = 0 then 0 else lowSymbol r k

theorem lowSymbol_zero (r : ℝ) : lowSymbol r 0 = 1 := by
  rw [lowSymbol, scaledFrequency_zero, (cutoff_eq_one_iff _).mpr (by simp), Complex.ofReal_one]

theorem bandSymbol_zero (r : ℝ) : bandSymbol r 0 = 0 := by
  rw [bandSymbol, lowSymbol_zero, lowSymbol_zero, sub_self]

theorem lowPassSymbol_zero (r : ℝ) : lowPassSymbol r 0 = 0 := ite_eq_left rfl

theorem lowSymbol_eq_one_iff (r : ℝ) (k : Axis → ℤ) :
    lowSymbol r k = 1 ↔ ‖scaledFrequency r k‖ ≤ 1 := by
  rw [lowSymbol, Complex.ofReal_eq_one, cutoff_eq_one_iff]

theorem lowSymbol_eq_zero_iff (r : ℝ) (k : Axis → ℤ) :
    lowSymbol r k = 0 ↔ 2 ≤ ‖scaledFrequency r k‖ := by
  rw [lowSymbol, Complex.ofReal_eq_zero, cutoff_eq_zero_iff]

theorem norm_lowSymbol (r : ℝ) (k : Axis → ℤ) :
    ‖lowSymbol r k‖ = cutoff (scaledFrequency r k) :=
  Complex.norm_of_nonneg (cutoff_nonneg _)

theorem norm_lowSymbol_le (r : ℝ) (k : Axis → ℤ) : ‖lowSymbol r k‖ ≤ 1 :=
  (norm_lowSymbol r k).le.trans (cutoff_le_one _)

theorem lowSymbol_act (r : ℝ) (g : Gamma) (k : Axis → ℤ) :
    lowSymbol r (act g k) = lowSymbol r k := by
  simp only [lowSymbol, scaledFrequency_act, cutoff_eq, LinearIsometryEquiv.norm_map]

theorem finite_lowSymbol {r : ℝ} (hr : 0 < r) : FiniteSymbol (lowSymbol r) := by
  refine FiniteSymbol.of_radius (R := 2) hr (fun k hk =>
    (lt_of_not_ge (mt (lowSymbol_eq_zero_iff r k).mpr hk)).le) ?_
  intro k
  simp only [lowSymbol, scaledFrequency_neg, cutoff_eq, norm_neg, Complex.conj_ofReal]

theorem lowSymbol_reproduces {r : ℝ} (hr : 0 < r) {f : Torus → ℝ} (hf : SmoothScalar f)
    (h : ∀ k, 1 < ‖scaledFrequency r k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0) :
    scalarMultiplier (lowSymbol r) f = f :=
  (finite_lowSymbol hr).scalar_eq_self hf fun k hk =>
    (lowSymbol_eq_one_iff r k).mpr (le_of_not_gt (fun ht => hk (h k ht)))

theorem bandSymbol_eq (r : ℝ) (k : Axis → ℤ) :
    bandSymbol r k = (annular (scaledFrequency r k) : ℂ) := by
  rw [bandSymbol, lowSymbol, lowSymbol, scaledFrequency_double, annular, Complex.ofReal_sub]

theorem bandSymbol_ne_zero_iff (r : ℝ) (k : Axis → ℤ) :
    bandSymbol r k ≠ 0 ↔ 1/2 < ‖scaledFrequency r k‖ ∧ ‖scaledFrequency r k‖ < 2 := by
  rw [bandSymbol_eq, Ne, Complex.ofReal_eq_zero, ← Ne, annular_ne_zero_iff]

theorem norm_bandSymbol (r : ℝ) (k : Axis → ℤ) :
    ‖bandSymbol r k‖ = annular (scaledFrequency r k) := by
  rw [bandSymbol_eq, Complex.norm_of_nonneg (annular_nonneg _)]

theorem norm_bandSymbol_le (r : ℝ) (k : Axis → ℤ) : ‖bandSymbol r k‖ ≤ 1 :=
  (norm_bandSymbol r k).le.trans (annular_le_one _)

theorem bandSymbol_act (r : ℝ) (g : Gamma) (k : Axis → ℤ) :
    bandSymbol r (act g k) = bandSymbol r k := by
  simp only [bandSymbol, lowSymbol_act]

theorem finite_bandSymbol {r : ℝ} (hr : 0 < r) : FiniteSymbol (bandSymbol r) :=
  (finite_lowSymbol hr).sub (finite_lowSymbol (by positivity : 0 < 2*r))

theorem lowPassSymbol_ne_zero_iff (r : ℝ) (k : Axis → ℤ) :
    lowPassSymbol r k ≠ 0 ↔ k ≠ 0 ∧ ‖scaledFrequency r k‖ < 2 := by
  by_cases hk : k = 0
  · simp [hk, lowPassSymbol_zero]
  rw [lowPassSymbol, ite_eq_right hk, Ne, lowSymbol_eq_zero_iff, not_le, and_iff_right hk]

theorem norm_lowPassSymbol_le (r : ℝ) (k : Axis → ℤ) : ‖lowPassSymbol r k‖ ≤ 1 := by
  rw [lowPassSymbol]
  split
  · simp
  · exact norm_lowSymbol_le r k

theorem lowPassSymbol_act (r : ℝ) (g : Gamma) (k : Axis → ℤ) :
    lowPassSymbol r (act g k) = lowPassSymbol r k := by
  have h : act g k = 0 ↔ k = 0 := (actEquiv (A := ℤ) g).map_eq_zero_iff
  simp only [lowPassSymbol, lowSymbol_act, h]

theorem finite_lowPassSymbol {r : ℝ} (hr : 0 < r) : FiniteSymbol (lowPassSymbol r) := by
  refine FiniteSymbol.of_radius (R := 2) hr (fun k hk =>
    ((lowPassSymbol_ne_zero_iff r k).mp hk).2.le) ?_
  intro k
  by_cases hk : k = 0
  · simp [hk, lowPassSymbol_zero]
  simp only [lowPassSymbol, neg_eq_zero, ite_eq_right hk, (finite_lowSymbol hr).2]



theorem norm_scaledFrequency_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (k : Axis → ℤ) :
    ‖scaledFrequency r k‖ ≤ ‖scaledFrequency s k‖ := by
  rw [norm_scaledFrequency hr, norm_scaledFrequency (hr.trans hrs)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (by positivity)) (norm_nonneg _)

theorem bandSymbol_disjoint {r s : ℝ} (hr : 0 ≤ r) (hrs : 4*r ≤ s) (k : Axis → ℤ) :
    bandSymbol r k * bandSymbol s k = 0 := by
  by_cases hk : bandSymbol r k = 0
  · rw [hk, zero_mul]
  refine mul_eq_zero.mpr (Or.inr (not_ne_iff.mp fun h => ?_))
  have h₁ := ((bandSymbol_ne_zero_iff r k).mp hk).1
  have h₂ := ((bandSymbol_ne_zero_iff s k).mp h).2
  have hi := norm_scaledFrequency_mono (by positivity) hrs k
  rw [show (4:ℝ)*r = 2*(2*r) by ring, scaledFrequency_double, norm_two_smul_vec,
    scaledFrequency_double, norm_two_smul_vec] at hi
  linarith

theorem lowSymbol_eq_mean {r : ℝ} (hr : 1 ≤ π*r) (k : Axis → ℤ) :
    lowSymbol r k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · rw [ite_eq_left hk, hk, lowSymbol_zero]
  rw [ite_eq_right hk, lowSymbol_eq_zero_iff]
  have h : 0 ≤ r := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ π*r) Real.pi_pos
  rw [norm_scaledFrequency h]
  exact (show 2 ≤ 2*π*r by linarith).trans (le_mul_of_one_le_right (by positivity)
    ((one_le_frequency_norm hk).trans (norm_le_frequency k)))

theorem bandSymbol_empty {r : ℝ} (hr : 1 ≤ π*r) : bandSymbol r = 0 := by
  funext k
  rw [bandSymbol, lowSymbol_eq_mean hr, lowSymbol_eq_mean (by linarith : 1 ≤ π*(2*r)), sub_self]
  rfl

/-- 原稿 (2.25) 的同时选择，取 a = B ^ (-γ₂)。 -/
theorem exists_dyadic_cutoff {a D : ℝ} (ha : 0 < a) (had : a ≤ D) :
    ∃ ℓ > 0, ∃ n : ℕ, a ≤ ℓ ∧ ℓ < 2*a ∧ 2^n * ℓ = D := by
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near ((one_le_div ha).mpr had) (one_lt_two : (1:ℝ) < 2)
  have hD := ha.trans_le had
  refine ⟨D / 2^n, by positivity, n, ?_, ?_, mul_div_cancel₀ _ (by positivity)⟩
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ ha).mp hl
  · rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ ha, pow_succ] at hu
    linarith

theorem sum_bandSymbol (r : ℝ) (n : ℕ) (k : Axis → ℤ) :
    ∑ j ∈ Finset.range n, bandSymbol (2^j * r) k = lowSymbol r k - lowSymbol (2^n * r) k := by
  simpa only [bandSymbol, pow_succ', mul_assoc, pow_zero, one_mul] using
    Finset.sum_range_sub' (fun j => lowSymbol (2^j * r) k) n

theorem dyadicSymbol {r : ℝ} {n : ℕ} (h : 2^n * r = 1) :
    (fun k => ∑ j ∈ Finset.range (n+1), bandSymbol (2^j * r) k) = lowPassSymbol r := by
  funext k
  rw [sum_bandSymbol, pow_succ', mul_assoc, h, mul_one,
    lowSymbol_eq_mean (by linarith [Real.two_le_pi] : 1 ≤ π*2), lowPassSymbol]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk, hk, lowSymbol_zero, sub_self]
  rw [ite_eq_right hk, ite_eq_right hk, sub_zero]

theorem dyadicScalar {r : ℝ} (hr : 0 < r) {n : ℕ} (h : 2^n * r = 1) (f : Torus → ℝ) :
    scalarMultiplier (lowPassSymbol r) f =
      fun x => ∑ j ∈ Finset.range (n+1), scalarMultiplier (bandSymbol (2^j * r)) f x := by
  rw [← dyadicSymbol h]
  exact scalarMultiplier_sum _ (a := fun j => bandSymbol (2^j * r))
    (fun _ _ => finite_bandSymbol (by positivity)) _

theorem dyadicVector {r : ℝ} (hr : 0 < r) {n : ℕ} (h : 2^n * r = 1) (u : Slice) :
    vectorMultiplier (lowPassSymbol r) u =
      ∑ j ∈ Finset.range (n+1), vectorMultiplier (bandSymbol (2^j * r)) u := by
  rw [← dyadicSymbol h]
  exact vectorMultiplier_sum _ (a := fun j => bandSymbol (2^j * r))
    (fun _ _ => finite_bandSymbol (by positivity)) _


end CriticalNS.Fourier
