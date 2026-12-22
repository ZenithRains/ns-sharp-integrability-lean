module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import CriticalNS.Foundation.HeatSobolev
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Iteration.WaveEquations
public import CriticalNS.Uniqueness.WeakRegularity
public import CriticalNS.Vortex.BandStress
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Correction.HarmonicAnnuli
import CriticalNS.Vortex.HillCommutators

/-!
# Pressure Recovery, Space-Time Testing, Harmonic Localization, and Interval Profiles

Monograph chapter `CriticalNS.Results.WeakSolutions` consolidating 10 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Topology NNReal CriticalNS Real

namespace CriticalNS

/-!
## Damped Bump Example

Prescribed-energy examples following Theorem 1.1, with zero sets at the closed endpoints and temporal support equal to the closure of the nonvanishing set.
-/

section

open scoped ContDiff

@[expose] def exampleEnergy (T t : ℝ) := expNegInvGlue (1-(4*t/T-2)^2)

theorem exampleEnergy_formula (T t : ℝ) :
    exampleEnergy T t = if |4*t/T-2| < 1 then Real.exp (-1/(1-(4*t/T-2)^2)) else 0 := by
  simp only [exampleEnergy, expNegInvGlue, ← sq_lt_one_iff_abs_lt_one]
  by_cases h : (4 * t / T - 2) ^ 2 < 1
  · rw [ite_eq_right (by linarith), ite_eq_left h, neg_div, one_div]
  · rw [ite_eq_left (by linarith), ite_eq_right h]

theorem exampleEnergy_nonneg (T t : ℝ) : 0 ≤ exampleEnergy T t := expNegInvGlue.nonneg _

theorem exampleEnergy_smooth (T : ℝ) : ContDiff ℝ ∞ (exampleEnergy T) :=
  (expNegInvGlue.contDiff (n := ⊤)).comp
    (contDiff_const.sub ((((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const).pow 2))

variable {T : ℝ}

theorem exampleEnergy_support (hT : 0 < T) :
    Function.support (exampleEnergy T) = Ioo (T/4) (3*T/4) := by
  ext t
  simp only [Function.mem_support, exampleEnergy, ne_eq, expNegInvGlue.zero_iff_nonpos, not_le,
    sub_pos, sq_lt_one_iff_abs_lt_one, abs_lt, mem_Ioo]
  rw [lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hT, div_lt_iff₀ hT]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem exampleEnergy_tsupport (hT : 0 < T) :
    tsupport (exampleEnergy T) = Icc (T/4) (3*T/4) := by
  rw [tsupport, exampleEnergy_support hT, closure_Ioo (by linarith : T / 4 ≠ 3 * T / 4)]

theorem exampleEnergy_midpoint (hT : 0 < T) : exampleEnergy T (T/2) = Real.exp (-1) := by
  rw [exampleEnergy, show 4 * (T / 2) / T - 2 = 0 by field_simp; ring]; norm_num [expNegInvGlue]

theorem bump_example
    (h : ∀ E : ℝ → ℝ, (∀ t, 0 ≤ E t) → ContDiff ℝ ∞ E → HasCompactSupport E →
      ∃ u : Velocity, Profile E u)
    (hT : 0 < T) :
    ∃ u : Velocity, Profile (exampleEnergy T) u ∧ AtRest (u 0) ∧
      energy u (T/2) = Real.exp (-1) ∧ timeSupport u = Icc (T/4) (3*T/4) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T := by
  have hK : HasCompactSupport (exampleEnergy T) := by
    rw [HasCompactSupport, exampleEnergy_tsupport hT]; exact isCompact_Icc
  obtain ⟨u, hu⟩ := h _ (exampleEnergy_nonneg T) (exampleEnergy_smooth T) hK
  have hs := hu.timeSupport_eq.trans (exampleEnergy_tsupport hT)
  refine ⟨u, hu, (hu.rest_iff 0).mpr ?_, (hu.energy_eq _).trans (exampleEnergy_midpoint hT), hs,
    hs ▸ isCompact_Icc, hs ▸ (Icc_subset_Ioo_iff (by linarith : T / 4 ≤ 3 * T / 4)).mpr
      ⟨by linarith, by linarith⟩⟩
  exact Function.notMem_support.mp fun h0 => by
    rw [exampleEnergy_support hT] at h0; linarith [h0.1]

/-!
## Linear Extension of Closed-Interval Energies

Both sides decay linearly with slope `L`; taking `L` to be the maximum of the original Lipschitz
constant and the two endpoint values guarantees vanishing outside `[-1, T + 1]`, allowing simple
zeros at the endpoints.
-/

variable {T t : ℝ} {E : ℝ → ℝ} {K L : ℝ≥0}

/-! Linear decay outside `[0, T]` from the clamped projection value, clamped below at `0`. -/
@[expose] def joinedEnergy (hT : 0 ≤ T) (L : ℝ≥0) (E : ℝ → ℝ) (t : ℝ) :=
  let s : ℝ := projIcc 0 T hT t
  max 0 (E s - L * |t-s|)

@[expose] def joinSlope (T : ℝ) (K : ℝ≥0) (E : ℝ → ℝ) := max K (max (E 0) (E T)).toNNReal

theorem joinedEnergy_nonneg (hT : 0 ≤ T) (L : ℝ≥0) (E : ℝ → ℝ) (t : ℝ) :
    0 ≤ joinedEnergy hT L E t := le_max_left _ _

theorem joinedEnergy_eq (hT : 0 ≤ T) (L : ℝ≥0) (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) :
    EqOn (joinedEnergy hT L E) E (Icc 0 T) := by
  intro t ht
  simp only [joinedEnergy,projIcc_of_mem hT ht,sub_self,abs_zero,mul_zero,sub_zero,
    max_eq_right (hE t ht)]

theorem joinedEnergy_left (hT : 0 ≤ T) (L : ℝ≥0) (E : ℝ → ℝ) (ht : t ≤ 0) :
    joinedEnergy hT L E t = max 0 (E 0 + L*t) := by
  simp only [joinedEnergy,projIcc_of_le_left hT ht,sub_zero,abs_of_nonpos ht,mul_neg,sub_neg_eq_add]

theorem joinedEnergy_right (hT : 0 ≤ T) (L : ℝ≥0) (E : ℝ → ℝ) (ht : T ≤ t) :
    joinedEnergy hT L E t = max 0 (E T - L*(t-T)) := by
  simp only [joinedEnergy,projIcc_of_right_le hT ht,abs_of_nonneg (sub_nonneg.mpr ht)]

/-- Exact decomposition of real distances into clamped `[0, T]` displacement and normal boundary displacements. -/
theorem split_clamped_distance (hT : 0 ≤ T) (x y : ℝ) :
    let p := fun t : ℝ => (projIcc 0 T hT t : ℝ)
    dist (p x) (p y) + dist (x-p x) (y-p y) = dist x y := by
  intro p
  have he (s t : ℝ) (hst : s ≤ t) : dist (p s) (p t) + dist (s - p s) (t - p t) = dist s t := by
    have hp : p s ≤ p t := monotone_projIcc hT hst
    have h₁ : dist (p s) (p t) ≤ dist s t := by
      simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, p] using
        (LipschitzWith.projIcc hT).dist_le_mul s t
    simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp),
      abs_of_nonpos (sub_nonpos.mpr hst)] at h₁ ⊢
    rw [abs_of_nonpos (show s - p s - (t - p t) ≤ 0 by linarith)]; ring
  rcases le_total x y with h | h
  · exact he x y h
  · rw [dist_comm (p x), dist_comm (x - p x), dist_comm x]; exact he y x h

theorem joinedEnergy_lipschitz (hT : 0 ≤ T) (hK : LipschitzOnWith K E (Icc 0 T))
    (hKL : K ≤ L) : LipschitzWith L (joinedEnergy hT L E) := by
  let p := fun t : ℝ => (projIcc 0 T hT t : ℝ)
  have hs : LipschitzWith L (fun t : ℝ => E (p t) - L * |t - p t|) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      have h₁ := (hK.dist_le_mul _ (projIcc 0 T hT x).property _ (projIcc 0 T hT y).property).trans
        (mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ L from hKL) dist_nonneg)
      have h₂ : dist ((L : ℝ) * |x - p x|) ((L : ℝ) * |y - p y|) ≤ L * dist (x - p x) (y - p y) := by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg, Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) L.coe_nonneg
      exact (dist_sub_sub_le _ _ _ _).trans <| (add_le_add h₁ h₂).trans_eq <| by
        rw [← mul_add, split_clamped_distance hT x y]
  exact ((LipschitzWith.const (0 : ℝ)).max hs).weaken (max_le (show 0 ≤ L from bot_le) le_rfl)

theorem joinSlope_left (T : ℝ) (K : ℝ≥0) (E : ℝ → ℝ) : E 0 ≤ (joinSlope T K E : ℝ) := by
  simp only [joinSlope, NNReal.coe_max]
  exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem joinSlope_right (T : ℝ) (K : ℝ≥0) (E : ℝ → ℝ) : E T ≤ (joinSlope T K E : ℝ) := by
  simp only [joinSlope, NNReal.coe_max]
  exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem joinedEnergy_support (hT : 0 ≤ T) (h₀ : E 0 ≤ L) (h₁ : E T ≤ L) :
    Function.support (joinedEnergy hT L E) ⊆ Ioo (-1) (T+1) := fun t ht =>
  ⟨by_contra fun hh => ht <| by
      rw [joinedEnergy_left hT L E (by linarith), max_eq_left]
      linarith [mul_le_mul_of_nonneg_left (not_lt.mp hh) L.coe_nonneg],
   by_contra fun hh => ht <| by
      rw [joinedEnergy_right hT L E (by linarith), max_eq_left]
      linarith [mul_le_mul_of_nonneg_left (show 1 ≤ t - T by linarith) L.coe_nonneg]⟩

theorem joinedEnergy_lipEnergy (hT : 0 ≤ T) (hK : LipschitzOnWith K E (Icc 0 T)) :
    LipEnergy (joinedEnergy hT (joinSlope T K E) E) :=
  ⟨joinedEnergy_nonneg _ _ _, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((joinedEnergy_support hT (joinSlope_left T K E) (joinSlope_right T K E)).trans
      Ioo_subset_Icc_self), ⟨_, joinedEnergy_lipschitz hT hK (le_max_left _ _)⟩⟩

/-- Energy profile `E` vanishing in an open collar inside `[0, T]` near both endpoints `0` and `T`. -/
@[expose] def VanishesNearEndpoints (T : ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 T, t < ε ∨ T-ε < t → E t = 0

theorem vanishesNearEndpoints_of_support {F : ℝ → ℝ} (he : EqOn F E (Icc 0 T))
    (hs : tsupport F ⊆ Ioo 0 T) : VanishesNearEndpoints T E := by
  obtain ⟨a, ha, hf⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h => lt_irrefl _ (hs h).1)
  obtain ⟨b, hb, hg⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h => lt_irrefl _ (hs h).2)
  refine ⟨min a b, lt_min ha hb, fun t ht h => ?_⟩
  rw [← he ht]
  rcases h with hl | hr
  · exact hf (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact hl.trans_le (min_le_left _ _))
  · exact hg (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [min_le_right a b])

theorem VanishesNearEndpoints.support (h : VanishesNearEndpoints T E)
    (hT : 0 ≤ T) (L : ℝ≥0) :
    tsupport (joinedEnergy hT L E) ⊆ Ioo 0 T := by
  obtain ⟨ε, hε, h⟩ := h
  have h₀ := h 0 (left_mem_Icc.mpr hT) (.inl hε)
  have h₁ := h T (right_mem_Icc.mpr hT) (.inr (sub_lt_self T hε))
  have hs : Function.support (joinedEnergy hT L E) ⊆ Icc ε (T - ε) := fun t ht => by
    have hi : t ∈ Icc 0 T :=
      ⟨by_contra fun hn => ht <| by
          rw [joinedEnergy_left hT L E (not_le.mp hn).le, h₀, zero_add,
            max_eq_left (mul_nonpos_of_nonneg_of_nonpos L.coe_nonneg (not_le.mp hn).le)],
       by_contra fun hn => ht <| by
          rw [joinedEnergy_right hT L E (not_le.mp hn).le, h₁,
            max_eq_left (sub_nonpos.mpr (mul_nonneg L.coe_nonneg (sub_nonneg.mpr (not_le.mp hn).le)))]⟩
    by_contra hn
    have he : t < ε ∨ T - ε < t :=
      (lt_or_ge t ε).imp_right fun hl => lt_of_not_ge fun hr => hn ⟨hl, hr⟩
    exact ht (by simp only [joinedEnergy, projIcc_of_mem hT hi, h t hi he,
      sub_self, abs_zero, mul_zero, max_self])
  exact (closure_minimal hs isClosed_Icc).trans
    fun _ ht => ⟨hε.trans_le ht.1, ht.2.trans_lt (sub_lt_self T hε)⟩

theorem joinedEnergy_support_iff (hT : 0 ≤ T) (L : ℝ≥0) (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) :
    tsupport (joinedEnergy hT L E) ⊆ Ioo 0 T ↔ VanishesNearEndpoints T E :=
  ⟨vanishesNearEndpoints_of_support (joinedEnergy_eq hT L hE),fun h => h.support hT L⟩

/-!
## From Locally Compactly Supported Tests to Arbitrary Open Sets

Successively subtracting smooth cutoffs on neighborhoods reduces the remaining support to a
smaller finite cover without passing distributions across coordinate charts.
-/

variable {f : Torus → ℝ} {U : Set Torus} {x : Torus}

/-! Existence of a smooth torus cutoff supported in `U` and identically `1` on a smaller open neighborhood `V` of `x`. -/
theorem torus_cutoff_in (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (V : Set Torus) (χ : Torus → ℝ), IsOpen V ∧ x ∈ V ∧ SmoothScalar χ ∧
      tsupport χ ⊆ U ∧ ∀ y ∈ V, χ y = 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r := min (δ / 3) (1 / 8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hs : (r + r) / 1 < 1 / 2 := by linarith [show r ≤ 1 / 8 from min_le_right _ _]
  let χ := fun y : Torus => Radial.cutoff 1 r r (y - x)
  have he (y : Torus) : flatDist (y - x) 0 = flatDist y x := by
    simpa only [sub_self] using flatDist_sub y x x
  refine ⟨{y | flatDist y x < r}, χ, isOpen_lt (continuous_flatDist x) continuous_const,
    (flatDist_self x).trans_lt hr,
    by simpa only [χ, sub_eq_add_neg] using smooth_translate (Radial.cutoff_smooth zero_lt_one hr hr hs) (-x),
    (closure_minimal (s := Function.support χ) (fun y hy => by_contra fun hn => hy <|
      Radial.cutoff_zero hr (by rw [one_mul, he]; exact le_of_not_ge hn))
      (isClosed_le (continuous_flatDist x) continuous_const)).trans fun y hy =>
      hball ((dist_pi_lt_iff hδ).mpr fun i => ((dist_le_flatDist y x i).trans hy).trans_lt
        (by linarith [show r ≤ δ / 3 from min_le_left _ _])),
    fun y hy => Radial.cutoff_one hr (by rw [one_mul, he]; exact le_of_lt hy)⟩

variable {P : (Torus → ℝ) → Prop}

theorem smooth_test_of_finset {ι : Type*} (V : ι → Set Torus) (χ : ι → Torus → ℝ)
    (hV : ∀ i, IsOpen (V i)) (hχ : ∀ i, SmoothScalar (χ i))
    (hone : ∀ i, ∀ x ∈ V i, χ i x = 1) (hzero : P 0)
    (hsub : ∀ {f g}, SmoothScalar f → SmoothScalar g → P f → P g → P (f-g))
    (hloc : ∀ i, ∀ g, SmoothScalar g → tsupport g ⊆ tsupport (χ i) → P g)
    (I : Finset ι) (hf : SmoothScalar f) (h : tsupport f ⊆ ⋃ i ∈ I, V i) : P f := by
  classical
  induction I using Finset.induction_on generalizing f with
  | empty =>
    rw [tsupport_eq_empty_iff.mp (eq_empty_of_subset_empty (s := tsupport f) (by simpa using h))]
    exact hzero
  | @insert i s hi ih =>
    let f₁ := fun x => χ i x * f x
    let f₂ := fun x => (χ i x - 1) * f x
    have h₁ : SmoothScalar f₁ := ContDiff.mul (hχ i) hf
    have h₂ : SmoothScalar f₂ := ContDiff.mul (ContDiff.sub (hχ i) contDiff_const) hf
    have hcover : tsupport f₂ ⊆ ⋃ j ∈ s, V j := fun y hy => by
      obtain ⟨j, hj, hVj⟩ := mem_iUnion₂.mp (h (tsupport_mul_subset_right hy))
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact absurd hy (notMem_tsupport_iff_eventuallyEq.mpr <|
          ((hV j).eventually_mem hVj).mono fun z hz => by simp [f₂, hone j z hz])
      · exact mem_iUnion₂.mpr ⟨j, hj, hVj⟩
    have he : f₁ - f₂ = f := funext fun x => by simp only [Pi.sub_apply, f₁, f₂]; ring
    exact he ▸ hsub h₁ h₂ (hloc i _ h₁ tsupport_mul_subset_left) (ih h₂ hcover)

theorem smooth_test_of_local (hf : SmoothScalar f) (hzero : P 0)
    (hsub : ∀ {f g}, SmoothScalar f → SmoothScalar g → P f → P g → P (f-g))
    (hloc : ∀ x ∈ tsupport f, ∃ U : Set Torus, IsOpen U ∧ x ∈ U ∧
      ∀ g, SmoothScalar g → tsupport g ⊆ U → P g) : P f := by
  choose U hU hx h using fun i : ↥(tsupport f) => hloc i i.property
  choose V χ hV hy hs ht he using fun i => torus_cutoff_in (hU i) (hx i)
  obtain ⟨I,hI⟩ := (isClosed_tsupport f).isCompact.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hy _⟩)
  exact smooth_test_of_finset V χ hV hs he hzero hsub
    (fun i g hg htg => h i g hg (htg.trans (ht i))) I hf hI

end

end CriticalNS

namespace CriticalNS.Fourier

/-!
## Poisson Test Kernel

On the 3-torus, `Δ⁻¹` has an absolutely summable symbol; applying this continuous kernel to
`Δψ` handles all spacetime pressure tests without differentiating the kernel.
-/

open UnitAddTorus
open scoped ContDiff ComplexConjugate

variable {f : Torus → ℝ} {m : (Axis → ℤ) → ℂ}

theorem scalar_eq_integral_of_summable (hm : Summable m) (hc : ∀ k, m (-k) = conj (m k))
    (hf : Integrable f dx) (x : Torus) :
    scalarMultiplier m f x = ∫𝕋 y, kernel m (x-y) * f y := by
  let F := fun (k : Axis → ℤ) y => (m k * mFourier k x) * ((f y : ℂ) * mFourier (-k) y)
  have hi (k) : Integrable (F k) dx := (integrable_mul_mFourier hf (-k)).const_mul _
  have hs : Summable (fun k => ∫ y, ‖F k y‖ ∂dx) := by
    simpa only [F, norm_mul, norm_mFourier_apply, mul_one, integral_const_mul] using
      hm.norm.mul_right (∫ y, ‖(f y : ℂ)‖ ∂dx)
  have he (y) : ((kernel m (x - y) * f y : ℝ) : ℂ) = ∑' k, F k y := by
    rw [Complex.ofReal_mul, kernel, ofReal_realSynthesis hc, synthesis, ← tsum_mul_right]
    exact tsum_congr fun k => by unfold F; rw [mFourier_sub]; ring
  apply Complex.ofReal_inj.mp
  rw [scalarMultiplier, ofReal_realSynthesis fun k => by rw [hc, mFourierCoeff_real_neg, map_mul],
    ← integral_complex_ofReal]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs, synthesis]
  exact tsum_congr fun k => by unfold F; rw [mFourierCoeff_eq_integral_dx, integral_const_mul]; ring

theorem poisson_sq_bound (k : Axis → ℤ) :
    ‖poissonSymbol k ^ 2‖ ≤ ((π ^ 2)⁻¹)^2 * (1 / (1 + ‖k‖) ^ 4) := by
  have h := pow_le_pow_left₀ (by positivity) (weighted_poissonSymbol_le k) 2
  rw [mul_pow, ← pow_mul, mul_comm] at h
  rw [norm_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact h

theorem summable_poisson_sq : Summable (fun k => poissonSymbol k ^ 2) :=
  Summable.of_norm_bounded (summable_inv_pow_four.mul_left (((π : ℝ) ^ 2)⁻¹ ^ 2)) poisson_sq_bound

@[expose] def biharmonicKernel := kernel (fun k => poissonSymbol k ^ 2)

theorem continuous_biharmonicKernel : Continuous biharmonicKernel :=
  Complex.continuous_re.comp (continuous_synthesis summable_poisson_sq)

theorem biharmonicKernel_bound (x : Torus) :
    |biharmonicKernel x| ≤ ((π ^ 2)⁻¹)^2 * 25 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, biharmonicKernel, kernel,
    ofReal_realSynthesis fun k => by rw [poissonSymbol_conj, map_pow]]
  refine (norm_tsum_le_tsum_norm (summable_synthesis summable_poisson_sq x).norm).trans ?_
  simp only [norm_mul, norm_mFourier_apply, mul_one]
  refine (summable_poisson_sq.norm.tsum_le_tsum poisson_sq_bound
    (summable_inv_pow_four.mul_left (((π : ℝ) ^ 2)⁻¹ ^ 2))).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (summable_inv_pow_four.tsum_le_of_sum_le sum_inv_pow_four_le) (sq_nonneg _)

theorem biharmonic_laplacian (hf : SmoothScalar f) :
    scalarMultiplier (fun k => poissonSymbol k^2) (Δₓ f) = solvePoisson f := by
  unfold scalarMultiplier solvePoisson
  refine congrArg realSynthesis (funext fun k => ?_)
  rw [mFourierCoeff_laplacianX hf]
  change poissonSymbol k ^ 2 * (-(frequencySquare k : ℂ) * _) = _
  by_cases hk : k = 0
  · simp [hk, poissonSymbol_zero]
  · rw [poissonSymbol, ← mul_assoc, sq, inv_mul_cancel_right₀
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (frequencySquare_pos hk).ne'))]

theorem solvePoisson_kernel (hf : SmoothScalar f) (x : Torus) :
    solvePoisson f x = ∫𝕋 y, biharmonicKernel y * Δₓ f (x-y) := by
  rw [← biharmonic_laplacian hf, scalar_eq_integral_of_summable summable_poisson_sq
    (fun k => by rw [poissonSymbol_conj, map_pow]) (((smooth_laplacianX hf).memLp 1).integrable le_rfl),
    ← integral_reflect (fun y => biharmonicKernel y * Δₓ f (x - y)) x]
  simp only [biharmonicKernel, sub_sub_cancel]

theorem solvePoisson_abs {A : ℝ} (hf : SmoothScalar f)
    (h : ∀ y, |Δₓ f y| ≤ A) (x : Torus) :
    |solvePoisson f x| ≤ ((π ^ 2)⁻¹)^2 * 25 * A := by
  rw [solvePoisson_kernel hf, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ((π ^ 2)⁻¹) ^ 2 * 25 * A)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (biharmonicKernel_bound y) (h _) (abs_nonneg _) (by positivity))).trans_eq
    (by simp only [volume_one, mul_one])

theorem solvePoisson_hessian_abs {A : ℝ} (hf : SmoothScalar f) (i j : Axis)
    (h : ∀ y, |Δₓ (∂[j] (∂[i] f)) y| ≤ A) (x : Torus) :
    |∂[j] (∂[i] (solvePoisson f)) x| ≤ ((π ^ 2)⁻¹)^2 * 25 * A := by
  rw [← solvePoisson_partialX hf,← solvePoisson_partialX (hf.partialX i)]
  exact solvePoisson_abs ((hf.partialX i).partialX j) h x

end CriticalNS.Fourier

namespace CriticalNS.Regularity

/-!
## Regularity Hs

Time continuity in `H^s(𝕋³)` obtained purely from low-frequency `L²` convergence and uniform
high-frequency tail smallness, without using the equation or time support.
-/

variable {s p M : ℝ} {u : Velocity} {E : ℝ → ℝ}

/-! Continuity in `H^s(𝕋³)` with squared norm weighted by `(1 + 4π²|k|²)^s`, explicitly recording
summability of differences to avoid `tsum` defaults on nonsummable series. -/
@[expose] def ContinuousHs (s : ℝ) (u : Velocity) : Prop :=
  (∀ t, MemLp (u t) 2 dx ∧ Summable (mode s (u t))) ∧
  (∀ r t, Summable (mode s (u r - u t))) ∧
  ∀ t, Tendsto (fun r => ∑' k, mode s (u r - u t) k) (𝓝 t) (𝓝 0)

theorem decay_eq (p s : ℝ) : decay p s = 5-2*s-6/p := by
  unfold decay loss
  ring

theorem hs_exponent (hs : 0 ≤ s) (hs' : s < 1/2) :
    let p := 6/(9/2-s)
    1 < p ∧ p < 3/2 ∧ decay p s = 1/2-s := by
  have hp : 0 < 9 / 2 - s := by linarith
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith),
    by rw [decay_eq]; field_simp; ring⟩

theorem eventual_Hs (h₂ : ContinuousLp 2 u) (hs : 0 ≤ s) (hp : 1 < p) (hp' : p ≤ 2)
    (ha : 0 < decay p s) (t : ℝ)
    (hg : ∀ᶠ r in 𝓝 t, gradientControl p M (u r - u t)) :
    Tendsto (fun r => ∑' k, mode s (u r - u t) k) (𝓝 t) (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => tailCost (decay p s) (shellCost p s M) *
      (n : ℝ) ^ (-decay p s)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul _
  have hm (r : ℝ) : MemLp (u r - u t) 2 dx := by simpa using (h₂.memLp r).sub (h₂.memLp t)
  have ht : Tendsto (fun r => ‖u r - u t‖_{L[2]} ^ 2) (𝓝 t) (𝓝 0) := by
    simpa using (diff_norm_limit h₂ t).pow 2
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (tsum_nonneg (mode_nonneg s _)),
    fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (h₁.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hl : Tendsto (fun r => (1 + (2 * π) ^ 2 * (3 * (n : ℝ) ^ 2)) ^ s * ‖u r - u t‖_{L[2]} ^ 2)
      (𝓝 t) (𝓝 0) := by simpa using ht.const_mul _
  filter_upwards [hg, hl.eventually (gt_mem_nhds (half_pos hε))] with r hr hlow
  exact (mode_bound hs ha hn ((hm r).integrable (by norm_num)) hp hp' hr).2.trans_lt
    ((add_lt_add ((mode_low_sum hs (hm r) n).trans_lt hlow) hn').trans_eq (add_halves ε))

theorem hs_of_continuous (h₂ : ContinuousLp 2 u) (h : ContinuousW1p p u)
    (hs : 0 ≤ s) (hp : 1 < p) (hp' : p ≤ 2) (ha : 0 < decay p s) :
    ContinuousHs s u := by
  have hm (r : ℝ) : MemLp (u r) 2 dx := by simpa using h₂.memLp r
  have hi (r : ℝ) := (hm r).integrable (by norm_num)
  have hc (t : ℝ) : ∃ M, gradientControl p M (u t) := by
    obtain ⟨A, _, hA⟩ := compact_control h hp.le (isCompact_singleton (x := t))
    exact ⟨A, hA t rfl⟩
  refine ⟨fun t => by obtain ⟨A, hA⟩ := hc t; exact ⟨hm t, (mode_bound hs ha (n := 1) le_rfl (hi t) hp hp' hA).1⟩,
    fun r t => by
      obtain ⟨A, hA⟩ := hc r; obtain ⟨B, hB⟩ := hc t
      exact (mode_bound hs ha (n := 1) le_rfl ((hi r).sub (hi t)) hp hp' (hA.sub hB hp.le (hi r) (hi t))).1,
    fun t => by
      obtain ⟨A, _, hA⟩ := compact_control h hp.le (isCompact_closedBall t 1)
      refine eventual_Hs (M := A + A) h₂ hs hp hp' ha t ?_
      filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with r hr
      exact (hA r hr).sub (hA t (Metric.mem_closedBall_self zero_le_one)) hp.le (hi r) (hi t)⟩

theorem continuous_Hs (h₂ : ContinuousLp 2 u)
    (h : ∀ p : ℝ, 1 ≤ p → p < 3/2 → ContinuousW1p p u) (hs : 0 ≤ s) (hs' : s < 1/2) :
    ContinuousHs s u := by
  obtain ⟨hp,hq,ha⟩ := hs_exponent hs hs'
  exact hs_of_continuous h₂ (h _ hp.le hq) hs hp (hq.le.trans (by norm_num))
    (ha.symm ▸ sub_pos.mpr hs')

theorem profile_Hs (h : Profile E u) (hs : 0 ≤ s) (hs' : s < 1/2) :
    ContinuousHs s u :=
  continuous_Hs (h.continuous_lp 2 (by norm_num) (by norm_num)) h.continuous_w1p hs hs'

end CriticalNS.Regularity

namespace CriticalNS

/-!
## Prescribed-Energy Solutions on Closed Intervals

Characterizes compact temporal support strictly inside `(0, T)` together with initial traces,
realizing the weak equation on `(0, T)` and all trace/regularity properties via one global-time solution.
-/

section

variable {I : Set ℝ} {E : ℝ → ℝ} {u : Velocity} {T c : ℝ} {K : ℝ≥0}

theorem Test.to_univ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → Torus → F} (h : Test I φ) : Test univ φ := by
  obtain ⟨hs,A,hA,_,hz⟩ := h
  exact ⟨hs,A,hA,subset_univ _,hz⟩

theorem Test.outside_time {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → Torus → F} (h : Test I φ) {t : ℝ} (ht : t ∉ I) (x : Torus) : φ t x = 0 := by
  obtain ⟨_,_,_,hA,hz⟩ := h
  exact hz t (fun h => ht (hA h)) x

theorem timeSpace_restrict (I : Set ℝ) :
    timeSpace I = (timeSpace univ).restrict (I ×ˢ univ) := by
  rw [timeSpace,timeSpace,Measure.restrict_univ,Measure.restrict_prod_eq_prod_univ]

theorem restrict_test_integral {f : ℝ × Torus → ℝ}
    (hf : Integrable f (timeSpace univ) ∧ (∫ z, f z ∂timeSpace univ) = 0)
    (h₀ : ∀ t ∉ I, ∀ x, f (t,x) = 0) :
    Integrable f (timeSpace I) ∧ (∫ z, f z ∂timeSpace I) = 0 := by
  rw [timeSpace_restrict]
  exact ⟨hf.1.restrict,(setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := I ×ˢ (univ : Set Torus)) (f := f) (fun z hz => h₀ z.1 (fun h => hz ⟨h,trivial⟩) z.2)).trans hf.2⟩

theorem SolvesOn.restrict (h : SolvesOn univ u) (I : Set ℝ) : SolvesOn I u :=
  ⟨⟨by rw [timeSpace_restrict]; exact h.local_l2.aestronglyMeasurable.restrict,
    fun K hK _ => h.local_l2.memLp_compact K hK (subset_univ _)⟩,
   fun ψ hψ => restrict_test_integral (h.div_free ψ hψ.to_univ) fun t ht x =>
     Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((hψ.partialX i).outside_time ht x),
   fun φ hφ hd => restrict_test_integral (h.momentum φ hφ.to_univ hd) fun t ht x =>
     Finset.sum_eq_zero fun i _ => by
       simp only [(hφ.linear i).outside_time ht x, mul_zero, zero_add]
       exact Finset.sum_eq_zero fun j _ =>
         mul_eq_zero_of_right _ (((hφ.component i).partialX j).outside_time ht x)⟩

abbrev LocalizedSolver : Prop :=
  ∀ E : ℝ → ℝ, LipEnergy E → ∀ x₀ : Torus, ∀ {c : ℝ}, 0 < c →
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}

theorem interval_solution (h : LocalizedSolver) (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T))
    (x₀ : Torus) (hc : 0 < c) :
    let A := joinedEnergy hT (joinSlope T K E) E
    ∃ u : Velocity, Profile A u ∧ SolvesOn (Ioo 0 T) u ∧ EqOn (energy u) E (Icc 0 T) ∧
      (AtRest (u 0) ↔ E 0 = 0) ∧ IsCompact (timeSupport u) ∧
      (timeSupport u ⊆ Ioo 0 T ↔ VanishesNearEndpoints T E) ∧
      (∀ t ∈ Icc 0 T, 0 < E t → ¬ WeakThree (u t)) ∧
      ∀ t ∈ Icc 0 T, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  intro A
  have hA := joinedEnergy_lipEnergy hT hK
  have he : EqOn A E (Icc 0 T) := joinedEnergy_eq hT _ hE
  obtain ⟨u, hu, hcurl⟩ := h A hA x₀ hc
  exact ⟨u, hu, hu.solves.restrict _, fun _ ht => (hu.energy_eq _).trans (he ht),
    by rw [hu.rest_iff, he (left_mem_Icc.mpr hT)], hu.timeSupport_eq ▸ hA.compact_support,
    hu.timeSupport_eq ▸ joinedEnergy_support_iff hT _ hE,
    fun _ ht hp => hu.not_weakThree _ ((he ht).symm ▸ hp),
    fun _ ht => he ht ▸ hcurl _⟩

theorem interval_subtype_solution (h : LocalizedSolver) (hT : 0 ≤ T)
    {e : Icc 0 T → ℝ} (he : ∀ t, 0 ≤ e t) (hK : LipschitzWith K e) (x₀ : Torus) (hc : 0 < c) :
    ∃ (A : ℝ → ℝ) (u : Velocity), LipEnergy A ∧ (∀ t : Icc 0 T, A t = e t) ∧
      Profile A u ∧ SolvesOn (Ioo 0 T) u ∧
      (∀ t : Icc 0 T, energy u t = e t) ∧
      (AtRest (u 0) ↔ e ⟨0,left_mem_Icc.mpr hT⟩ = 0) ∧ IsCompact (timeSupport u) ∧
      (timeSupport u ⊆ Ioo 0 T ↔
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : Icc 0 T, (t:ℝ) < ε ∨ T-ε < t → e t = 0) ∧
      ∀ t : Icc 0 T, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(e t)} := by
  let E := e ∘ projIcc 0 T hT
  have he' (t : Icc 0 T) : E t = e t := by simp only [E, Function.comp_apply, projIcc_of_mem hT t.property]
  have hE : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun _ _ => he _
  have hK' : LipschitzOnWith K E (Icc 0 T) := by
    simpa only [mul_one] using (hK.comp (LipschitzWith.projIcc hT)).lipschitzOnWith (s := Icc 0 T)
  obtain ⟨u, hu, hsol, hener, hrest, hcompact, hsupp, _, hcurl⟩ :=
    interval_solution h hT hE hK' x₀ hc
  refine ⟨_, u, joinedEnergy_lipEnergy hT hK', fun t => (joinedEnergy_eq hT _ hE t.property).trans (he' t),
    hu, hsol, fun t => (hener t.property).trans (he' t),
    by rw [hrest, he' ⟨0, left_mem_Icc.mpr hT⟩], hcompact,
    hsupp.trans ⟨fun ⟨ε, hε, hz⟩ => ⟨ε, hε, fun t ht => (he' t).symm.trans (hz _ t.property ht)⟩,
      fun ⟨ε, hε, hz⟩ => ⟨ε, hε, fun t ht hn => (he' ⟨t, ht⟩).trans (hz ⟨t, ht⟩ hn)⟩⟩,
    fun t => he' t ▸ hcurl _ t.property⟩

theorem vanishesNearEndpoints_of_velocity (he : EqOn (energy u) E (Icc 0 T))
    (hs : timeSupport u ⊆ Ioo 0 T) : VanishesNearEndpoints T E :=
  vanishesNearEndpoints_of_support he <|
    (closure_mono (s := Function.support (energy u)) (t := {t | ¬ AtRest (u t)})
      fun _ ht hrest => ht <| integral_eq_zero_of_ae (hrest.mono fun _ hx => by simp [hx])).trans hs

theorem compact_interval_iff (h : LocalizedSolver) (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ EqOn (energy u) E (Icc 0 T) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T) ↔ VanishesNearEndpoints T E :=
  ⟨fun ⟨_, _, he, _, hs⟩ => vanishesNearEndpoints_of_velocity he hs,
   fun hv => by
     obtain ⟨u, _, hsol, he, _, hcomp, hs, _⟩ := interval_solution h hT hE hK 0 zero_lt_one
     exact ⟨u, hsol, he, hcomp, hs.mpr hv⟩⟩

theorem zero_initial_iff (h : LocalizedSolver) (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ ContinuousLp 2 u ∧
      EqOn (energy u) E (Icc 0 T) ∧ AtRest (u 0)) ↔ E 0 = 0 :=
  ⟨fun ⟨_, _, hcont, he, hrest⟩ => (he (left_mem_Icc.mpr hT)).symm.trans
      ((energy_eq_zero_iff (by simpa using hcont.memLp 0)).mpr hrest),
   fun hz => by
     obtain ⟨u, hu, hsol, he, hrest, _⟩ := interval_solution h hT hE hK 0 zero_lt_one
     exact ⟨u, hsol, hu.continuous_lp _ (by norm_num) (by norm_num), he, hrest.mpr hz⟩⟩

end

/-!
## Distributional Harmonicity Outside the Vorticity Support

Extends the local curl pairing to the full complement of the vorticity support and commutes
partial derivatives on smooth test functions, requiring only slice integrability and weak
solenoidality without slice differentiability.
-/

section

open scoped ENNReal

variable {u : Velocity} {v : Slice} {K : Set Torus} {ψ : Torus → ℝ} {E : ℝ → ℝ} {t : ℝ}

theorem tsupport_partialX_subset (ψ : Torus → ℝ) (j : Axis) :
    tsupport (∂[j] ψ) ⊆ tsupport ψ :=
  closure_minimal (fun _ hx => by_contra fun h => hx (partialX_of_notMem_tsupport h j))
    (isClosed_tsupport ψ)

theorem integrable_component_test (hv : MemLp v 1 dx) (hψ : SmoothScalar ψ) (i : Axis) :
    Integrable (fun x => v x i * ψ x) dx :=
  (memLp_component hv i).integrable_mul (hψ.memLp ∞)

theorem integral_partialX_sub_test (hv : MemLp v 1 dx) {f g : Torus → ℝ}
    (hf : SmoothScalar f) (hg : SmoothScalar g) (i j : Axis) :
    (∫𝕋 x, v x i * ∂[j] (f-g) x) =
      (∫𝕋 x, v x i * ∂[j] f x) - ∫𝕋 x, v x i * ∂[j] g x := by
  simp only [show ∂[j] (f - g) = ∂[j] f - ∂[j] g from partialX_sub hf hg j, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_component_test hv (hf.partialX j) i)
    (integrable_component_test hv (hg.partialX j) i)

theorem curlOff_of_support (hv : MemLp v 1 dx) (hk : curlSupport v ⊆ K) : CurlOff K v := by
  intro ψ hψ hs i j
  refine smooth_test_of_local (P := fun f => (∫𝕋 x, v x j * ∂[i] f x) = ∫𝕋 x, v x i * ∂[j] f x)
    hψ (by simp [partialX])
    (fun hf hg h₁ h₂ => by rw [integral_partialX_sub_test hv hf hg, integral_partialX_sub_test hv hf hg, h₁, h₂])
    (fun x hx => by
      obtain ⟨U, hU, hx', ht⟩ := not_not.mp (show x ∉ curlSupport v from fun h => hs hx (hk h))
      exact ⟨U, hU, hx', fun f hf hsf => ht f hf hsf i j⟩)

theorem curlOff_iff_support (hv : MemLp v 1 dx) (hk : IsClosed K) :
    CurlOff K v ↔ curlSupport v ⊆ K :=
  ⟨fun h => h.subset hk, curlOff_of_support hv⟩

theorem CurlOff.harmonic (h : CurlOff K v) (hv : MemLp v 1 dx)
    (hd : ∀ f, SmoothScalar f → (∫𝕋 x, ∑ j, v x j * ∂[j] f x) = 0)
    (hψ : SmoothScalar ψ) (hs : tsupport ψ ⊆ Kᶜ) (i : Axis) :
    (∫𝕋 x, v x i * Δₓ ψ x) = 0 := by
  have hz := hd _ (hψ.partialX i)
  simp only [laplacianX, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_component_test hv ((hψ.partialX j).partialX j) i]
  rw [integral_finsetSum _ fun j _ => integrable_component_test hv ((hψ.partialX i).partialX j) j] at hz
  exact (Finset.sum_congr rfl fun j _ => by
    rw [h _ (hψ.partialX j) ((tsupport_partialX_subset ψ j).trans hs) j i, partialX_comm hψ i j]).trans hz

theorem Profile.harmonic_off (h : Profile E u) (hk : curlSupport (u t) ⊆ K)
    (hψ : SmoothScalar ψ) (hs : tsupport ψ ⊆ Kᶜ) (i : Axis) :
    (∫𝕋 x, u t x i * Δₓ ψ x) = 0 := by
  have hv : MemLp (u t) 1 dx := (h.memLp_two t).mono_exponent (by norm_num)
  exact (curlOff_of_support hv hk).harmonic hv (fun _ => h.solenoidal_slice t) hψ hs i

theorem harmonic_localized
    (h : ∀ E : ℝ → ℝ, LipEnergy E → ∀ x₀ : Torus, ∀ {c : ℝ}, 0 < c →
      ∃ u : Velocity, Profile E u ∧
        ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)})
    (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧ ∀ t,
      let K := closure {x | flatDist x x₀ < c * √(E t)}
      curlSupport (u t) ⊆ K ∧ ∀ ψ, SmoothScalar ψ → tsupport ψ ⊆ Kᶜ →
        ∀ i, (∫𝕋 x, u t x i * Δₓ ψ x) = 0 := by
  obtain ⟨u,hu,hcurl⟩ := h E hE x₀ hc
  exact ⟨u,hu,fun t => ⟨hcurl t,fun _ => hu.harmonic_off (hcurl t)⟩⟩

end

/-!
## Space Time Test

Spatial convolution and mixed derivatives of periodic spacetime test functions; the kernel need only be continuous, with all derivatives placed on the test function.
-/

section

open Chart ContinuousLinearMap
open scoped ENNReal ContDiff

variable {I : Set ℝ} {φ : Velocity} {ψ : ℝ → Torus → ℝ}

/-! Spatial convolution of a spacetime test function against a continuous torus kernel `K`. -/
theorem Test.spaceConvolution {K : Torus → ℝ} (h : Test I ψ) (hK : Continuous K) :
    Test I (fun t x => ∫𝕋 y, K y * ψ t (x-y)) := by
  obtain ⟨hf,A,hA,hI,hz⟩ := h
  refine ⟨?_,A,hA,hI,fun t ht x => by simp [hz t ht]⟩
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)
  let G : Torus → Vec × ℝ := fun y => (rep y, K y)
  let S := Metric.closedBall (0:Vec) 1 ×ˢ range K
  have hm : Measurable G := rep_emb.measurable.prodMk hK.measurable
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_range hK)
  have hs' : G ⁻¹' S = univ := eq_univ_of_forall fun y =>
    ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using cube_norm_le (rep_mem y),
      mem_range_self y⟩
  let F : (ℝ × (Axis → ℝ)) → (Vec × ℝ) → ℝ :=
    fun z p => p.2 * ψ z.1 (project (z.2 - L p.1))
  have hc : ContDiff ℝ ∞ (Function.uncurry F) := by
    have hp : ContDiff ℝ ∞
        (fun q : (ℝ × (Axis → ℝ)) × (Vec × ℝ) => (q.1.1,q.1.2 - L q.2.1)) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).sub
        (L.contDiff.comp (contDiff_fst.comp contDiff_snd)))
    exact (contDiff_snd.comp contDiff_snd).mul (hf.comp hp)
  have he (z : ℝ × (Axis → ℝ)) :
      (∫ y, K y * ψ z.1 (project z.2-y) ∂dx) = ∫ p in S, F z p ∂dx.map G := by
    have hF : Continuous (F z) := hc.continuous.comp (continuous_const.prodMk continuous_id)
    rw [Measure.restrict_map hm hs.measurableSet,hs',Measure.restrict_univ,
      integral_map hm.aemeasurable hF.aestronglyMeasurable]
    have hp (y : Torus) : project (z.2 - L (rep y)) = project z.2 - y := by
      change wrap (WithLp.toLp 2 z.2 - rep y) = project z.2 - y
      rw [wrap_sub,wrap_rep]
      rfl
    simp only [F,G,hp]
  rw [funext he]
  exact ContDiff.parametric_integral (μ := dx.map G) (f := F) hs Subset.rfl
    (measure_ne_top _ _) hc

theorem Test.gradientX (h : Test I ψ) : Test I (fun t => Fourier.gradientX (ψ t)) := by
  obtain ⟨A, hA, hI, hz⟩ := h.compact_time
  exact ⟨(contDiff_piLp 2).mpr fun i => (h.partialX i).smooth, A, hA, hI, fun t ht x => by
    ext i; simp [Fourier.gradientX, CriticalNS.partialX, hz t ht]⟩

theorem Test.divergenceX (h : Test I φ) : Test I (fun t => Fourier.divergenceX (φ t)) := by
  change Test I (fun t x => ∑ i : Fin 3, CriticalNS.partialX i (fun y => φ t y i) x)
  simp only [Fin.sum_univ_three]
  exact (((h.component 0).partialX 0).add ((h.component 1).partialX 1)).add ((h.component 2).partialX 2)

theorem Test.sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → Torus → F} (hf : Test I f) (hg : Test I g) :
    Test I (fun t x => f t x - g t x) := by
  obtain ⟨hf, A, ha, hi, hf₀⟩ := hf; obtain ⟨hg, B, hb, hj, hg₀⟩ := hg
  exact ⟨hf.sub hg, A ∪ B, ha.union hb, union_subset hi hj, fun t ht x => by
    rw [hf₀ t (fun h => ht (.inl h)), hg₀ t (fun h => ht (.inr h)), sub_self]⟩

theorem smooth_line_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (h : ContDiff ℝ ∞ f) (x v w : X) :
    deriv (fun s : ℝ => deriv (fun r : ℝ => f (x + s • v + r • w)) 0) 0 =
      deriv (fun r : ℝ => deriv (fun s : ℝ => f (x + r • w + s • v)) 0) 0 := by
  have hd := h.differentiable (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (show ContDiff ℝ ∞ (fderiv ℝ f) from h.fderiv_right (by simp)).differentiable (by simp) x
  have he (u z : X) : deriv (fun s : ℝ => deriv (fun r : ℝ => f (x + s • u + r • z)) 0) 0 =
      fderiv ℝ (fderiv ℝ f) x u z := by
    change lineDeriv ℝ (fun y => lineDeriv ℝ f y z) x u = _
    simp_rw [hd.differentiableAt.lineDeriv_eq_fderiv]
    rw [(hD.clm_apply (differentiableAt_const z)).lineDeriv_eq_fderiv,
      fderiv_clm_apply hD (differentiableAt_const z)]
    simp
  rw [he, he]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem Test.mixed (h : Test I ψ) (t : ℝ) (x : Torus) (i : Axis) :
    deriv (fun s => ∂[i] (ψ s) x) t =
      ∂[i] (fun y => deriv (fun s => ψ s y) t) x := by
  obtain ⟨y, rfl⟩ := project_surjective x
  have he := smooth_line_comm h.smooth (t, y) (1, 0) (0, Pi.single i 1)
  have hd (f : ℝ → ℝ) : deriv (fun s => f (t + s)) 0 = deriv f t := by
    simpa using deriv_comp_const_add f t 0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
    smul_eq_mul, mul_one, mul_zero, single_direction, project_add] at he
  simp only [show ∀ z : Torus, deriv (fun s => ψ (t + s) z) 0 = deriv (fun s => ψ s z) t
    from fun z => hd (fun s => ψ s z)] at he
  rwa [← hd (fun s => ∂[i] (ψ s) (project y))]

theorem Test.timeDifferentiable (h : Test I ψ) (x : Torus) :
    Differentiable ℝ (fun t => ψ t x) := by
  obtain ⟨y, rfl⟩ := project_surjective x
  exact (h.smooth.comp (f := fun t => (t, y)) (contDiff_id.prodMk contDiff_const)).differentiable
    (by simp)

theorem Test.poisson (h : Test I ψ) : Test I (fun t => solvePoisson (ψ t)) := by
  simp_rw [show ∀ t : ℝ, solvePoisson (ψ t) = fun x => ∫𝕋 y, biharmonicKernel y * Δₓ (ψ t) (x - y)
    from fun t => funext (solvePoisson_kernel (h.smoothScalar t))]
  exact h.laplacianX.spaceConvolution continuous_biharmonicKernel

/-- Helmholtz–Leray solenoidal projection of a spacetime test field, preserving its spatial mean. -/
theorem Test.solenoidalPart (h : Test I φ) :
    let v := fun t => φ t - Fourier.gradientX (solvePoisson (Fourier.divergenceX (φ t)))
    Test I v ∧ SolenoidalTest v :=
  ⟨h.sub h.divergenceX.poisson.gradientX, fun t x => by
    have hs := h.smoothSlice t
    have hd := smooth_divergenceX hs
    change Fourier.divergenceX (φ t - Fourier.gradientX (solvePoisson _)) x = 0
    rw [divergenceX_sub hs (smooth_gradientX (smooth_solvePoisson hd)),
      divergenceX_gradientX, laplacianX_solvePoisson hd, integral_divergenceX hs]
    simp only [sub_zero, sub_self]⟩

end

/-!
## Pressure Equation

Recovery of the normalized distributional pressure in spacetime. Since `solvePoisson` inverts
`Δ`, the scalar pressure pairing carries a minus sign; only `LocalL2` regularity is required.
-/

section

open scoped ContDiff

variable {I : Set ℝ} {u φ v : Velocity} {ψ : ℝ → Torus → ℝ}

@[expose] def doubleDivPair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  ∑ i, ∑ j, u z.1 z.2 i * u z.1 z.2 j * ∂[j] (∂[i] (ψ z.1)) z.2

@[expose] def pressurePair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  -doubleDivPair u (fun t => solvePoisson (ψ t)) z

@[expose] def pressure (I : Set ℝ) (u : Velocity) (ψ : ℝ → Torus → ℝ) : ℝ :=
  ∫ z, pressurePair u ψ z ∂timeSpace I

theorem LocalL2.integrable_doubleDivPair (hu : LocalL2 I u) (h : Test I ψ) :
    Integrable (doubleDivPair u ψ) (timeSpace I) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    hu.productTest i j ((h.partialX i).partialX j)

theorem LocalL2.integrable_pressurePair (hu : LocalL2 I u) (h : Test I ψ) :
    Integrable (pressurePair u ψ) (timeSpace I) :=
  (hu.integrable_doubleDivPair h.poisson).neg

theorem laplacianX_sub {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) :
    Δₓ (fun x => f x - g x) = fun x => Δₓ f x - Δₓ g x := by
  funext x
  simp only [laplacianX,partialX_sub hf hg,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => congrFun (partialX_sub (hf.partialX j) (hg.partialX j) j) x

theorem momentumPair_sub (u : Velocity) (h : Test I φ) (hv : Test I v) (z : ℝ × Torus) :
    momentumPair u (fun t => φ t - v t) z = momentumPair u φ z - momentumPair u v z := by
  simp only [momentumPair,Pi.sub_apply,PiLp.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf := h.smoothSlice z.1 i
  have hg := hv.smoothSlice z.1 i
  rw [deriv_fun_sub ((h.component i).timeDifferentiable z.2 z.1)
      ((hv.component i).timeDifferentiable z.2 z.1),laplacianX_sub hf hg]
  simp only [partialX_sub hf hg,mul_sub,Finset.sum_sub_distrib]
  ring

theorem momentumPair_gradient (u : Velocity) (h : Test I ψ) (z : ℝ × Torus) :
    momentumPair u (fun t => gradientX (ψ t)) z =
      divPair u (fun t x => deriv (fun s => ψ s x) t + Δₓ (ψ t) x) z +
      doubleDivPair u ψ z := by
  unfold momentumPair divPair doubleDivPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := h.smoothScalar z.1
  have ha := congrFun (partialX_add (h.timeDeriv.smoothScalar z.1) (smooth_laplacianX hs) i) z.2
  simp only [Pi.add_apply] at ha
  simp only [gradientX, WithLp.ofLp_toLp, h.mixed, HarmonicMean.laplacian_partial hs]
  rw [← ha]; rfl

theorem SolvesOn.integral_momentumPair_gradient (hu : SolvesOn I u) (h : Test I ψ) :
    (∫ z, momentumPair u (fun t => gradientX (ψ t)) z ∂timeSpace I) =
      ∫ z, doubleDivPair u ψ z ∂timeSpace I := by
  obtain ⟨hd, he⟩ := hu.div_free _ (h.timeDeriv.add h.laplacianX)
  simp_rw [momentumPair_gradient u h]
  rw [integral_add hd (hu.local_l2.integrable_doubleDivPair h), he, zero_add]

theorem SolvesOn.with_pressure (hu : SolvesOn I u) (h : Test I φ) :
    Integrable (momentumPair u φ) (timeSpace I) ∧
    Integrable (pressurePair u (fun t => divergenceX (φ t))) (timeSpace I) ∧
    (∫ z, momentumPair u φ z ∂timeSpace I) + pressure I u (fun t => divergenceX (φ t)) = 0 := by
  have hi := hu.local_l2.integrable_momentumPair h
  refine ⟨hi, hu.local_l2.integrable_pressurePair h.divergenceX, ?_⟩
  have hp := h.divergenceX.poisson
  obtain ⟨ht, hs⟩ := h.solenoidalPart
  have he := (hu.momentum _ ht hs).2
  simp_rw [momentumPair_sub u h hp.gradientX] at he
  rw [integral_sub hi (hu.local_l2.integrable_momentumPair hp.gradientX),
    hu.integral_momentumPair_gradient hp] at he
  simpa only [pressure, pressurePair, integral_neg, ← sub_eq_add_neg] using he

/-! Pressure normalization: `pressure` vanishes on spatially constant test functions `c(t)`. -/
theorem pressure_const (I : Set ℝ) (u : Velocity) (c : ℝ → ℝ) :
    pressure I u (fun t _ => c t) = 0 := by
  have he (t : ℝ) (x : Torus) : solvePoisson (fun _ => c t) x = 0 := by
    rw [solvePoisson_kernel (show SmoothScalar (fun _ => c t) from contDiff_const)]
    simp [laplacianX, partialX]
  simp [pressure, pressurePair, doubleDivPair, partialX, he]

/-- Distributional Poisson equation `-Δπ = div div (u ⊗ u)`. -/
theorem pressure_laplacianX (u : Velocity) (h : Test I ψ) :
    pressure I u (fun t => Δₓ (ψ t)) =
      -(∫ z, doubleDivPair u ψ z ∂timeSpace I) := by
  simp only [pressure, pressurePair, doubleDivPair, solvePoisson_laplacianX (h.smoothScalar _),
    partialX_sub_const, integral_neg]

/-- Equivalence between the pressure-explicit weak formulation on all test fields and the solenoidal-test formulation. -/
theorem solvesOn_iff_pressure :
    SolvesOn I u ↔ LocalL2 I u ∧
      (∀ ψ : ℝ → Torus → ℝ, Test I ψ → (∫ z, divPair u ψ z ∂timeSpace I) = 0) ∧
      (∀ φ : Velocity, Test I φ →
        (∫ z, momentumPair u φ z ∂timeSpace I) + pressure I u (fun t => divergenceX (φ t)) = 0) :=
  ⟨fun h => ⟨h.local_l2, fun _ hψ => (h.div_free _ hψ).2, fun _ hφ => (h.with_pressure hφ).2.2⟩,
   fun ⟨hu, hd, hp⟩ => solvesOn_iff.mpr ⟨hu, hd, fun φ hφ hs => by
     have hm := hp φ hφ
     rwa [show (fun t => divergenceX (φ t)) = fun _ _ => (0 : ℝ) from funext fun t => funext (hs t),
       pressure_const, add_zero] at hm⟩⟩

/-- Uniqueness of the distributional pressure under spatial-mean normalization and the Poisson equation. -/
theorem pressure_unique
    (p : (ℝ → Torus → ℝ) → ℝ)
    (hsub : ∀ f g, Test I f → Test I g → p (fun t x => f t x - g t x) = p f - p g)
    (hz : ∀ c : ℝ → ℝ, Test I (fun t _ => c t) → p (fun t _ => c t) = 0)
    (he : ∀ f, Test I f → p (fun t => Δₓ (f t)) =
      -(∫ z, doubleDivPair u f z ∂timeSpace I)) (h : Test I ψ) :
    p ψ = pressure I u ψ := by
  have hm : Test I (fun t _ => ∫𝕋 y, ψ t y) := by
    simpa only [laplacianX_solvePoisson (h.smoothScalar _), sub_sub_cancel] using
      h.sub h.poisson.laplacianX
  have hp := he _ h.poisson
  simp only [laplacianX_solvePoisson (h.smoothScalar _)] at hp
  rw [hsub _ _ h hm, hz _ hm, sub_zero] at hp
  simpa only [pressure, pressurePair, integral_neg] using hp

end

/-!
## Pressure Distribution

Linearity and continuity of the distributional pressure on fixed compact time sets, using only fourth-order spatial derivatives of the test function.
-/

section

variable {I K : Set ℝ} {u : Velocity} {ψ η : ℝ → Torus → ℝ} {A : ℝ}

theorem pressure_sub (hu : LocalL2 I u) (hf : Test I ψ) (hg : Test I η) :
    pressure I u (fun t x => ψ t x - η t x) = pressure I u ψ - pressure I u η := by
  unfold pressure
  rw [← integral_sub (hu.integrable_pressurePair hf) (hu.integrable_pressurePair hg)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have ha := smooth_solvePoisson (hf.smoothScalar z.1)
  have hb := smooth_solvePoisson (hg.smoothScalar z.1)
  simp only [pressurePair,doubleDivPair,solvePoisson_sub (hf.smoothScalar z.1) (hg.smoothScalar z.1),
    partialX_sub ha hb,partialX_sub (ha.partialX _) (hb.partialX _),mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem pressure_add (hu : LocalL2 I u) (hf : Test I ψ) (hg : Test I η) :
    pressure I u (fun t x => ψ t x + η t x) = pressure I u ψ + pressure I u η := by
  have he := pressure_sub hu (hf.add hg) hg
  simp only [add_sub_cancel_right] at he
  exact sub_eq_iff_eq_add.mp he.symm

theorem pressure_const_mul (u : Velocity) (hf : Test I ψ) (c : ℝ) :
    pressure I u (fun t x => c * ψ t x) = c * pressure I u ψ := by
  unfold pressure
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have ha := smooth_solvePoisson (hf.smoothScalar z.1)
  simp only [pressurePair, doubleDivPair, solvePoisson_const_mul (hf.smoothScalar z.1),
    partialX_const_mul ha, partialX_const_mul (ha.partialX _), mul_neg, Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-- Pointwise pressure pairing estimate; the factor `3` comes from comparing `ℓ¹` and `ℓ²` norms in `ℝ³`. -/
theorem pressurePair_abs (u : Velocity) {t : ℝ} (h : SmoothScalar (ψ t)) (hA : 0 ≤ A)
    (hb : ∀ i j y, |Δₓ (∂[j] (∂[i] (ψ t))) y| ≤ A) (x : Torus) :
    |pressurePair u ψ (t,x)| ≤ (3 * ((π ^ 2)⁻¹)^2 * 25 * A) * ‖u t x‖ ^ 2 := by
  let v := u t x
  let C := ((π ^ 2)⁻¹) ^ 2 * 25 * A
  have hv : (∑ i, |v i|) ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Axis, Real.norm_eq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Axis => (1 : ℝ)) (fun i => ‖v i‖)
  simp only [pressurePair, doubleDivPair, abs_neg]
  calc
    |∑ i, ∑ j, v i * v j * ∂[j] (∂[i] (solvePoisson (ψ t))) x|
      ≤ ∑ i, |∑ j, v i * v j * ∂[j] (∂[i] (solvePoisson (ψ t))) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i| * |v j| * C :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (solvePoisson_hessian_abs h i j (hb i j) x) (by positivity)
    _ = (∑ i, |v i|) ^ 2 * C := by simp only [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ (3 * ‖v‖ ^ 2) * C := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by unfold C v; ring

theorem pressure_restrict (u : Velocity) (hk : MeasurableSet K) (hi : K ⊆ I)
    (hz : ∀ t ∉ K, ∀ x, ψ t x = 0) :
    pressure I u ψ = pressure K u ψ := by
  let S := K ×ˢ (univ : Set Torus)
  have he : timeSpace K = (timeSpace I).restrict S := by
    unfold timeSpace S
    rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hk, inter_eq_left.mpr hi]
  rw [pressure, pressure, he, ← integral_indicator (hk.prod MeasurableSet.univ)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : z.1 ∈ K
  · exact (indicator_of_mem (show z ∈ S from ⟨h, trivial⟩) _).symm
  · rw [indicator_of_notMem (show z ∉ S from fun h' => h h'.1)]
    simp [pressurePair, doubleDivPair, show ψ z.1 = 0 from funext (hz z.1 h), solvePoisson_zero, partialX]

/-- On a fixed compact time set `K ⊆ I`, the pressure pairing is bounded by the local kinetic energy and the fourth-order spatial derivative bound `A`. -/
theorem LocalL2.pressure_abs (hu : LocalL2 I u) (h : Test I ψ) (hk : IsCompact K)
    (hi : K ⊆ I) (hz : ∀ t ∉ K, ∀ x, ψ t x = 0) (hA : 0 ≤ A)
    (hb : ∀ t ∈ K, ∀ i j y, |Δₓ (∂[j] (∂[i] (ψ t))) y| ≤ A) :
    |pressure I u ψ| ≤
      (3 * ((π ^ 2)⁻¹)^2 * 25 * A) * ∫ z, ‖u z.1 z.2‖ ^ 2 ∂timeSpace K := by
  have hL := hu.memLp_compact K hk hi
  have hint := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  rw [pressure_restrict u hk.measurableSet hi hz,pressure,← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hk.measurableSet)]
    with z ht
  rw [Real.norm_eq_abs]
  exact pressurePair_abs u (h.smoothScalar z.1) hA (hb _ ht) _

end

end CriticalNS
