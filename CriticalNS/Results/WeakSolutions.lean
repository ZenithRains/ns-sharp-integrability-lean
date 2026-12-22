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

section Shard_DampedBumpExample

/-! Prescribed-energy examples following Theorem 1.1, with zero sets at the closed endpoints and temporal support equal to the closure of the nonvanishing set. -/

namespace CriticalNS

open MeasureTheory Set
open scoped ContDiff

@[expose] def exampleEnergy (T t : ℝ) := expNegInvGlue (1-(4*t/T-2)^2)

theorem exampleEnergy_formula (T t : ℝ) :
    exampleEnergy T t = if |4*t/T-2| < 1 then Real.exp (-1/(1-(4*t/T-2)^2)) else 0 := by
  simp only [exampleEnergy,expNegInvGlue,← sq_lt_one_iff_abs_lt_one]
  by_cases h : (4*t/T-2)^2 < 1
  · rw [ite_eq_right (by linarith),ite_eq_left h,neg_div,one_div]
  rw [ite_eq_left (by linarith),ite_eq_right h]

theorem exampleEnergy_nonneg (T t : ℝ) : 0 ≤ exampleEnergy T t := expNegInvGlue.nonneg _

theorem exampleEnergy_smooth (T : ℝ) : ContDiff ℝ ∞ (exampleEnergy T) := by
  refine (expNegInvGlue.contDiff (n := ⊤)).comp (f := fun t : ℝ => 1-(4*t/T-2)^2) ?_
  exact contDiff_const.sub ((((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const).pow 2)

variable {T : ℝ}

theorem exampleEnergy_support (hT : 0 < T) :
    Function.support (exampleEnergy T) = Ioo (T/4) (3*T/4) := by
  ext t
  simp only [Function.mem_support,exampleEnergy,ne_eq,expNegInvGlue.zero_iff_nonpos,not_le,
    sub_pos,sq_lt_one_iff_abs_lt_one,abs_lt,mem_Ioo]
  rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hT,div_lt_iff₀ hT]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem exampleEnergy_tsupport (hT : 0 < T) :
    tsupport (exampleEnergy T) = Icc (T/4) (3*T/4) := by
  rw [tsupport,exampleEnergy_support hT,closure_Ioo (by linarith : T/4 ≠ 3*T/4)]

theorem exampleEnergy_midpoint (hT : 0 < T) : exampleEnergy T (T/2) = Real.exp (-1) := by
  rw [exampleEnergy,show 4*(T/2)/T-2 = 0 by field_simp; ring]
  norm_num [expNegInvGlue]

theorem bump_example
    (h : ∀ E : ℝ → ℝ, (∀ t, 0 ≤ E t) → ContDiff ℝ ∞ E → HasCompactSupport E →
      ∃ u : Velocity, Profile E u)
    (hT : 0 < T) :
    ∃ u : Velocity, Profile (exampleEnergy T) u ∧ AtRest (u 0) ∧
      energy u (T/2) = Real.exp (-1) ∧ timeSupport u = Icc (T/4) (3*T/4) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T := by
  have hK : HasCompactSupport (exampleEnergy T) := by
    rw [HasCompactSupport,exampleEnergy_tsupport hT]
    exact isCompact_Icc
  obtain ⟨u,hu⟩ := h _ (exampleEnergy_nonneg T) (exampleEnergy_smooth T) hK
  have hs := hu.timeSupport_eq.trans (exampleEnergy_tsupport hT)
  refine ⟨u,hu,(hu.rest_iff 0).mpr ?_,(hu.energy_eq _).trans (exampleEnergy_midpoint hT),hs,?_⟩
  · apply Function.notMem_support.mp
    rw [exampleEnergy_support hT]
    exact fun h => (show 0 ≤ T/4 by linarith).not_gt h.1
  rw [hs]
  exact ⟨isCompact_Icc,(Icc_subset_Ioo_iff (by linarith : T/4 ≤ 3*T/4)).mpr
    ⟨by linarith,by linarith⟩⟩

end CriticalNS

end Shard_DampedBumpExample

section Shard_DampedIntervalEnergy

/-!
# Linear Extension of Closed-Interval Energies

Both sides decay linearly with slope `L`; taking `L` to be the maximum of the original Lipschitz
constant and the two endpoint values guarantees vanishing outside `[-1, T + 1]`, allowing simple
zeros at the endpoints.
-/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped Topology NNReal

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
  have he (s t : ℝ) (hst : s ≤ t) :
      dist (p s) (p t) + dist (s-p s) (t-p t) = dist s t := by
    have hp : p s ≤ p t := monotone_projIcc hT hst
    have h₁ : dist (p s) (p t) ≤ dist s t := by
      simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq,p] using (LipschitzWith.projIcc hT).dist_le_mul s t
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hp),Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hst)] at h₁
    simp only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hp),
      abs_of_nonpos (show s-p s - (t-p t) ≤ 0 by linarith),abs_of_nonpos (sub_nonpos.mpr hst)]
    ring
  rcases le_total x y with h | h
  · exact he x y h
  rw [dist_comm (p x),dist_comm (x-p x),dist_comm x]
  exact he y x h

theorem joinedEnergy_lipschitz (hT : 0 ≤ T) (hK : LipschitzOnWith K E (Icc 0 T))
    (hKL : K ≤ L) : LipschitzWith L (joinedEnergy hT L E) := by
  let p := fun t : ℝ => (projIcc 0 T hT t : ℝ)
  have hi (t : ℝ) : p t ∈ Icc 0 T := (projIcc 0 T hT t).property
  have hs : LipschitzWith L (fun t : ℝ => E (p t) - L * |t-p t|) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    have h₁ := (hK.dist_le_mul _ (hi x) _ (hi y)).trans
      (mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ L from hKL) (dist_nonneg))
    have h₂ : dist ((L:ℝ) * |x-p x|) ((L:ℝ) * |y-p y|) ≤ L * dist (x-p x) (y-p y) := by
      rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg L.coe_nonneg,Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) L.coe_nonneg
    exact (add_le_add h₁ h₂).trans_eq (by rw [← mul_add,show dist (p x) (p y) +
      dist (x-p x) (y-p y) = dist x y from split_clamped_distance hT x y])
  exact ((LipschitzWith.const (0:ℝ)).max hs).weaken (max_le (show 0 ≤ L from bot_le) le_rfl)

theorem joinSlope_left (T : ℝ) (K : ℝ≥0) (E : ℝ → ℝ) : E 0 ≤ (joinSlope T K E : ℝ) := by
  simp only [joinSlope,NNReal.coe_max]
  exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem joinSlope_right (T : ℝ) (K : ℝ≥0) (E : ℝ → ℝ) : E T ≤ (joinSlope T K E : ℝ) := by
  simp only [joinSlope,NNReal.coe_max]
  exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem joinedEnergy_support (hT : 0 ≤ T) (h₀ : E 0 ≤ L) (h₁ : E T ≤ L) :
    Function.support (joinedEnergy hT L E) ⊆ Ioo (-1) (T+1) := by
  intro t ht
  constructor
  · by_contra! hh
    refine ht ?_
    rw [joinedEnergy_left hT L E (by linarith),max_eq_left]
    linarith [mul_le_mul_of_nonneg_left hh L.coe_nonneg]
  by_contra! hh
  refine ht ?_
  rw [joinedEnergy_right hT L E (by linarith),max_eq_left]
  linarith [mul_le_mul_of_nonneg_left (show 1 ≤ t-T by linarith) L.coe_nonneg]

theorem joinedEnergy_lipEnergy (hT : 0 ≤ T) (hK : LipschitzOnWith K E (Icc 0 T)) :
    LipEnergy (joinedEnergy hT (joinSlope T K E) E) :=
  ⟨joinedEnergy_nonneg _ _ _,HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((joinedEnergy_support hT (joinSlope_left T K E) (joinSlope_right T K E)).trans
      Ioo_subset_Icc_self),⟨_,joinedEnergy_lipschitz hT hK (le_max_left _ _)⟩⟩

/-- Energy profile `E` vanishing in an open collar inside `[0, T]` near both endpoints `0` and `T`. -/
@[expose] def VanishesNearEndpoints (T : ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 T, t < ε ∨ T-ε < t → E t = 0

theorem vanishesNearEndpoints_of_support {F : ℝ → ℝ} (he : EqOn F E (Icc 0 T))
    (hs : tsupport F ⊆ Ioo 0 T) : VanishesNearEndpoints T E := by
  have h₀ : (0:ℝ) ∉ tsupport F := fun h => lt_irrefl _ (hs h).1
  have h₁ : T ∉ tsupport F := fun h => lt_irrefl _ (hs h).2
  obtain ⟨a,ha,hf⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp h₀)
  obtain ⟨b,hb,hg⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp h₁)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t ht h
  rw [← he ht]
  rcases h with hl | hr
  · exact hf (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact hl.trans_le (min_le_left _ _))
  exact hg (by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [min_le_right a b])

theorem VanishesNearEndpoints.support (h : VanishesNearEndpoints T E)
    (hT : 0 ≤ T) (L : ℝ≥0) :
    tsupport (joinedEnergy hT L E) ⊆ Ioo 0 T := by
  obtain ⟨ε,hε,h⟩ := h
  have h₀ := h 0 (left_mem_Icc.mpr hT) (.inl hε)
  have h₁ := h T (right_mem_Icc.mpr hT) (.inr (sub_lt_self T hε))
  have hs : Function.support (joinedEnergy hT L E) ⊆ Icc ε (T-ε) := by
    intro t ht
    have hi : t ∈ Icc 0 T := by
      constructor
      · by_contra! hn
        refine ht ?_
        rw [joinedEnergy_left hT L E hn.le,h₀,zero_add,
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos L.coe_nonneg hn.le)]
      by_contra! hn
      refine ht ?_
      rw [joinedEnergy_right hT L E hn.le,h₁,max_eq_left
        (sub_nonpos.mpr (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hn.le)))]
    by_contra hn
    have he : t < ε ∨ T-ε < t := by
      by_cases hl : t < ε
      · exact .inl hl
      exact .inr (lt_of_not_ge (fun hr => hn ⟨le_of_not_gt hl,hr⟩))
    refine ht ?_
    simp only [joinedEnergy,projIcc_of_mem hT hi,h t hi he,sub_self,abs_zero,mul_zero,max_self]
  exact (closure_minimal hs isClosed_Icc).trans
    (fun t ht => ⟨hε.trans_le ht.1,ht.2.trans_lt (sub_lt_self T hε)⟩)

theorem joinedEnergy_support_iff (hT : 0 ≤ T) (L : ℝ≥0) (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) :
    tsupport (joinedEnergy hT L E) ⊆ Ioo 0 T ↔ VanishesNearEndpoints T E :=
  ⟨vanishesNearEndpoints_of_support (joinedEnergy_eq hT L hE),fun h => h.support hT L⟩

end CriticalNS

end Shard_DampedIntervalEnergy

section Shard_DampedTestCover

/-!
# From Locally Compactly Supported Tests to Arbitrary Open Sets

Successively subtracting smooth cutoffs on neighborhoods reduces the remaining support to a
smaller finite cover without passing distributions across coordinate charts.
-/

namespace CriticalNS

open MeasureTheory Set Filter Fourier
open scoped Topology ContDiff

variable {f : Torus → ℝ} {U : Set Torus} {x : Torus}

/-! Existence of a smooth torus cutoff supported in `U` and identically `1` on a smaller open neighborhood `V` of `x`. -/
theorem torus_cutoff_in (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (V : Set Torus) (χ : Torus → ℝ), IsOpen V ∧ x ∈ V ∧ SmoothScalar χ ∧
      tsupport χ ⊆ U ∧ ∀ y ∈ V, χ y = 1 := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r := min (δ/3) (1/8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hs : (r+r)/1 < 1/2 := by linarith [show r ≤ 1/8 from min_le_right _ _]
  let χ := fun y : Torus => Radial.cutoff 1 r r (y-x)
  have he (y : Torus) : flatDist (y-x) 0 = flatDist y x := by
    simpa only [sub_self] using flatDist_sub y x x
  refine ⟨{y | flatDist y x < r},χ,isOpen_lt (continuous_flatDist x) continuous_const,?_,?_,?_,?_⟩
  · exact (flatDist_self x).trans_lt hr
  · simpa only [χ,sub_eq_add_neg] using smooth_translate (Radial.cutoff_smooth zero_lt_one hr hr hs) (-x)
  · have ht : Function.support χ ⊆ {y | flatDist y x ≤ r+r} := by
      intro y hy
      by_contra hn
      apply hy
      exact Radial.cutoff_zero hr (by rw [one_mul,he]; exact le_of_not_ge hn)
    refine (closure_minimal ht (isClosed_le (continuous_flatDist x) continuous_const)).trans ?_
    intro y hy
    exact hball ((dist_pi_lt_iff hδ).mpr fun i => ((dist_le_flatDist y x i).trans hy).trans_lt
      (by linarith [show r ≤ δ/3 from min_le_left _ _]))
  intro y hy
  exact Radial.cutoff_one hr (by rw [one_mul,he]; exact le_of_lt hy)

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
    have hh : tsupport f = ∅ := eq_empty_of_subset_empty (by simpa using h)
    rw [tsupport_eq_empty_iff.mp hh]
    exact hzero
  | @insert i s hi ih =>
    let f₁ := fun x => χ i x * f x
    let f₂ := fun x => (χ i x - 1) * f x
    have h₁ : SmoothScalar f₁ := ContDiff.mul (hχ i) hf
    have h₂ : SmoothScalar f₂ := ContDiff.mul (ContDiff.sub (hχ i) contDiff_const) hf
    have hcover : tsupport f₂ ⊆ ⋃ j ∈ s, V j := by
      intro y hy
      have hf' : y ∈ tsupport f :=
        tsupport_mul_subset_right (f := fun x => χ i x - 1) (g := f) hy
      obtain ⟨j,hj,hVj⟩ := mem_iUnion₂.mp (h hf')
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exfalso
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
        filter_upwards [(hV j).eventually_mem hVj] with z hz
        simp only [f₂,hone j z hz,sub_self,zero_mul,Pi.zero_apply]
      exact mem_iUnion₂.mpr ⟨j,hj,hVj⟩
    have hp := hsub h₁ h₂ (hloc i _ h₁ tsupport_mul_subset_left) (ih h₂ hcover)
    have he : f₁-f₂ = f := by funext x; simp only [Pi.sub_apply,f₁,f₂]; ring
    exact he ▸ hp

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

end CriticalNS

end Shard_DampedTestCover

section Shard_PoissonTestKernel

/-! On the 3-torus, `Δ⁻¹` has an absolutely summable symbol; applying this continuous kernel to
`Δψ` handles all spacetime pressure tests without differentiating the kernel. -/

namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus
open scoped Real Topology ContDiff ComplexConjugate

variable {f : Torus → ℝ} {m : (Axis → ℤ) → ℂ}

theorem scalar_eq_integral_of_summable (hm : Summable m) (hc : ∀ k, m (-k) = conj (m k))
    (hf : Integrable f dx) (x : Torus) :
    scalarMultiplier m f x = ∫ y, kernel m (x-y) * f y ∂dx := by
  let F := fun (k : Axis → ℤ) y => (m k * mFourier k x) * ((f y : ℂ) * mFourier (-k) y)
  have hi (k) : Integrable (F k) dx := (integrable_mul_mFourier hf (-k)).const_mul _
  have hs : Summable (fun k => ∫ y, ‖F k y‖ ∂dx) := by
    simpa only [F,norm_mul,norm_mFourier_apply,mul_one,integral_const_mul] using
      hm.norm.mul_right (∫ y, ‖(f y : ℂ)‖ ∂dx)
  have he (y) : ((kernel m (x-y) * f y : ℝ) : ℂ) = ∑' k, F k y := by
    rw [Complex.ofReal_mul,kernel,ofReal_realSynthesis hc,synthesis,← tsum_mul_right]
    refine tsum_congr fun k => ?_
    unfold F
    rw [mFourier_sub]
    ring
  have ha : ∀ k, (m (-k) * mFourierCoeff (fun x => (f x : ℂ)) (-k)) =
      conj (m k * mFourierCoeff (fun x => (f x : ℂ)) k) :=
    fun k => by rw [hc,mFourierCoeff_real_neg,map_mul]
  apply Complex.ofReal_inj.mp
  rw [scalarMultiplier,ofReal_realSynthesis ha,← integral_complex_ofReal]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs,synthesis]
  refine tsum_congr fun k => ?_
  rw [mFourierCoeff_eq_integral_dx]
  unfold F
  rw [integral_const_mul]
  ring

theorem poisson_sq_bound (k : Axis → ℤ) :
    ‖poissonSymbol k ^ 2‖ ≤ ((π ^ 2)⁻¹)^2 * (1 / (1 + ‖k‖) ^ 4) := by
  have h := pow_le_pow_left₀ (by positivity) (weighted_poissonSymbol_le k) 2
  rw [mul_pow,← pow_mul,mul_comm] at h
  rw [norm_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact h

theorem summable_poisson_sq : Summable (fun k => poissonSymbol k ^ 2) :=
  Summable.of_norm_bounded (summable_inv_pow_four.mul_left (((π:ℝ)^2)⁻¹^2)) poisson_sq_bound

@[expose] def biharmonicKernel := kernel (fun k => poissonSymbol k ^ 2)

theorem continuous_biharmonicKernel : Continuous biharmonicKernel :=
  Complex.continuous_re.comp (continuous_synthesis summable_poisson_sq)

theorem biharmonicKernel_bound (x : Torus) :
    |biharmonicKernel x| ≤ ((π ^ 2)⁻¹)^2 * 25 := by
  have h : ∀ k, poissonSymbol (-k)^2 = conj (poissonSymbol k^2) :=
    fun k => by rw [poissonSymbol_conj,map_pow]
  rw [← Real.norm_eq_abs,← Complex.norm_real,biharmonicKernel,kernel,ofReal_realSynthesis h]
  refine (norm_tsum_le_tsum_norm (summable_synthesis summable_poisson_sq x).norm).trans ?_
  simp only [norm_mul,norm_mFourier_apply,mul_one]
  refine (summable_poisson_sq.norm.tsum_le_tsum poisson_sq_bound
    (summable_inv_pow_four.mul_left (((π:ℝ)^2)⁻¹^2))).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (summable_inv_pow_four.tsum_le_of_sum_le sum_inv_pow_four_le) (sq_nonneg _)

theorem biharmonic_laplacian (hf : SmoothScalar f) :
    scalarMultiplier (fun k => poissonSymbol k^2) (laplacianX f) = solvePoisson f := by
  unfold scalarMultiplier solvePoisson
  apply congrArg realSynthesis
  funext k
  rw [mFourierCoeff_laplacianX hf]
  change poissonSymbol k ^ 2 * (-(frequencySquare k : ℂ) * _) = _
  by_cases hk : k = 0
  · simp [hk,poissonSymbol_zero]
  have h : -(frequencySquare k : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (frequencySquare_pos hk).ne')
  rw [poissonSymbol,← mul_assoc,sq,inv_mul_cancel_right₀ h]

theorem solvePoisson_kernel (hf : SmoothScalar f) (x : Torus) :
    solvePoisson f x = ∫ y, biharmonicKernel y * laplacianX f (x-y) ∂dx := by
  rw [← biharmonic_laplacian hf,scalar_eq_integral_of_summable summable_poisson_sq
    (fun k => by rw [poissonSymbol_conj,map_pow]) (((smooth_laplacianX hf).memLp 1).integrable le_rfl)]
  rw [← integral_reflect (fun y => biharmonicKernel y * laplacianX f (x-y)) x]
  simp only [biharmonicKernel,sub_sub_cancel]

theorem solvePoisson_abs {A : ℝ} (hf : SmoothScalar f)
    (h : ∀ y, |laplacianX f y| ≤ A) (x : Torus) :
    |solvePoisson f x| ≤ ((π ^ 2)⁻¹)^2 * 25 * A := by
  rw [solvePoisson_kernel hf,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ((π ^ 2)⁻¹)^2 * 25 * A) ?_).trans_eq ?_
  · refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (biharmonicKernel_bound y) (h _) (abs_nonneg _) (by positivity)
  · simp only [volume_one,mul_one]

theorem solvePoisson_hessian_abs {A : ℝ} (hf : SmoothScalar f) (i j : Axis)
    (h : ∀ y, |laplacianX (partialX j (partialX i f)) y| ≤ A) (x : Torus) :
    |partialX j (partialX i (solvePoisson f)) x| ≤ ((π ^ 2)⁻¹)^2 * 25 * A := by
  rw [← solvePoisson_partialX hf,← solvePoisson_partialX (hf.partialX i)]
  exact solvePoisson_abs ((hf.partialX i).partialX j) h x

end CriticalNS.Fourier

end Shard_PoissonTestKernel

section Shard_RegularityHs

/-! Time continuity in `H^s(𝕋³)` obtained purely from low-frequency `L²` convergence and uniform
high-frequency tail smallness, without using the equation or time support. -/
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier
open scoped Real Topology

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
  have hp : 0 < 9/2-s := by linarith
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  constructor
  · rw [div_lt_iff₀ hp]
    linarith
  rw [decay_eq]
  field_simp
  ring

theorem eventual_Hs (h₂ : ContinuousLp 2 u) (hs : 0 ≤ s) (hp : 1 < p) (hp' : p ≤ 2)
    (ha : 0 < decay p s) (t : ℝ)
    (hg : ∀ᶠ r in 𝓝 t, gradientControl p M (u r - u t)) :
    Tendsto (fun r => ∑' k, mode s (u r - u t) k) (𝓝 t) (𝓝 0) := by
  have h₀ := (tendsto_rpow_neg_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ : Tendsto (fun n : ℕ => tailCost (decay p s) (shellCost p s M) *
      (n:ℝ)^(-decay p s)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h₀.const_mul (tailCost (decay p s) (shellCost p s M))
  have hm (r : ℝ) : MemLp (u r - u t) 2 dx := by simpa using (h₂.memLp r).sub (h₂.memLp t)
  have ht : Tendsto (fun r => (eLpNorm (u r - u t) 2 dx).toReal^2) (𝓝 t) (𝓝 0) := by
    simpa using (diff_norm_limit h₂ t).pow 2
  refine tendsto_order.mpr ⟨fun a h => Eventually.of_forall fun r =>
    h.trans_le (tsum_nonneg (mode_nonneg s _)),?_⟩
  intro ε hε
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (h₁.eventually (gt_mem_nhds (half_pos hε)))).exists
  let A := (1+(2*π)^2 * (3*(n:ℝ)^2))^s
  have hl : Tendsto (fun r => A * (eLpNorm (u r-u t) 2 dx).toReal^2) (𝓝 t) (𝓝 0) := by
    simpa using ht.const_mul A
  filter_upwards [hg,hl.eventually (gt_mem_nhds (half_pos hε))] with r hr hlow
  have hh := (mode_bound hs ha hn ((hm r).integrable (by norm_num)) hp hp' hr).2
  exact hh.trans_lt ((add_lt_add ((mode_low_sum hs (hm r) n).trans_lt hlow) hn').trans_eq
    (add_halves ε))

theorem hs_of_continuous (h₂ : ContinuousLp 2 u) (h : ContinuousW1p p u)
    (hs : 0 ≤ s) (hp : 1 < p) (hp' : p ≤ 2) (ha : 0 < decay p s) :
    ContinuousHs s u := by
  have hm (r : ℝ) : MemLp (u r) 2 dx := by simpa using h₂.memLp r
  have hi (r : ℝ) := (hm r).integrable (by norm_num)
  have hc (t : ℝ) : ∃ M, gradientControl p M (u t) := by
    obtain ⟨A,_,hA⟩ := compact_control h hp.le (isCompact_singleton (x:=t))
    exact ⟨A,hA t rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro t
    obtain ⟨A,hA⟩ := hc t
    exact ⟨hm t,(mode_bound hs ha (n:=1) le_rfl (hi t) hp hp' hA).1⟩
  · intro r t
    obtain ⟨A,hA⟩ := hc r
    obtain ⟨B,hB⟩ := hc t
    exact (mode_bound hs ha (n:=1) le_rfl ((hi r).sub (hi t)) hp hp'
      (hA.sub hB hp.le (hi r) (hi t))).1
  · intro t
    obtain ⟨A,_,hA⟩ := compact_control h hp.le (isCompact_closedBall t 1)
    refine eventual_Hs (M:=A+A) h₂ hs hp hp' ha t ?_
    filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with r hr
    exact (hA r hr).sub (hA t (Metric.mem_closedBall_self zero_le_one)) hp.le (hi r) (hi t)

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

end Shard_RegularityHs

section Shard_DampedIntervalProfile

/-!
# Prescribed-Energy Solutions on Closed Intervals

Characterizes compact temporal support strictly inside `(0, T)` together with initial traces,
realizing the weak equation on `(0, T)` and all trace/regularity properties via one global-time solution.
-/

namespace CriticalNS

open MeasureTheory Set
open scoped Real NNReal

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

theorem SolvesOn.restrict (h : SolvesOn univ u) (I : Set ℝ) : SolvesOn I u := by
  refine ⟨⟨?_,fun K hK _ => h.local_l2.memLp_compact K hK (subset_univ _)⟩,?_,?_⟩
  · rw [timeSpace_restrict]
    exact h.local_l2.aestronglyMeasurable.restrict
  · intro ψ hψ
    refine restrict_test_integral (h.div_free ψ hψ.to_univ) fun t ht x => ?_
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((hψ.partialX i).outside_time ht x)
  intro φ hφ hd
  refine restrict_test_integral (h.momentum φ hφ.to_univ hd) fun t ht x => ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (hφ.linear i).outside_time ht x
  exact add_eq_zero_iff_eq_neg.mpr (by
    rw [mul_eq_zero_of_right _ hi,Finset.sum_eq_zero
      (fun j _ => mul_eq_zero_of_right _ (((hφ.component i).partialX j).outside_time ht x)),neg_zero])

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
  obtain ⟨u,hu,hcurl⟩ := h A hA x₀ hc
  refine ⟨u,hu,hu.solves.restrict _,fun t ht => (hu.energy_eq t).trans (he ht),?_,?_,?_,?_,?_⟩
  · rw [hu.rest_iff,he (left_mem_Icc.mpr hT)]
  · rw [hu.timeSupport_eq]
    exact hA.compact_support
  · rw [hu.timeSupport_eq]
    exact joinedEnergy_support_iff hT _ hE
  · intro t ht hp
    exact hu.not_weakThree t ((he ht).symm ▸ hp)
  intro t ht
  rw [← he ht]
  exact hcurl t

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
  have he' (t : Icc 0 T) : E t = e t := by simp only [E,Function.comp_apply,projIcc_of_mem hT t.property]
  have hE : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun t _ => he _
  have hK' : LipschitzOnWith K E (Icc 0 T) := by
    simpa only [mul_one] using (hK.comp (LipschitzWith.projIcc hT)).lipschitzOnWith (s := Icc 0 T)
  obtain ⟨u,hu,hsol,hener,hrest,hcompact,hsupp,_,hcurl⟩ :=
    interval_solution h hT hE hK' x₀ hc
  refine ⟨_,u,joinedEnergy_lipEnergy hT hK',fun t =>
    (joinedEnergy_eq hT _ hE t.property).trans (he' t),hu,hsol,
    fun t => (hener t.property).trans (he' t),?_,hcompact,?_,?_⟩
  · have hzero : E 0 = e ⟨0,left_mem_Icc.mpr hT⟩ := he' ⟨0,left_mem_Icc.mpr hT⟩
    rw [hrest,hzero]
  · rw [hsupp]
    constructor
    · rintro ⟨ε,hε,hz⟩
      exact ⟨ε,hε,fun t ht => (he' t).symm.trans (hz _ t.property ht)⟩
    rintro ⟨ε,hε,hz⟩
    exact ⟨ε,hε,fun t ht hn => (he' ⟨t,ht⟩).trans (hz ⟨t,ht⟩ hn)⟩
  intro t
  rw [← he' t]
  exact hcurl _ t.property

theorem vanishesNearEndpoints_of_velocity (he : EqOn (energy u) E (Icc 0 T))
    (hs : timeSupport u ⊆ Ioo 0 T) : VanishesNearEndpoints T E := by
  refine vanishesNearEndpoints_of_support he ((closure_mono ?_).trans hs)
  intro t ht hrest
  exact ht (by
    unfold energy
    refine integral_eq_zero_of_ae ?_
    filter_upwards [show u t =ᵐ[dx] 0 from hrest] with x hx
    simp [hx])

theorem compact_interval_iff (h : LocalizedSolver) (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ EqOn (energy u) E (Icc 0 T) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T) ↔ VanishesNearEndpoints T E := by
  constructor
  · rintro ⟨u,_,he,_,hs⟩
    exact vanishesNearEndpoints_of_velocity he hs
  intro hv
  obtain ⟨u,_,hsol,he,_,hcomp,hs,_⟩ := interval_solution h hT hE hK 0 zero_lt_one
  exact ⟨u,hsol,he,hcomp,hs.mpr hv⟩

theorem zero_initial_iff (h : LocalizedSolver) (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ ContinuousLp 2 u ∧
      EqOn (energy u) E (Icc 0 T) ∧ AtRest (u 0)) ↔ E 0 = 0 := by
  constructor
  · rintro ⟨u,_,hcont,he,hrest⟩
    have hu : MemLp (u 0) 2 dx := by simpa using hcont.memLp 0
    exact (he (left_mem_Icc.mpr hT)).symm.trans ((energy_eq_zero_iff hu).mpr hrest)
  intro hz
  obtain ⟨u,hu,hsol,he,hrest,_⟩ := interval_solution h hT hE hK 0 zero_lt_one
  exact ⟨u,hsol,hu.continuous_lp _ (by norm_num) (by norm_num),he,hrest.mpr hz⟩

end CriticalNS

end Shard_DampedIntervalProfile

section Shard_DampedHarmonic

/-!
# Distributional Harmonicity Outside the Vorticity Support

Extends the local curl pairing to the full complement of the vorticity support and commutes
partial derivatives on smooth test functions, requiring only slice integrability and weak
solenoidality without slice differentiability.
-/

namespace CriticalNS

open MeasureTheory Set Fourier
open scoped Real ENNReal

variable {u : Velocity} {v : Slice} {K : Set Torus} {ψ : Torus → ℝ} {E : ℝ → ℝ} {t : ℝ}

theorem tsupport_partialX_subset (ψ : Torus → ℝ) (j : Axis) :
    tsupport (partialX j ψ) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport ψ)
  intro x hx
  exact by_contra fun h => hx (partialX_of_notMem_tsupport h j)

theorem integrable_component_test (hv : MemLp v 1 dx) (hψ : SmoothScalar ψ) (i : Axis) :
    Integrable (fun x => v x i * ψ x) dx :=
  (memLp_component hv i).integrable_mul (hψ.memLp ∞)

theorem integral_partialX_sub_test (hv : MemLp v 1 dx) {f g : Torus → ℝ}
    (hf : SmoothScalar f) (hg : SmoothScalar g) (i j : Axis) :
    (∫ x, v x i * partialX j (f-g) x ∂dx) =
      (∫ x, v x i * partialX j f x ∂dx) - ∫ x, v x i * partialX j g x ∂dx := by
  have he : partialX j (f-g) = partialX j f - partialX j g := partialX_sub hf hg j
  simp only [he,Pi.sub_apply,mul_sub]
  exact integral_sub (integrable_component_test hv (hf.partialX j) i)
    (integrable_component_test hv (hg.partialX j) i)

theorem curlOff_of_support (hv : MemLp v 1 dx) (hk : curlSupport v ⊆ K) : CurlOff K v := by
  intro ψ hψ hs i j
  let P := fun f : Torus → ℝ =>
    (∫ x, v x j * partialX i f x ∂dx) = (∫ x, v x i * partialX j f x ∂dx)
  change P ψ
  apply smooth_test_of_local hψ
  · simp [P,partialX]
  · intro f g hf hg h₁ h₂
    unfold P at *
    rw [integral_partialX_sub_test hv hf hg,integral_partialX_sub_test hv hf hg,h₁,h₂]
  intro x hx
  have h : x ∉ curlSupport v := fun h => hs hx (hk h)
  obtain ⟨U,hU,hx',ht⟩ := not_not.mp h
  exact ⟨U,hU,hx',fun f hf hs => ht f hf hs i j⟩

theorem curlOff_iff_support (hv : MemLp v 1 dx) (hk : IsClosed K) :
    CurlOff K v ↔ curlSupport v ⊆ K :=
  ⟨fun h => h.subset hk,curlOff_of_support hv⟩

theorem CurlOff.harmonic (h : CurlOff K v) (hv : MemLp v 1 dx)
    (hd : ∀ f, SmoothScalar f → (∫ x, ∑ j, v x j * partialX j f x ∂dx) = 0)
    (hψ : SmoothScalar ψ) (hs : tsupport ψ ⊆ Kᶜ) (i : Axis) :
    (∫ x, v x i * laplacianX ψ x ∂dx) = 0 := by
  have hh (j : Axis) :
      (∫ x, v x i * partialX j (partialX j ψ) x ∂dx) =
        ∫ x, v x j * partialX j (partialX i ψ) x ∂dx := by
    rw [h _ (hψ.partialX j) ((tsupport_partialX_subset ψ j).trans hs) j i,
      partialX_comm hψ i j]
  have hz := hd _ (hψ.partialX i)
  simp only [laplacianX,Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_component_test hv ((hψ.partialX j).partialX j) i]
  rw [integral_finsetSum _ fun j _ => integrable_component_test hv ((hψ.partialX i).partialX j) j] at hz
  exact (Finset.sum_congr rfl fun j _ => hh j).trans hz

theorem Profile.harmonic_off (h : Profile E u) (hk : curlSupport (u t) ⊆ K)
    (hψ : SmoothScalar ψ) (hs : tsupport ψ ⊆ Kᶜ) (i : Axis) :
    (∫ x, u t x i * laplacianX ψ x ∂dx) = 0 := by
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
        ∀ i, (∫ x, u t x i * laplacianX ψ x ∂dx) = 0 := by
  obtain ⟨u,hu,hcurl⟩ := h E hE x₀ hc
  exact ⟨u,hu,fun t => ⟨hcurl t,fun _ => hu.harmonic_off (hcurl t)⟩⟩

end CriticalNS

end Shard_DampedHarmonic

section Shard_SpaceTimeTest

/-! Spatial convolution and mixed derivatives of periodic spacetime test functions; the kernel need only be continuous, with all derivatives placed on the test function. -/

namespace CriticalNS

open MeasureTheory Set Filter Chart CriticalNS.Fourier ContinuousLinearMap
open scoped Topology ENNReal ContDiff

variable {I : Set ℝ} {φ : Velocity} {ψ : ℝ → Torus → ℝ}

/-! Spatial convolution of a spacetime test function against a continuous torus kernel `K`. -/
theorem Test.spaceConvolution {K : Torus → ℝ} (h : Test I ψ) (hK : Continuous K) :
    Test I (fun t x => ∫ y, K y * ψ t (x-y) ∂dx) := by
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
  refine ⟨(contDiff_piLp 2).mpr (fun i => (h.partialX i).smooth),?_⟩
  obtain ⟨A,hA,hI,hz⟩ := h.compact_time
  refine ⟨A,hA,hI,fun t ht x => ?_⟩
  ext i
  simp [Fourier.gradientX,CriticalNS.partialX,hz t ht]

theorem Test.divergenceX (h : Test I φ) : Test I (fun t => Fourier.divergenceX (φ t)) := by
  change Test I (fun t x => ∑ i : Fin 3, CriticalNS.partialX i (fun y => φ t y i) x)
  simp only [Fin.sum_univ_three]
  exact (((h.component 0).partialX 0).add ((h.component 1).partialX 1)).add
    ((h.component 2).partialX 2)

theorem Test.sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → Torus → F} (hf : Test I f) (hg : Test I g) :
    Test I (fun t x => f t x - g t x) := by
  obtain ⟨hf,A,ha,hi,hf₀⟩ := hf
  obtain ⟨hg,B,hb,hj,hg₀⟩ := hg
  refine ⟨hf.sub hg,A ∪ B,ha.union hb,union_subset hi hj,fun t ht x => ?_⟩
  rw [hf₀ t (fun h => ht (Or.inl h)),hg₀ t (fun h => ht (Or.inr h)),sub_self]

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
    have hz : DifferentiableAt ℝ (fun _ : X => z) x := differentiableAt_const _
    rw [(hD.clm_apply hz).lineDeriv_eq_fderiv,fderiv_clm_apply hD hz]
    simp only [add_apply,comp_apply,flip_apply,fderiv_const_apply,zero_apply,map_zero,zero_add]
  rw [he,he]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem Test.mixed (h : Test I ψ) (t : ℝ) (x : Torus) (i : Axis) :
    deriv (fun s => CriticalNS.partialX i (ψ s) x) t =
      CriticalNS.partialX i (fun y => deriv (fun s => ψ s y) t) x := by
  obtain ⟨y,rfl⟩ := project_surjective x
  have he := smooth_line_comm h.smooth (t,y) (1,0) (0,Pi.single i 1)
  have hd (f : ℝ → ℝ) : deriv (fun s => f (t + s)) 0 = deriv f t := by
    simpa using deriv_comp_const_add f t 0
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,
    smul_eq_mul,mul_one,mul_zero,single_direction,project_add] at he
  have hc (z : Torus) : deriv (fun s => ψ (t+s) z) 0 = deriv (fun s => ψ s z) t :=
    hd (fun s => ψ s z)
  simp only [hc] at he
  rw [← hd (fun s => CriticalNS.partialX i (ψ s) (project y))]
  exact he

theorem Test.timeDifferentiable (h : Test I ψ) (x : Torus) :
    Differentiable ℝ (fun t => ψ t x) := by
  obtain ⟨y,rfl⟩ := project_surjective x
  exact (h.smooth.comp (f := fun t => (t,y)) (contDiff_id.prodMk contDiff_const)).differentiable
    (by simp)

theorem Test.poisson (h : Test I ψ) : Test I (fun t => solvePoisson (ψ t)) := by
  have he (t : ℝ) : solvePoisson (ψ t) =
      fun x => ∫ y, biharmonicKernel y * CriticalNS.laplacianX (ψ t) (x-y) ∂dx :=
    funext (solvePoisson_kernel (h.smoothScalar t))
  simp_rw [he]
  exact h.laplacianX.spaceConvolution continuous_biharmonicKernel

/-- Helmholtz–Leray solenoidal projection of a spacetime test field, preserving its spatial mean. -/
theorem Test.solenoidalPart (h : Test I φ) :
    let v := fun t => φ t - Fourier.gradientX (solvePoisson (Fourier.divergenceX (φ t)))
    Test I v ∧ SolenoidalTest v := by
  intro v
  refine ⟨h.sub h.divergenceX.poisson.gradientX,fun t x => ?_⟩
  have hs := h.smoothSlice t
  have hd := smooth_divergenceX hs
  change Fourier.divergenceX (φ t - Fourier.gradientX (solvePoisson _)) x = 0
  rw [divergenceX_sub hs (smooth_gradientX (smooth_solvePoisson hd)),
    divergenceX_gradientX,laplacianX_solvePoisson hd,integral_divergenceX hs]
  simp only [sub_zero,sub_self]

end CriticalNS

end Shard_SpaceTimeTest

section Shard_PressureEquation

/-! Recovery of the normalized distributional pressure in spacetime. Since `solvePoisson` inverts
`Δ`, the scalar pressure pairing carries a minus sign; only `LocalL2` regularity is required. -/

namespace CriticalNS

open MeasureTheory Set CriticalNS.Fourier
open scoped ContDiff

variable {I : Set ℝ} {u φ v : Velocity} {ψ : ℝ → Torus → ℝ}

@[expose] def doubleDivPair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  ∑ i, ∑ j, u z.1 z.2 i * u z.1 z.2 j * partialX j (partialX i (ψ z.1)) z.2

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
    laplacianX (fun x => f x - g x) = fun x => laplacianX f x - laplacianX g x := by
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
      divPair u (fun t x => deriv (fun s => ψ s x) t + laplacianX (ψ t) x) z +
      doubleDivPair u ψ z := by
  unfold momentumPair divPair doubleDivPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := h.smoothScalar z.1
  have hd := h.timeDeriv.smoothScalar z.1
  have ha := congrFun (partialX_add hd (smooth_laplacianX hs) i) z.2
  simp only [Pi.add_apply] at ha
  simp only [gradientX,WithLp.ofLp_toLp,h.mixed,HarmonicMean.laplacian_partial hs]
  rw [← ha]
  rfl

theorem SolvesOn.integral_momentumPair_gradient (hu : SolvesOn I u) (h : Test I ψ) :
    (∫ z, momentumPair u (fun t => gradientX (ψ t)) z ∂timeSpace I) =
      ∫ z, doubleDivPair u ψ z ∂timeSpace I := by
  obtain ⟨hd,he⟩ := hu.div_free _ (h.timeDeriv.add h.laplacianX)
  simp_rw [momentumPair_gradient u h]
  rw [integral_add hd (hu.local_l2.integrable_doubleDivPair h),he,zero_add]

theorem SolvesOn.with_pressure (hu : SolvesOn I u) (h : Test I φ) :
    Integrable (momentumPair u φ) (timeSpace I) ∧
    Integrable (pressurePair u (fun t => divergenceX (φ t))) (timeSpace I) ∧
    (∫ z, momentumPair u φ z ∂timeSpace I) + pressure I u (fun t => divergenceX (φ t)) = 0 := by
  have hi := hu.local_l2.integrable_momentumPair h
  refine ⟨hi,hu.local_l2.integrable_pressurePair h.divergenceX,?_⟩
  have hp := h.divergenceX.poisson
  obtain ⟨ht,hs⟩ := h.solenoidalPart
  have he := (hu.momentum _ ht hs).2
  simp_rw [momentumPair_sub u h hp.gradientX] at he
  rw [integral_sub hi (hu.local_l2.integrable_momentumPair hp.gradientX),
    hu.integral_momentumPair_gradient hp] at he
  rw [pressure]
  simp only [pressurePair,integral_neg,← sub_eq_add_neg]
  exact he

/-! Pressure normalization: `pressure` vanishes on spatially constant test functions `c(t)`. -/
theorem pressure_const (I : Set ℝ) (u : Velocity) (c : ℝ → ℝ) :
    pressure I u (fun t _ => c t) = 0 := by
  have he (t : ℝ) (x : Torus) : solvePoisson (fun _ => c t) x = 0 := by
    rw [solvePoisson_kernel (show SmoothScalar (fun _ => c t) from contDiff_const)]
    simp [laplacianX,partialX]
  simp [pressure,pressurePair,doubleDivPair,partialX,he]

/-- Distributional Poisson equation `-Δπ = div div (u ⊗ u)`. -/
theorem pressure_laplacianX (u : Velocity) (h : Test I ψ) :
    pressure I u (fun t => laplacianX (ψ t)) =
      -(∫ z, doubleDivPair u ψ z ∂timeSpace I) := by
  simp only [pressure,pressurePair,doubleDivPair,solvePoisson_laplacianX (h.smoothScalar _),
    partialX_sub_const,integral_neg]

/-- Equivalence between the pressure-explicit weak formulation on all test fields and the solenoidal-test formulation. -/
theorem solvesOn_iff_pressure :
    SolvesOn I u ↔ LocalL2 I u ∧
      (∀ ψ : ℝ → Torus → ℝ, Test I ψ → (∫ z, divPair u ψ z ∂timeSpace I) = 0) ∧
      (∀ φ : Velocity, Test I φ →
        (∫ z, momentumPair u φ z ∂timeSpace I) + pressure I u (fun t => divergenceX (φ t)) = 0) := by
  constructor
  · intro h
    exact ⟨h.local_l2,fun _ hψ => (h.div_free _ hψ).2,fun _ hφ => (h.with_pressure hφ).2.2⟩
  rintro ⟨hu,hd,hp⟩
  refine solvesOn_iff.mpr ⟨hu,hd,fun φ hφ hs => ?_⟩
  have he : (fun t => divergenceX (φ t)) = fun _ _ => (0:ℝ) := funext fun t => funext (hs t)
  have hm := hp φ hφ
  rw [he,pressure_const,add_zero] at hm
  exact hm

/-- Uniqueness of the distributional pressure under spatial-mean normalization and the Poisson equation. -/
theorem pressure_unique
    (p : (ℝ → Torus → ℝ) → ℝ)
    (hsub : ∀ f g, Test I f → Test I g → p (fun t x => f t x - g t x) = p f - p g)
    (hz : ∀ c : ℝ → ℝ, Test I (fun t _ => c t) → p (fun t _ => c t) = 0)
    (he : ∀ f, Test I f → p (fun t => laplacianX (f t)) =
      -(∫ z, doubleDivPair u f z ∂timeSpace I)) (h : Test I ψ) :
    p ψ = pressure I u ψ := by
  have hm : Test I (fun t _ => ∫ y, ψ t y ∂dx) := by
    have ht := h.sub h.poisson.laplacianX
    simpa only [laplacianX_solvePoisson (h.smoothScalar _),sub_sub_cancel] using ht
  have hp := he _ h.poisson
  simp only [laplacianX_solvePoisson (h.smoothScalar _)] at hp
  rw [hsub _ _ h hm,hz _ hm,sub_zero] at hp
  simpa only [pressure,pressurePair,integral_neg] using hp

end CriticalNS

end Shard_PressureEquation

section Shard_PressureDistribution

/-! Linearity and continuity of the distributional pressure on fixed compact time sets, using only fourth-order spatial derivatives of the test function. -/

namespace CriticalNS

open MeasureTheory Set CriticalNS.Fourier
open scoped Real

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
  exact (sub_eq_iff_eq_add.mp he.symm)

theorem pressure_const_mul (u : Velocity) (hf : Test I ψ) (c : ℝ) :
    pressure I u (fun t x => c * ψ t x) = c * pressure I u ψ := by
  unfold pressure
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have ha := smooth_solvePoisson (hf.smoothScalar z.1)
  simp only [pressurePair,doubleDivPair,solvePoisson_const_mul (hf.smoothScalar z.1),
    partialX_const_mul ha,partialX_const_mul (ha.partialX _),mul_neg,Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

/-- Pointwise pressure pairing estimate; the factor `3` comes from comparing `ℓ¹` and `ℓ²` norms in `ℝ³`. -/
theorem pressurePair_abs (u : Velocity) {t : ℝ} (h : SmoothScalar (ψ t)) (hA : 0 ≤ A)
    (hb : ∀ i j y, |laplacianX (partialX j (partialX i (ψ t))) y| ≤ A) (x : Torus) :
    |pressurePair u ψ (t,x)| ≤ (3 * ((π ^ 2)⁻¹)^2 * 25 * A) * ‖u t x‖ ^ 2 := by
  let v := u t x
  let C := ((π ^ 2)⁻¹)^2 * 25 * A
  have hv : (∑ i, |v i|) ^ 2 ≤ 3 * ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Axis,Real.norm_eq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Axis => (1:ℝ)) (fun i => ‖v i‖)
  simp only [pressurePair,doubleDivPair,abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, ∑ j, (|v i| * |v j|) * C := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (solvePoisson_hessian_abs h i j (hb i j) x) (by positivity)
    _ = (∑ i, |v i|)^2 * C := by simp only [sq,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ (3 * ‖v‖^2) * C := mul_le_mul_of_nonneg_right hv (by unfold C; positivity)
    _ = _ := by unfold C v; ring

theorem pressure_restrict (u : Velocity) (hk : MeasurableSet K) (hi : K ⊆ I)
    (hz : ∀ t ∉ K, ∀ x, ψ t x = 0) :
    pressure I u ψ = pressure K u ψ := by
  let S := K ×ˢ (univ : Set Torus)
  have hs : MeasurableSet S := hk.prod MeasurableSet.univ
  have he : timeSpace K = (timeSpace I).restrict S := by
    unfold timeSpace S
    rw [← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict hk,
      inter_eq_left.mpr hi]
  rw [pressure,pressure,he,← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : z.1 ∈ K
  · exact (indicator_of_mem (show z ∈ S from ⟨h,trivial⟩) _).symm
  rw [indicator_of_notMem (show z ∉ S from fun h' => h h'.1)]
  have hψ : ψ z.1 = 0 := funext (hz z.1 h)
  simp [pressurePair,doubleDivPair,hψ,solvePoisson_zero,partialX]

/-- On a fixed compact time set `K ⊆ I`, the pressure pairing is bounded by the local kinetic energy and the fourth-order spatial derivative bound `A`. -/
theorem LocalL2.pressure_abs (hu : LocalL2 I u) (h : Test I ψ) (hk : IsCompact K)
    (hi : K ⊆ I) (hz : ∀ t ∉ K, ∀ x, ψ t x = 0) (hA : 0 ≤ A)
    (hb : ∀ t ∈ K, ∀ i j y, |laplacianX (partialX j (partialX i (ψ t))) y| ≤ A) :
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

end CriticalNS

end Shard_PressureDistribution
