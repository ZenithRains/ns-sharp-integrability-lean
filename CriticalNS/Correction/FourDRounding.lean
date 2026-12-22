module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Std
public import CriticalNS.Correction.DampedWeights
public import CriticalNS.Correction.ProjectedGreen
public import CriticalNS.Scales.Regimes
public import CriticalNS.Vortex.DampedHeat
public import CriticalNS.Vortex.PrimaryWindows
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Transport.AnnularHeat

/-!
# Four-Dimensional Rounding Selection, Prefix Equations, and Heat Transport Bounds

Monograph chapter `CriticalNS.Correction.FourDRounding` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_Preliminary

/-! Small independent checks for §§3–5. No PDE conclusion is assumed or declared. -/
open Std Lean.Grind
namespace CriticalNS

/-! §3.2. With s free coefficients, group and protected row equations have
strictly fewer rows. The row mass comparison has been divided by Λ > 0. -/
private theorem freeDirectionCount (s groups rows : Nat) (hs : 0 < s)
    (hg : 2 * groups ≤ s) (hr : rows = 0 ∨ 2 * rows < s) :
    groups + rows < s := by omega

section
variable {E : Type} [IntModule E]

/-- (3.15)–(3.17). The impulse is centered with the original mean.
B only has to be additive and to factor through the projection. -/
private theorem midpointJump (P B : E → E)
    (add : ∀ x y, B (x + y) = B x + B y)
    (factor : ∀ x, B (P x) = B x)
    (source q mean : E) (balance : source + P mean = 0) :
    B (source + q) - B (q - mean) = 0 := by
  have hz := add 0 0
  have h0 : B 0 = 0 := by simp only [AddCommMonoid.add_zero] at hz; grind
  have h := add source (P mean)
  rw [balance, h0, factor] at h
  have hd := add (q - mean) mean
  rw [AddCommGroup.sub_add_cancel] at hd
  rw [add]
  grind

/-- (5.27). No commutativity or idempotence of the filters. -/
private theorem orderedFilters (C S : E → E)
    (sub : ∀ x y, C (x - y) = C x - C y)
    (F target projected : E) (hF : C F = F) (hμ : C projected = projected) :
    F - C (S target) = C ((F - target) + (target - S target)) ∧
    S projected - C (S projected) =
      (S projected - projected) - C (S projected - projected) := by
  have : (F - target) + (target - S target) = F - S target := by grind
  rw [this, sub, hF, sub, hμ]
  grind
end

section
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R]

/-- §4.1. D is the old gap, θ is the *squared* cutoff, δ the next
energy scale. In the high branch no upper bound on D is needed. -/
private theorem nominalGap (D θ δ κ κ₂ : R) (hδ : 0 ≤ δ) (hk : κ ≤ κ₂)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (branch : θ = 1 ∨ (κ * δ ≤ D ∧ D ≤ κ₂ * δ)) :
    κ * δ ≤ D - θ * (D - κ * δ) ∧ D - θ * (D - κ * δ) ≤ κ₂ * δ := by
  rcases branch with he | ⟨hl, hu⟩
  · have hm := OrderedRing.mul_le_mul_of_nonneg_right hk hδ
    rw [he]; grind
  · have h₁ : 0 ≤ (1 - θ) * (D - κ * δ) := OrderedRing.mul_nonneg (by grind) (by grind)
    have h₂ : 0 ≤ θ * (D - κ * δ) := OrderedRing.mul_nonneg hθ (by grind)
    grind

/-- §4.1. Both margins matter. Lower margin is κ−1, upper margin k−κ₂. -/
private theorem actualGap (nominal error δ κ κ₂ k : R)
    (lo : κ * δ ≤ nominal) (hi : nominal ≤ κ₂ * δ)
    (loss : error ≤ (κ - 1) * δ) (gain : -(k - κ₂) * δ ≤ error) :
    δ ≤ nominal - error ∧ nominal - error ≤ k * δ := by grind

end
section
variable {R : Type} [Lean.Grind.CommRing R]
/-- §5.2. Tensor symmetrization without dividing by two. -/
private theorem antisymmetry (C : Nat → Nat → Nat → R)
    (skew : ∀ i j k, C i j k = -C j i k) (i j k : Nat) :
    let T := fun i j k => C i j k - C j k i + C k i j
    T i j k + T i k j = 0 ∧ T i j k - T j i k = 2 * C i j k := by
  have h₁ := skew i j k
  have h₂ := skew j k i
  have h₃ := skew k i j
  dsimp
  grind
end
end CriticalNS

end Shard_Preliminary

section Shard_WeightedIntegral

/-! Integral bounds for the weighted physical L¹ norm; representations of spatial partials are given separately and apply at jump times. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {F : α → List Axis → Slice} {g : List Axis → Slice} {k : ℕ} {ν L d D : ℝ}

/-! Combine the norms of all partial derivatives before integrating. -/
private theorem jetMass_integral_le (w : ℝ) (x : Torus)
    (hF : ∀ j ∈ words k, Integrable (fun r => F r j x) μ)
    (he : ∀ j ∈ words k, g j x = ν • ∫ r, F r j x ∂μ) :
    jetMass w k g x ≤ |ν| * ∫ r, jetMass w k (F r) x ∂μ := by
  have hi (j : List Axis) (hj : j ∈ words k) :
      Integrable (fun r => ‖w ^ j.length • F r j x‖) μ :=
    ((hF j hj).smul (w ^ j.length)).norm
  unfold jetMass
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [he j hj, smul_comm, norm_smul, Real.norm_eq_abs, ← integral_smul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)

private theorem integrable_jetMass_prod (w : ℝ)
    (hF : ∀ j ∈ words k, Integrable (Function.uncurry fun r => F r j) (μ.prod dx)) :
    Integrable (Function.uncurry fun r => jetMass w k (F r)) (μ.prod dx) :=
  integrable_finsetSum (f := fun j (p : α × Torus) => ‖w ^ j.length • F p.1 j p.2‖)
    (words k) fun j hj => ((hF j hj).smul (w ^ j.length)).norm

variable [SFinite μ]

private theorem integral_jetMass_le (w : ℝ)
    (hF : ∀ j ∈ words k, Integrable (Function.uncurry fun r => F r j) (μ.prod dx))
    (he : ∀ j ∈ words k, ∀ x, g j x = ν • ∫ r, F r j x ∂μ) :
    (∫ x, jetMass w k g x ∂dx) ≤ |ν| * ∫ r, ∫ x, jetMass w k (F r) x ∂dx ∂μ := by
  have hi := integrable_jetMass_prod w hF
  have hg (j : List Axis) (hj : j ∈ words k) : Integrable (g j) dx :=
    ((hF j hj).integral_prod_right.smul ν).congr (.of_forall fun x => (he j hj x).symm)
  have ha : ∀ᵐ x ∂dx, ∀ j ∈ words k, Integrable (fun r => F r j x) μ :=
    (words k).eventually_all.mpr fun j hj => (hF j hj).prod_left_ae
  rw [integral_integral_swap hi, ← integral_const_mul]
  refine integral_mono_ae (jetMass_integrable w hg) (hi.integral_prod_right.const_mul _) ?_
  filter_upwards [ha] with x hx
  exact jetMass_integral_le w x hx fun j hj => he j hj x

/-- Here D may be taken to be the physical d²; neither the time weight nor the measure need be normalized. -/
private theorem physicalNorm_integral_le {C : α → ℝ} (hL : 0 < L) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hF : ∀ j ∈ words k, Integrable (Function.uncurry fun r => F r j) (μ.prod dx))
    (he : ∀ j ∈ words k, ∀ x, g j x = ν • ∫ r, F r j x ∂μ)
    (hC : Integrable C μ) (hC₀ : ∀ᵐ r ∂μ, 0 ≤ C r)
    (hb : ∀ᵐ r ∂μ, ENNReal.ofReal D * physicalNorm L d k 1 (F r) ≤ ENNReal.ofReal (C r)) :
    ENNReal.ofReal D * physicalNorm L d k 1 g ≤ ENNReal.ofReal (|ν| * ∫ r, C r ∂μ) := by
  have hi := integrable_jetMass_prod (d / L) hF
  have hg (j : List Axis) (hj : j ∈ words k) : Integrable (g j) dx :=
    ((hF j hj).integral_prod_right.smul ν).congr (.of_forall fun x => (he j hj x).symm)
  have ha : ∀ᵐ r ∂μ, ∀ j ∈ words k, Integrable (F r j) dx :=
    (words k).eventually_all.mpr fun j hj => (hF j hj).prod_right_ae
  rw [physicalNorm_one_jetMass hL hd hg, ← ENNReal.ofReal_mul hD]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_jetMass_le (d / L) hF he) (pow_nonneg hL.le 3)) hD).trans ?_
  calc
    _ = |ν| * ∫ r, D * (L ^ 3 * ∫ x, jetMass (d/L) k (F r) x ∂dx) ∂μ := by
        rw [integral_const_mul, integral_const_mul]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae
          ((hi.integral_prod_left.const_mul _).const_mul _) hC ?_) (abs_nonneg _)
        filter_upwards [ha, hb, hC₀] with r hr h₁ h₂
        rw [physicalNorm_one_jetMass hL hd hr, ← ENNReal.ofReal_mul hD] at h₁
        exact (ENNReal.ofReal_le_ofReal_iff h₂).mp h₁

end CriticalNS.Damped

end Shard_WeightedIntegral

section Shard_Rounding

/-!
# Grouped Rounding for Lemma 3.2

Here I indexes all columns, g : I → J assigns groups, and R indexes rows.
Moving along a conservative direction until some weight hits zero preserves unit group sums, which automatically bound weights above.
-/

namespace CriticalNS.Rounding

open Finset
variable {I J R : Type*} [Fintype I] [DecidableEq J] [Fintype R]

@[expose] def Prob (g : I → J) (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ j, ∑ i with g i = j, p i = 1

@[expose] def active (p : I → ℝ) : Finset I := univ.filter fun i => 0 < p i ∧ p i < 1

@[expose] def mass (c : I → R → ℝ) (s : Finset I) (r : R) : ℝ := ∑ i ∈ s, |c i r|

@[expose] def protectedRows (c : I → R → ℝ) (Λ : ℝ) (s : Finset I) : Finset R :=
  univ.filter fun r => 2 * Λ < mass c s r

@[expose] def value (c : I → R → ℝ) (p : I → ℝ) (r : R) : ℝ := ∑ i, p i * c i r

variable {g : I → J} {p : I → ℝ} {c : I → R → ℝ} {Λ : ℝ}

@[simp] theorem mem_active {i : I} : i ∈ active p ↔ 0 < p i ∧ p i < 1 := by
  simp [active]

theorem Prob.le_one (hp : Prob g p) (i : I) : p i ≤ 1 := by
  rw [← hp.2 (g i)]
  exact single_le_sum (f := p) (fun k _ => hp.1 k) (by simp)

private theorem Prob.pair_le (hp : Prob g p) {i k : I} (h : g k = g i) (hne : k ≠ i) :
    p k + p i ≤ 1 := by
  classical
  let A := univ.filter fun a => g a = g i
  have hi : i ∈ A := by simp [A]
  have hk : k ∈ A.erase i := by simp [A, h, hne]
  calc
    _ ≤ (∑ a ∈ A.erase i, p a) + p i := by
      exact add_le_add_left (single_le_sum (f := p) (fun a _ => hp.1 a) hk) _
    _ = 1 := by rw [sum_erase_add _ _ hi]; exact hp.2 (g i)

private theorem Prob.active_group_count (hp : Prob g p) :
    2 * ((active p).image g).card ≤ (active p).card := by
  calc
    _ = ∑ _j ∈ (active p).image g, 2 := by simp [mul_comm]
    _ ≤ ∑ j ∈ (active p).image g, ((active p).filter fun i => g i = j).card := by
      apply sum_le_sum
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have hi' := mem_active.mp hi
      have he : ∃ k, g k = g i ∧ k ≠ i ∧ p k ≠ 0 := by
        by_contra! hn
        have ht := hp.2 (g i)
        rw [sum_eq_single_of_mem i (by simp)
          (fun k hk hki => hn k (mem_filter.mp hk).2 hki)] at ht
        exact hi'.2.ne ht
      obtain ⟨k, hk, hki, hpk⟩ := he
      have hka : k ∈ active p :=
        mem_active.mpr ⟨(hp.1 k).lt_of_ne hpk.symm, by linarith [hp.pair_le hk hki, hi'.1]⟩
      exact one_lt_card.mpr ⟨k, mem_filter.mpr ⟨hka, hk⟩, i, mem_filter.mpr ⟨hi, rfl⟩, hki⟩
    _ = _ := (card_eq_sum_card_image _ _).symm

omit [Fintype I] in
/-! Rows whose mass strictly exceeds the threshold number fewer than half the active columns; zero threshold is also allowed. -/
private theorem protected_count (hΛ : 0 ≤ Λ) (hc : ∀ i, ∑ r, |c i r| ≤ Λ)
    (s : Finset I) : (protectedRows c Λ s).card = 0 ∨
      2 * (protectedRows c Λ s).card < s.card := by
  classical
  let T := protectedRows c Λ s
  by_cases ht : T.card = 0
  · exact Or.inl ht
  right
  have hlt : (2 * (T.card : ℝ)) * Λ < (s.card : ℝ) * Λ := by
    calc
      _ = ∑ _r ∈ T, 2 * Λ := by simp; ring
      _ < ∑ r ∈ T, mass c s r :=
        sum_lt_sum_of_nonempty (card_pos.mp (Nat.pos_of_ne_zero ht))
          (fun r hr => (mem_filter.mp hr).2)
      _ ≤ ∑ r, mass c s r :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => sum_nonneg
          (fun _ _ => abs_nonneg _))
      _ = ∑ i ∈ s, ∑ r, |c i r| := by unfold mass; rw [sum_comm]
      _ ≤ ∑ _i ∈ s, Λ := sum_le_sum (fun i _ => hc i)
      _ = _ := by simp
  have hcard := lt_of_mul_lt_mul_right hlt hΛ
  exact_mod_cast hcard

/-- A homogeneous linear system with fewer equations than unknowns admits a solution having a strictly positive coordinate. -/
private theorem positive_kernel {K : Type*} [Fintype K]
    (A : K → I → ℝ) (h : Fintype.card K < Fintype.card I) :
    ∃ d : I → ℝ, (∃ i, 0 < d i) ∧ ∀ k, ∑ i, d i * A k i = 0 := by
  let F : (I → ℝ) →ₗ[ℝ] (K → ℝ) :=
    { toFun := fun x k => ∑ i, x i * A k i
      map_add' := by
        intro x y
        ext k
        simp [add_mul, sum_add_distrib]
      map_smul' := by
        intro a x
        ext k
        simp [mul_assoc, mul_sum] }
  have hn : ¬ Function.Injective F := by
    intro hinj
    have hf := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi] at hf
    exact h.not_ge hf
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x, y, he, hne⟩ := hn
  have aux (u v : I → ℝ) (huv : F u = F v) (k : K) :
      ∑ i, (u i - v i) * A k i = 0 := by
    simp_rw [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun huv k)
  rw [Function.ne_iff] at hne
  obtain ⟨i, hi⟩ := hne
  rcases hi.lt_or_gt with hi | hi
  · exact ⟨fun b => y b - x b, ⟨i, sub_pos.mpr hi⟩, aux y x he.symm⟩
  · exact ⟨fun b => x b - y b, ⟨i, sub_pos.mpr hi⟩, aux x y he⟩

omit [Fintype R] in
/-- Take all columns as unknowns and impose zero equations on frozen columns, avoiding extension of directions off a subspace. -/
theorem direction (s : Finset I) (g : I → J) (c : I → R → ℝ) (T : Finset R)
    (h : (s.image g).card + T.card < s.card) :
    ∃ d : I → ℝ, (∃ i, 0 < d i) ∧ (∀ i ∉ s, d i = 0) ∧
      (∀ j, ∑ i with g i = j, d i = 0) ∧ ∀ r ∈ T, value c d r = 0 := by
  classical
  let K := (↥(sᶜ : Finset I)) ⊕ (↥(s.image g)) ⊕ (↥T)
  let A : K → I → ℝ := fun k i => match k with
    | .inl a => if i = a.val then 1 else 0
    | .inr (.inl j) => if g i = j.val then 1 else 0
    | .inr (.inr r) => c i r.val
  have hk : Fintype.card K < Fintype.card I := by
    have := card_le_univ s
    simp only [K, Fintype.card_sum, Fintype.card_coe, card_compl]
    omega
  obtain ⟨d, hd, hA⟩ := positive_kernel A hk
  have hz (i : I) (hi : i ∉ s) : d i = 0 := by
    simpa [A] using hA (.inl ⟨i, mem_compl.mpr hi⟩)
  refine ⟨d, hd, hz, ?_, fun r hr => hA (.inr (.inr ⟨r, hr⟩))⟩
  intro j
  by_cases hj : j ∈ s.image g
  · simpa [A, sum_filter] using hA (.inr (.inl ⟨j, hj⟩))
  · exact sum_eq_zero fun i hi => hz i fun hsi =>
      hj (mem_image.mpr ⟨i, hsi, (mem_filter.mp hi).2⟩)


omit [Fintype R] in
/-- The step size is the minimum ratio required for a positively oriented coordinate to reach zero;
both group sums and protected row values are preserved during the step. -/
private theorem move (hp : Prob g p) (c : I → R → ℝ) (T : Finset R)
    (h : ((active p).image g).card + T.card < (active p).card) :
    ∃ q : I → ℝ, Prob g q ∧ active q ⊂ active p ∧
      (∀ i ∉ active p, q i = p i) ∧ ∀ r ∈ T, value c q r = value c p r := by
  classical
  obtain ⟨d, ⟨i₀, hi₀⟩, hz, hg, ht⟩ := direction (active p) g c T h
  let S := univ.filter fun i => 0 < d i
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun i => p i / d i)
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  have hdj : 0 < d j := (mem_filter.mp hj).2
  have hja : j ∈ active p := by
    by_contra hh
    exact hdj.ne' (hz j hh)
  let a := p j / d j
  have ha : 0 ≤ a := div_nonneg (hp.1 j) hdj.le
  let q := fun i => p i - a * d i
  have hf (i : I) (hi : i ∉ active p) : q i = p i := by simp [q, hz i hi]
  have hsub : active q ⊆ active p := by
    intro i hi
    by_contra hn
    exact hn (mem_active.mpr (by rw [← hf i hn]; exact mem_active.mp hi))
  have hjq : q j = 0 := by
    dsimp [q, a]
    rw [div_mul_cancel₀ _ hdj.ne', sub_self]
  refine ⟨q, ⟨?_, ?_⟩, ⟨hsub, ?_⟩, hf, ?_⟩
  · intro i
    apply sub_nonneg.mpr
    by_cases hi : 0 < d i
    · exact (le_div_iff₀ hi).mp (hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hi)).trans (hp.1 i)
  · intro b
    simp only [q, sum_sub_distrib, ← mul_sum, hg b, hp.2 b, mul_zero, sub_zero]
  · intro hh
    exact (mem_active.mp (hh hja)).1.ne' hjq
  · intro r hr
    have he := ht r hr
    unfold value at he ⊢
    simp only [q, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, he, mul_zero, sub_zero]

omit [Fintype R] in
/-- Once the active mass of a row does not exceed the threshold, any subsequent frozen continuation satisfies the discrepancy bound. -/
private theorem released {q : I → ℝ} (hp : Prob g p) (hq : Prob g q)
    (hf : ∀ i ∉ active p, q i = p i) (c : I → R → ℝ) (r : R) :
    |value c q r - value c p r| ≤ mass c (active p) r := by
  classical
  unfold value mass
  rw [← sum_sub_distrib]
  have he : (∑ i, (q i * c i r - p i * c i r)) =
      ∑ i ∈ active p, (q i * c i r - p i * c i r) := by
    symm
    exact sum_subset (subset_univ _) (fun i _ hi => by rw [hf i hi, sub_self])
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hp.le_one i, hq.1 i], by linarith [hq.le_one i, hp.1 i]⟩)

/-- Induction proceeds on the number of active columns; each released row is estimated once, yielding a bound independent of the number of steps. -/
private theorem round_weights {p : I → ℝ} (hp : Prob g p) (hΛ : 0 ≤ Λ)
    (hc : ∀ i, ∑ r, |c i r| ≤ Λ) :
    ∃ q : I → ℝ, Prob g q ∧ active q = ∅ ∧ (∀ i ∉ active p, q i = p i) ∧
      ∀ r, |value c q r - value c p r| ≤ 2 * Λ := by
  classical
  by_cases hs : active p = ∅
  · exact ⟨p, hp, hs, fun _ _ => rfl, fun r => by simp [hΛ]⟩
  let T := protectedRows c Λ (active p)
  have hdim : ((active p).image g).card + T.card < (active p).card :=
    CriticalNS.freeDirectionCount _ _ _ (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
      hp.active_group_count (protected_count hΛ hc _)
  obtain ⟨p', hp', hsub, hf, hT⟩ := move hp c T hdim
  obtain ⟨q, hq, hempty, hf', hbound⟩ := round_weights hp' hΛ hc
  have hfix (i : I) (hi : i ∉ active p) : q i = p i :=
    (hf' i (fun h => hi (hsub.1 h))).trans (hf i hi)
  refine ⟨q, hq, hempty, hfix, fun r => ?_⟩
  by_cases hr : r ∈ T
  · rw [← hT r hr]
    exact hbound r
  · apply (released hp hq hfix c r).trans
    exact le_of_not_gt fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)
termination_by (active p).card
decreasing_by exact card_lt_card hsub


section
variable [Fintype J] {L : J → Type*} [∀ j, Fintype (L j)]

private theorem group_sum (w : (Σ j, L j) → ℝ) (j : J) :
    (∑ i with i.fst = j, w i) = ∑ k, w ⟨j, k⟩ := by
  rw [sum_filter, Fintype.sum_sigma, sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [hne]
  · simp

/-- Every frozen group has a unique unit weight. -/
private theorem choose_unit {w : (Σ j, L j) → ℝ} (hw : Prob Sigma.fst w) (hz : active w = ∅)
    (j : J) : ∃ k : L j, w ⟨j, k⟩ = 1 := by
  have he := hw.2 j
  rw [group_sum] at he
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero (he ▸ one_ne_zero : (∑ k, w ⟨j, k⟩) ≠ 0)
  refine ⟨k, (hw.le_one _).eq_of_not_lt ?_⟩
  intro h
  have hi := mem_active.mpr ⟨(hw.1 _).lt_of_ne hk.symm, h⟩
  simp [hz] at hi

/-- Public Lemma 3.2. Group sizes may vary, the row set may be empty, and column bounds may vanish. -/
theorem grouped_rounding (c : ∀ j, L j → R → ℝ) (p : ∀ j, L j → ℝ)
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (hΛ : 0 ≤ Λ) (hc : ∀ j l, ∑ r, |c j l r| ≤ Λ) :
    ∃ k : ∀ j, L j, ∀ r, |∑ j, (c j (k j) r - ∑ l, p j l * c j l r)| ≤ 2 * Λ := by
  classical
  let P : (Σ j, L j) → ℝ := fun i => p i.1 i.2
  let C : (Σ j, L j) → R → ℝ := fun i => c i.1 i.2
  have hP : Prob Sigma.fst P :=
    ⟨fun i => hp _ _, fun j => (group_sum P j).trans (hs j)⟩
  obtain ⟨w, hw, hz, _, h⟩ := round_weights hP hΛ (c := C) (fun i => hc _ _)
  choose k hk using choose_unit hw hz
  refine ⟨k, fun r => ?_⟩
  have hsum (j : J) : (∑ l, w ⟨j, l⟩ * c j l r) = c j (k j) r := by
    rw [sum_eq_single (k j)]
    · rw [hk j, one_mul]
    · intro l _ hl
      have hne : (⟨j, l⟩ : Σ j, L j) ≠ ⟨j, k j⟩ := by simpa
      have hm := hw.pair_le (i := ⟨j, k j⟩) (k := ⟨j, l⟩) rfl hne
      have hl0 : w ⟨j, l⟩ = 0 := by linarith [hw.1 ⟨j, l⟩, hk j]
      rw [hl0, zero_mul]
    · simp
  have hr := h r
  unfold value at hr
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at hr
  rw [sum_sub_distrib]
  simpa only [C, P, hsum] using hr

end


/-- Nonnegativity of Λ for a nonempty family of groups follows from the column bound and probability normalization. -/
private theorem grouped_rounding_nonempty [Fintype J] [Nonempty J] {L : J → Type*}
    [∀ j, Fintype (L j)] (c : ∀ j, L j → R → ℝ) (p : ∀ j, L j → ℝ)
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (hc : ∀ j l, ∑ r, |c j l r| ≤ Λ) :
    ∃ k : ∀ j, L j, ∀ r, |∑ j, (c j (k j) r - ∑ l, p j l * c j l r)| ≤ 2 * Λ := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨l, _, _⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ l, p j l ≠ 0 by rw [hs j]; norm_num)
  exact grouped_rounding c p hp hs ((sum_nonneg fun _ _ => abs_nonneg _).trans (hc j l)) hc

/-- Simultaneous selection for finitely many centered observables, allowing a distinct positive scale for each row. -/
private theorem scaled_selection [Fintype J] {L : J → Type*} [∀ j, Fintype (L j)]
    (c : ∀ j, L j → R → ℝ) (p : ∀ j, L j → ℝ) (s : R → ℝ)
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (h0 : ∀ j r, ∑ l, p j l * c j l r = 0) (hscale : ∀ r, 0 < s r)
    (hΛ : 0 ≤ Λ) (hc : ∀ j l, ∑ r, |c j l r| / s r ≤ Λ) :
    ∃ k : ∀ j, L j, ∀ r, |∑ j, c j (k j) r| ≤ 2 * Λ * s r := by
  obtain ⟨k, hk⟩ := grouped_rounding (fun j l r => c j l r / s r) p hp hs hΛ
    (fun j l => by simpa only [abs_div, abs_of_pos (hscale _)] using hc j l)
  refine ⟨k, fun r => ?_⟩
  have hr := hk r
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul, h0, zero_mul, sub_zero, abs_mul,
    abs_inv, abs_of_pos (hscale r)] at hr
  rw [← div_eq_mul_inv] at hr
  exact (div_le_iff₀ (hscale r)).mp hr


end CriticalNS.Rounding

end Shard_Rounding

section Shard_HeatTransport

/-! §3. Terminal-time derivative of transport with a varying heat input. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart PDE.Analysis PDE.Analysis.ODE CriticalNS.Fourier CriticalNS.Scheme
open scoped NNReal ContDiff

variable {a b s t L r₀ d ν R : ℝ} {u : ℝ → Vec → Vec} {κ : ℝ → Vec → ℝ}
  {Du : ℝ → Vec → Vec →L[ℝ] Vec} {K : ℝ≥0} {v Y : Velocity}

theorem smooth_transport_final_varying (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) {F : ℝ → Vec → ℝ} (hF : SpatiallySmooth F (Icc a b)) :
    SpatiallySmooth (fun r => transport u κ a b r s (F r)) (Icc a b) :=
  fun n => (((smooth_attenuation hv hu hκ hs).mul hF) n).comp (smooth_flow_initial hv (hu n) hs)

/-! Along the forward characteristic, fixing the spatial position back to the initial point requires the heat input to be time-differentiable only there. -/
private theorem transport_final_varying (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    {F : ℝ → Vec → ℝ} {G : Vec → ℝ} (hF : SpatiallySmooth F (Icc a b))
    (hd : ∀ x, HasDerivWithinAt (fun r => F r x) (G x) (Icc a b) t) (x : Vec) :
    HasDerivWithinAt (fun r => transport u κ a b r s (F r) x)
      (transport u κ a b t s G x - generator u κ t (transport u κ a b t s (F t)) x)
      (Icc a b) t := by
  have h := hv.isLipschitzFieldOn
  have hh := fixed_deriv_of_material h hs ht
    (G := fun y => transport u κ a b t s G y - κ t y * transport u κ a b t s (F t) y)
    (smooth_transport_final_varying hv hu hκ hs hF 1) (fun y => by
      have hc : ContinuousOn (fun r => κ r (flowOn u a b r s y)) (Icc a b) :=
        (hκ 0).continuousOn.comp (continuousOn_id.prodMk (h.continuousOn_flowOn_time hs y))
          fun _ hr => ⟨hr, mem_univ _⟩
      have he := (((primitive_deriv hc hs ht).neg).exp).mul (hd y)
      refine (he.congr_of_mem (fun r hr => transport_flow h κ hr hs (F r) y) ht).congr_deriv ?_
      rw [transport_flow h κ ht hs, transport_flow h κ ht hs, attenuation, Pi.neg_apply]
      ring) x
  exact hh.congr_deriv (by unfold generator; ring)

theorem HeatImpulse.spatial (h : HeatImpulse L d ν s R Y) (hd : 0 < d) (hL : 0 < L)
    (i : Axis) (I : Set ℝ) : SpatiallySmooth (fun r y => Y r (wrap y) i) I := by
  obtain ⟨μ, _, f, _, _, _, hf, _, _, _, _, rfl⟩ := h
  let F (r : ℝ) := physicalPotential L d ν μ f (r-s)
  have hm := finite_bandSymbol (div_pos hd hL)
  let c (r : ℝ) (k : Axis → ℤ) := sliceCoeff (F r) k i
  have hc (k : Axis → ℤ) (r : ℝ) :
      c r k = Real.exp (-(frequencySquare k * (ν * (r-s) / L^2))) •
        sliceCoeff (physicalPotential L d ν μ f 0) k i := by
    rw [show c r k = sliceCoeff (physicalPotential L d ν μ f (r-s)) k i from rfl,
      physicalPotential_coeff hd hL ν (r-s) hf]
    rfl
  have hs : SpatiallySmooth (fun r => realSynthesis (c r) ∘ wrap) I := by
    refine smooth_finite_synthesis hm.1.toFinset ?_ ?_
    · intro r _ k hk
      have hz : bandSymbol (d/L) k = 0 := by simpa [Function.mem_support] using hk
      rw [hc, physicalPotential, heatBandSymbol_initial, sliceCoeff_smul,
        sliceCoeff_vectorPotential (hm.smooth_vectorDensity hf), hm.coeff_vectorDensity hf, hz]
      simp
    · intro k _
      simp_rw [hc]
      fun_prop
  intro n
  refine (hs n).congr fun r _ => ?_
  exact congrArg (· ∘ wrap) (realSynthesis_mFourierCoeff
    (smooth_physicalPotential hd hL ν (r-s) hf i))

/-- Slices after heat-time differentiation remain a jointly continuous spatially smooth family. -/
theorem HeatImpulse.spatial_laplacian (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (i : Axis) :
    SpatiallySmooth (fun r y => ((ν / L^2) • laplacianSlice (Y r)) (wrap y) i) (Icc a b) := by
  have hF := h.spatial hd hL i (Icc a b)
  intro n
  refine (hF.laplace.scaled (ν / L^2) n).congr fun r hr => ?_
  funext x
  rw [Pi.smul_apply, PiLp.smul_apply, laplacianSlice_lift i (fun _ => rfl) (hF.slice hr)]
  rfl

/-- For an endpoint-dependent input, the time derivative is U G − B U F; the same formula and continuity in the intermediate time persist after arbitrary spatial differentiation. -/
private theorem advect_final_varying_jet (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) {F G : Velocity}
    (hF : ∀ i, SpatiallySmooth (fun r y => F r (wrap y) i) (Icc a b))
    (hG : ∀ i, SpatiallySmooth (fun r y => G r (wrap y) i) (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => F z x) (G r x) (Icc a b) r)
    (l : List Axis) (x : Torus) :
    let X := fun r => advect u κ a b r s (F r)
    let H := fun r => advect u κ a b r s (G r) - generatorSlice u κ r (X r)
    ContinuousOn (fun r => partialsSlice l (H r) x) (Icc a b) ∧
      ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => partialsSlice l (X z) x)
        (partialsSlice l (H r) x) (Icc a b) r := by
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  let X := fun r => advect u κ a b r s (F r)
  let H := fun r => advect u κ a b r s (G r) - generatorSlice u κ r (X r)
  have hcoord (i : Axis) :
      ContinuousOn (fun r => partialsSlice l (H r) (wrap y) i) (Icc a b) ∧
        ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => partialsSlice l (X z) (wrap y) i)
          (partialsSlice l (H r) (wrap y) i) (Icc a b) r := by
    let f := fun r z => F r (wrap z) i
    let g := fun r z => G r (wrap z) i
    let Z := fun r => transport u κ a b r s (f r)
    let D := fun r => transport u κ a b r s (g r) - generator u κ r (Z r)
    have hZ : SpatiallySmooth Z (Icc a b) := smooth_transport_final_varying hv hu hκ hs (hF i)
    have hD : SpatiallySmooth D (Icc a b) :=
      (smooth_transport_final_varying hv hu hκ hs (hG i)).sub_scalar (hu.generator hκ hZ)
    have hX (r : ℝ) (hr : r ∈ Icc a b) : ∀ z, X r (wrap z) i = Z r z :=
      advect_wrap hv.isLipschitzFieldOn hp hq hs hr (F r) i
    have hH (r : ℝ) (hr : r ∈ Icc a b) : ∀ z, H r (wrap z) i = D r z := by
      intro z
      unfold H
      rw [Pi.sub_apply, PiLp.sub_apply, advect_wrap hv.isLipschitzFieldOn hp hq hs hr,
        generatorSlice_lift hp hq hr i (hX r hr) ((hZ.slice hr).differentiable (by simp))]
      rfl
    have hd (z : Vec) (r : ℝ) (hr : r ∈ Icc a b) :
        HasDerivWithinAt (fun q => Z q z) (D r z) (Icc a b) r := by
      refine transport_final_varying hv hu hκ hr hs (hF i) (G := g r) (fun w => ?_) z
      exact (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt r
        (heq (wrap w) r hr)
    have hD' (r : ℝ) (hr : r ∈ Icc a b) :
        partialsSlice l (H r) (wrap y) i = jet 1 l (D r) y :=
      partialsSlice_lift i (hH r hr) (hD.slice hr) l y
    refine ⟨(continuousOn_slice (hD.jet 1 l 0) y).congr hD', fun r hr => ?_⟩
    rw [hD' r hr]
    exact (time_deriv_jet hZ hD hd 1 l y hr).congr_of_mem
      (fun q hq' => partialsSlice_lift i (hX q hq') (hZ.slice hq') l y) hr
  exact ⟨continuousOn_of_coords (fun i => (hcoord i).1),
    fun r hr => hasDerivWithinAt_vec (fun i => (hcoord i).2 r hr)⟩

/-- The drift is divided by L for unit periodic coordinates, while the damping keeps its fixed coefficient. -/
@[expose] def physicalGenerator (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  generatorSlice (coarseDrift L (retained L r₀) (wavelength L) v)
    (fun r y => fixedDamping * totalEnvelope positiveKernel L (retained L r₀)
      (wavelength L) v r y) t f

@[expose] def transportDiffusion (ν L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  physicalGenerator L r₀ v t f - (ν / L^2) • laplacianSlice f

/-- Terminal-time derivative of the solution evaluated on an arbitrary given heat slice. -/
@[expose] def solutionSlope (ν L r₀ : ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) : Slice :=
  solution L (retained L r₀) (wavelength L) v a b t s ((ν / L^2) • laplacianSlice f) -
    physicalGenerator L r₀ v t (solution L (retained L r₀) (wavelength L) v a b t s f)

private theorem solutionSlope_eq (ν L r₀ : ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) :
    solutionSlope ν L r₀ v a b t s f =
      -(ν • solutionCommutator L r₀ v a b t s f) - transportDiffusion ν L r₀ v t
        (solution L (retained L r₀) (wavelength L) v a b t s f) := by
  rw [solutionSlope, solution_smul, solutionCommutator, transportDiffusion, smul_smul,
    ← div_eq_mul_inv, smul_sub]
  abel

private theorem smooth_physicalGenerator {f : Slice} (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hf : SmoothSlice f) : SmoothSlice (physicalGenerator L r₀ v t f) := by
  obtain ⟨hu, hκ, hp, hq, _⟩ := dyadic_coefficients hL h₀ hv
  exact smooth_generatorSlice hu hκ hp hq ht hf

theorem smooth_solutionSlope {f : Slice} (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) (ν : ℝ) :
    SmoothSlice (solutionSlope ν L r₀ v a b t s f) :=
  (smooth_dyadic_solution hL h₀ hv ht hs ((smooth_laplacianSlice hf).smul _)).sub
    (smooth_physicalGenerator hL h₀ hv ht (smooth_dyadic_solution hL h₀ hv ht hs hf))

theorem HeatImpulse.solution_deriv (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hs : s ∈ Icc a b)
    (l : List Axis) (x : Torus) :
    ContinuousOn (fun r => partialsSlice l (solutionSlope ν L r₀ v a b r s (Y r)) x) (Icc a b) ∧
    ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => partialsSlice l
      (solution L (retained L r₀) (wavelength L) v a b z s (Y z)) x)
      (partialsSlice l (solutionSlope ν L r₀ v a b r s (Y r)) x) (Icc a b) r := by
  obtain ⟨hu, hκ, hp, hq, _, hfield⟩ := dyadic_coefficients hL h₀ hv
  exact advect_final_varying_jet hfield hu hκ hp hq hs (F := Y)
    (G := fun r => (ν / L^2) • laplacianSlice (Y r))
    (fun i => h.spatial hd hL i _) (h.spatial_laplacian hd hL)
    (fun y r _ => (h.hasDerivAt hd hL r y).hasDerivWithinAt) l x

end CriticalNS.Damped

end Shard_HeatTransport

section Shard_PrefixIntegral

/-! §3. Commute the signed finite sum with the time integral before bounding the sum at intermediate times. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier CriticalNS.Scheme

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {a b t L r₀ : ℝ}
  {v : Velocity} {Y : ι → ℝ → Slice}

/-! When the right endpoint coincides with the source time, the time integral vanishes; equality is retained in the summation condition. -/
theorem integral_time_prefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ι → ℝ → E} (hs : ∀ j ∈ I, a ≤ s j)
    (hG : ∀ j ∈ I, ContinuousOn (G j) (Icc a t)) :
    (∫ r in Icc a t, ∑ j ∈ I.filter (fun j => s j ≤ r), G j r) =
      ∑ j ∈ I.filter (fun j => s j ≤ t), ∫ r in Icc (s j) t, G j r := by
  let H (j : ι) := (Ici (s j)).indicator (G j)
  have hH (j : ι) (hj : j ∈ I) : IntegrableOn (H j) (Icc a t) :=
    (hG j hj).integrableOn_Icc.indicator measurableSet_Ici
  have he (r : ℝ) :
      (∑ j ∈ I.filter (fun j => s j ≤ r), G j r) = ∑ j ∈ I, H j r := by
    simp only [Finset.sum_filter, H, Set.indicator, mem_Ici]
  simp_rw [he]
  rw [integral_finsetSum I hH, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi : Icc a t ∩ Ici (s j) = Icc (s j) t :=
    Set.ext fun q => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hs j hj).trans h.1, h.2⟩, h.1⟩⟩
  unfold H
  rw [setIntegral_indicator measurableSet_Ici, hi]
  split
  · rfl
  · next h => rw [Icc_eq_empty h, setIntegral_empty]

private theorem integrable_time_prefix {G : ι → ℝ → Slice}
    (hG : ∀ j ∈ I, ContinuousOn (Function.uncurry (G j)) (Icc a t ×ˢ univ)) (s : ι → ℝ) :
    Integrable (Function.uncurry fun r => ∑ j ∈ I.filter (fun j => s j ≤ r), G j r)
      ((volume.restrict (Icc a t)).prod dx) := by
  let H (j : ι) := (Prod.fst ⁻¹' Ici (s j) : Set (ℝ × Torus)).indicator (Function.uncurry (G j))
  have hH (j : ι) (hj : j ∈ I) :
      Integrable (H j) ((volume.restrict (Icc a t)).prod dx) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((hG j hj).integrableOn_compact (μ := volume.prod dx)
      (isCompact_Icc.prod isCompact_univ)).indicator (measurable_fst measurableSet_Ici)
  refine (integrable_finsetSum I hH).congr <| .of_forall fun p => ?_
  simp only [Function.uncurry, H, Set.indicator, mem_preimage, mem_Ici, Finset.sum_apply,
    Finset.sum_filter]

/-- Fix the terminal time t and retain the full signed sum at the intermediate time r. -/
@[expose] def commutatorProfile (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι)
    (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t r : ℝ) : Slice :=
  transportedCommutator L r₀ v a b t r (prefixSolution L r₀ v a b I s ω Y r t)

/-- Define the error via the finite sum of the commutators [Δ, U] on each source; the integral representation is proved separately. -/
@[expose] def commutatorError (ν L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι)
    (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t : ℝ) : Slice :=
  ν • ∑ j ∈ I.filter (fun j => s j ≤ t), ω j t • solutionCommutator L r₀ v a b t (s j) (Y j t)

theorem smooth_commutatorError (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) :
    SmoothSlice (commutatorError ν L r₀ v a b I s ω Y t) := by
  refine SmoothSlice.smul (smoothSlice_sum _ fun j hj => ?_) _
  have hi := (Finset.mem_filter.mp hj).1
  exact (smooth_solutionCommutator hL h₀ hv ht (hs j hi) (hY j hi)).smul _

private theorem integrable_commutatorProfile (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (l : List Axis) :
    Integrable (Function.uncurry fun r => partialsSlice l (commutatorProfile L r₀ v a b I s ω Y t r))
      ((volume.restrict (Icc a t)).prod dx) := by
  let G (j : ι) (r : ℝ) := (-ω j t) • partialsSlice l
    (commutatorKernel L r₀ v a b t (s j) (Y j t) r)
  have hG (j : ι) (hj : j ∈ I) : ContinuousOn (Function.uncurry (G j)) (Icc a t ×ˢ univ) :=
    (continuousOn_const (c := -ω j t)).smul <|
      (continuousOn_commutatorKernel hL h₀ hv ht (hs j hj) (hY j hj) l).mono
        (Set.prod_mono (Icc_subset_Icc le_rfl ht.2) subset_rfl)
  refine (integrable_time_prefix hG s).congr ?_
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  have hr : p.1 ∈ Icc a b := ⟨hp.1.1, hp.1.2.trans ht.2⟩
  exact congrFun (transportedCommutator_prefix hL h₀ hv ht hr hs hY ω l).symm p.2

/-- The finite sum of the raw [Δ, U] terms equals the integral of U(t, r)[Δ, B(r)]Ψ(r; t),
and remains valid after arbitrary ordered partial derivatives; here both ω and the heat inputs are evaluated solely at t. -/
private theorem commutatorError_integral (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (l : List Axis) (x : Torus) :
    partialsSlice l (commutatorError ν L r₀ v a b I s ω Y t) x =
      ν • ∫ r in Icc a t, partialsSlice l (commutatorProfile L r₀ v a b I s ω Y t r) x := by
  let J := I.filter (fun j => s j ≤ t)
  let F (j : ι) := solutionCommutator L r₀ v a b t (s j) (Y j t)
  let G (j : ι) (r : ℝ) := (-ω j t) • partialsSlice l
    (commutatorKernel L r₀ v a b t (s j) (Y j t) r) x
  have hF (j : ι) (hj : j ∈ J) : SmoothSlice (F j) := by
    have hi := (Finset.mem_filter.mp hj).1
    exact smooth_solutionCommutator hL h₀ hv ht (hs j hi) (hY j hi)
  have hG (j : ι) (hj : j ∈ I) : ContinuousOn (G j) (Icc a t) :=
    (continuousOn_const (c := -ω j t)).smul <| continuousOn_time_slice
      (continuousOn_commutatorKernel hL h₀ hv ht (hs j hj) (hY j hj) l)
      (Icc_subset_Icc le_rfl ht.2) x
  change partialsSlice l (ν • ∑ j ∈ J, ω j t • F j) x = _
  rw [partialsSlice_smul (smoothSlice_sum J (w := fun j => ω j t • F j)
    fun j hj => (hF j hj).smul _), partialsSlice_sum_smul hF, Pi.smul_apply, Finset.sum_apply]
  refine congrArg (ν • ·) ?_
  symm
  calc
    _ = ∫ r in Icc a t, ∑ j ∈ I.filter (fun j => s j ≤ r), G j r := by
        refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
        have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
        have he := congrFun (transportedCommutator_prefix hL h₀ hv ht hr' hs hY ω l) x
        rw [Finset.sum_apply] at he
        exact he
    _ = ∑ j ∈ J, ∫ r in Icc (s j) t, G j r :=
        integral_time_prefix (s := s) (fun j hj => (hs j hj).1) hG
    _ = _ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hi, hst⟩ := Finset.mem_filter.mp hj
        unfold F G
        rw [integral_smul, Pi.smul_apply, solutionCommutator_integral hL h₀ hv ht (hs j hi)
          hst (hY j hi), neg_smul, smul_neg]

end CriticalNS.Damped

end Shard_PrefixIntegral

section Shard_PrefixBound

/-! §3. Time integral of the commutator term, retaining the finite time window and distinct decay rates at the two endpoints. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier CriticalNS.Scheme
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {a b t L r₀ d z ν B U A rate p q : ℝ}
  {v : Velocity} {Y : ι → ℝ → Slice} {ω : ι → ℝ → ℝ} {k : ℕ}

private theorem integral_past_exp (hrate : 0 < rate) (hat : a ≤ t) :
    (∫ r in Icc a t, Real.exp (-(rate * (t-r)))) =
      (1 - Real.exp (-(rate * (t-a)))) / rate := by
  let E (r : ℝ) := Real.exp (-(rate * (t-r)))
  have hd (r : ℝ) : HasDerivAt (fun y => E y / rate) (E r) r := by
    have he := (((((hasDerivAt_const r t).sub (hasDerivAt_id' r)).const_mul rate).neg).exp).div_const rate
    refine he.congr_deriv ?_
    change E r * -(rate * (0 - 1)) / rate = E r
    simp [hrate.ne']
  have hc : Continuous E := by unfold E; fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (hc.intervalIntegrable _ _)]
  simp [E, sub_div]

private theorem interpolation_exp (hU : 0 ≤ U) (hA : 0 ≤ A) (p q x : ℝ) :
    (U * Real.exp (-(p*x))) ^ (2/3 : ℝ) * (A * Real.exp (-(q*x))) ^ (1/3 : ℝ) =
      (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) * Real.exp (-(((2*p+q)/3)*x)) := by
  rw [Real.mul_rpow hU (Real.exp_pos _).le, Real.mul_rpow hA (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

@[expose] def commutatorConstant (k : ℕ) (z : ℝ) : ℝ :=
  (normCost k).toReal * (commutatorCost k).toReal *
    (midConstant * z + farConstant * (z ^ 2)⁻¹)

theorem commutatorConstant_nonneg (k : ℕ) (hz : 0 ≤ z) : 0 ≤ commutatorConstant k z := by
  unfold commutatorConstant
  have hm := midConstant_nonneg
  have hf := farConstant_nonneg
  positivity

/-! The two input endpoints may carry distinct heat decay rates. -/
private theorem TransportOn.commutatorProfile_bound (hv : TransportOn v a b) {r : ℝ}
    (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀) (hz : 0 < z) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a t)
    (hΔ : L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ Real.sqrt B)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hf : SmoothSlice (prefixSolution L r₀ v a b I s ω Y r t))
    (htop : sliceNorm L d (2 + k) ∞ (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (U * Real.exp (-(p * (t-r)))))
    (hone : sliceNorm L d (2 + k) 1 (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (A * Real.exp (-(q * (t-r))))) :
    ENNReal.ofReal (d ^ 2) * sliceNorm L d k 1 (commutatorProfile L r₀ v a b I s ω Y t r) ≤
      ENNReal.ofReal (commutatorConstant k z * Real.sqrt B * (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) *
        Real.exp (-(((2*p+q)/3) * (t-r)))) := by
  have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
  have h := solution_commutator_bound hz hL hd h₀ hv.continuous hv.smooth hv.div hr' ht hr.2
    hk hΔ hf (mul_nonneg hU (Real.exp_pos _).le) (mul_nonneg hA (Real.exp_pos _).le) htop hone
  rw [ENNReal.ofReal_pow hd.le]
  refine h.trans_eq ?_
  rw [interpolation_exp hU hA]
  rw [← ENNReal.ofReal_toReal (normCost_finite k),
    ← ENNReal.ofReal_toReal (commutatorCost_ne_top k),
    ← ENNReal.ofReal_mul (ENNReal.toReal_nonneg (a := commutatorCost k)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, commutatorConstant]
  congr 1
  ring

private theorem prefix_filter (I : Finset ι) (s : ι → ℝ) {r : ℝ} (hr : r ≤ t) :
    (I.filter (fun j => s j ≤ t)).filter (fun j => s j ≤ r) =
      I.filter (fun j => s j ≤ r) := by
  ext j
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hr⟩, h.2⟩⟩

/-- Only the weighted average of the two heat decay rates need be strictly positive; columns starting after t require no hypothesis. -/
private theorem TransportOn.commutator_integral_bound (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀) (hz : 0 < z) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ≤ t → a ≤ s j)
    (hY : ∀ j ∈ I, s j ≤ t → SmoothSlice (Y j t))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ Real.sqrt B)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hpq : 0 < (2*p+q)/3)
    (htop : ∀ r ∈ Icc a t, sliceNorm L d (2 + k) ∞ (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (U * Real.exp (-(p * (t-r)))))
    (hone : ∀ r ∈ Icc a t, sliceNorm L d (2 + k) 1 (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (A * Real.exp (-(q * (t-r))))) (ν : ℝ) :
    ENNReal.ofReal (d ^ 2) * sliceNorm L d k 1 (commutatorError ν L r₀ v a b I s ω Y t) ≤
      ENNReal.ofReal (|ν| * (commutatorConstant k z * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ))) *
        ((1 - Real.exp (-(((2*p+q)/3) * (t-a)))) / ((2*p+q)/3))) := by
  let J := I.filter (fun j => s j ≤ t)
  let C := commutatorConstant k z * Real.sqrt B * (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ))
  let E (r : ℝ) := Real.exp (-(((2*p+q)/3) * (t-r)))
  let F (r : ℝ) (j : List Axis) := partialsSlice j (commutatorProfile L r₀ v a b J s ω Y t r)
  have hr₀ := hd.trans_le h₀
  have hC : 0 ≤ C := by
    have h := commutatorConstant_nonneg k hz.le
    unfold C
    positivity
  have hsJ (j : ι) (hj : j ∈ J) : s j ∈ Icc a b := by
    obtain ⟨hi, hst⟩ := Finset.mem_filter.mp hj
    exact ⟨hs j hi hst, hst.trans ht.2⟩
  have hYJ (j : ι) (hj : j ∈ J) : SmoothSlice (Y j t) := by
    obtain ⟨hi, hst⟩ := Finset.mem_filter.mp hj
    exact hY j hi hst
  have he : commutatorError ν L r₀ v a b J s ω Y t =
      commutatorError ν L r₀ v a b I s ω Y t := by
    rw [commutatorError, commutatorError, show J.filter (fun j => s j ≤ t) = J from
      prefix_filter I s le_rfl]
  have hi : IntegrableOn (fun r => C * E r) (Icc a t) :=
    (show Continuous (fun r => C * E r) by unfold E; fun_prop).continuousOn.integrableOn_Icc
  have hb : ∀ᵐ r ∂volume.restrict (Icc a t), ENNReal.ofReal (d ^ 2) *
      physicalNorm L d k 1 (F r) ≤ ENNReal.ofReal (C * E r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
    have hP : prefixSolution L r₀ v a b J s ω Y r t = prefixSolution L r₀ v a b I s ω Y r t := by
      unfold prefixSolution J
      rw [prefix_filter I s hr.2]
    have hf : SmoothSlice (prefixSolution L r₀ v a b J s ω Y r t) := by
      refine smooth_negative (smoothSlice_sum _ fun j hj => ?_)
      have hj' := (Finset.mem_filter.mp hj).1
      exact (smooth_dyadic_solution hL hr₀ hv.continuous hr' (hsJ j hj') (hYJ j hj')).smul _
    exact hv.commutatorProfile_bound hL hd h₀ hz hk ht hr (hΔ r hr) hU hA hf
      (hP.symm ▸ htop r hr) (hP.symm ▸ hone r hr)
  rw [← he]
  refine (physicalNorm_integral_le (F := F) (ν := ν) hL hd.le (sq_nonneg d)
    (fun j _ => integrable_commutatorProfile hL hr₀ hv.continuous ht hsJ hYJ ω j)
    (fun j _ => commutatorError_integral hL hr₀ hv.continuous ht hsJ hYJ ω ν j)
    hi (.of_forall fun r => mul_nonneg hC (Real.exp_pos _).le) hb).trans_eq ?_
  rw [integral_const_mul, ← mul_assoc]
  unfold E
  rw [integral_past_exp hpq ht.1]

/-- Exact finite-window factor retained after changing variables to heat time. -/
@[expose] def heatWindow (d ν c a t : ℝ) : ℝ :=
  (1 - Real.exp (-(c / bandTime d ν * (t-a)))) / c

theorem heatWindow_le_inv {c : ℝ} (hc : 0 < c) (d ν a t : ℝ) :
    heatWindow d ν c a t ≤ c⁻¹ :=
  (div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hc.le).trans_eq
    (one_div _)

theorem heatWindow_nonneg {c : ℝ} (hc : 0 < c) (hd : 0 < d) (hν : 0 < ν) (hat : a ≤ t) :
    0 ≤ heatWindow d ν c a t :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (div_pos hc (bandTime_pos hd hν)).le (sub_nonneg.mpr hat))))) hc.le

/-- Using ν T₀ = d² cancels the diffusive scale exactly, leaving only the reciprocal of the weighted average decay rate on the continuous window. -/
private theorem TransportOn.commutator_heat_bound (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀) (hz : 0 < z) (hk : k ≤ 6)
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ≤ t → a ≤ s j)
    (hY : ∀ j ∈ I, s j ≤ t → SmoothSlice (Y j t))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ Real.sqrt B)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hpq : 0 < (2*p+q)/3) (hν : 0 < ν)
    (htop : ∀ r ∈ Icc a t, sliceNorm L d (2 + k) ∞ (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (U * Real.exp (-(p / bandTime d ν * (t-r)))))
    (hone : ∀ r ∈ Icc a t, sliceNorm L d (2 + k) 1 (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (A * Real.exp (-(q / bandTime d ν * (t-r))))) :
    sliceNorm L d k 1 (commutatorError ν L r₀ v a b I s ω Y t) ≤
      ENNReal.ofReal (commutatorConstant k z * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) * heatWindow d ν ((2*p+q)/3) a t) := by
  have hav : (2 * (p / bandTime d ν) + q / bandTime d ν) / 3 =
      ((2*p+q)/3) / bandTime d ν := by ring
  have hp' := hav.symm ▸ div_pos hpq (bandTime_pos hd hν)
  have hh := hv.commutator_integral_bound hL hd h₀ hz hk ht hs hY hΔ hU hA hp' htop hone ν
  rw [hav, abs_of_pos hν] at hh
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hd 2)).ne'
    ENNReal.ofReal_ne_top).mp (hh.trans_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg d), heatWindow]
  congr 1
  generalize 1 - Real.exp _ = e
  unfold bandTime
  field_simp

end CriticalNS.Damped

end Shard_PrefixBound

section Shard_TimeAtoms

/-! §3. Record atoms produced by activated sources against C¹ test functions on a closed time window. -/

namespace CriticalNS.Damped

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b s : ℝ} {φ w : ℝ → ℝ} {X H : ℝ → E}

/-! The negated weighted source −wX activates at s, and the test function vanishes at b. -/
private theorem integral_time_atom (hs : s ∈ Icc a b)
    (hH : ContinuousOn H (Icc a b))
    (hX : ∀ r ∈ Icc a b, HasDerivWithinAt X (H r) (Icc a b) r)
    (hw : ContDiff ℝ 1 w) (hw₀ : w s = 1)
    (hφ : ContDiff ℝ 1 φ) (hb : φ b = 0) :
    let Q := fun r => φ r • ((-w r) • H r + (-(deriv w r)) • X r) +
      deriv φ r • ((-w r) • X r)
    ContinuousOn Q (Icc a b) ∧ (∫ r in Icc s b, Q r) = φ s • X s := by
  let F (r : ℝ) := φ r • ((-w r) • X r)
  let Q (r : ℝ) := φ r • ((-w r) • H r + (-(deriv w r)) • X r) +
    deriv φ r • ((-w r) • X r)
  have hXc : ContinuousOn X (Icc a b) := fun r hr => (hX r hr).continuousWithinAt
  have hc : ContinuousOn Q (Icc a b) :=
    (hφ.continuous.continuousOn.smul ((hw.continuous.continuousOn.neg.smul hH).add
      (hw.continuous_deriv_one.continuousOn.neg.smul hXc))).add
      (hφ.continuous_deriv_one.continuousOn.smul (hw.continuous.continuousOn.neg.smul hXc))
  have hf (r : ℝ) (hr : r ∈ Icc a b) : HasDerivWithinAt F (Q r) (Icc a b) r :=
    ((hφ.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt).smul
      (((hw.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt.neg).smul (hX r hr))
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hfc : ContinuousOn F (Icc a b) := fun r hr => (hf r hr).continuousWithinAt
  have hi : IntervalIntegrable Q volume s b :=
    (hc.mono (by rw [uIcc_of_le hs.2]; exact hsub)).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 (hfc.mono hsub)
    (fun r hr => ((hf r (hsub (mem_Icc_of_Ioo hr))).mono hsub).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)) hi
  refine ⟨hc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2, he]
  simp [F, hb, hw₀]

/-- Multiple sources may activate simultaneously; the sign and weight of each initial atom are determined by termwise integration by parts. -/
private theorem integral_time_atoms {ι : Type} {I : Finset ι} {s : ι → ℝ} {w : ι → ℝ → ℝ}
    {X H : ι → ℝ → E} (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hH : ∀ j ∈ I, ContinuousOn (H j) (Icc a b))
    (hX : ∀ j ∈ I, ∀ r ∈ Icc a b, HasDerivWithinAt (X j) (H j r) (Icc a b) r)
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (w j)) (hw₀ : ∀ j ∈ I, w j (s j) = 1)
    (hφ : ContDiff ℝ 1 φ) (hb : φ b = 0) :
    (∫ r in Icc a b, φ r • (∑ j ∈ I.filter (fun j => s j ≤ r),
      ((-w j r) • H j r + (-(deriv (w j) r)) • X j r)) +
        deriv φ r • (∑ j ∈ I.filter (fun j => s j ≤ r), (-w j r) • X j r)) =
      ∑ j ∈ I, φ (s j) • X j (s j) := by
  let Q (j : ι) (r : ℝ) := φ r • ((-w j r) • H j r + (-(deriv (w j) r)) • X j r) +
    deriv φ r • ((-w j r) • X j r)
  have hQ (j : ι) (hj : j ∈ I) : ContinuousOn (Q j) (Icc a b) ∧
      (∫ r in Icc (s j) b, Q j r) = φ (s j) • X j (s j) :=
    integral_time_atom (hs j hj) (hH j hj) (hX j hj) (hw j hj) (hw₀ j hj) hφ hb
  have he : I.filter (fun j => s j ≤ b) = I :=
    Finset.filter_true_of_mem fun j hj => (hs j hj).2
  simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [integral_time_prefix (s := s) (G := Q) (fun j hj => (hs j hj).1)
    (fun j hj => (hQ j hj).1), he]
  exact Finset.sum_congr rfl fun j hj => (hQ j hj).2

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrableOn_time_prefix {ι : Type} {I : Finset ι} {G : ι → ℝ → E}
    (hG : ∀ j ∈ I, ContinuousOn (G j) (Icc a b)) (s : ι → ℝ) :
    IntegrableOn (fun r => ∑ j ∈ I.filter (fun j => s j ≤ r), G j r) (Icc a b) := by
  let H (j : ι) := (Ici (s j)).indicator (G j)
  have hH (j : ι) (hj : j ∈ I) : IntegrableOn (H j) (Icc a b) :=
    (hG j hj).integrableOn_Icc.indicator measurableSet_Ici
  refine (integrable_finsetSum I hH).congr (.of_forall fun r => ?_)
  simp only [Finset.sum_filter, H, Set.indicator, mem_Ici]

end CriticalNS.Damped

end Shard_TimeAtoms

section Shard_PrefixGain

/-! §3. Both endpoints of the two-time prefix carry σ(d), so the factor passes directly through interpolation. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {a b t L r₀ d z B P Q p q γ A W : ℝ}
  {v : Velocity} {Y : ι → ℝ → Slice} {ω : ι → ℝ → ℝ} {k : ℕ}

@[expose] def commutatorScale (B d β : ℝ) : ℝ :=
  B ^ ((2 - 2*β)/3) * d ^ (-(1/3 : ℝ)) * sigma d

private theorem commutatorScale_eq (hd : 0 < d) (B β : ℝ) :
    commutatorScale B d β = balancedCost B d β (sigma d) * sigma d ^ (2/3 : ℝ) := by
  rw [commutatorScale, balancedCost, mul_assoc (_ * _), ← Real.rpow_add (sigma_pos hd)]
  norm_num

private theorem commutatorScale_le (hB : 0 < B) (hd : 0 < d) (β : ℝ) :
    commutatorScale B d β ≤ balancedCost B d β (sigma d) := by
  rw [commutatorScale_eq hd]
  have hs := sigma_pos hd
  exact mul_le_of_le_one_right (by unfold balancedCost; positivity)
    (Real.rpow_le_one hs.le (sigma_le_one d) (by norm_num))

private theorem commutatorScale_long (hd : 1 ≤ d) (B β : ℝ) :
    commutatorScale B d β = B ^ ((2-2*β)/3) * d ^ (-(4/3 : ℝ)) := by
  have hd' := zero_lt_one.trans_le hd
  rw [commutatorScale, sigma, min_eq_right (inv_le_one_of_one_le₀ hd), mul_assoc,
    ← Real.rpow_neg_one, ← Real.rpow_add hd']
  norm_num

theorem commutatorScale_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) :
    commutatorScale B d (3 / 2) ≤ B ^ (-Scale.commutatorDecay) ∧
    d⁻¹ * commutatorScale B d (3 / 2) ≤ B ^ (-Scale.commutatorForceDecay) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have h := commutatorScale_le hB hd' (3 / 2)
  obtain ⟨hu, hu'⟩ := balanced_public hB hd
  exact ⟨h.trans hu, (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd'.le)).trans hu'⟩

theorem commutatorScale_interpolation (hB : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (β : ℝ) :
    Real.sqrt B * ((P * B ^ (-β) * (d ^ 2)⁻¹ * sigma d) ^ (2/3 : ℝ) *
      (Q * Real.sqrt B * d ^ 3 * sigma d) ^ (1/3 : ℝ)) =
    (P ^ (2/3 : ℝ) * Q ^ (1/3 : ℝ)) * commutatorScale B d β := by
  have hs := sigma_pos hd
  have h := balanced_scale hB hd hP hQ (zero_le_one : (0 : ℝ) ≤ 1) β
  rw [mul_one, balancedCost, Real.one_rpow, mul_one] at h
  rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by positivity) hs.le,
    mul_mul_mul_comm, ← Real.rpow_add hs, show (2/3 : ℝ)+1/3 = 1 by norm_num,
    Real.rpow_one, ← mul_assoc, h, commutatorScale, mul_assoc]

/-! Prefactor for the endpoint L¹ bound, retaining the sampling error B^(2γ−2). -/
@[expose] def prefixOneConstant (B γ A W : ℝ) (hq : q < 1/4) (k : ℕ) : ℝ :=
  (normCost k).toReal * impulseConstant hq k * A * W * (B ^ (2*γ-2) + q⁻¹)

theorem prefixOneConstant_nonneg (hB : 0 < B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hq : 0 < q) (hq' : q < 1/4) (γ : ℝ) (k : ℕ) :
    0 ≤ prefixOneConstant B γ A W hq' k := by
  unfold prefixOneConstant
  have hc := impulseConstant_pos hq' k
  positivity

/-- Substitute spaced heat impulses and L¹ summation. The only remaining prefix hypothesis is the signed L∞ bound,
without taking L∞ absolute values on individual atoms beforehand. -/
theorem TransportOn.commutator_heat_impulses (hv : TransportOn v a b)
    (hL : 0 < L) (hB : 0 < B) (hd : B ^ (-γ) ≤ d) (h₀ : d ≤ r₀)
    (hz : 0 < z) (hk : 2 + k ≤ 6) (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ≤ t → a ≤ s j)
    (hsp : Spaced I s (Scale.τ B))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ Real.sqrt B)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hP : 0 ≤ P) (hq : 0 < q) (hq' : q < 1/4)
    (hpq : 0 < (2*p+q)/3) (hw : ∀ j ∈ I, s j ≤ t → |ω j t| ≤ W)
    (hY : ∀ j ∈ I, s j ≤ t → HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j))
    (htop : ∀ r ∈ Icc a t, sliceNorm L d (2+k) ∞ (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (P * Scale.τ B * (d ^ 2)⁻¹ * sigma d *
        Real.exp (-(p / bandTime d (√B)⁻¹ * (t-r))))) :
    sliceNorm L d k 1 (commutatorError (√B)⁻¹ L r₀ v a b I s ω Y t) ≤
      ENNReal.ofReal (commutatorConstant k z *
        (P ^ (2/3 : ℝ) * prefixOneConstant B γ A W hq' (2+k) ^ (1/3 : ℝ)) *
        commutatorScale B d (3/2) * heatWindow d (√B)⁻¹ ((2*p+q)/3) a t) := by
  let Q := prefixOneConstant B γ A W hq' (2+k)
  have hQ : 0 ≤ Q := prefixOneConstant_nonneg hB hA hW hq hq' γ (2+k)
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hν : 0 < (√B)⁻¹ := by positivity
  have hσ := sigma_pos hd'
  have hτ := Scale.τ_pos hB
  have hone (r : ℝ) (hr : r ∈ Icc a t) :
      sliceNorm L d (2+k) 1 (prefixSolution L r₀ v a b I s ω Y r t) ≤
        ENNReal.ofReal (Q * (√B * d^3 * sigma d) * Real.exp (-(q / bandTime d (√B)⁻¹ * (t-r)))) :=
    (hv.prefix_Aone hL hB hd h₀ hk ⟨hr.1, hr.2.trans ht.2⟩ hr.2
      (fun j hj h => ⟨hs j hj (h.trans hr.2), h.trans (hr.2.trans ht.2)⟩)
      hsp hq hq' hA hW (fun j hj h => hw j hj (h.trans hr.2))
      (fun j hj h => hY j hj (h.trans hr.2))).2
  have hU : 0 ≤ P * Scale.τ B * (d ^ 2)⁻¹ * sigma d := by positivity
  have h₁ : 0 ≤ Q * (√B * d^3 * sigma d) := by positivity
  refine (hv.commutator_heat_bound hL hd' h₀ hz (by omega : k ≤ 6) ht hs
    (fun j hj h => (hY j hj h).smooth hd' hL t) hΔ hU h₁ hpq hν htop hone).trans_eq ?_
  rw [Scale.τ_rpow hB, show Q * (√B * d^3 * sigma d) = Q * √B * d^3 * sigma d by ring,
    mul_assoc (commutatorConstant k z) (√B),
    commutatorScale_interpolation hB hd' hP hQ (3/2), ← mul_assoc]

/-- Uniform powers for the total weighted error and its quotient by d; C may absorb actual
selection losses, weight variations, discrete sampling terms, and low-frequency kernel constants. -/
theorem commutator_public_bound {Z : ℝ≥0∞} {C c ν : ℝ}
    (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hc : 0 < c) (hC : 0 ≤ C)
    (hZ : Z ≤ ENNReal.ofReal (C * commutatorScale B d (3 / 2) * heatWindow d ν c a t)) :
    Z ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorDecay) * c⁻¹) ∧
    ENNReal.ofReal d⁻¹ * Z ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorForceDecay) * c⁻¹) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hs := sigma_pos hd'
  have hm : 0 ≤ commutatorScale B d (3/2) := by unfold commutatorScale; positivity
  obtain ⟨h₀, h₁⟩ := commutatorScale_public hB hd
  have h := hZ.trans <| ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
    (heatWindow_le_inv hc d ν a t) (mul_nonneg hC hm)
  refine ⟨h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ hC) (inv_nonneg.mpr hc.le))),
    (mul_le_mul_right h (ENNReal.ofReal d⁻¹)).trans ?_⟩
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd'.le), ← mul_assoc, mul_left_comm d⁻¹ C]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ hC) (inv_nonneg.mpr hc.le))

end CriticalNS.Damped

end Shard_PrefixGain

section Shard_PrefixEquation

/-! §3. Distributional time equation along the diagonal for the two-time prefix. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {a b t L r₀ d ν : ℝ} {v : Velocity}

theorem dyadic_solution_self (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (f : Slice) :
    solution L (retained L r₀) (wavelength L) v a b t t f = f := by
  obtain ⟨_, _, _, _, _, hfield⟩ := dyadic_coefficients hL h₀ hv
  exact advect_self hfield.isLipschitzFieldOn _ ht f

private theorem transportDiffusion_sum_smul {F : ι → Slice}
    (hF : ∀ j ∈ I, SmoothSlice (F j)) (c : ι → ℝ) (ν L r₀ : ℝ) (v : Velocity) (t : ℝ) :
    transportDiffusion ν L r₀ v t (∑ j ∈ I, c j • F j) =
      ∑ j ∈ I, c j • transportDiffusion ν L r₀ v t (F j) := by
  rw [transportDiffusion, physicalGenerator, generatorSlice_sum_smul hF,
    laplacianSlice_sum_smul hF, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transportDiffusion, physicalGenerator, smul_sub, smul_comm _ (c j)]

theorem partialsSlice_add {f g : Slice} (hf : SmoothSlice f) (hg : SmoothSlice g) (l : List Axis) :
    partialsSlice l (f + g) = partialsSlice l f + partialsSlice l g := by
  rw [← sub_neg_eq_add, partialsSlice_sub hf (smooth_negative hg),
    ← neg_one_smul ℝ g, partialsSlice_smul hg, neg_one_smul, sub_neg_eq_add]

theorem partialsSlice_prefixSolution (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (l : List Axis) (x : Torus) :
    partialsSlice l (prefixSolution L r₀ v a b I s ω Y t t) x =
      ∑ j ∈ I.filter (fun j => s j ≤ t), (-ω j t) • partialsSlice l
        (solution L (retained L r₀) (wavelength L) v a b t (s j) (Y j t)) x := by
  let J := I.filter (fun j => s j ≤ t)
  let X (j : ι) := solution L (retained L r₀) (wavelength L) v a b t (s j) (Y j t)
  have hX (j : ι) (hj : j ∈ J) : SmoothSlice (X j) := by
    have hi := (Finset.mem_filter.mp hj).1
    exact smooth_dyadic_solution hL h₀ hv ht (hs j hi) (hY j hi)
  simp only [prefixSolution, ← Finset.sum_neg_distrib, ← neg_smul]
  rw [partialsSlice_sum_smul hX, Finset.sum_apply]
  rfl

theorem commutator_sub_transport (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) :
    commutatorError ν L r₀ v a b I s ω Y t -
      transportDiffusion ν L r₀ v t (prefixSolution L r₀ v a b I s ω Y t t) =
      ∑ j ∈ I.filter (fun j => s j ≤ t), (-ω j t) • solutionSlope ν L r₀ v a b t (s j) (Y j t) := by
  let J := I.filter (fun j => s j ≤ t)
  let X (j : ι) := solution L (retained L r₀) (wavelength L) v a b t (s j) (Y j t)
  have hX (j : ι) (hj : j ∈ J) : SmoothSlice (X j) := by
    have hi := (Finset.mem_filter.mp hj).1
    exact smooth_dyadic_solution hL h₀ hv ht (hs j hi) (hY j hi)
  simp only [prefixSolution, ← Finset.sum_neg_distrib, ← neg_smul]
  rw [transportDiffusion_sum_smul hX, commutatorError, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [solutionSlope_eq, smul_sub, smul_neg, neg_smul, neg_smul, neg_neg, smul_comm ν]

/-! Time derivative away from atoms, with positive signs on both cutoff and diffusion-commutator terms. -/
@[expose] def prefixSlope (ν L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι) (s : ι → ℝ)
    (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t : ℝ) : Slice :=
  commutatorError ν L r₀ v a b I s ω Y t -
    transportDiffusion ν L r₀ v t (prefixSolution L r₀ v a b I s ω Y t t) +
      cutoffError L r₀ v a b I s ω Y t

theorem smooth_prefixSolution (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) : SmoothSlice (prefixSolution L r₀ v a b I s ω Y t t) := by
  refine smooth_negative (smoothSlice_sum _ fun j hj => ?_)
  have hi := (Finset.mem_filter.mp hj).1
  exact (smooth_dyadic_solution hL h₀ hv ht (hs j hi) (hY j hi)).smul _

theorem partialsSlice_prefixSlope (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (l : List Axis) (x : Torus) :
    partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y t) x =
      ∑ j ∈ I.filter (fun j => s j ≤ t),
        ((-ω j t) • partialsSlice l (solutionSlope ν L r₀ v a b t (s j) (Y j t)) x +
        (-(deriv (ω j) t)) • partialsSlice l
          (solution L (retained L r₀) (wavelength L) v a b t (s j) (Y j t)) x) := by
  let J := I.filter (fun j => s j ≤ t)
  let H (j : ι) := solutionSlope ν L r₀ v a b t (s j) (Y j t)
  have hH (j : ι) (hj : j ∈ J) : SmoothSlice (H j) := by
    have hi := (Finset.mem_filter.mp hj).1
    exact smooth_solutionSlope hL h₀ hv ht (hs j hi) (hY j hi) ν
  have hsum : SmoothSlice (∑ j ∈ J, (-ω j t) • H j) :=
    smoothSlice_sum _ (w := fun j => (-ω j t) • H j) fun j hj => (hH j hj).smul _
  rw [prefixSlope, commutator_sub_transport hL h₀ hv ht hs hY, cutoffError,
    partialsSlice_add hsum (smooth_prefixSolution hL h₀ hv ht hs hY _),
    partialsSlice_sum_smul hH, Pi.add_apply, Finset.sum_apply,
    partialsSlice_prefixSolution hL h₀ hv ht hs hY, Finset.sum_add_distrib]
  rfl

/-- Distributional time equation and actual integrability of the integral. The left-hand side is ∫(φD + φ'Ψ) and the right-hand side is the sum
of heat initial data at the activation times, so the distributional derivative is D minus these initial data times Dirac masses.
Test functions need only vanish at the right endpoint; activation at the left endpoint and simultaneous activations are allowed. -/
theorem prefix_distribution {R : ι → ℝ}
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1)
    (l : List Axis) (x : Torus) :
    let P := fun r => partialsSlice l (prefixSolution L r₀ v a b I s ω Y r r) x
    let D := fun r => partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x
    IntegrableOn P (Icc a b) ∧ IntegrableOn D (Icc a b) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ b = 0 →
        (∫ r in Icc a b, φ r • D r + deriv φ r • P r) =
          ∑ j ∈ I, φ (s j) • partialsSlice l (Y j (s j)) x := by
  let X (j : ι) (r : ℝ) := partialsSlice l
    (solution L (retained L r₀) (wavelength L) v a b r (s j) (Y j r)) x
  let H (j : ι) (r : ℝ) := partialsSlice l (solutionSlope ν L r₀ v a b r (s j) (Y j r)) x
  have he (j : ι) (hj : j ∈ I) : ContinuousOn (H j) (Icc a b) ∧
      ∀ r ∈ Icc a b, HasDerivWithinAt (X j) (H j r) (Icc a b) r :=
    (hY j hj).solution_deriv hd hL h₀ hv (hs j hj) l x
  have hc (j : ι) (hj : j ∈ I) : ContinuousOn (X j) (Icc a b) :=
    fun r hr => ((he j hj).2 r hr).continuousWithinAt
  have hf (r : ℝ) (j : ι) (hj : j ∈ I) := (hY j hj).smooth hd hL r
  have hP (r : ℝ) (hr : r ∈ Icc a b) :=
    partialsSlice_prefixSolution hL h₀ hv hr hs (hf r) ω l x
  have hD (r : ℝ) (hr : r ∈ Icc a b) :=
    partialsSlice_prefixSlope hL h₀ hv hr hs (hf r) ω ν l x
  refine ⟨?_, ?_, fun φ hφ hb => ?_⟩
  · have hF (j : ι) (hj : j ∈ I) :
        ContinuousOn (fun r => (-ω j r) • X j r) (Icc a b) :=
      (hw j hj).continuous.continuousOn.neg.smul (hc j hj)
    exact (integrableOn_time_prefix hF s).congr_fun
      (fun r hr => (hP r hr).symm) measurableSet_Icc
  · have hF (j : ι) (hj : j ∈ I) : ContinuousOn
        (fun r => (-ω j r) • H j r + (-(deriv (ω j) r)) • X j r) (Icc a b) :=
      ((hw j hj).continuous.continuousOn.neg.smul (he j hj).1).add
        ((hw j hj).continuous_deriv_one.continuousOn.neg.smul (hc j hj))
    exact (integrableOn_time_prefix hF s).congr_fun
      (fun r hr => (hD r hr).symm) measurableSet_Icc
  · have hat := integral_time_atoms (X := X) (H := H) hs (fun j hj => (he j hj).1)
      (fun j hj => (he j hj).2) hw hw₀ hφ hb
    refine Eq.trans (setIntegral_congr_fun measurableSet_Icc ?_) (hat.trans ?_)
    · intro r hr
      dsimp only
      rw [hD r hr, hP r hr]
    · refine Finset.sum_congr rfl fun j hj => ?_
      unfold X
      rw [dyadic_solution_self hL h₀ hv (hs j hj)]

theorem residualInput_at_time (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) (G : Residual) :
    residualInput hd hL ν t G t = (L / L^3) • vectorPotential
      ((finite_bandSymbol (div_pos hd hL)).residual G) := by
  rw [residualInput, sub_self, residualPotential]
  have he {m m' : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m) (hm' : FiniteSymbol m')
      (h : m = m') : hm.residual G = hm'.residual G := by
    subst m'
    rfl
  rw [he (finite_heatBandSymbol hd hL ν 0) (finite_bandSymbol (div_pos hd hL))
    (heatBandSymbol_initial L d ν)]

/-- Express atoms directly via band potentials of residuals; only columnwise finiteness is needed, with no uniform norm bound. -/
private theorem residual_prefix_distribution {G : ι → Residual}
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hf : ∀ j ∈ I, forceNorm (G j) ≠ ∞) (hm : ∀ j ∈ I, stressNorm L (G j) ≠ ∞)
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1)
    (ν : ℝ) (l : List Axis) (x : Torus) :
    let Y := fun j => residualInput hd hL ν (s j) (G j)
    let P := fun r => partialsSlice l (prefixSolution L r₀ v a b I s ω Y r r) x
    let D := fun r => partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x
    IntegrableOn P (Icc a b) ∧ IntegrableOn D (Icc a b) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ b = 0 →
        (∫ r in Icc a b, φ r • D r + deriv φ r • P r) =
          ∑ j ∈ I, φ (s j) • partialsSlice l ((L / L^3) • vectorPotential
            ((finite_bandSymbol (div_pos hd hL)).residual (G j))) x := by
  let Y := fun j => residualInput hd hL ν (s j) (G j)
  let R := fun j => max (forceNorm (G j)).toReal (stressNorm L (G j)).toReal
  have hY (j : ι) (hj : j ∈ I) : HeatImpulse L d ν (s j) (R j) (Y j) := by
    refine heatImpulse_of_residual hd hL ν _ (le_max_of_le_left ENNReal.toReal_nonneg) ?_ ?_
    · exact (ENNReal.ofReal_toReal (hf j hj)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (ENNReal.ofReal_toReal (hm j hj)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨hP, hD, he⟩ := prefix_distribution hd hL h₀ hv hs hY hw hw₀ l x
  refine ⟨hP, hD, fun φ hφ hb => (he φ hφ hb).trans ?_⟩
  exact Finset.sum_congr rfl fun j _ => by unfold Y; rw [residualInput_at_time]

end CriticalNS.Damped

end Shard_PrefixEquation

section Shard_DampedCutoff

/-!
# Prefix Supremum Constant for Time-Cutoff Errors
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open scoped ENNReal

@[expose] def prefixTopConstant (n k : ℕ) (K W : ℝ) : ℝ :=
  W * (n+1 : ℝ) * (normCost k).toReal * K

theorem prefixTopConstant_nonneg {K W : ℝ} (hK : 0 ≤ K) (hW : 0 ≤ W) (n k : ℕ) :
    0 ≤ prefixTopConstant n k K W := by
  unfold prefixTopConstant
  positivity

end CriticalNS.Damped

end Shard_DampedCutoff
