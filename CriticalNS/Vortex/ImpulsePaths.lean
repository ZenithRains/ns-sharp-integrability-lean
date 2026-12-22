module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import CriticalNS.Scales.Exponents
public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.PulseInteraction
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.HillCommutators
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.TransportCommutator
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving Hill Profiles, Pulse Impulses, and Positive Dual Path Laws

Monograph chapter `CriticalNS.Vortex.ImpulsePaths` consolidating 14 topological layer sections.
-/

public section
noncomputable section

section Shard_OrbitFlow

/-!
# Ideal Paths and Drifted Centers on Closed Windows

Paths are lifted to Euclidean space while the drift is evaluated on the torus
at scale l. Time derivatives are taken within the closed interval, so the
equation constrains intervals of vanishing amplitude as well; drift errors are
estimated separately to cancel the principal velocity.
-/

namespace CriticalNS.Rotations

open Set Metric
open scoped NNReal Topology

@[expose] def IdealMotion (I : Set ℝ) (A : ℝ → ℝ) (ξ : Vec) (X : ℝ → Vec) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt X (A t • ξ) I t

@[expose] def CenterMotion (l : ℝ) (I : Set ℝ) (V : Velocity) (A : ℝ → ℝ) (ξ : Vec) (X : ℝ → Vec) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt X (A t • ξ + V t (scaledWrap l (X t))) I t

@[expose] def idealPath (a : ℝ) (x ξ : Vec) (A : ℝ → ℝ) (t : ℝ) : Vec :=
  x + (∫ r in a..t, A r) • ξ

variable {a b l M U : ℝ} {I : Set ℝ} {x ξ y : Vec}
  {X Y X₀ : ℝ → Vec} {V : Velocity} {A : ℝ → ℝ}

@[simp] theorem idealPath_initial (a : ℝ) (x ξ : Vec) (A : ℝ → ℝ) :
    idealPath a x ξ A a = x := by simp [idealPath]

private theorem idealPath_straight (a : ℝ) (x ξ : Vec) (A : ℝ → ℝ) (I : Set ℝ) :
    StraightOn (idealPath a x ξ A) I :=
  ⟨x, ξ, fun t _ => ⟨∫ r in a..t, A r, rfl⟩⟩

theorem idealPath_motion (hA : ContinuousOn A (Icc a b)) (x ξ : Vec) :
    IdealMotion (Icc a b) A ξ (idealPath a x ξ A) := by
  intro t ht
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h : HasDerivWithinAt (fun t => ∫ r in a..t, A r) (A t) (Icc a b) t := by
    have hc : ContinuousOn (Function.uncurry (fun r (_ : ℝ) => A r))
        (Icc a b ×ˢ (univ : Set ℝ)) :=
      hA.comp continuous_fst.continuousOn fun _ hr => hr.1
    have hh := ODE.hasDerivWithinAt_picard_Icc (α := fun _ => (0 : ℝ)) ha hc
      continuousOn_const (fun _ _ => mem_univ _) 0 ht
    exact hh.congr_of_mem (fun r _ => by rw [ODE.picard_apply, zero_add]) ht
  exact (h.smul_const ξ).const_add x

theorem IdealMotion.rotated (h : IdealMotion I A ξ X) (g : Gamma) :
    IdealMotion I A (rotate g ξ) (fun t => rotate g (X t)) := by
  intro t ht
  rw [← map_smul]
  exact (rotate g).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (h t ht)

theorem CenterMotion.rotated (h : CenterMotion l I V A ξ X)
    (hV : ∀ t ∈ I, Equivariant (V t)) (g : Gamma) :
    CenterMotion l I V A (rotate g ξ) (fun t => rotate g (X t)) := by
  intro t ht
  rw [scaledWrap_rotate, hV t ht, ← map_smul, ← map_add]
  exact (rotate g).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (h t ht)

theorem CenterMotion.continuousOn (h : CenterMotion l I V A ξ X) : ContinuousOn X I :=
  fun t ht => (h t ht).continuousWithinAt

theorem CenterMotion.interior (h : CenterMotion l (Icc a b) V A ξ X)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt X (A t • ξ + V t (scaledWrap l (X t))) t :=
  (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem CenterMotion.speed (h : CenterMotion l I V A ξ X)
    {t : ℝ} (ht : t ∈ I) (hξ : ‖ξ‖ = 1) (ha : 0 ≤ A t)
    (hv : ‖V t (scaledWrap l (X t))‖ ≤ M) :
    ∃ v, HasDerivWithinAt X v I t ∧ ‖v‖ ≤ A t + M := by
  refine ⟨_, h t ht, (norm_add_le _ _).trans (add_le_add ?_ hv)⟩
  rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg ha]

theorem IdealMotion.speed_bound (h : IdealMotion (Icc a b) A ξ X)
    (hA : ∀ t ∈ Icc a b, |A t| * ‖ξ‖ ≤ U) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ U * |s - t| := by
  intro s hs t ht
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r => A r • ξ) h (by simpa only [norm_smul, Real.norm_eq_abs] using hA) ht hs

theorem CenterMotion.speed_bound (h : CenterMotion l (Icc a b) V A ξ X)
    (hA : ∀ t ∈ Icc a b, |A t| * ‖ξ‖ ≤ U)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ (U + M) * |s - t| := by
  intro s hs t ht
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  refine (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r => A r • ξ + V r (scaledWrap l (X r))) h ?_ ht hs
  intro r hr
  refine (norm_add_le _ _).trans (add_le_add ?_ (hV r hr))
  rw [norm_smul, Real.norm_eq_abs]
  exact hA r hr

theorem CenterMotion.lipschitzOnWith (h : CenterMotion l (Icc a b) V A ξ X)
    (hA : ∀ t ∈ Icc a b, |A t| * ‖ξ‖ ≤ U)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) :
    LipschitzOnWith (U + M).toNNReal X (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [Real.dist_eq]
  exact (h.speed_bound hA hV s hs t ht).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

theorem CenterMotion.difference (h : CenterMotion l I V A ξ X)
    (h₀ : IdealMotion I A ξ X₀) :
    ∀ t ∈ I, HasDerivWithinAt (fun t => X t - X₀ t) (V t (scaledWrap l (X t))) I t := by
  intro t ht
  simpa only [add_sub_cancel_left] using (h t ht).fun_sub (h₀ t ht)

theorem CenterMotion.drift (h : CenterMotion l (Icc a b) V A ξ X)
    (h₀ : IdealMotion (Icc a b) A ξ X₀) (hinit : X a = X₀ a + y)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (X₀ t + y) (X t) ≤ M * (t - a) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hdiff := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (h.difference h₀) hV ha ht
  rw [hinit, add_sub_cancel_left, ← sub_add_eq_sub_sub, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdiff
  rwa [dist_comm, dist_eq_norm]

/-! When the velocity is bounded, the radius is taken as the velocity bound
times the full window length; the spatial Lipschitz constant need only be
finite without its product with the window length being less than 1. -/
private theorem exists_window_solution {f : ℝ → Vec → Vec} {K : ℝ≥0} (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hM : ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ M) (x : Vec) :
    ∃ X : ℝ → Vec, X a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt X (f t (X t)) (Icc a b) t := by
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let r := M.toNNReal * (b - a).toNNReal
  have hp : IsPicardLindelof f t₀ x r 0 M.toNNReal K := by
    refine ⟨fun t ht => (hK t ht).lipschitzOnWith, fun z _ => hc z,
      fun t ht z _ => (hM t ht z).trans (Real.le_coe_toNNReal _), ?_⟩
    simp only [t₀, r, NNReal.coe_zero, sub_zero, sub_self, max_eq_left (sub_nonneg.mpr hab),
      NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hab), le_refl]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem window_solution_unique {f : ℝ → Vec → Vec} {K : ℝ≥0}
    (hK : ∀ t ∈ Ico a b, LipschitzWith K (f t))
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (f t (X t)) (Icc a b) t)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (f t (Y t)) (Icc a b) t)
    (hinit : X a = Y a) : EqOn X Y (Icc a b) := by
  refine ODE_solution_unique_of_mem_Icc_right (v := f) (s := fun _ => univ)
    (fun t ht => (hK t ht).lipschitzOnWith)
    (HasDerivWithinAt.continuousOn hX) ?_ (fun _ _ => mem_univ _)
    (HasDerivWithinAt.continuousOn hY) ?_ (fun _ _ => mem_univ _) hinit
  · exact fun t ht => (hX t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · exact fun t ht => (hY t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)

/-- Obtains the bound for the rescaled lift from the spatial Lipschitz bound on the unit torus. -/
theorem scaled_lipschitz {K : ℝ≥0} (hl : 0 < l) {v : Slice}
    (hK : ∀ p q, dist (v p) (v q) ≤ K * flatDist p q) :
    LipschitzWith (K * l.toNNReal) (fun x => v (scaledWrap l x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hl.le, mul_assoc]
  exact (hK _ _).trans (mul_le_mul_of_nonneg_left (flatDist_scaledWrap_le hl x y) K.2)

private theorem translated_lipschitz {K : ℝ≥0} {f : Vec → Vec}
    (hK : LipschitzWith K f) (u : Vec) :
    LipschitzWith K (fun x => u + f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_add_left]
  exact hK.dist_le_mul x y

private theorem exists_center_motion {K : ℝ≥0} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hV : ∀ p, ContinuousOn (fun t => V t p) (Icc a b))
    (hM : ∀ t ∈ Icc a b, ∀ p, ‖V t p‖ ≤ M)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (fun x => V t (scaledWrap l x)))
    (x ξ : Vec) :
    ∃ X : ℝ → Vec, X a = x ∧ CenterMotion l (Icc a b) V A ξ X := by
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  refine exists_window_solution (f := fun t z => A t • ξ + V t (scaledWrap l z))
    (M := U * ‖ξ‖ + M) hab (fun t ht => translated_lipschitz (hK t ht) _) ?_ ?_ x
  · intro z
    exact (hA.smul (continuousOn_const (c := ξ))).add (hV (scaledWrap l z))
  · intro t ht z
    refine (norm_add_le _ _).trans (add_le_add ?_ (hM t ht _))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hU t ht) (norm_nonneg _)

theorem CenterMotion.unique {K : ℝ≥0} (hX : CenterMotion l (Icc a b) V A ξ X)
    (hY : CenterMotion l (Icc a b) V A ξ Y)
    (hK : ∀ t ∈ Ico a b, LipschitzWith K (fun x => V t (scaledWrap l x)))
    (hinit : X a = Y a) : EqOn X Y (Icc a b) :=
  window_solution_unique (f := fun t z => A t • ξ + V t (scaledWrap l z))
    (fun t ht => translated_lipschitz (hK t ht) _) hX hY hinit

private theorem CenterMotion.rotated_unique {K : ℝ≥0} (hX : CenterMotion l (Icc a b) V A ξ X)
    (g : Gamma) (hY : CenterMotion l (Icc a b) V A (rotate g ξ) Y)
    (he : ∀ t ∈ Icc a b, Equivariant (V t))
    (hK : ∀ t ∈ Ico a b, LipschitzWith K (fun x => V t (scaledWrap l x)))
    (hinit : Y a = rotate g (X a)) :
    EqOn Y (fun t => rotate g (X t)) (Icc a b) :=
  hY.unique (hX.rotated he g) hK hinit


/-- Recovers the rectilinear image directly from the differential equation without requiring monotonicity of the time parameter of the amplitude. -/
theorem IdealMotion.straightOn (h : IdealMotion (Icc a b) A ξ X) :
    StraightOn X (Icc a b) := by
  let W := (ℝ ∙ ξ)ᗮ
  have hker : W.starProjection ξ = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, show Wᗮ = ℝ ∙ ξ from
      Submodule.orthogonal_orthogonal _]
    exact Submodule.mem_span_singleton_self _
  have hp : ∀ t ∈ Icc a b, HasDerivWithinAt (W.starProjection ∘ X) 0 (Icc a b) t := by
    intro t ht
    have hh := W.starProjection.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
    rwa [map_smul, hker, smul_zero] at hh
  refine ⟨X a, ξ, fun t ht => ?_⟩
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : Vec)) (C := 0) hp (by simp) ha ht
  rw [zero_mul, norm_le_zero_iff, Function.comp_apply, Function.comp_apply,
    ← map_sub, Submodule.starProjection_apply_eq_zero_iff, show Wᗮ = ℝ ∙ ξ from
      Submodule.orthogonal_orthogonal _] at he
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp he
  exact ⟨s, by rw [hs, add_sub_cancel]⟩

theorem CenterMotion.drift_le (h : CenterMotion l (Icc a b) V A ξ X)
    (h₀ : IdealMotion (Icc a b) A ξ X₀) (hinit : X a = X₀ a + y)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (X₀ t + y) (X t) ≤ M * (b - a) :=
  (h.drift h₀ hinit hV ht).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _)
    ((norm_nonneg _).trans (hV t ht)))

theorem CenterMotion.radius (h : CenterMotion l (Icc a b) V A ξ X)
    (h₀ : IdealMotion (Icc a b) A ξ X₀) (hinit : X a = X₀ a + y)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖X t‖ ≤ ‖X₀ t‖ + ‖y‖ + M * (t - a) := by
  have hd := h.drift h₀ hinit hV ht
  rw [dist_comm, dist_eq_norm] at hd
  exact (norm_le_norm_sub_add _ (X₀ t + y)).trans
    ((add_le_add hd (norm_add_le _ _)).trans (add_comm _ _).le)

/-- After placing the translations, the center equation is solved individually on the entire closed window without moving the old centers. -/
theorem FamilyApart.exists_centers {ι κ : Type*} {S : Finset ι} {J : ι → Finset κ}
    {a b : ι → ℝ} {a₀ b₀ : ι → κ → ℝ} {Y : κ → ℝ → Torus} {X₀ : ι → ℝ → Vec}
    {A : ι → ℝ → ℝ} {ξ y : ι → Vec} {M : ι → ℝ} {K : ι → ℝ≥0}
    {Dnew Dold dnew dold e : ℝ}
    (h : FamilyApart S J (fun i => Icc (a i) (b i)) a₀ b₀ (l * Dnew) (l * Dold)
      (fun i t => scaledWrap l (X₀ i t + y i)) Y)
    (hl : 0 < l) (hab : ∀ i ∈ S, a i ≤ b i)
    (hwin : ∀ i ∈ S, ∀ j ∈ J i, Icc (a₀ i j) (b₀ i j) ⊆ Icc (a i) (b i))
    (h₀ : ∀ i ∈ S, IdealMotion (Icc (a i) (b i)) (A i) (ξ i) (X₀ i))
    (hA : ∀ i ∈ S, ContinuousOn (A i) (Icc (a i) (b i)))
    (hV : ∀ i ∈ S, ∀ p, ContinuousOn (fun t => V t p) (Icc (a i) (b i)))
    (hM : ∀ i ∈ S, ∀ t ∈ Icc (a i) (b i), ∀ p, ‖V t p‖ ≤ M i)
    (hK : ∀ i ∈ S, ∀ t ∈ Icc (a i) (b i),
      LipschitzWith (K i) (fun x => V t (scaledWrap l x)))
    (herr : ∀ i ∈ S, M i * (b i - a i) ≤ e)
    (hnew : dnew + e + e ≤ Dnew) (hold : dold + e ≤ Dold) :
    ∃ X : ι → ℝ → Vec,
      (∀ i ∈ S, X i (a i) = X₀ i (a i) + y i ∧
        CenterMotion l (Icc (a i) (b i)) V (A i) (ξ i) (X i)) ∧
      FamilyApart S J (fun i => Icc (a i) (b i)) a₀ b₀ (l * dnew) (l * dold)
        (fun i t => scaledWrap l (X i t)) Y := by
  have hsolve (i : ι) (hi : i ∈ S) :=
    exists_center_motion (hab i hi) (hA i hi) (hV i hi) (hM i hi) (hK i hi)
      (X₀ i (a i) + y i) (ξ i)
  choose! X hinit hm using hsolve
  refine ⟨X, fun i hi => ⟨hinit i hi, hm i hi⟩, h.after_drift (e := l * e) hwin ?_ ?_ ?_⟩
  · intro i hi t ht
    refine (flatDist_scaledWrap_le hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hl.le)
    exact ((hm i hi).drift_le (h₀ i hi) (hinit i hi)
      (fun s hs => hM i hi s hs _) ht).trans (herr i hi)
  · simpa only [mul_add] using mul_le_mul_of_nonneg_left hnew hl.le
  · simpa only [mul_add] using mul_le_mul_of_nonneg_left hold hl.le


/-- Converts from the spatial and temporal units of the previous step to the current units. -/
private theorem scaledWrap_smul (l σ : ℝ) (x : Vec) :
    scaledWrap l (σ • x) = scaledWrap (l * σ) x := by
  rw [scaledWrap, ← mul_smul]
  rfl

theorem CenterMotion.rescale {σ r : ℝ} {T : Set ℝ}
    (h : CenterMotion (l * σ) I V A ξ X) (ht : MapsTo (fun t => r * t) T I) :
    CenterMotion l T (fun t p => (σ * r) • V (r * t) p)
      (fun t => (σ * r) * A (r * t)) ξ (fun t => σ • X (r * t)) := by
  intro t ht'
  have htime : HasDerivWithinAt (fun s => r * s) r T t := by
    simpa using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt (s := T)
  have hd := ((h (r * t) (ht ht')).scomp t htime ht).const_smul σ
  rw [scaledWrap_smul, mul_smul, ← smul_add, mul_smul]
  exact hd

private theorem rescaled_speed_bound {σ r K : ℝ} {T : Set ℝ}
    (h : ∀ s ∈ I, ∀ t ∈ I, dist (X s) (X t) ≤ K * |s - t|)
    (ht : MapsTo (fun t => r * t) T I) :
    ∀ s ∈ T, ∀ t ∈ T,
      dist (σ • X (r * s)) (σ • X (r * t)) ≤ |σ * r| * K * |s - t| := by
  intro s hs t ht'
  rw [dist_smul₀, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h _ (ht hs) _ (ht ht')) (abs_nonneg _)).trans ?_
  rw [← mul_sub, abs_mul, abs_mul, mul_left_comm K, ← mul_assoc, ← mul_assoc]

private theorem rescaled_torus_speed {σ r K : ℝ} {T : Set ℝ} (hl : 0 < l)
    (h : ∀ s ∈ I, ∀ t ∈ I, dist (X s) (X t) ≤ K * |s - t|)
    (ht : MapsTo (fun t => r * t) T I) :
    TorusLipschitzOn l (|σ * r| * K) T (fun t => scaledWrap l (σ • X (r * t))) :=
  torusLipschitzOn_scaledWrap hl (rescaled_speed_bound h ht)

end CriticalNS.Rotations

end Shard_OrbitFlow

section Shard_PulseImpulse

/-! Measurable representative of the amplitude derivative and integration by parts along the ideal orbit. -/

namespace CriticalNS.Pulse

open MeasureTheory Set Filter Rotations
open scoped NNReal Topology RealInnerProductSpace ContDiff

variable {A : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} {ξ : Vec} {X : ℝ → Vec}

/-! Uses Mathlib's derivative representative directly for the nonnegative amplitude, including at zeros and points of non-differentiability. -/
private theorem amplitude_deriv_spec (hA : LipschitzWith K A) (hpos : ∀ t, 0 ≤ A t) :
    Measurable (deriv A) ∧ (∀ t, |deriv A t| ≤ K) ∧
    (∀ t, A t = 0 → deriv A t = 0) ∧
    (∀ t, ¬ DifferentiableAt ℝ A t → deriv A t = 0) ∧
    (∀ᵐ t, HasDerivAt A (deriv A t) t) := by
  refine ⟨measurable_deriv _, fun t => ?_, fun t ht => ?_,
    fun _ ht => deriv_zero_of_not_differentiableAt ht,
    hA.ae_differentiableAt_real.mono fun _ ht => ht.hasDerivAt⟩
  · rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hA
  · have hmin : IsLocalMin A t :=
      Eventually.of_forall fun s => ht.le.trans (hpos s)
    exact hmin.deriv_eq_zero

private theorem amplitude_deriv_rescale (A : ℝ → ℝ) (c d t : ℝ) :
    deriv (fun s => A (c*s+d)) t = c * deriv A (c*t+d) := by
  rw [deriv_comp_mul_left c (fun x => A (x+d)), deriv_comp_add_const, smul_eq_mul]


private theorem ideal_contDiffOn (hab : a < b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : ContinuousOn A (Icc a b)) : ContDiffOn ℝ 1 X (Icc a b) := by
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
    ⟨fun t ht => (hX t ht).differentiableWithinAt, ?_⟩
  exact (hA.smul (continuousOn_const (c := ξ))).congr
    fun t ht => (hX t ht).derivWithin (uniqueDiffOn_Icc hab t ht)

/-- Here φ is the inner product of the given direction with the test vector; the right-hand side uses the ideal orbit, with divergence introducing a minus sign. -/
private theorem ideal_impulse (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    {φ : Vec → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ t in a..b, deriv A t * φ (X t)) =
      -(∫ t in a..b, A t ^ 2 * (fderiv ℝ φ (X t)) ξ) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hX' := ideal_contDiffOn h hX (uIcc_of_le h.le ▸ hA.continuousOn)
  have hf : AbsolutelyContinuousOnInterval (φ ∘ X) a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le h.le]
    exact hφ.comp_contDiffOn hX'
  have hp := hf.integral_mul_deriv_eq_deriv_mul hA
  simp only [ha, hb, mul_zero, sub_zero, zero_sub] at hp
  simp_rw [mul_comm (deriv A _) (φ _)]
  refine hp.trans (congrArg Neg.neg (intervalIntegral.integral_congr_ae ?_))
  filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)] with t ht
  rw [uIoc_of_le h.le]
  intro ht'
  have hi : t ∈ Ioo a b := (show t ∈ Ioo a b ↔ t ∈ Ioc a b from ht).mpr ht'
  have hd := (hX t (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
  rw [(((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hd).deriv,
    map_smul, smul_eq_mul]
  ring


end CriticalNS.Pulse

end Shard_PulseImpulse

section Shard_PrimaryPaths

/-! Translated distribution of the actual primary pulse along the ideal trajectory, where D is the spatial period and d, ℓ are physical lengths. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse

variable {Q d D τ ℓ : ℝ}

private theorem travel_le_one (Q : ℝ) : travel Q ≤ 1 := by
  have hQ := (majorantRadius_ge Q).trans' zero_le_one
  have hM := momentMax_nonneg 36 1
  have hd : 0 ≤ 3 * (majorantRadius Q * momentMax 36 1) * 2^36 := by positivity
  exact (div_le_self (by norm_num : (0:ℝ) ≤ 1/6) (le_add_of_nonneg_right hd)).trans (by norm_num)

@[expose] def travelLength (Q d : ℝ) := travel Q * min d 1

theorem travelLength_pos (Q : ℝ) (hd : 0 < d) : 0 < travelLength Q d :=
  mul_pos (travel_pos _) (lt_min hd zero_lt_one)

private theorem travelLength_le (Q d : ℝ) : travelLength Q d ≤ travel Q * d :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) (travel_pos _).le

theorem travelLength_unit (Q : ℝ) (hd : 0 < d) : travelLength Q d ∈ Icc (0:ℝ) 1 :=
  ⟨(travelLength_pos _ hd).le, (mul_le_of_le_one_right (travel_pos _).le (min_le_right d 1)).trans
    (travel_le_one _)⟩

@[expose] def excursion (ℓ : ℝ) (e : Dir) (s : ℝ) := (ℓ * primitive s) • direction e

@[expose] def shift (D ℓ : ℝ) (e : Dir) (s : ℝ) : Torus := scaledWrap D⁻¹ (excursion ℓ e s)

private theorem excursion_continuous (ℓ : ℝ) (e : Dir) : Continuous (excursion ℓ e) :=
  (continuous_const.mul primitive_continuous).smul continuous_const

theorem shift_continuous (D ℓ : ℝ) (e : Dir) : Continuous (shift D ℓ e) :=
  wrap_continuous.comp ((excursion_continuous ℓ e).const_smul D⁻¹)

private theorem shift_le (hD : 0 < D) (hℓ : 0 ≤ ℓ) (e : Dir) (s : ℝ) :
    flatDist (shift D ℓ e s) 0 ≤ (5/12) * (ℓ/D) := by
  have hp := primitive_bounds s
  have h := flatDist_scaledWrap_le (inv_pos.mpr hD) (excursion ℓ e s) 0
  rw [show scaledWrap D⁻¹ 0 = 0 by simp [scaledWrap,wrap_zero], dist_zero_right,
    excursion, norm_smul, direction_norm, mul_one, Real.norm_of_nonneg (mul_nonneg hℓ hp.1)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.2 hℓ)
    (inv_pos.mpr hD).le).trans_eq (by ring))

@[expose] def pathLaw (D ℓ : ℝ) (e : Dir) := densityLaw volume primarySq (shift D ℓ e)

instance pathLaw_prob (D ℓ : ℝ) (e : Dir) : IsProbabilityMeasure (pathLaw D ℓ e) :=
  densityLaw_probability (shift_continuous _ _ _).measurable primarySq_int primarySq_nonneg c₂_pos

private theorem pathLaw_short (hD : 0 < D) (hd : 0 < d) (Q : ℝ) (e : Dir) :
    ∀ᵐ y ∂pathLaw D (travelLength Q d) e, flatDist y 0 ≤ travel Q * (d/D) := by
  refine ae_densityLaw _ _ (shift_continuous _ _ _).measurable
    (isClosed_le (continuous_flatDist 0) continuous_const).measurableSet fun s => ?_
  exact (shift_le hD (travelLength_pos _ hd).le e s).trans
    ((mul_le_of_le_one_left (div_nonneg (travelLength_pos _ hd).le hD.le)
      (by norm_num : (5:ℝ)/12 ≤ 1)).trans ((div_le_div_of_nonneg_right
        (travelLength_le Q d) hD.le).trans_eq (mul_div_assoc _ _ _)))

private theorem pathMean_eq (D ℓ : ℝ) (e : Dir) {f : Torus → ℝ} (hf : Continuous f) (x : Torus) :
    pathMean (pathLaw D ℓ e) f x =
      c₂⁻¹ * ∫ s, primaryWindow s ^ 2 * f (x - shift D ℓ e s) := by
  exact integral_densityLaw (shift_continuous D ℓ e).measurable primarySq_measurable
    primarySq_nonneg c₂_pos (f := fun y => f (x-y))
    (hf.comp (continuous_const.sub continuous_id)).stronglyMeasurable

@[expose] def waveAmplitude (ℓ τ s₀ t : ℝ) := primaryAmp ℓ τ (primaryWindow ((t-s₀)/τ))

@[expose] def wavePath (ℓ τ s₀ : ℝ) (e : Dir) (y : Vec) (t : ℝ) :=
  y + excursion ℓ e ((t-s₀)/τ)

theorem wave_motion (ℓ τ s₀ : ℝ) (e : Dir) (y : Vec) (I : Set ℝ) :
    IdealMotion I (waveAmplitude ℓ τ s₀) (direction e) (wavePath ℓ τ s₀ e y) := by
  intro t _
  have hd : HasDerivAt (fun z => (z-s₀)/τ) (1/τ) t :=
    ((hasDerivAt_id' t).sub_const s₀).div_const τ
  have hp := (primitive_deriv ((t-s₀)/τ)).comp t hd
  have hv := (((hp.const_mul ℓ).smul_const (direction e)).const_add y)
  rw [show ℓ * (primaryWindow ((t-s₀)/τ) * (1/τ)) = waveAmplitude ℓ τ s₀ t by
    unfold waveAmplitude primaryAmp; ring] at hv
  exact hv.hasDerivWithinAt

theorem wave_initial (hτ : 0 < τ) (ℓ s₀ : ℝ) (e : Dir) (y : Vec)
    {t : ℝ} (ht : t ≤ s₀ - τ/4) : wavePath ℓ τ s₀ e y t = y := by
  have h : (t-s₀)/τ ≤ -(1/4:ℝ) := (div_le_iff₀ hτ).mpr (by linarith)
  simp [wavePath, excursion, primitive_zero h]

private theorem wave_in_box (ℓ τ D s₀ : ℝ) (e : Dir) (y : Vec) (t : ℝ) :
    scaledWrap D⁻¹ (wavePath ℓ τ s₀ e y t) =
      scaledWrap D⁻¹ y + shift D ℓ e ((t-s₀)/τ) :=
  scaledWrap_add _ _ _


end CriticalNS.Scheme

end Shard_PrimaryPaths

section Shard_PulseAction

/-! Transfers Euclidean integration by parts along the ideal orbit to the physical torus, separating the shifted basepoint y from the actual trajectory. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

open CriticalNS.Fourier Chart Rotations MeasureTheory
open scoped RealInnerProductSpace

variable {D a b : ℝ} {ξ : Vec} {X : ℝ → Vec} {A : ℝ → ℝ}

@[expose] def probe (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) (x : Vec) :=
  ⟪ξ, φ.val (y + scaledWrap D⁻¹ x)⟫

private theorem probe_lift (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) :
    probe D y ξ φ = (innerSL ℝ ξ) ∘ (φ.val ∘ wrap) ∘ (fun x => rep y + D⁻¹ • x) := by
  ext x
  simp [probe,wrap_add,wrap_rep,scaledWrap]

private theorem smooth_lift (φ : SpatialTest) : ContDiff ℝ ∞ (φ.val ∘ wrap) :=
  ContDiff.comp (g := fun y => φ.val (project y)) (test_smooth φ).contDiff PiLp.contDiff_ofLp

private theorem smooth_probe (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) :
    ContDiff ℝ 1 (probe D y ξ φ) := by
  rw [probe_lift]
  exact (innerSL ℝ ξ).contDiff.comp (((smooth_lift φ).of_le (by simp)).comp
    (show ContDiff ℝ 1 (fun x : Vec => rep y + D⁻¹ • x) by fun_prop))

private theorem probe_deriv (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) (x v : Vec) :
    fderiv ℝ (probe D y ξ φ) x v =
      ⟪ξ, D⁻¹ • fderiv ℝ (φ.val ∘ wrap) (rep y + D⁻¹ • x) v⟫ := by
  have h : HasFDerivAt (fun z : Vec => rep y + D⁻¹ • z)
      (D⁻¹ • ContinuousLinearMap.id ℝ Vec) x := (((hasFDerivAt_id (𝕜 := ℝ) x).const_smul D⁻¹).const_add (rep y))
  have h' := (((smooth_lift φ).differentiable (by simp) _).hasFDerivAt.comp x h)
  rw [probe_lift, ((innerSL ℝ ξ).hasFDerivAt.comp x h').fderiv]
  simp [real_inner_smul_right]

@[expose] def rankPair (D : ℝ) (ξ : Vec) (φ : SpatialTest) (z : Torus) :=
  ∑ i, ∑ j, ξ i * ξ j * stressEntry D φ i j z

private theorem rankPair_continuous (D : ℝ) (ξ : Vec) (φ : SpatialTest) :
    Continuous (rankPair D ξ φ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (stressEntry_smooth _ _ i j).continuous

private theorem probe_rank (D : ℝ) (y : Torus) (ξ : Vec) (φ : SpatialTest) (x : Vec) :
    -fderiv ℝ (probe D y ξ φ) x ξ = rankPair D ξ φ (y + scaledWrap D⁻¹ x) := by
  rw [probe_deriv]
  have h := congrArg (fderiv ℝ (φ.val ∘ wrap) (rep y + D⁻¹ • x)) (axis_decomposition ξ)
  rw [map_sum] at h
  rw [← h,Finset.smul_sum,inner_sum,rankPair,Finset.sum_comm]
  simp_rw [← Finset.sum_neg_distrib, map_smul, fderiv_wrap_axis (test_smooth φ),
    wrap_add, wrap_rep, real_inner_smul_right, Hill.inner_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [partialSlice_apply,stressEntry,scaledWrap]
  ring

private theorem torus_impulse (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    (D : ℝ) (y : Torus) (φ : SpatialTest) :
    (∫ t in Ioc a b, deriv A t * probe D y ξ φ (X t)) =
      ∫ t in Ioc a b, A t ^ 2 * rankPair D ξ φ (y + scaledWrap D⁻¹ (X t)) := by
  have h := ideal_impulse hab hX hA ha hb (smooth_probe D y ξ φ)
  simp_rw [intervalIntegral.integral_of_le hab] at h
  rw [h,← integral_neg]
  simp_rw [← mul_neg,probe_rank]

private theorem rankPair_le (hD : 0 < D) (ξ : Vec) (φ : SpatialTest) (z : Torus) :
    |rankPair D ξ φ z| ≤ ‖ξ‖^2 * ‖spatialGradient D φ.val z‖ := by
  rw [show z = z + scaledWrap D⁻¹ 0 by simp [scaledWrap, wrap_zero], ← probe_rank,
    abs_neg, probe_deriv]
  simp only [smul_zero, add_zero, scaledWrap, wrap_zero]
  have h := norm_fderiv_wrap_le hD (test_smooth φ) (rep z)
  rw [wrap_rep] at h
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (((fderiv ℝ (φ.val ∘ wrap) (rep z)).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg ξ))) (inv_pos.mpr hD).le) (norm_nonneg ξ)).trans_eq
  field_simp

private theorem motion_continuous (hX : IdealMotion (Icc a b) A ξ X) : ContinuousOn X (Icc a b) :=
  fun t ht => (hX t ht).continuousWithinAt

theorem probe_integrable (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (D : ℝ) (y : Torus) (φ : SpatialTest) :
    Integrable (fun t => deriv A t * probe D y ξ φ (X t)) (volume.restrict (Ioc a b)) := by
  apply (hA.intervalIntegrable_deriv.mul_continuousOn (g := probe D y ξ φ ∘ X) ?_).1
  rw [uIcc_of_le hab]
  exact (smooth_probe D y ξ φ).continuous.comp_continuousOn (motion_continuous hX)

@[expose] def windowImpulse (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (D r : ℝ) (y : Torus) : Residual where
  toFun φ := 2 * Real.pi * r^3 * ∫ t in Ioc a b, deriv A t * probe D y ξ φ (X t)
  map_add' := by
    intro φ ψ
    have he (x) : probe D y ξ (φ+ψ) x = probe D y ξ φ x + probe D y ξ ψ x :=
      inner_add_right _ _ _
    simp only [he, mul_add]
    rw [integral_add (probe_integrable hab hX hA D y φ) (probe_integrable hab hX hA D y ψ), mul_add]
  map_smul' := by
    intro c φ
    have he (x) : probe D y ξ (c • φ) x = c * probe D y ξ φ x := real_inner_smul_right _ _ _
    simp only [he, mul_left_comm (deriv _ _) c, integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end CriticalNS.Pulse

end Shard_PulseAction

section Shard_PathDual

/-! Dual pairing of translation averages: the test function is translated forward while the initial-point density is translated backward. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [Measure.IsAddRightInvariant μ]
private theorem path_dual {m f : X → ℝ} (hm : Continuous m) (hf : Continuous f) :
    (∫ z, (∫ y, m (z-y) ∂ν) * f z ∂μ) =
      ∫ x, m x * (∫ y, f (x+y) ∂ν) ∂μ := by
  have h1 : Integrable (Function.uncurry fun z y : X => m (z - y) * f z) (μ.prod ν) :=
    (Continuous.mul (hm.comp (continuous_fst.sub continuous_snd)) (hf.comp continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (Function.uncurry fun x y : X => m x * f (x + y)) (μ.prod ν) :=
    (Continuous.mul (hm.comp continuous_fst) (hf.comp (continuous_fst.add continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap h1, integral_integral_swap h2]
  congr 1
  funext y
  rw [← integral_add_right_eq_self (fun z => m (z - y) * f z) y]
  simp [add_sub_cancel_right]

open Pulse Chart

private theorem path_dual_physical {D : ℝ} (hD : 0 < D) (ℓ : ℝ) (e : Dir)
    {m f : Torus → ℝ} (hm : Continuous m) (hf : Continuous f) :
    (∫ z, pathMean (pathLaw D ℓ e) m z * f z ∂boxVolume D⁻¹) =
      ∫ x, m x * (c₂⁻¹ * ∫ s, primarySq s * f (x + shift D ℓ e s)) ∂boxVolume D⁻¹ := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have hx (x : Torus) : (∫ y, f (x+y) ∂pathLaw D ℓ e) =
      c₂⁻¹ * ∫ s, primarySq s * f (x + shift D ℓ e s) :=
    integral_densityLaw (shift_continuous D ℓ e).measurable primarySq_measurable primarySq_nonneg
      c₂_pos (f := fun y => f (x+y)) (hf.comp (continuous_const.add continuous_id)).stronglyMeasurable
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp_rw [← hx]
  exact congrArg (fun z => _ * z) (path_dual hm hf)

end CriticalNS.Scheme

end Shard_PathDual

section Shard_PositiveLemma

/-! Public version of Lemma 2.5, representing the torus of physical side length D in normalized coordinates with h = d/D. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse

variable {D d Q : ℝ} {H : TensorField}

@[expose] def averagePath (D ℓ : ℝ) (e : Dir) (f : Torus → ℝ) (x : Torus) :=
  c₂⁻¹ * ∫ s, primaryWindow s ^ 2 * f (x - shift D ℓ e s)

@[expose] def pressurePart (h Q : ℝ) (H : TensorField) (x : Torus) := 3 * majorant h Q H x

private theorem pressure_mem {h : ℝ} (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    pressurePart h Q H ∈ band (freqBall h (majorantRadius Q)) :=
  (band _).smul_mem (3 : ℝ) (majorant_mem hh Q H)

private theorem pressure_zero {h : ℝ} (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    leray (tensorDiv (isotropic (pressurePart h Q H))) = 0 := by
  have hp := (pressure_mem hh Q H).1
  rw [tensorDiv_isotropic hp, leray_gradientX hp]

private theorem mass_physical {m : Dir → Torus → ℝ} {C : ℝ}
    (hD : 0 < D) (hb : (∑ e, ∫ x, |m e x| ∂dx) ≤ C * tensorMass dx H) :
    (∑ e, ∫ x, |m e x| ∂boxVolume D⁻¹) ≤ C * tensorMass (boxVolume D⁻¹) H := by
  simp_rw [tensorMass, integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, ← Finset.mul_sum]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-! Zero mode is permitted; spatial frequency radius Q corresponds to physical Q/d, and the conclusion does not even require d ≤ D. -/
theorem lemma_2_5 (hQ : 0 < Q) (hd : 0 < d) (hD : 0 < D)
    (hH : ∀ i j, H i j ∈ band (freqBall (d/D) Q))
    (hs : ∀ x i j, H i j x = H j i x) :
    let h := d/D
    let ℓ := travelLength Q d
    let ρ := pressurePart h Q H
    0 < travel Q ∧ ρ ∈ band (freqBall h (majorantRadius Q)) ∧
    ∃ m : Dir → Torus → ℝ,
      (∀ e, m e ∈ band (freqBall h (majorantRadius Q))) ∧
      (∀ e x, 0 ≤ m e x ∧ m e x ≤ 6 * lowCost (2*π/Q) * positiveAverage h H x) ∧
      (∀ x i j, ∑ e, averagePath D ℓ e (m e) x * dyad e i j =
        H i j x + ρ x * Hill.axis i j) ∧
      (∑ e, ∫ x, |m e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) H ∧
      (∑ e, ∫ x, m e x ∂dx) = ∫ x, 3 * ρ x + ∑ i, H i i x ∂dx := by
  have hh := div_pos hd hD
  obtain ⟨m,hm,he,hb,hrep⟩ := exists_starts hh hQ hH hs (pathLaw_short hD hd Q)
  have hp (e x) : 0 ≤ m e x := (div_nonneg (majorant_nonneg hh hQ hH x) (by norm_num : (0:ℝ) ≤ 2)).trans (hb e x).1
  refine ⟨travel_pos Q,pressure_mem hh Q H,m,hm,fun e x => ⟨hp e x,?_⟩,?_,
    mass_physical hD (starts_mass_bound hh hQ hH hs hm hp he),?_⟩
  · exact (hb e x).2.trans_eq (by unfold majorant; ring)
  · intro x i j
    have he' (e : Dir) := pathMean_eq D (travelLength Q d) e (hm e).1.continuous x
    have hr := hrep x i j
    simp_rw [he'] at hr
    exact hr
  · apply (starts_mass hm hs he).trans
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold pressurePart
    ring

end CriticalNS.Scheme

end Shard_PositiveLemma

section Shard_PrimaryBudget

/-! Uniformly bounds the primary-pulse occupancy on every time cell for any fixed γ > 0, simultaneously accommodating all 24 copies. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse
open scoped ENNReal
variable {d g q D γ : ℝ}

@[expose] def amplitudeFactor : ℝ := 1/(384*CV)

theorem amplitudeFactor_pos : 0 < amplitudeFactor := by
  have h := CV_pos
  unfold amplitudeFactor
  positivity

private theorem primaryWeight_le {r : ℕ} (hr : r ≤ 24) (Q : ℝ) (hd : 0 < d) :
    weight r CV amplitudeFactor (travelLength Q d) ∈ Icc (0:ℝ) (1/16) :=
  small_weight hr CV_pos (travelLength_unit _ hd) ⟨amplitudeFactor_pos.le, le_rfl⟩

@[expose] def gridBand (D : ℝ) (k : ℕ) (b : Fin (k+1)) := wavelength D b.val

theorem gridBand_pos (hD : 0 < D) (k : ℕ) (b : Fin (k+1)) : 0 < gridBand D k b :=
  wavelength_pos hD _

end CriticalNS.Scheme

end Shard_PrimaryBudget

section Shard_ImpulseBudget

/-! Force and stress budgets on a single window for an arbitrary absolutely continuous amplitude; the tensor bound requires only that the amplitude vanish at both endpoints. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

open CriticalNS.Fourier Chart Rotations MeasureTheory
open scoped Real RealInnerProductSpace

variable {D a b r : ℝ} {ξ : Vec} {X : ℝ → Vec} {A : ℝ → ℝ}
    (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X) (hA : AbsolutelyContinuousOnInterval A a b)

theorem windowImpulse_stress (ha : A a = 0) (hb : A b = 0) (D r : ℝ) (y : Torus) (φ : SpatialTest) :
    windowImpulse hab hX hA D r y φ =
      2*π*r^3 * ∫ t in Ioc a b, A t ^ 2 * rankPair D ξ φ (y + scaledWrap D⁻¹ (X t)) :=
  congrArg (fun z => 2*π*r^3 * z) (torus_impulse hab hX hA ha hb D y φ)

theorem windowImpulse_force_le (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) (D : ℝ) (y : Torus) :
    forceNorm (windowImpulse hab hX hA D r y) ≤
      ENNReal.ofReal (2*π*r^3 * ∫ t in Ioc a b, |deriv A t|) := by
  have hc : 0 ≤ 2*π*r^3 := by positivity
  apply (forceNorm_le_iff (mul_nonneg hc (integral_nonneg fun _ => abs_nonneg _))).mpr
  intro φ hφ
  change |2*π*r^3 * ∫ t in Ioc a b, deriv A t * probe D y ξ φ (X t)| ≤ _
  rw [abs_mul, abs_of_nonneg hc, ← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ hc
  refine norm_integral_le_of_norm_le hA.intervalIntegrable_deriv.1.abs (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,abs_mul,probe]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (by rw [hξ,one_mul]; exact hφ _))

theorem windowImpulse_stress_le (ha : A a = 0) (hb : A b = 0)
    (hD : 0 < D) (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) (y : Torus) :
    stressNorm D (windowImpulse hab hX hA D r y) ≤
      ENNReal.ofReal (2*π*r^3 * ∫ t in Ioc a b, A t ^ 2) := by
  have hc : 0 ≤ 2*π*r^3 := by positivity
  have hi : IntervalIntegrable (fun t => A t ^ 2) volume a b :=
    (hA.continuousOn.pow 2).intervalIntegrable
  apply (stressNorm_le_iff (mul_nonneg hc (integral_nonneg fun _ => sq_nonneg _))).mpr
  intro φ hφ
  rw [windowImpulse_stress hab hX hA ha hb,abs_mul,abs_of_nonneg hc,← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ hc
  refine norm_integral_le_of_norm_le hi.1 (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) ((rankPair_le hD ξ φ _).trans
    (by rw [hξ,one_pow,one_mul]; exact hφ _))

end CriticalNS.Pulse

end Shard_ImpulseBudget

section Shard_PrimaryLaw

/-! Physical initial-point measure of the primary pulse and time integral of the ideal tensor. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse
open scoped ENNReal

variable {D γ ℓ τ Q d : ℝ} {m f : Torus → ℝ}

@[expose] def startWeight (D γ ℓ : ℝ) (m : Torus → ℝ) :=
  weightedLaw (boxVolume D⁻¹) (fun y => m y / (2*π*γ*c₂*ℓ))

private theorem startWeight_mass (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ)
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) :
    startWeight D γ ℓ m univ = ENNReal.ofReal ((∫ x, |m x| ∂boxVolume D⁻¹) / (2*π*γ*c₂*ℓ)) := by
  have h := c₂_pos
  rw [startWeight, weightedLaw_univ ((hm.div_const _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (fun x => div_nonneg (hp x) (by positivity)), integral_div]
  simp_rw [abs_of_nonneg (hp _)]

@[expose] def impulse (D γ ℓ τ : ℝ) (e : Dir) (i j : Axis) (f : Torus → ℝ) (y : Torus) :=
  2*π*γ*ℓ*τ * dyad e i j * ∫ s, primarySq s * f (y + shift D ℓ e s)

private theorem time_rescale (ht : 0 < τ) (a : ℝ) (g : ℝ → ℝ) :
    (∫ t, g ((t-a)/τ)) = τ * ∫ s, g s := by
  have h := Measure.integral_comp_smul_of_nonneg volume g τ⁻¹ (hR := (inv_pos.mpr ht).le)
  rw [show (fun t => g ((t-a)/τ)) = (fun t => g (τ⁻¹ • (t + -a))) from by
    ext t; simp [div_eq_mul_inv,sub_eq_add_neg,mul_comm],
    integral_add_right_eq_self (fun z => g (τ⁻¹ • z)) (-a)]
  simpa using h

private theorem chosen_mass (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ) (ht : 0 < τ) (a : ℝ)
    (e : Dir) (i j : Axis) (f : Torus → ℝ) (y : Torus) :
    (∫ t, 2*π*primaryRadius γ τ ℓ ^ 3 * waveAmplitude ℓ τ a t ^ 2 *
      dyad e i j * f (y + shift D ℓ e ((t-a)/τ))) = impulse D γ ℓ τ e i j f y := by
  let g := fun s => primarySq s * f (y + shift D ℓ e s)
  calc
    _ = ∫ t, 2*π*γ*ℓ * dyad e i j * g ((t-a)/τ) := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp [waveAmplitude, primaryAmp, g, primarySq]
      rw [primary_cube hg ht hl]
      field_simp
    _ = _ := by rw [integral_const_mul, time_rescale ht]; unfold impulse; dsimp [g]; ring

private theorem startWeight_impulse (hD : 0 < D) (hg : 0 < γ) (hl : 0 < ℓ) (τ : ℝ)
    (e : Dir) (i j : Axis) (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) (hf : Continuous f) :
    (∫ y, impulse D γ ℓ τ e i j f y ∂startWeight D γ ℓ m) =
      τ * ∫ z, averagePath D ℓ e m z * dyad e i j * f z ∂boxVolume D⁻¹ := by
  have hc := c₂_pos
  have he : averagePath D ℓ e m = pathMean (pathLaw D ℓ e) m :=
    funext fun x => (pathMean_eq D ℓ e hm x).symm
  rw [he, startWeight, integral_weightedLaw (hm.div_const _).measurable
    (fun x => div_nonneg (hp x) (by positivity))]
  simp_rw [mul_right_comm (pathMean _ _ _) (dyad e i j)]
  rw [integral_mul_const,path_dual_physical hD ℓ e hm hf,← integral_mul_const,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [smul_eq_mul,impulse]
  field_simp

theorem startWeight_finite (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ) (hm : Continuous m)
    (hp : ∀ x, 0 ≤ m x) : IsFiniteMeasure (startWeight D γ ℓ m) :=
  ⟨by rw [startWeight_mass D hg hl hm hp]; exact ENNReal.ofReal_lt_top⟩

@[expose] def bandCost (Q γ : ℝ) := densityCost Q / (2*π*γ*c₂*travel Q)

private theorem densityCost_nonneg (hQ : 0 < Q) : 0 ≤ densityCost Q :=
  mul_nonneg (mul_nonneg (by norm_num) (lowCost_nonneg (by positivity)))
    (integral_nonneg fun z => (kernel_pos z).le)

theorem bandCost_nonneg (hQ : 0 < Q) (hg : 0 < γ) : 0 ≤ bandCost Q γ := by
  have hc := c₂_pos
  have ht := travel_pos Q
  exact div_nonneg (densityCost_nonneg hQ) (by positivity)

/-! First retains the exact mass across the nine directions. -/
private theorem bandMass_eq {w : Dir → Torus → ℝ} (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ)
    (hw : ∀ e, Continuous (w e)) (hp : ∀ e x, 0 ≤ w e x) :
    (∑ e, startWeight D γ ℓ (w e) univ) =
      ENNReal.ofReal ((∑ e, ∫ x, |w e x| ∂boxVolume D⁻¹) / (2*π*γ*c₂*ℓ)) := by
  have hc := c₂_pos
  simp_rw [startWeight_mass D hg hl (hw _) (hp _)]
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun e _ => div_nonneg
    (integral_nonneg fun _ => abs_nonneg _) (by positivity)]

theorem bandMass_le {w : Dir → Torus → ℝ} {H : TensorField} {ρ : ℝ}
    (D : ℝ) (hg : 0 < γ) (hQ : 0 < Q) (hd : 0 < d)
    (hw : ∀ e, Continuous (w e)) (hp : ∀ e x, 0 ≤ w e x)
    (hm : (∑ e, ∫ x, |w e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) H)
    (hH : tensorMass (boxVolume D⁻¹) H ≤ ρ * min d 1) :
    (∑ e, startWeight D γ (travelLength Q d) (w e) univ) ≤ ENNReal.ofReal (bandCost Q γ * ρ) := by
  have hc := c₂_pos
  have ht := travel_pos Q
  have hd' := lt_min hd zero_lt_one
  rw [bandMass_eq D hg (travelLength_pos Q hd) hw hp, travelLength]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right (hm.trans
    (mul_le_mul_of_nonneg_left hH (densityCost_nonneg hQ))) (by positivity)).trans_eq
  unfold bandCost
  field_simp

private theorem bandImpulse_eq {w : Dir → Torus → ℝ} {H : TensorField} {ρ : Torus → ℝ}
    {S : Finset Freq} (hD : 0 < D) (hg : 0 < γ) (hl : 0 < ℓ) (τ : ℝ)
    (hw : ∀ e, w e ∈ band S) (hp : ∀ e x, 0 ≤ w e x)
    (he : ∀ x i j, ∑ e, averagePath D ℓ e (w e) x * dyad e i j = H i j x + ρ x * Hill.axis i j)
    (i j : Axis) (hf : Continuous f) :
    (∑ e, ∫ y, impulse D γ ℓ τ e i j f y ∂startWeight D γ ℓ (w e)) =
      τ * ∫ z, (H i j z + ρ z * Hill.axis i j) * f z ∂boxVolume D⁻¹ := by
  have hc (e : Dir) : Continuous (averagePath D ℓ e (w e)) := by
    rw [show averagePath D ℓ e (w e) = pathMean (pathLaw D ℓ e) (w e) from
      funext fun x => (pathMean_eq D ℓ e (hw e).1.continuous x).symm]
    exact (pathMean_mem_band _ (hw e)).1.continuous
  simp_rw [startWeight_impulse hD hg hl τ _ i j (hw _).1.continuous (hp _) hf]
  have hi (e : Dir) : Integrable (fun z => averagePath D ℓ e (w e) z * dyad e i j * f z)
      (boxVolume D⁻¹) := (((hc e).mul continuous_const).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun e _ => hi e]
  simp_rw [← Finset.sum_mul, he]

private theorem impulse_continuous (D γ ℓ τ : ℝ) (e : Dir) (i j : Axis) (hf : Continuous f) :
    Continuous (impulse D γ ℓ τ e i j f) := by
  have h := continuous_parametric_integral_of_continuous (μ := pathLaw D ℓ e)
    (f := fun x y : Torus => f (x+y)) (hf.comp (continuous_fst.add continuous_snd)) isCompact_univ
  rw [Measure.restrict_univ] at h
  have he (x : Torus) : (∫ y, f (x+y) ∂pathLaw D ℓ e) =
      c₂⁻¹ * ∫ s, primarySq s * f (x + shift D ℓ e s) :=
    integral_densityLaw (shift_continuous D ℓ e).measurable primarySq_measurable primarySq_nonneg
      c₂_pos (f := fun y => f (x+y)) (hf.comp (continuous_const.add continuous_id)).stronglyMeasurable
  have h' := (continuous_const (y := c₂)).mul h
  change Continuous (fun x => c₂ * ∫ y, f (x+y) ∂pathLaw D ℓ e) at h'
  simp_rw [he, mul_inv_cancel_left₀ c₂_pos.ne'] at h'
  exact continuous_const.mul h'

end CriticalNS.Scheme

end Shard_PrimaryLaw

section Shard_PrimaryOptions

/-! Simultaneously selects the primary-pulse type and initial point over a finite wavelength family, allowing empty families and zero-mass bands. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse ChoiceSpace
open scoped ENNReal

abbrev Primary (ι : Type*) := ChoiceSpace (ι × Dir) Torus

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]
  {D γ Q τ ρ : ℝ} {d : ι → ℝ} {w : ι → Dir → Torus → ℝ} {H : ι → TensorField}

@[expose] def starts (D γ Q : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ) (a : ι × Dir) :=
  startWeight D γ (travelLength Q (d a.1)) (w a.1 a.2)

@[expose] def primaryLaw (D γ Q : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ) :=
  law (starts D γ Q d w)

omit [MeasurableSpace ι] in
theorem totalWeight (D : ℝ) (hg : 0 < γ) (hQ : 0 < Q) (hd : ∀ b, 0 < d b) (hr : 0 ≤ ρ)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hm : ∀ b, (∑ e, ∫ x, |w b e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) (H b))
    (hH : ∀ b, tensorMass (boxVolume D⁻¹) (H b) ≤ ρ * min (d b) 1) :
    (∑ a, starts D γ Q d w a univ) ≤ ENNReal.ofReal (Fintype.card ι * (bandCost Q γ * ρ)) := by
  rw [Fintype.sum_prod_type]
  apply (Finset.sum_le_sum fun b _ => bandMass_le D hg hQ (hd b) (hw b) (hp b) (hm b) (hH b)).trans_eq
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (bandCost_nonneg hQ hg) hr)]
  simp

theorem primaryLaw_probability (D : ℝ) (hg : 0 < γ) (hQ : 0 < Q) (hd : ∀ b, 0 < d b)
    (hr : 0 ≤ ρ) (hsmall : Fintype.card ι * (bandCost Q γ * ρ) ≤ 1)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hm : ∀ b, (∑ e, ∫ x, |w b e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) (H b))
    (hH : ∀ b, tensorMass (boxVolume D⁻¹) (H b) ≤ ρ * min (d b) 1) :
    IsProbabilityMeasure (primaryLaw D γ Q d w) :=
  law_probability ((totalWeight D hg hQ hd hr hw hp hm hH).trans
    ((ENNReal.ofReal_le_ofReal hsmall).trans_eq ENNReal.ofReal_one))

@[expose] def primaryImpulse (D γ Q τ : ℝ) (d : ι → ℝ) (i j : Axis) (f : Torus → ℝ) : Primary ι → ℝ :=
  value 0 (fun a => impulse D γ (travelLength Q (d a.1)) τ a.2 i j f)

variable [TopologicalSpace ι] [DiscreteTopology ι]

omit [Fintype ι] [MeasurableSpace ι] in
private theorem primaryImpulse_continuous (D γ Q τ : ℝ) (d : ι → ℝ) (i j : Axis)
    {f : Torus → ℝ} (hf : Continuous f) : Continuous (primaryImpulse D γ Q τ d i j f) :=
  value_continuous _ fun _ => impulse_continuous _ _ _ _ _ _ _ hf

variable [BorelSpace ι]

private theorem primaryImpulse_mean {S : ι → Finset Freq} {p : ι → Torus → ℝ}
    (hD : 0 < D) (hg : 0 < γ) (Q τ : ℝ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, w b e ∈ band (S b)) (hp : ∀ b e x, 0 ≤ w b e x)
    (he : ∀ b x i j, ∑ e, averagePath D (travelLength Q (d b)) e (w b e) x * dyad e i j =
      H b i j x + p b x * Hill.axis i j)
    (i j : Axis) {f : Torus → ℝ} (hf : Continuous f) :
    (∫ o, primaryImpulse D γ Q τ d i j f o ∂primaryLaw D γ Q d w) =
      τ * ∑ b, ∫ z, (H b i j z + p b z * Hill.axis i j) * f z ∂boxVolume D⁻¹ := by
  have hi (a : ι × Dir) : Integrable (fun x => primaryImpulse D γ Q τ d i j f (place a x))
      (starts D γ Q d w a) := by
    let _ : IsFiniteMeasure (starts D γ Q d w a) :=
      startWeight_finite _ hg (travelLength_pos _ (hd _)) (hw _ _).1.continuous (hp _ _)
    exact (impulse_continuous D γ (travelLength Q (d a.1)) τ a.2 i j hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [primaryLaw, law_integral (primaryImpulse_continuous _ _ _ _ _ _ _ hf).stronglyMeasurable hi,
    show primaryImpulse D γ Q τ d i j f blank = 0 from rfl, smul_zero, add_zero,
    Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ =>
    bandImpulse_eq hD hg (travelLength_pos _ (hd b)) τ (hw b) (hp b) (he b) i j hf

end CriticalNS.Scheme

end Shard_PrimaryOptions

section Shard_PrimarySource

/-! The primary pulse viewed as a projected distribution; each option pairs with the same physical negative gradient and impulse tensor. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse ChoiceSpace
open scoped RealInnerProductSpace

variable {ι : Type*} {D γ ℓ τ Q : ℝ} {d : ι → ℝ}

theorem impulse_path (D γ ℓ τ : ℝ) (e : Dir) (i j : Axis)
    {f : Torus → ℝ} (hf : Continuous f) (y : Torus) :
    impulse D γ ℓ τ e i j f y =
      2*π*γ*ℓ*τ * dyad e i j * c₂ * ∫ z, f (y + z) ∂pathLaw D ℓ e := by
  have he : (∫ z, f (y + z) ∂pathLaw D ℓ e) =
      c₂⁻¹ * ∫ s, primarySq s * f (y + shift D ℓ e s) :=
    integral_densityLaw (shift_continuous D ℓ e).measurable primarySq_measurable primarySq_nonneg
      c₂_pos (f := fun z => f (y+z)) (hf.comp (continuous_const.add continuous_id)).stronglyMeasurable
  rw [impulse,he,mul_assoc _ c₂,mul_inv_cancel_left₀ c₂_pos.ne']

@[expose] def componentImpulse (D γ ℓ τ : ℝ) (e : Dir) (i j : Axis) (y : Torus) : Residual where
  toFun φ := impulse D γ ℓ τ e i j (stressEntry D φ i j) y
  map_add' := by
    intro φ ψ
    have hi (u : SpatialTest) : Integrable (fun z => stressEntry D u i j (y+z)) (pathLaw D ℓ e) :=
      ((stressEntry_smooth D u i j).continuous.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [impulse_path _ _ _ _ _ _ _ (stressEntry_smooth _ _ _ _).continuous,
      stressEntry_eq, map_add, ContinuousMap.add_apply, PiLp.add_apply]
    rw [integral_add, mul_add]
    · simp_rw [← stressEntry_eq]; exact hi φ
    · simp_rw [← stressEntry_eq]; exact hi ψ
  map_smul' := by
    intro a φ
    simp only [impulse_path _ _ _ _ _ _ _ (stressEntry_smooth _ _ _ _).continuous,
      stressEntry_eq, map_smul, ContinuousMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
      integral_const_mul, RingHom.id_apply]
    ring

@[expose] def primarySource (D γ Q τ : ℝ) (d : ι → ℝ) : Primary ι → Residual :=
  value 0 fun a y => ∑ i, ∑ j,
    componentImpulse D γ (travelLength Q (d a.1)) τ a.2 i j y

private theorem primarySource_apply (D γ Q τ : ℝ) (d : ι → ℝ) (o : Primary ι) (φ : SpatialTest) :
    primarySource D γ Q τ d o φ =
      ∑ i, ∑ j, primaryImpulse D γ Q τ d i j (stressEntry D φ i j) o := by
  rcases o with ⟨⟩ | ⟨a,y⟩
  · simp [primarySource,primaryImpulse,value]
  · simp only [primarySource,primaryImpulse,value,Sum.elim_inr,Function.uncurry_apply_pair,
      LinearMap.sum_apply]
    rfl

theorem primarySource_continuous [TopologicalSpace ι] [DiscreteTopology ι]
    (D γ Q τ : ℝ) (d : ι → ℝ) (φ : SpatialTest) :
    Continuous (fun o => primarySource D γ Q τ d o φ) := by
  simp_rw [primarySource_apply]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    primaryImpulse_continuous _ _ _ _ _ _ _ (stressEntry_smooth _ _ i j).continuous

variable [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι]
    {w : ι → Dir → Torus → ℝ}

theorem primarySource_mean {S : ι → Finset Freq} {p : ι → Torus → ℝ} {H : ι → TensorField}
    (hD : 0 < D) (hg : 0 < γ) (Q τ : ℝ) (hd : ∀ b, 0 < d b)
    [IsFiniteMeasure (primaryLaw D γ Q d w)]
    (hw : ∀ b e, w b e ∈ band (S b)) (hp : ∀ b e x, 0 ≤ w b e x)
    (he : ∀ b x i j, ∑ e, averagePath D (travelLength Q (d b)) e (w b e) x * dyad e i j =
      H b i j x + p b x * Hill.axis i j)
    (hH : ∀ b, SmoothTensor (H b)) (hsm : ∀ b, SmoothScalar (p b)) (φ : SpatialTest) :
    (∫ o, primarySource D γ Q τ d o φ ∂primaryLaw D γ Q d w) =
      τ * ∑ b, ∫ x, ⟪φ.val x, D⁻¹ • tensorDiv (H b) x⟫ ∂boxVolume D⁻¹ := by
  have hi (i j : Axis) : Integrable (primaryImpulse D γ Q τ d i j (stressEntry D φ i j))
      (primaryLaw D γ Q d w) :=
    (primaryImpulse_continuous _ _ _ _ _ _ _ (stressEntry_smooth _ _ i j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [primarySource_apply]
  rw [← matrixIntegral_sum hi]
  simp_rw [primaryImpulse_mean hD hg Q τ hd hw hp he _ _ (stressEntry_smooth D φ _ _).continuous,
    ← Finset.mul_sum]
  congr 1
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => stressAction hD (hH b) (hsm b) φ

end CriticalNS.Scheme

end Shard_PrimarySource

section Shard_PrimaryWindow

/-! Amplitude, time derivative, and both costs of the primary pulse; the window need only cover the support of the amplitude. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse

variable {D γ τ ℓ s a b : ℝ}

theorem wave_smooth (ℓ τ s : ℝ) : ContDiff ℝ ∞ (waveAmplitude ℓ τ s) := by
  unfold waveAmplitude primaryAmp
  refine contDiff_const.mul (primaryWindow_smooth.comp ?_)
  exact (contDiff_id.sub contDiff_const).div_const _

theorem wave_ac (ℓ τ s a b : ℝ) :
    AbsolutelyContinuousOnInterval (waveAmplitude ℓ τ s) a b :=
  ((wave_smooth ℓ τ s).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval

theorem wave_zero (hτ : 0 < τ) (ℓ : ℝ) {t : ℝ} (ht : τ/4 ≤ |t-s|) :
    waveAmplitude ℓ τ s t = 0 := by
  have hz : 1/4 ≤ |(t-s)/τ| := by
    rw [abs_div, abs_of_pos hτ, le_div_iff₀ hτ]
    linarith
  simp [waveAmplitude,primaryAmp,primaryWindow_zero hz]

theorem wave_deriv (ℓ τ s t : ℝ) :
    deriv (waveAmplitude ℓ τ s) t =
      ℓ / τ^2 * deriv primaryWindow ((t-s)/τ) := by
  have hd : HasDerivAt (fun x => (x-s)/τ) (1/τ) t :=
    ((hasDerivAt_id' t).sub_const s).div_const τ
  have hp := ((primaryWindow_smooth.differentiable (by simp)) ((t-s)/τ)).hasDerivAt
  have he := ((hp.comp t hd).const_mul (ℓ / τ)).deriv
  exact he.trans (by ring)

private theorem wave_outside (hτ : 0 < τ) (ℓ : ℝ) (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    ∀ t ∉ Ioc a b, waveAmplitude ℓ τ s t = 0 := by
  intro t ht
  apply wave_zero hτ
  by_contra! hn
  exact ht ⟨by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩

@[expose] def primaryVariation := ∫ t, |deriv primaryWindow t|

private theorem primaryVariation_int : Integrable (fun t => |deriv primaryWindow t|) :=
  ((primaryWindow_smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport
    primaryWindow_compact.deriv).abs

theorem primaryVariation_nonneg : 0 ≤ primaryVariation := integral_nonneg fun _ => abs_nonneg _


private theorem wave_deriv_total (hτ : 0 < τ) (hl : 0 < ℓ) (s : ℝ) :
    (∫ t, |deriv (waveAmplitude ℓ τ s) t|) = ℓ/τ * primaryVariation := by
  simp_rw [wave_deriv,abs_mul,abs_of_pos (by positivity : 0 < ℓ/τ^2)]
  rw [integral_const_mul,time_rescale hτ _ (fun x => |deriv primaryWindow x|)]
  unfold primaryVariation
  field_simp

private theorem wave_force_cost (hτ : 0 < τ) (hl : 0 < ℓ) (hg : 0 < γ) (s : ℝ) :
    2*π*primaryRadius γ τ ℓ ^ 3 * (∫ t, |deriv (waveAmplitude ℓ τ s) t|) =
      2*π*γ*τ*primaryVariation := by
  rw [wave_deriv_total hτ hl, primary_cube hg hτ hl]
  field_simp

private theorem wave_stress_cost (hτ : 0 < τ) (hl : 0 < ℓ) (hg : 0 < γ)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    2*π*primaryRadius γ τ ℓ ^ 3 * (∫ t in Ioc a b, waveAmplitude ℓ τ s t ^ 2) =
      2*π*γ*ℓ*τ*c₂ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    simp [wave_outside hτ ℓ ha hb t ht]), primary_cube hg hτ hl]
  simp_rw [waveAmplitude,primaryAmp,mul_pow]
  rw [integral_const_mul,time_rescale hτ _ (fun x => primaryWindow x ^ 2)]
  unfold c₂ primarySq
  field_simp

private theorem wave_deriv_outside (hτ : 0 < τ) (ℓ : ℝ) (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    ∀ t ∉ Ioc a b, deriv (waveAmplitude ℓ τ s) t = 0 := by
  intro t ht
  have hz : (t-s)/τ ∉ tsupport primaryWindow := by
    intro hc
    obtain ⟨hl,hu⟩ := primaryWindow_support hc
    exact ht ⟨by linarith [(le_div_iff₀ hτ).mp hl],by linarith [(div_le_iff₀ hτ).mp hu]⟩
  rw [wave_deriv,deriv_of_notMem_tsupport hz,mul_zero]

private theorem wave_force_window (hτ : 0 < τ) (hl : 0 < ℓ) (hg : 0 < γ)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    2*π*primaryRadius γ τ ℓ ^ 3 * (∫ t in Ioc a b, |deriv (waveAmplitude ℓ τ s) t|) =
      2*π*γ*τ*primaryVariation := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    simp [wave_deriv_outside hτ ℓ ha hb t ht]), wave_force_cost hτ hl hg]

end CriticalNS.Scheme

end Shard_PrimaryWindow

section Shard_PrimaryImpulse

/-! Identifies the ideal source of the actual primary pulse; the window-wide amplitude derivative and position probability share a single trajectory. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse ChoiceSpace
open scoped RealInnerProductSpace

variable {D γ τ ℓ s a b : ℝ} {ι : Type*}

@[expose] def singleSource (D γ ℓ τ : ℝ) (e : Dir) (y : Torus) : Residual :=
  ∑ i, ∑ j, componentImpulse D γ ℓ τ e i j y

private theorem primarySource_place (D γ Q τ : ℝ) (d : ι → ℝ) (k : ι) (e : Dir) (y : Torus) :
    primarySource D γ Q τ d (place (k,e) y) = singleSource D γ (travelLength Q (d k)) τ e y := rfl

private theorem single_tensor (D : ℝ) (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ) (e : Dir) (y : Torus)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (φ : SpatialTest) :
    singleSource D γ ℓ τ e y φ =
      2*π*primaryRadius γ τ ℓ^3 * ∫ t in Ioc a b, waveAmplitude ℓ τ s t ^ 2 *
        rankPair D (direction e) φ (y + shift D ℓ e ((t-s)/τ)) := by
  let g := fun (i j : Axis) (t : ℝ) => 2*π*primaryRadius γ τ ℓ ^ 3 * waveAmplitude ℓ τ s t ^ 2 *
      dyad e i j * stressEntry D φ i j (y + shift D ℓ e ((t-s)/τ))
  have hi (i j) : Integrable (g i j) (volume.restrict (Ioc a b)) := by
    have hc : Continuous (g i j) := by
      have ht : Continuous (fun t : ℝ => (t-s)/τ) := (continuous_id.sub continuous_const).div_const _
      exact ((continuous_const.mul ((wave_smooth _ _ _).continuous.pow 2)).mul continuous_const).mul
        ((stressEntry_smooth D φ i j).continuous.comp
          (continuous_const.add ((shift_continuous D ℓ e).comp ht)))
    exact hc.integrableOn_Ioc
  have h (i j : Axis) : componentImpulse D γ ℓ τ e i j y φ = ∫ t in Ioc a b, g i j t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      simp [g,wave_outside hτ ℓ ha hb t ht])]
    exact (chosen_mass D hγ hl hτ s e i j (stressEntry D φ i j) y).symm
  simp only [singleSource,LinearMap.sum_apply,h]
  rw [matrixIntegral_sum hi,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [rankPair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold g dyad
  ring

theorem single_window (D : ℝ) (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ) (e : Dir) (y : Torus)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    singleSource D γ ℓ τ e y =
      windowImpulse (show a ≤ b by linarith) (wave_motion ℓ τ s e 0 (Icc a b))
        (wave_ac ℓ τ s a b) D (primaryRadius γ τ ℓ) y := by
  refine LinearMap.ext fun φ => ?_
  have h₁ : waveAmplitude ℓ τ s a = 0 := wave_zero hτ ℓ ((by linarith : τ/4 ≤ -(a-s)).trans
    (neg_le_abs _))
  have h₂ : waveAmplitude ℓ τ s b = 0 := wave_zero hτ ℓ ((by linarith : τ/4 ≤ b-s).trans
    (le_abs_self _))
  rw [single_tensor D hγ hl hτ e y ha hb,windowImpulse_stress _ _ _ h₁ h₂]
  simp only [wavePath,zero_add,shift]

theorem primaryRadius_pos (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ) :
    0 < primaryRadius γ τ ℓ := Real.rpow_pos_of_pos (by positivity) _

theorem single_bounds (hD : 0 < D) (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ) (e : Dir) (y : Torus) :
    forceNorm (singleSource D γ ℓ τ e y) ≤ ENNReal.ofReal (2*π*γ*τ*primaryVariation) ∧
    stressNorm D (singleSource D γ ℓ τ e y) ≤ ENNReal.ofReal (2*π*γ*ℓ*τ*c₂) := by
  have ha : -τ/4 ≤ 0-τ/4 := by linarith
  have hb : 0+τ/4 ≤ τ/4 := by linarith
  have h₁ : waveAmplitude ℓ τ 0 (-τ/4) = 0 := wave_zero hτ ℓ
    ((by linarith : τ/4 ≤ -(-τ/4-0)).trans (neg_le_abs _))
  have h₂ : waveAmplitude ℓ τ 0 (τ/4) = 0 := wave_zero hτ ℓ
    ((by linarith : τ/4 ≤ τ/4-0).trans (le_abs_self _))
  have hr := (primaryRadius_pos hγ hl hτ).le
  rw [single_window D hγ hl hτ e y ha hb, ← wave_force_window hτ hl hγ ha hb,
    ← wave_stress_cost hτ hl hγ ha hb]
  exact ⟨windowImpulse_force_le _ _ _ hr (direction_norm e) D y,
    windowImpulse_stress_le _ _ _ h₁ h₂ hD hr (direction_norm e) y⟩

theorem primary_bounds (hD : 0 < D) (hγ : 0 < γ) (hτ : 0 < τ) (Q : ℝ)
    {d : ι → ℝ} (hd : ∀ k, 0 < d k) (o : Primary ι) :
    forceNorm (primarySource D γ Q τ d o) ≤ ENNReal.ofReal (2*π*γ*τ*primaryVariation) ∧
    stressNorm D (primarySource D γ Q τ d o) ≤ ENNReal.ofReal (2*π*γ*travel Q*τ*c₂) := by
  rcases o with ⟨⟩ | ⟨⟨k,e⟩,y⟩
  · simp [primarySource,value,forceNorm,stressNorm,dualSize]
  obtain ⟨hf,hs⟩ := single_bounds hD hγ (travelLength_pos Q (hd k)) hτ e y
  refine ⟨hf,hs.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hl := mul_le_of_le_one_right (travel_pos Q).le (min_le_right (d k) 1)
  have hc := c₂_pos
  unfold travelLength
  gcongr

end CriticalNS.Scheme

end Shard_PrimaryImpulse

section Shard_FiniteOptions

/-! Finitization of positive weights: points are selected within the joint support and shared across all frequency bands. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
  {q : X → Residual} {G : Residual}

/-- Finitely many tests suffice to make the functional vanish on average over any given finite-dimensional subspace. -/
private theorem finite_test_center (T : Submodule ℝ SpatialTest) [FiniteDimensional ℝ T]
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (he : ∀ φ ∈ T, (∫ x, q x φ ∂μ) = 0) :
    ∃ (n : ℕ) (o : Fin n → X) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ T + 1 ∧ (∀ i, o i ∈ μ.support) ∧ (∀ i, 0 < p i) ∧
      (∑ i, p i = 1) ∧ ∀ φ ∈ T, (∑ i, p i • q (o i)) φ = 0 := by
  let _ : Module.Free ℝ T := Module.Free.of_divisionRing ℝ T
  let b := Module.finBasis ℝ T
  let f (x : X) (i : Fin (Module.finrank ℝ T)) := q x (b i).val
  have hf : Continuous f := continuous_pi fun i => hc _
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨n,o,p,hn,ho,hp,hs,h⟩ := finite_supported_moments (μ := μ) hf
  refine ⟨n,o,p,by simpa using hn,ho,hp,hs,?_⟩
  have hz : (∑ i, p i • q (o i)).comp T.subtype = (0 : T →ₗ[ℝ] ℝ) := by
    refine b.ext fun i => ?_
    let L : (Fin (Module.finrank ℝ T) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hv := congrArg L h
    rw [← L.integral_comp_comm hi] at hv
    change L (∑ j, p j • f (o j)) = ∫ x, q x (b i).val ∂μ at hv
    rw [he _ (b i).property, map_sum] at hv
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.zero_apply]
    exact hv
  exact fun φ hφ => DFunLike.congr_fun hz ⟨φ,hφ⟩

theorem finite_band_options {D r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (he : ∀ φ : SpatialTest, (∫ x, q x φ ∂μ) = G φ) :
    ∃ (n : ℕ) (o : Fin n → X) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ (bandTests (freqBall (r/D) 2)) + 1 ∧
      (∀ i, o i ∈ μ.support) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ φ ∈ bandTests (freqBall (r/D) 2), (∑ i, p i • (q (o i) - G)) φ = 0) ∧
      ∀ d : ℝ, ∀ h : r ≤ d, residualBand (hr.trans_le h) hD
        (∑ i, p i • (q (o i) - G)) = 0 := by
  let T := bandTests (freqBall (r/D) 2)
  have hz (φ : SpatialTest) (_ : φ ∈ T) : (∫ x, (q x - G) φ ∂μ) = 0 := by
    simp only [LinearMap.sub_apply]
    rw [integral_sub ((hc φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _), he]
    simp
  obtain ⟨n,o,p,hn,ho,hp,hs,he'⟩ := finite_test_center (q := fun x => q x-G) T
    (fun φ => (hc φ).sub continuous_const) hz
  exact ⟨n,o,p,hn,ho,hp,hs,he',fun d h => band_centered _ hD hr h he'⟩

end CriticalNS.Scheme

end Shard_FiniteOptions
