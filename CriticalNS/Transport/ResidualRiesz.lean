module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import CriticalNS.Foundation.HeatSobolev
public import CriticalNS.Transport.AnnularHeat
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual Stress Norms, Riesz Potential Domination, and Measure Representations

Monograph chapter `CriticalNS.Transport.ResidualRiesz` consolidating 4 topological layer sections.
-/

public section
noncomputable section

section Shard_ResidualNorms

/-!
Two primal error norms from Section 2.1, allowed to take the value ∞. A
projected distribution is determined by its action on real, smooth, mean-zero,
divergence-free test fields. The test space is required only to be ℝ-linear, and
finiteness of the norm implies continuity; Hahn–Banach extension from the image
of the test map preserves the minimal norm.
-/

namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real RealInnerProductSpace ENNReal

section Dual
variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : V →ₗ[ℝ] E} {G : V →ₗ[ℝ] ℝ} {B : ℝ}

@[expose] def dualSize (J : V →ₗ[ℝ] E) (G : V →ₗ[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ v : V, ⨆ _ : ‖J v‖ ≤ 1, ENNReal.ofReal |G v|

theorem dualSize_le_iff (hB : 0 ≤ B) :
    dualSize J G ≤ ENNReal.ofReal B ↔ ∀ v, ‖J v‖ ≤ 1 → |G v| ≤ B := by
  simp only [dualSize, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hB]

theorem dualSize_bound (hB : 0 ≤ B) (h : dualSize J G ≤ ENNReal.ofReal B) (v : V) :
    |G v| ≤ B * ‖J v‖ := by
  have hb := (dualSize_le_iff hB).mp h
  by_cases hz : J v = 0
  · rw [hz, norm_zero, mul_zero]
    by_contra! hp
    let a := (B+1)/|G v|
    have ha : 0 ≤ a := div_nonneg (by linarith) hp.le
    have hh := hb (a • v) (by simp [hz])
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg ha] at hh
    unfold a at hh
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    linarith
  have hp := norm_pos_iff.mpr hz
  have hh := hb (‖J v‖⁻¹ • v) (by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖J v‖⁻¹),
      inv_mul_cancel₀ hp.ne'])
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div,
    div_le_iff₀ hp] at hh
  exact hh

theorem dualSize_le_bound (hB : 0 ≤ B) (h : ∀ v, |G v| ≤ B * ‖J v‖) :
    dualSize J G ≤ ENNReal.ofReal B :=
  (dualSize_le_iff hB).mpr fun v hv =>
    (h v).trans ((mul_le_mul_of_nonneg_left hv hB).trans_eq (mul_one _))

theorem dualSize_le_rep {L : E →L[ℝ] ℝ} (h : ∀ v, L (J v) = G v) :
    dualSize J G ≤ ENNReal.ofReal ‖L‖ := by
  refine dualSize_le_bound (norm_nonneg _) fun v => ?_
  rw [← h v, ← Real.norm_eq_abs]
  exact L.le_opNorm _

/-! Injectivity of the test map is not required; finiteness of the norm already implies that the functional vanishes on its kernel. -/
theorem dualSize_extension_le (hB : 0 ≤ B) (h : dualSize J G ≤ ENNReal.ofReal B) :
    ∃ L : E →L[ℝ] ℝ, (∀ v, L (J v) = G v) ∧ ‖L‖ ≤ B := by
  have hs : Function.Surjective J.rangeRestrict := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  have hk : LinearMap.ker J.rangeRestrict ≤ LinearMap.ker G := by
    intro v hv
    have hz : J v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    have he := dualSize_bound hB h v
    rw [hz, norm_zero, mul_zero, abs_nonpos_iff] at he
    exact LinearMap.mem_ker.mpr he
  let F : J.range →ₗ[ℝ] ℝ := LinearMap.liftOfSurjective hs ⟨G, hk⟩
  have he (v) : F (J.rangeRestrict v) = G v := LinearMap.equivOfSurjective_apply hs hk
  have hb (x : J.range) : ‖F x‖ ≤ B * ‖x‖ := by
    obtain ⟨v, rfl⟩ := hs x
    rw [he, Real.norm_eq_abs]
    exact dualSize_bound hB h _
  obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq J.range (F.mkContinuous B hb)
  exact ⟨L, fun v => (hL (J.rangeRestrict v)).trans (he v),
    hn.le.trans (F.mkContinuous_norm_le hB hb)⟩

private theorem dualSize_extension (h : dualSize J G ≠ ∞) :
    ∃ L : E →L[ℝ] ℝ, (∀ v, L (J v) = G v) ∧ ENNReal.ofReal ‖L‖ = dualSize J G := by
  obtain ⟨L, he, hn⟩ := dualSize_extension_le ENNReal.toReal_nonneg
    (show dualSize J G ≤ ENNReal.ofReal (dualSize J G).toReal from (ENNReal.ofReal_toReal h).ge)
  exact ⟨L, he, le_antisymm ((ENNReal.ofReal_le_ofReal hn).trans_eq
    (ENNReal.ofReal_toReal h)) (dualSize_le_rep he)⟩

end Dual

@[expose] def projectedTests : Submodule ℝ Slice where
  carrier := {φ | SmoothSlice φ ∧ leray φ = φ}
  zero_mem' := ⟨fun _ => contDiff_const, leray_const 0⟩
  add_mem' := fun {u v} hu hv => ⟨hu.1.add hv.1, by rw [leray_add hu.1 hv.1, hu.2, hv.2]⟩
  smul_mem' := fun a v hv => ⟨hv.1.smul a, by rw [leray_smul hv.1, hv.2]⟩

abbrev SpatialTest := ↥projectedTests
abbrev Residual := SpatialTest →ₗ[ℝ] ℝ
abbrev StressSpace := PiLp 2 (fun _ : Axis => Vec)

@[expose] def projectTest (u : Slice) (hu : SmoothSlice u) : SpatialTest :=
  ⟨leray u, smooth_leray hu, leray_idempotent hu⟩

theorem test_smooth (φ : SpatialTest) : SmoothSlice φ.val := φ.property.1

theorem test_projected (φ : SpatialTest) : leray φ.val = φ.val := φ.property.2

theorem test_mean_zero (φ : SpatialTest) : (∫ x, φ.val x ∂dx) = 0 := by
  rw [← test_projected φ, integral_leray (test_smooth φ)]

theorem test_divergence_zero (φ : SpatialTest) : divergenceX φ.val = 0 := by
  rw [← test_projected φ, divergenceX_leray (test_smooth φ)]

theorem mem_projectedTests (u : Slice) :
    u ∈ projectedTests ↔ SmoothSlice u ∧ (∫ x, u x ∂dx) = 0 ∧ divergenceX u = 0 := by
  constructor
  · intro h
    exact ⟨h.1, test_mean_zero ⟨u,h⟩, test_divergence_zero ⟨u,h⟩⟩
  · rintro ⟨hs, hm, hd⟩
    exact ⟨hs, leray_eq_self hm hd⟩

private theorem projectTest_self (φ : SpatialTest) :
    projectTest φ.val (test_smooth φ) = φ := Subtype.ext (test_projected φ)

theorem partialSlice_sub {u v : Slice} (hu : SmoothSlice u) (hv : SmoothSlice v) (j : Axis) :
    partialSlice j (u-v) = partialSlice j u - partialSlice j v := by
  ext x i
  exact congrFun (partialX_sub (hu i) (hv i) j) x

theorem partialSlice_add {u v : Slice} (hu : SmoothSlice u) (hv : SmoothSlice v) (j : Axis) :
    partialSlice j (u+v) = partialSlice j u + partialSlice j v := by
  have h := partialSlice_sub (hu.add hv) hv j
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

@[expose] def spatialGradient (D : ℝ) (φ : Slice) (x : Torus) : StressSpace :=
  D⁻¹ • WithLp.toLp 2 (fun j => partialSlice j φ x)

theorem continuous_spatialGradient (D : ℝ) {φ : Slice} (hφ : SmoothSlice φ) :
    Continuous (spatialGradient D φ) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => Vec)).symm.continuous.comp
    (continuous_pi fun j => (smooth_partialSlice hφ j).continuous)).const_smul D⁻¹

@[expose] def forceTest : SpatialTest →ₗ[ℝ] C(Torus, Vec) where
  toFun φ := ⟨φ.val, (test_smooth φ).continuous⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[expose] def stressTest (D : ℝ) : SpatialTest →ₗ[ℝ] C(Torus, StressSpace) where
  toFun φ := ⟨fun x => -spatialGradient D φ.val x, (continuous_spatialGradient D (test_smooth φ)).neg⟩
  map_add' := by
    intro φ ψ
    apply ContinuousMap.ext
    intro x
    change -spatialGradient D (φ.val + ψ.val) x =
      -spatialGradient D φ.val x + -spatialGradient D ψ.val x
    ext j
    simp only [spatialGradient, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      partialSlice_add (test_smooth φ) (test_smooth ψ), Pi.add_apply, smul_add, neg_add]
  map_smul' := by
    intro a φ
    apply ContinuousMap.ext
    intro x
    change -spatialGradient D (a • φ.val) x = a • -spatialGradient D φ.val x
    ext j
    simp only [spatialGradient, PiLp.neg_apply, PiLp.smul_apply,
      partialSlice_smul (test_smooth φ), Pi.smul_apply, smul_neg]
    rw [smul_comm]

@[expose] def forceNorm (G : Residual) : ℝ≥0∞ := dualSize forceTest G

@[expose] def stressNorm (D : ℝ) (G : Residual) : ℝ≥0∞ := dualSize (stressTest D) G


variable {D B C : ℝ} {G : Residual}

private theorem forceTest_apply (φ : SpatialTest) (x : Torus) : forceTest φ x = φ.val x := rfl

theorem stressTest_apply (D : ℝ) (φ : SpatialTest) (x : Torus) :
    stressTest D φ x = -spatialGradient D φ.val x := rfl

theorem spatialGradient_apply (D : ℝ) (φ : Slice) (x : Torus) (j : Axis) :
    spatialGradient D φ x j = D⁻¹ • partialSlice j φ x := rfl

theorem spatialGradient_norm_sq (D : ℝ) (φ : Slice) (x : Torus) :
    ‖spatialGradient D φ x‖^2 = D⁻¹ ^ 2 * ∑ j, ‖partialSlice j φ x‖^2 := by
  rw [spatialGradient, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, PiLp.norm_sq_eq_of_L2]

theorem norm_partialSlice_le_gradient (hD : 0 < D) (φ : Slice) (x : Torus) (j : Axis) :
    ‖partialSlice j φ x‖ ≤ D * ‖spatialGradient D φ x‖ := by
  have h := PiLp.norm_apply_le (spatialGradient D φ x) j
  rw [spatialGradient_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le,
    inv_mul_le_iff₀ hD] at h
  exact h

theorem forceTest_norm_le_iff (φ : SpatialTest) :
    ‖forceTest φ‖ ≤ C ↔ ∀ x, ‖φ.val x‖ ≤ C := (forceTest φ).norm_le_of_nonempty

theorem stressTest_norm_le_iff (D : ℝ) (φ : SpatialTest) :
    ‖stressTest D φ‖ ≤ C ↔ ∀ x, ‖spatialGradient D φ.val x‖ ≤ C := by
  rw [ContinuousMap.norm_le_of_nonempty]
  simp only [stressTest_apply, norm_neg]

theorem forceNorm_le_iff (hB : 0 ≤ B) :
    forceNorm G ≤ ENNReal.ofReal B ↔
      ∀ φ : SpatialTest, (∀ x, ‖φ.val x‖ ≤ 1) → |G φ| ≤ B := by
  simp only [forceNorm, dualSize_le_iff hB, forceTest_norm_le_iff]

theorem stressNorm_le_iff (hB : 0 ≤ B) :
    stressNorm D G ≤ ENNReal.ofReal B ↔
      ∀ φ : SpatialTest, (∀ x, ‖spatialGradient D φ.val x‖ ≤ 1) → |G φ| ≤ B := by
  simp only [stressNorm, dualSize_le_iff hB, stressTest_norm_le_iff]

theorem forceNorm_bound (hB : 0 ≤ B) (h : forceNorm G ≤ ENNReal.ofReal B)
    (φ : SpatialTest) (hb : ∀ x, ‖φ.val x‖ ≤ C) : |G φ| ≤ B * C :=
  (dualSize_bound (J := forceTest) hB h φ).trans
    (mul_le_mul_of_nonneg_left ((forceTest_norm_le_iff φ).mpr hb) hB)

theorem stressNorm_bound (hB : 0 ≤ B) (h : stressNorm D G ≤ ENNReal.ofReal B)
    (φ : SpatialTest) (hb : ∀ x, ‖spatialGradient D φ.val x‖ ≤ C) : |G φ| ≤ B * C :=
  (dualSize_bound (J := stressTest D) hB h φ).trans
    (mul_le_mul_of_nonneg_left ((stressTest_norm_le_iff D φ).mpr hb) hB)

private theorem force_extension (h : forceNorm G ≠ ∞) :
    ∃ L : C(Torus, Vec) →L[ℝ] ℝ, (∀ φ, L (forceTest φ) = G φ) ∧
      ENNReal.ofReal ‖L‖ = forceNorm G :=
  dualSize_extension (J := forceTest) h

private theorem stress_extension (h : stressNorm D G ≠ ∞) :
    ∃ L : C(Torus, StressSpace) →L[ℝ] ℝ, (∀ φ, L (stressTest D φ) = G φ) ∧
      ENNReal.ofReal ‖L‖ = stressNorm D G :=
  dualSize_extension (J := stressTest D) h


end CriticalNS.Fourier

end Shard_ResidualNorms

section Shard_RieszDomination

/-!
A linear functional on continuous vector fields is dominated by a positive
measure of equal mass. Adjoining a continuous scalar variable, we extend from
the vector subspace via the sublinear bound ‖L‖ sup (a + ‖v‖); setting a equal
to the negative norm yields the domination inequality directly without
coordinate decomposition.
-/

namespace CriticalNS.Fourier
open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

@[expose] def upperGraph (z : C(Torus, ℝ) × C(Torus, E)) : ℝ :=
  ⨆ x : Torus, z.1 x + ‖z.2 x‖

private theorem le_upperGraph (z : C(Torus, ℝ) × C(Torus, E)) (x : Torus) :
    z.1 x + ‖z.2 x‖ ≤ upperGraph z :=
  le_ciSup (isCompact_range (z.1.continuous.add z.2.continuous.norm)).bddAbove x

private theorem upperGraph_add (z w : C(Torus, ℝ) × C(Torus, E)) :
    upperGraph (z+w) ≤ upperGraph z + upperGraph w := by
  refine ciSup_le fun x => ?_
  change z.1 x + w.1 x + ‖z.2 x + w.2 x‖ ≤ _
  linarith [le_upperGraph z x, le_upperGraph w x, norm_add_le (z.2 x) (w.2 x)]

variable [NormedSpace ℝ E]

private theorem upperGraph_smul (z : C(Torus, ℝ) × C(Torus, E)) {c : ℝ} (hc : 0 < c) :
    upperGraph (c • z) = c * upperGraph z := by
  rw [upperGraph, upperGraph, Real.mul_iSup_of_nonneg hc.le]
  refine iSup_congr fun x => ?_
  change c * z.1 x + ‖c • z.2 x‖ = _
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_add]

private theorem exists_scalar_dominator (L : C(Torus, E) →L[ℝ] ℝ) :
    ∃ A : C(Torus, ℝ) →ₗ[ℝ] ℝ, Monotone A ∧ A 1 = ‖L‖ ∧
      ∀ v : C(Torus, E), |L v| ≤ A ⟨fun x => ‖v x‖, v.continuous.norm⟩ := by
  let S := LinearMap.ker (LinearMap.fst ℝ C(Torus, ℝ) C(Torus, E))
  let F : (C(Torus, ℝ) × C(Torus, E)) →ₗ.[ℝ] ℝ :=
    ⟨S, (L.toLinearMap.comp (LinearMap.snd ℝ _ _)).comp S.subtype⟩
  let N (z : C(Torus, ℝ) × C(Torus, E)) := ‖L‖ * upperGraph z
  have hhom (a : ℝ) (ha : 0 < a) (z) : N (a • z) = a * N z := by
    unfold N
    rw [upperGraph_smul _ ha, mul_left_comm]
  have hadd (z w) : N (z+w) ≤ N z + N w := by
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (upperGraph_add z w) (norm_nonneg L)
  have hdom (z : F.domain) : F z ≤ N z.val := by
    have hz : z.val.1 = 0 := z.property
    have hv : ‖z.val.2‖ ≤ upperGraph z.val := by
      rw [ContinuousMap.norm_le_of_nonempty]
      intro x
      simpa only [hz, ContinuousMap.zero_apply, zero_add] using le_upperGraph z.val x
    change L z.val.2 ≤ ‖L‖ * upperGraph z.val
    exact (le_abs_self _).trans ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg L)))
  obtain ⟨g, hg, hN⟩ := exists_extension_of_le_sublinear F N hhom hadd hdom
  let A := g.comp (LinearMap.inl ℝ C(Torus, ℝ) C(Torus, E))
  have hsum (f : C(Torus, ℝ)) (v : C(Torus, E)) : g (f,v) = A f + L v := by
    have hv : g (0,v) = L v := hg ⟨(0,v), rfl⟩
    rw [show (f,v) = (f,0) + (0,v) by simp, map_add, hv]
    rfl
  have hupper (f : C(Torus, ℝ)) (v : C(Torus, E)) (a : ℝ)
      (h : ∀ x, f x + ‖v x‖ ≤ a) : A f + L v ≤ ‖L‖ * a := by
    rw [← hsum]
    exact (hN _).trans (mul_le_mul_of_nonneg_left (ciSup_le h) (norm_nonneg L))
  have hpos (f : C(Torus, ℝ)) (hf : 0 ≤ f) : 0 ≤ A f := by
    have h := hupper (-f) 0 0 fun x => by
      simp only [ContinuousMap.neg_apply, ContinuousMap.zero_apply, norm_zero, add_zero, neg_nonpos]
      exact hf x
    simpa using h
  refine ⟨A, fun f g h => sub_nonneg.mp (by rw [← map_sub]; exact hpos _ (sub_nonneg.mpr h)),
    ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · simpa using hupper 1 0 1 (by simp)
    · have h := hupper (-1) 0 (-1) (by simp)
      simpa using h
  · intro v
    let f : C(Torus, ℝ) := ⟨fun x => ‖v x‖, v.continuous.norm⟩
    have h₁ := hupper (-f) v 0 (fun x => (neg_add_cancel ‖v x‖).le)
    have h₂ := hupper (-f) (-v) 0 (fun x => by
      change -‖v x‖ + ‖-v x‖ ≤ 0
      rw [norm_neg, neg_add_cancel])
    simp only [map_neg, mul_zero] at h₁ h₂
    change |L v| ≤ A f
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exists_dominating_measure (L : C(Torus, E) →L[ℝ] ℝ) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ.real univ = ‖L‖ ∧
      ∀ v : C(Torus, E), |L v| ≤ ∫ x, ‖v x‖ ∂μ := by
  obtain ⟨A, hA, h₁, hdom⟩ := exists_scalar_dominator L
  let F : CompactlySupportedContinuousMap Torus ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => A f.toContinuousMap
      map_add' := fun f g => map_add A f.toContinuousMap g.toContinuousMap
      map_smul' := fun a f => map_smul A a f.toContinuousMap
      monotone' := fun _ _ h => hA h }
  let μ := RealRMK.rieszMeasure F
  have he (f : C(Torus, ℝ)) : (∫ x, f x ∂μ) = A f :=
    RealRMK.integral_rieszMeasure F ⟨f, .of_compactSpace _⟩
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · have h := (he 1).trans h₁
    simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] using h
  · intro v
    exact (hdom v).trans_eq (he ⟨fun x => ‖v x‖, v.continuous.norm⟩).symm

section Hilbert
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure Torus} [IsFiniteMeasure μ]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem integral_norm_L2 (w : Lp H 2 μ) :
    (∫ x, ‖w x‖ ∂μ) ≤ Real.sqrt (μ.real univ) * ‖w‖ := by
  let h₁ : MemLp (fun _ : Torus => (1:ℝ)) 2 μ := memLp_const 1
  let a := h₁.toLp _
  let b := (Lp.memLp w).norm.toLp _
  have he : (∫ x, ‖w x‖ ∂μ) = ⟪a, b⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, (Lp.memLp w).norm.coeFn_toLp] with x ha hb
    change ‖w x‖ = ⟪h₁.toLp _ x, (Lp.memLp w).norm.toLp _ x⟫
    rw [ha, hb, Real.inner_apply, one_mul]
  have ha : ‖a‖^2 = μ.real univ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ _ : Torus, (1:ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h₁.coeFn_toLp] with x hx
        change ⟪h₁.toLp _ x, h₁.toLp _ x⟫ = 1
        rw [hx, Real.inner_apply, mul_one]
      _ = _ := by rw [integral_const, smul_eq_mul, mul_one]
  have hb : ‖b‖ = ‖w‖ := by
    rw [Lp.norm_def w]
    unfold b
    rw [Lp.norm_toLp, eLpNorm_norm w (Lp.memLp w).aestronglyMeasurable]
  rw [he, ← ha, Real.sqrt_sq (norm_nonneg _), ← hb]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

private theorem density_of_domination (L : C(Torus, H) →L[ℝ] ℝ)
    (h : ∀ v : C(Torus, H), |L v| ≤ ∫ x, ‖v x‖ ∂μ) :
    ∃ w : Lp H 2 μ, ‖w‖ ≤ Real.sqrt (μ.real univ) ∧
      ∀ v : C(Torus, H), (∫ x, ⟪v x, w x⟫ ∂μ) = L v := by
  let J := (ContinuousMap.toLp 2 μ ℝ : C(Torus, H) →L[ℝ] Lp H 2 μ)
  have hb : dualSize J.toLinearMap L.toLinearMap ≤ ENNReal.ofReal (Real.sqrt (μ.real univ)) := by
    refine dualSize_le_bound (Real.sqrt_nonneg _) fun v => (h v).trans ?_
    have he := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_norm_L2 (J v))
    filter_upwards [he] with x hx
    exact congrArg norm hx.symm
  obtain ⟨F, hF, hn⟩ := dualSize_extension_le (Real.sqrt_nonneg _) hb
  let w := (InnerProductSpace.toDual ℝ (Lp H 2 μ)).symm F
  refine ⟨w, ?_, fun v => ?_⟩
  · unfold w
    rw [LinearIsometryEquiv.norm_map]
    exact hn
  · have he : ⟪J v, w⟫ = L v :=
      (real_inner_comm _ _).trans (InnerProductSpace.toDual_symm_apply.trans (hF v))
    rw [L2.inner_def] at he
    refine (integral_congr_ae ?_).trans he
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v] with x hx
    exact congrArg (fun y => ⟪y, w x⟫) hx.symm

end Hilbert


section Polar
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Torus} {w : Torus → H}

private theorem abs_integral_inner_le (hw : Integrable w μ) (v : C(Torus, H)) :
    |∫ x, ⟪v x, w x⟫ ∂μ| ≤ (∫ x, ‖w x‖ ∂μ) * ‖v‖ := by
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (ae_of_all _ fun x => ?_)
  rw [mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _))

private theorem norm_le_integral_density {L : C(Torus, H) →L[ℝ] ℝ}
    (hw : Integrable w μ) (h : ∀ v : C(Torus, H), (∫ x, ⟪v x, w x⟫ ∂μ) = L v) :
    ‖L‖ ≤ ∫ x, ‖w x‖ ∂μ := by
  refine L.opNorm_le_bound (integral_nonneg fun _ => norm_nonneg _) fun v => ?_
  rw [← h v, Real.norm_eq_abs]
  exact abs_integral_inner_le hw v

private theorem norm_one_ae_of_L2 [IsFiniteMeasure μ] {f : Lp H 2 μ}
    (hm : μ.real univ ≤ ∫ x, ‖f x‖ ∂μ) (hf : ‖f‖ ≤ Real.sqrt (μ.real univ)) :
    ∀ᵐ x ∂μ, ‖f x‖ = 1 := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have h₂ := (Lp.memLp f).norm.integrable_sq
  have he : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  let g (x : Torus) := ‖f x‖^2 - 2*‖f x‖ + 1
  have hg : Integrable g μ := (h₂.sub (hi.norm.const_mul 2)).add (integrable_const _)
  have hs (x : Torus) : g x = (‖f x‖-1)^2 := by unfold g; ring
  have hn (x : Torus) : 0 ≤ g x := (hs x).symm ▸ sq_nonneg _
  have h0 : (∫ x, g x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    unfold g
    rw [integral_add (f := fun x => ‖f x‖^2 - 2*‖f x‖) (h₂.sub (hi.norm.const_mul 2)) (integrable_const _),
      integral_sub h₂ (hi.norm.const_mul 2), integral_const_mul, he,
      integral_const, smul_eq_mul, mul_one]
    have hsq := pow_le_pow_left₀ (norm_nonneg f) hf 2
    rw [Real.sq_sqrt measureReal_nonneg] at hsq
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hg).mp h0] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((hs x).symm.trans hx))

/-! Equal mass yields a unit-direction density, with the zero functional corresponding to the zero measure. -/
private theorem exists_polar_density [CompleteSpace H] (L : C(Torus, H) →L[ℝ] ℝ) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ.real univ = ‖L‖ ∧
      ∃ u : Torus → H, Integrable u μ ∧ (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧
      ∀ v : C(Torus, H), (∫ x, ⟪v x, u x⟫ ∂μ) = L v := by
  obtain ⟨μ, hμ, he, hd⟩ := exists_dominating_measure L
  obtain ⟨w, hw, hv⟩ := density_of_domination L hd
  have hi := (Lp.memLp w).integrable (by norm_num)
  exact ⟨μ, hμ, he, w, hi, norm_one_ae_of_L2
    (he.le.trans (norm_le_integral_density hi hv)) hw, hv⟩

omit [InnerProductSpace ℝ H] in
private theorem polar_mass [IsFiniteMeasure μ] (hw : ∀ᵐ x ∂μ, ‖w x‖ = 1) :
    (∫ x, ‖w x‖ ∂μ) = μ.real univ := by
  rw [integral_congr_ae (g := fun _ => (1:ℝ)) hw, integral_const, smul_eq_mul, mul_one]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V →ₗ[ℝ] C(Torus, H)}
  {G : V →ₗ[ℝ] ℝ}

private theorem dualSize_le_density (hw : Integrable w μ)
    (h : ∀ v, (∫ x, ⟪J v x, w x⟫ ∂μ) = G v) :
    dualSize J G ≤ ENNReal.ofReal (∫ x, ‖w x‖ ∂μ) := by
  refine dualSize_le_bound (integral_nonneg fun _ => norm_nonneg _) fun v => ?_
  rw [← h v]
  exact abs_integral_inner_le hw _

private theorem dualSize_polar_rep [CompleteSpace H] (h : dualSize J G ≠ ∞) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ univ = dualSize J G ∧
      ∃ u : Torus → H, Integrable u μ ∧ (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧
      ∀ v, (∫ x, ⟪J v x, u x⟫ ∂μ) = G v := by
  obtain ⟨L, hL, hn⟩ := dualSize_extension h
  obtain ⟨μ, hμ, he, u, hu, hp, hi⟩ := exists_polar_density L
  refine ⟨μ, hμ, ?_, u, hu, hp, fun v => (hi (J v)).trans (hL v)⟩
  rw [← hn, ← he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ univ)]

end Polar

end CriticalNS.Fourier

end Shard_RieszDomination

section Shard_MeasureRepresentation

/-!
Isometric minima for the force and stress of Section 2.1, using Mathlib's vector
measures, variation, and bilinear pairing integrals. Vector-measure integration
is first reduced to scalar integration for a unit density and then applied
simultaneously to both test maps.
-/

namespace CriticalNS.Fourier
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
section Pairing
variable {X : Type*} [MeasurableSpace X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {σ : VectorMeasure X H} {w : X → H}

@[expose] def vectorPairing (σ : VectorMeasure X H) (f : X → H) : ℝ :=
  σ.integral f (innerSL ℝ)

private theorem integrable_inner_unit (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    {f : X → H} (hf : Integrable f μ) :
    Integrable (fun x => ⟪f x, w x⟫) μ := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.inner hw.aestronglyMeasurable) ?_
  filter_upwards [hp] with x hx
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hx, mul_one])

private theorem continuous_inner_unit (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1) :
    Continuous (fun f : Lp H 1 μ => ∫ x, ⟪f x, w x⟫ ∂μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [NNReal.coe_one, one_mul, dist_eq_norm, L1.dist_eq_integral_dist, ← integral_sub
    (integrable_inner_unit hw hp (L1.integrable_coeFn f))
    (integrable_inner_unit hw hp (L1.integrable_coeFn g))]
  simp_rw [dist_eq_norm]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).norm ?_
  filter_upwards [hp] with x hx
  rw [← inner_sub_left]
  change ‖⟪f x - g x, w x⟫‖ ≤ ‖f x - g x‖
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hx, mul_one])

private theorem continuous_vectorPairing (he : σ.variation = μ) :
    Continuous (fun f : Lp H 1 μ => vectorPairing σ f) := by
  subst μ
  exact VectorMeasure.continuous_integral

variable [CompleteSpace H]

private theorem variation_polar (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1) :
    (μ.withDensityᵥ w).variation = μ := by
  rw [Measure.variation_withDensityᵥ hw]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [hp] with x hx
  rw [← ofReal_norm, hx, ENNReal.ofReal_one, Pi.one_apply]

private theorem vectorPairing_polar (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    {f : X → H} (hf : Integrable f μ) :
    vectorPairing (μ.withDensityᵥ w) f = ∫ x, ⟪f x, w x⟫ ∂μ := by
  let σ := μ.withDensityᵥ w
  have he : σ.variation = μ := variation_polar hw hp
  have hi {g : X → H} (hg : Integrable g μ) : σ.Integrable g := by
    change Integrable g σ.variation
    rwa [he]
  apply hf.induction (P := fun f => vectorPairing σ f = ∫ x, ⟪f x, w x⟫ ∂μ)
  · intro c s hs hfin
    have : IsFiniteMeasure (σ.variation.restrict s) := by
      rw [he]
      exact ⟨by simpa using hfin⟩
    have hid : (fun x => ⟪s.indicator (fun _ => c) x, w x⟫) =
        s.indicator (fun x => ⟪c, w x⟫) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [vectorPairing, VectorMeasure.integral_indicator_const _ hs, hid,
      integral_indicator hs, integral_inner hw.integrableOn c]
    change ⟪c, (μ.withDensityᵥ w) s⟫ = _
    rw [withDensityᵥ_apply hw hs]
  · intro g k _ hg hk he₁ he₂
    rw [vectorPairing, VectorMeasure.integral_add (hi hg) (hi hk)]
    simp only [Pi.add_apply, inner_add_left]
    rw [integral_add (integrable_inner_unit hw hp hg) (integrable_inner_unit hw hp hk),
      ← he₁, ← he₂]
    rfl
  · exact isClosed_eq (continuous_vectorPairing he) (continuous_inner_unit hw hp)
  · intro g k hgk _ hg
    have heq : g =ᵐ[σ.variation] k := by rwa [he]
    exact (VectorMeasure.integral_congr_ae heq.symm).trans (hg.trans (integral_congr_ae
      (hgk.mono (fun x hx => congrArg (fun y => ⟪y, w x⟫) hx))))

end Pairing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure Torus} {σ : VectorMeasure Torus H}

section Minimum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {J : V →ₗ[ℝ] C(Torus, H)} {G : V →ₗ[ℝ] ℝ}

omit [CompleteSpace H] in
private theorem dualSize_le_variation [IsFiniteMeasure σ.variation]
    (h : ∀ v, vectorPairing σ (J v) = G v) : dualSize J G ≤ σ.variation univ := by
  have he : σ.variation univ = ENNReal.ofReal (σ.variation.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [he, dualSize_le_iff measureReal_nonneg]
  intro v hv
  rw [← h v, ← Real.norm_eq_abs]
  have h₁ : ∀ᵐ x ∂σ.variation, ‖J v x‖ ≤ 1 :=
    ae_of_all _ fun x => ((J v).norm_coe_le_norm x).trans hv
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (B := innerSL ℝ) h₁).trans ?_
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) measureReal_nonneg).trans_eq (one_mul _)

private theorem dualSize_minimum (h : dualSize J G ≠ ∞) :
    IsLeast {a : ℝ≥0∞ | ∃ σ : VectorMeasure Torus H, IsFiniteMeasure σ.variation ∧
      (∀ v, vectorPairing σ (J v) = G v) ∧ σ.variation univ = a} (dualSize J G) := by
  obtain ⟨μ, hμ, he, u, hu, hp, hi⟩ := dualSize_polar_rep h
  constructor
  · have hv := variation_polar hu hp
    refine ⟨μ.withDensityᵥ u, by rw [hv]; exact hμ, fun v => ?_, by rw [hv, he]⟩
    exact (vectorPairing_polar hu hp ((J v).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _))).trans (hi v)
  · rintro a ⟨σ, hσ, hs, rfl⟩
    exact dualSize_le_variation hs

end Minimum

/-! Force representation (2.3) over real vector measures of finite total variation. -/
private theorem forceNorm_minimum {G : Residual} (h : forceNorm G ≠ ∞) :
    IsLeast {a : ℝ≥0∞ | ∃ σ : VectorMeasure Torus Vec, IsFiniteMeasure σ.variation ∧
      (∀ φ : SpatialTest, vectorPairing σ φ.val = G φ) ∧ σ.variation univ = a} (forceNorm G) :=
  dualSize_minimum (J := forceTest) h

/-- Stress representation (2.3): matrices are packed columnwise with a minus sign on the test gradient, without symmetry assumptions on the stress. -/
private theorem stressNorm_minimum {G : Residual} {D : ℝ} (h : stressNorm D G ≠ ∞) :
    IsLeast {a : ℝ≥0∞ | ∃ σ : VectorMeasure Torus StressSpace, IsFiniteMeasure σ.variation ∧
      (∀ φ : SpatialTest, vectorPairing σ (fun x => -spatialGradient D φ.val x) = G φ) ∧
      σ.variation univ = a} (stressNorm D G) :=
  dualSize_minimum (J := stressTest D) h

theorem forceNorm_le_mass {G : Residual} {u : Slice} (hu : Integrable u μ)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ) :
    forceNorm G ≤ ENNReal.ofReal (∫ x, ‖u x‖ ∂μ) :=
  dualSize_le_density (J := forceTest) hu he

theorem stressNorm_le_mass {G : Residual} {D : ℝ} {R : TensorField}
    (hR : Integrable (tensorValue R) μ)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient D φ.val x, tensorValue R x⟫ ∂μ) = G φ) :
    stressNorm D G ≤ ENNReal.ofReal (tensorMass μ R) :=
  dualSize_le_density (J := stressTest D) hR he

theorem forceNorm_density {G : Residual} (h : forceNorm G ≠ ∞) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ univ = forceNorm G ∧
      ∃ u : Slice, Integrable u μ ∧ (∫ x, ‖u x‖ ∂μ) = (forceNorm G).toReal ∧
      ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ := by
  obtain ⟨μ, hμ, he, u, hu, hp, hi⟩ := dualSize_polar_rep (J := forceTest) h
  exact ⟨μ, hμ, he, u, hu, (polar_mass hp).trans (congrArg ENNReal.toReal he), hi⟩

theorem stressNorm_density {G : Residual} {D : ℝ} (h : stressNorm D G ≠ ∞) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ univ = stressNorm D G ∧
      ∃ R : TensorField, Integrable (tensorValue R) μ ∧ tensorMass μ R = (stressNorm D G).toReal ∧
      ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient D φ.val x, tensorValue R x⟫ ∂μ) = G φ := by
  obtain ⟨μ, hμ, he, w, hw, hp, hi⟩ := dualSize_polar_rep (J := stressTest D) h
  let R : TensorField := fun i j x => w x j i
  have hR : tensorValue R = w := by ext x j i; rfl
  refine ⟨μ, hμ, he, R, ?_, ?_, ?_⟩
  · rw [hR]
    exact hw
  · rw [tensorMass, hR]
    exact (polar_mass hp).trans (congrArg ENNReal.toReal he)
  · rw [hR]
    exact hi

end CriticalNS.Fourier

end Shard_MeasureRepresentation

section Shard_ResidualBands

/-!
Action of a finite frequency band on a primal distribution, defined first via
testing against the projection kernel and then shown to agree with convolution
against any force or stress representative. The two representatives may be
chosen independently and need not be measurable in time.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real RealInnerProductSpace ENNReal ComplexConjugate

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {u : Slice} {R : TensorField}
  {G : Residual} {D : ℝ}

@[expose] def FiniteSymbol.residual (hm : FiniteSymbol m) (G : Residual) : Slice :=
  fun x => WithLp.toLp 2 fun i => G (projectTest (kernelTest m x i) (hm.smooth_kernelTest x i))

theorem FiniteSymbol.residual_apply (hm : FiniteSymbol m) (G : Residual) (x : Torus) (i : Axis) :
    hm.residual G x i =
      G (projectTest (kernelTest m x i) (hm.smooth_kernelTest x i)) := rfl



private theorem FiniteSymbol.inner_leray_kernelTest (hm : FiniteSymbol m) (hz : m 0 = 0)
    (x y : Torus) (i : Axis) (a : Vec) :
    ⟪leray (kernelTest m x i) y, a⟫ =
      kernel m (x-y) * a i +
        ∑ j, kernel (derivSymbol i (derivSymbol j (greenSymbol m))) (x-y) * a j := by
  rw [Hill.inner_sum]
  simp_rw [hm.leray_kernelTest hz, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj]

private theorem FiniteSymbol.integral_leray_kernelTest (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) (x : Torus) (i : Axis) :
    (∫ y, ⟪leray (kernelTest m x i) y, u y⟫ ∂μ) = leray (vectorDensity m μ u) x i := by
  have hi {n : (Axis → ℤ) → ℂ} (hn : FiniteSymbol n) (j : Axis) :
      Integrable (fun y => kernel n (x-y) * u y j) μ :=
    integrable_smul_convolution hn.smooth_kernel.continuous (integrable_coord hu j) x
  have hs (j : Axis) := hi ((hm.green.deriv j).deriv i) j
  simp_rw [hm.inner_leray_kernelTest hz]
  rw [integral_add (hi hm i) (integrable_finsetSum _ (fun j _ => hs j)),
    integral_finsetSum _ (fun j _ => hs j), hm.leray_density_apply hz hu]
  rfl

theorem FiniteSymbol.residual_of_force (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) (he : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ) :
    hm.residual G = leray (vectorDensity m μ u) := by
  ext x i
  rw [hm.residual_apply, ← he]
  exact hm.integral_leray_kernelTest hz hu x i

private theorem FiniteSymbol.inner_stress_kernelTest (hm : FiniteSymbol m)
    (D : ℝ) (x y : Torus) (i : Axis) (R : TensorField) :
    ⟪-spatialGradient D (leray (kernelTest m x i)) y, tensorValue R y⟫ =
      ∑ j, D⁻¹ * ⟪leray (kernelTest (derivSymbol j m) x i) y, column R j y⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.neg_apply, spatialGradient_apply, hm.partial_leray_kernelTest, Pi.neg_apply,
    smul_neg, neg_neg, real_inner_smul_left]
  rfl

theorem integrable_inner_continuous {v : Slice} (hv : Continuous v) (hu : Integrable u μ) :
    Integrable (fun y => ⟪v y, u y⟫) μ := by
  let F : C(Torus, Vec) := ⟨v, hv⟩
  refine (hu.norm.const_mul ‖F‖).mono' (hv.aestronglyMeasurable.inner hu.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm y) (norm_nonneg _))

theorem FiniteSymbol.residual_of_stress (hm : FiniteSymbol m)
    (hR : Integrable (tensorValue R) μ)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient D φ.val x, tensorValue R x⟫ ∂μ) = G φ) :
    hm.residual G = ∑ j, D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j)) := by
  ext x i
  rw [hm.residual_apply, ← he]
  change (∫ y, ⟪-spatialGradient D (leray (kernelTest m x i)) y, tensorValue R y⟫ ∂μ) = _
  have hi (j : Axis) := (integrable_inner_continuous
    (smooth_leray ((hm.deriv j).smooth_kernelTest x i)).continuous (integrable_column hR j)).const_mul D⁻¹
  simp_rw [hm.inner_stress_kernelTest]
  rw [integral_finsetSum _ (fun j _ => hi j), Finset.sum_apply]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change _ = L (∑ j, (D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j))) x)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : derivSymbol j m 0 = 0 := by simp [derivSymbol]
  rw [integral_const_mul, (hm.deriv j).integral_leray_kernelTest hz (integrable_column hR j)]
  rfl

theorem FiniteSymbol.smooth_residual_of_force (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : SmoothSlice (hm.residual G) := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [hm.residual_of_force hz hu he]
  exact smooth_leray (hm.smooth_vectorDensity hu)

theorem FiniteSymbol.smooth_residual_of_stress (hm : FiniteSymbol m)
    (h : stressNorm D G ≠ ∞) : SmoothSlice (hm.residual G) := by
  obtain ⟨μ, _, _, R, hR, _, he⟩ := stressNorm_density h
  rw [hm.residual_of_stress hR he]
  exact smoothSlice_sum _ fun j _ => (smooth_leray
    ((hm.deriv j).smooth_vectorDensity (integrable_column hR j))).smul _

theorem FiniteSymbol.residual_projected (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : leray (hm.residual G) = hm.residual G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [hm.residual_of_force hz hu he, leray_idempotent (hm.smooth_vectorDensity hu)]


private theorem FiniteSymbol.residual_projected_of_stress (hm : FiniteSymbol m)
    (h : stressNorm D G ≠ ∞) : leray (hm.residual G) = hm.residual G := by
  obtain ⟨μ, _, _, R, hR, _, he⟩ := stressNorm_density h
  have hs (j : Axis) := (hm.deriv j).smooth_vectorDensity (integrable_column hR j)
  rw [hm.residual_of_stress hR he, leray_sum _
    (w := fun j => D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j)))
    (fun j _ => (smooth_leray (hs j)).smul _)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [leray_smul (smooth_leray (hs j)), leray_idempotent (hs j)]

@[expose] def FiniteSymbol.physicalResidual (hm : FiniteSymbol m) (D : ℝ) (G : Residual) : Slice :=
  (D^3)⁻¹ • hm.residual G

private theorem FiniteSymbol.physicalL1_residual (hm : FiniteSymbol m) (hD : 0 < D) (G : Residual) :
    physicalL1 D (hm.physicalResidual D G) = ∫ x, ‖hm.residual G x‖ ∂dx := by
  rw [FiniteSymbol.physicalResidual, physicalL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hD 3)),
    mul_inv_cancel₀ (pow_ne_zero _ hD.ne'), one_mul]

private theorem FiniteSymbol.physicalResidual_box (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hD : 0 < D) (hu : Integrable u dx)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂Chart.boxVolume D⁻¹) = G φ) :
    hm.physicalResidual D G = leray (vectorMultiplier m u) := by
  have hi : Integrable u (Chart.boxVolume D⁻¹) := by
    rw [Chart.boxVolume]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  rw [FiniteSymbol.physicalResidual, hm.residual_of_force hz hi he,
    vectorDensity_boxVolume hD, hm.vectorDensity_dx hu, leray_smul (hm.smooth_vector u),
    inv_smul_smul₀ (pow_ne_zero _ hD.ne')]

theorem FiniteSymbol.residual_force_L1 (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) :
    (∫ x, ‖hm.residual G x‖ ∂dx) ≤ (∫ x, lerayMajorant m x ∂dx) * (forceNorm G).toReal := by
  obtain ⟨μ, _, _, u, hu, he, hf⟩ := forceNorm_density h
  rw [hm.residual_of_force hz hu hf, ← he]
  exact hm.integral_leray hz hu

theorem FiniteSymbol.residual_stress_L1 (hm : FiniteSymbol m) (hD : 0 < D)
    (h : stressNorm D G ≠ ∞) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ j, (∫ x, lerayMajorant (derivSymbol j m) x ∂dx) ≤ C) :
    (∫ x, ‖hm.residual G x‖ ∂dx) ≤ D⁻¹ * C * (Real.sqrt 3 * (stressNorm D G).toReal) := by
  obtain ⟨μ, _, _, R, hR, he, hf⟩ := stressNorm_density h
  let V (j : Axis) := leray (vectorDensity (derivSymbol j m) μ (column R j))
  have hi (j : Axis) : Integrable (V j) dx :=
    (smooth_leray ((hm.deriv j).smooth_vectorDensity (integrable_column hR j))).integrable
  have hsum (j : Axis) : Integrable (fun x => D⁻¹ * ‖V j x‖) dx := (hi j).norm.const_mul _
  rw [hm.residual_of_stress hR hf, ← he]
  calc
    _ ≤ ∫ x, ∑ j, D⁻¹ * ‖V j x‖ ∂dx := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_finsetSum _ (fun j _ => hsum j)) (ae_of_all _ fun x => ?_)
      change ‖(∑ j, D⁻¹ • V j) x‖ ≤ _
      rw [Finset.sum_apply]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le])
    _ ≤ D⁻¹ * C * ∑ j, ∫ y, ‖column R j y‖ ∂μ := by
      rw [integral_finsetSum _ (fun j _ => hsum j), Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hz : derivSymbol j m 0 = 0 := by simp [derivSymbol]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (((hm.deriv j).integral_leray hz
        (integrable_column hR j)).trans (mul_le_mul_of_nonneg_right (hb _)
          (integral_nonneg fun _ => norm_nonneg _))) (inv_pos.mpr hD).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_integral_column_le hR) (mul_nonneg (inv_pos.mpr hD).le hc)


private theorem exists_leray_band_L1 (js : List Axis) :
    ∃ C > (0:ℝ), ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (bandSymbol r)) x ∂dx) ≤ C / r^js.length := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.leray_L1 smooth_bandProfile
    (by norm_num : (0:ℝ) < 1/4) 0 js
  refine ⟨C, hC, fun r hr => ?_⟩
  simpa [mixedHeatSymbol, timeSymbol_zero, heatSymbol_zero, heatFactor, div_eq_mul_inv] using
    hb (finite_bandSymbol hr) hr (by norm_num : (0:ℝ) ≤ 1 * 0) (bandSymbol_sample r)

private theorem exists_leray_band_deriv_L1 :
    ∃ C > (0:ℝ), ∀ r : ℝ, 0 < r → ∀ j,
      (∫ x, lerayMajorant (derivSymbol j (bandSymbol r)) x ∂dx) ≤ C / r := by
  choose C hC hb using fun j => exists_leray_band_L1 [j]
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_max_image C Finset.univ_nonempty
  refine ⟨C l, hC l, fun r hr j => ?_⟩
  have h := hb j r hr
  simp only [derivsSymbol, List.length_cons, List.length_nil, zero_add, pow_one] at h
  exact h.trans (div_le_div_of_nonneg_right (hl _ (Finset.mem_univ _)) hr.le)

/-- Action of the physical band on a projected distribution; the definition is independent of any representing measure. -/
@[expose] def residualBand {D d : ℝ} (hd : 0 < d) (hD : 0 < D) (G : Residual) : Slice :=
  (finite_bandSymbol (div_pos hd hD)).physicalResidual D G

/-- Estimate (2.28) of the manuscript, allowing either norm to be ∞ and retaining separate constants for the two terms. -/
private theorem residualBand_estimates :
    ∃ C₀ > (0:ℝ), ∃ C₁ > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) (G : Residual),
      ENNReal.ofReal (physicalL1 D (residualBand hd hD G)) ≤
        min (ENNReal.ofReal C₀ * forceNorm G) (ENNReal.ofReal (C₁/d) * stressNorm D G) := by
  obtain ⟨A, hA, ha⟩ := exists_leray_band_L1 []
  obtain ⟨B, hB, hb⟩ := exists_leray_band_deriv_L1
  refine ⟨A, hA, B * Real.sqrt 3, by positivity, ?_⟩
  intro D d hd hD G
  have hr := div_pos hd hD
  have hm := finite_bandSymbol hr
  rw [residualBand, hm.physicalL1_residual hD]
  refine le_min ?_ ?_
  · by_cases hf : forceNorm G = ∞
    · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne']
      exact le_top
    have hK := ha _ hr
    simp only [derivsSymbol, List.length_nil, pow_zero, div_one] at hK
    have he := (hm.residual_force_L1 (bandSymbol_zero _) hf).trans
      (mul_le_mul_of_nonneg_right hK ENNReal.toReal_nonneg)
    exact (ENNReal.ofReal_le_ofReal he).trans_eq (by
      rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_toReal hf])
  · have hc : 0 < B * Real.sqrt 3 / d := by positivity
    by_cases hf : stressNorm D G = ∞
    · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      exact le_top
    have he := hm.residual_stress_L1 hD hf (div_pos hB hr).le (hb _ hr)
    have hs : D⁻¹ * (B / (d/D)) * (Real.sqrt 3 * (stressNorm D G).toReal) =
        B * Real.sqrt 3 / d * (stressNorm D G).toReal := by field_simp
    rw [hs] at he
    exact (ENNReal.ofReal_le_ofReal he).trans_eq (by
      rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hf])

end CriticalNS.Fourier

end Shard_ResidualBands
