module

public import CriticalNS.Transport.HeatStress
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
第 2.1 节两种原始误差范数，允许取无穷。投影分布由在所有实光滑、
零均值无散测试场上的作用决定。测试空间只要求实线性，范数有限时自动
连续。通过测试映射的像作 Hahn Banach 延拓，保留最小范数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real RealInnerProductSpace ENNReal

section Dual
variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : V →ₗ[ℝ] E} {G : V →ₗ[ℝ] ℝ} {B : ℝ}

def dualSize (J : V →ₗ[ℝ] E) (G : V →ₗ[ℝ] ℝ) : ℝ≥0∞ :=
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

/-- 不需要测试映射单射。范数有限已蕴含泛函在它的核上为零。 -/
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

theorem dualSize_extension (h : dualSize J G ≠ ∞) :
    ∃ L : E →L[ℝ] ℝ, (∀ v, L (J v) = G v) ∧ ENNReal.ofReal ‖L‖ = dualSize J G := by
  obtain ⟨L, he, hn⟩ := dualSize_extension_le ENNReal.toReal_nonneg
    (show dualSize J G ≤ ENNReal.ofReal (dualSize J G).toReal from (ENNReal.ofReal_toReal h).ge)
  exact ⟨L, he, le_antisymm ((ENNReal.ofReal_le_ofReal hn).trans_eq
    (ENNReal.ofReal_toReal h)) (dualSize_le_rep he)⟩

end Dual

def projectedTests : Submodule ℝ Slice where
  carrier := {φ | SmoothSlice φ ∧ leray φ = φ}
  zero_mem' := ⟨fun _ => contDiff_const, leray_const 0⟩
  add_mem' := fun {u v} hu hv => ⟨hu.1.add hv.1, by rw [leray_add hu.1 hv.1, hu.2, hv.2]⟩
  smul_mem' := fun a v hv => ⟨hv.1.smul a, by rw [leray_smul hv.1, hv.2]⟩

abbrev SpatialTest := ↥projectedTests
abbrev Residual := SpatialTest →ₗ[ℝ] ℝ
abbrev StressSpace := PiLp 2 (fun _ : Axis => Vec)

def projectTest (u : Slice) (hu : SmoothSlice u) : SpatialTest :=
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

theorem projectTest_self (φ : SpatialTest) :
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

def spatialGradient (D : ℝ) (φ : Slice) (x : Torus) : StressSpace :=
  D⁻¹ • WithLp.toLp 2 (fun j => partialSlice j φ x)

theorem continuous_spatialGradient (D : ℝ) {φ : Slice} (hφ : SmoothSlice φ) :
    Continuous (spatialGradient D φ) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => Vec)).symm.continuous.comp
    (continuous_pi fun j => (smooth_partialSlice hφ j).continuous)).const_smul D⁻¹

def forceTest : SpatialTest →ₗ[ℝ] C(Torus, Vec) where
  toFun φ := ⟨φ.val, (test_smooth φ).continuous⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def stressTest (D : ℝ) : SpatialTest →ₗ[ℝ] C(Torus, StressSpace) where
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

def forceNorm (G : Residual) : ℝ≥0∞ := dualSize forceTest G

def stressNorm (D : ℝ) (G : Residual) : ℝ≥0∞ := dualSize (stressTest D) G


variable {D B C : ℝ} {G : Residual}

theorem forceTest_apply (φ : SpatialTest) (x : Torus) : forceTest φ x = φ.val x := rfl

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

theorem force_extension (h : forceNorm G ≠ ∞) :
    ∃ L : C(Torus, Vec) →L[ℝ] ℝ, (∀ φ, L (forceTest φ) = G φ) ∧
      ENNReal.ofReal ‖L‖ = forceNorm G :=
  dualSize_extension (J := forceTest) h

theorem stress_extension (h : stressNorm D G ≠ ∞) :
    ∃ L : C(Torus, StressSpace) →L[ℝ] ℝ, (∀ φ, L (stressTest D φ) = G φ) ∧
      ENNReal.ofReal ‖L‖ = stressNorm D G :=
  dualSize_extension (J := stressTest D) h


end CriticalNS.Fourier
