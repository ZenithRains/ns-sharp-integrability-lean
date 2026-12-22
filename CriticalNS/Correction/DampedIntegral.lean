module

public import CriticalNS.Correction.DampedTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 时间可测的带限源及其定积分

只在固定的有穷频谱测试空间上要求可测性。每个有界时间区间的作用
先在这个子空间上积分，再延拓到所有测试场。该延拓仅用于估计，
应用带限势后的积分与延拓选择无关。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

/-- 全时间源在 (α,β] 之外消失，允许端点或空集上的任意修改。 -/
structure BandSource (S : Finset Freq) (α β A : ℝ) (F : ℝ → Residual) : Prop where
  nonneg : 0 ≤ A
  measurable : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume
  bound : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal A
  supported : ∀ᵐ t, t ∉ Ioc α β → F t = 0

variable {S : Finset Freq} {a b t α β A : ℝ} {F : ℝ → Residual}

namespace BandSource

theorem finite_ae (h : BandSource S α β A F) : ∀ᵐ r, forceNorm (F r) ≠ ∞ :=
  h.bound.mono fun _ hr => (hr.trans_lt ENNReal.ofReal_lt_top).ne

theorem action_bound (h : BandSource S α β A F) (φ : SpatialTest) :
    ∀ᵐ r, ‖F r φ‖ ≤ A * ‖forceTest φ‖ := by
  simp only [Real.norm_eq_abs]
  exact h.bound.mono fun _ hr => dualSize_bound h.nonneg hr φ

theorem integrable (h : BandSource S α β A F)
    {φ : SpatialTest} (hφ : φ ∈ bandTests S) (a b : ℝ) :
    IntegrableOn (fun t => F t φ) (Ioc a b) :=
  IntegrableOn.of_bound (by simp) (h.measurable _ hφ).restrict _
    (ae_restrict_of_ae (h.action_bound φ))

def actionIntegral (h : BandSource S α β A F) (a b : ℝ) : bandTests S →ₗ[ℝ] ℝ where
  toFun φ := ∫ t in Ioc a b, F t φ.val
  map_add' := by
    intro φ ψ
    simp only [Submodule.coe_add, map_add]
    exact integral_add (h.integrable φ.property a b) (h.integrable ψ.property a b)
  map_smul' := by
    intro c φ
    simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, integral_const_mul,
      RingHom.id_apply]

theorem actionIntegral_bound (h : BandSource S α β A F) (a b : ℝ) (φ : bandTests S) :
    |h.actionIntegral a b φ| ≤ A * volume.real (Ioc a b ∩ Ioc α β) * ‖forceTest φ.val‖ := by
  have he : (fun t => F t φ.val) =ᵐ[volume] (Ioc α β).indicator (fun t => F t φ.val) := by
    filter_upwards [h.supported] with t ht
    by_cases hmem : t ∈ Ioc α β
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem, ht hmem]
      rfl
  change |∫ t in Ioc a b, F t φ.val| ≤ _
  rw [integral_congr_ae (ae_restrict_of_ae he), setIntegral_indicator measurableSet_Ioc,
    ← Real.norm_eq_abs, mul_right_comm]
  exact norm_setIntegral_le_of_norm_le_const_ae
    ((measure_mono inter_subset_left).trans_lt (by simp)) (ae_restrict_of_ae (h.action_bound _))

theorem extend_test_action {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (J : V →ₗ[ℝ] E) {U : Submodule ℝ V}
    (G : U →ₗ[ℝ] ℝ) (h : ∀ φ : U, |G φ| ≤ R * ‖J φ.val‖) :
    ∃ H : V →ₗ[ℝ] ℝ, (∀ φ : U, H φ.val = G φ) ∧ dualSize J H ≤ ENNReal.ofReal R := by
  let K := J.comp U.subtype
  have hb : dualSize K G ≤ ENNReal.ofReal R := dualSize_le_bound (J := K) (G := G) hR h
  obtain ⟨P,hP,hp⟩ := dualSize_extension_le hR hb
  let H : V →ₗ[ℝ] ℝ := P.toLinearMap.comp J
  have hH : dualSize J H ≤ ENNReal.ofReal ‖P‖ :=
    dualSize_le_rep (J := J) (G := H) (L := P) (fun _ => rfl)
  exact ⟨H,hP,hH.trans (ENNReal.ofReal_le_ofReal hp)⟩

theorem exists_integral (h : BandSource S α β A F) (a b : ℝ) :
    ∃ G : Residual,
      (∀ φ ∈ bandTests S, G φ = ∫ t in Ioc a b, F t φ) ∧
      forceNorm G ≤ ENNReal.ofReal (A * volume.real (Ioc a b ∩ Ioc α β)) := by
  have hm := mul_nonneg h.nonneg (measureReal_nonneg (μ := volume) (s := Ioc a b ∩ Ioc α β))
  obtain ⟨H,hH,hb⟩ := extend_test_action hm forceTest (U := bandTests S) (h.actionIntegral a b) (h.actionIntegral_bound a b)
  exact ⟨H,fun φ hφ => hH ⟨φ,hφ⟩,hb⟩

def integral (h : BandSource S α β A F) (a b : ℝ) : Residual := (h.exists_integral a b).choose

theorem integral_apply (h : BandSource S α β A F) (a b : ℝ)
    {φ : SpatialTest} (hφ : φ ∈ bandTests S) :
    h.integral a b φ = ∫ t in Ioc a b, F t φ := (h.exists_integral a b).choose_spec.1 φ hφ

theorem integral_bound (h : BandSource S α β A F) (a b : ℝ) :
    forceNorm (h.integral a b) ≤ ENNReal.ofReal (A * volume.real (Ioc a b ∩ Ioc α β)) :=
  (h.exists_integral a b).choose_spec.2

theorem integral_finite (h : BandSource S α β A F) (a b : ℝ) :
    forceNorm (h.integral a b) ≠ ∞ := ((h.integral_bound a b).trans_lt ENNReal.ofReal_lt_top).ne

theorem integral_mass (h : BandSource S α β A F) (a b : ℝ) :
    forceNorm (h.integral a b) ≤ ENNReal.ofReal (A * max (β-α) 0) := by
  refine (h.integral_bound a b).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ h.nonneg))
  rw [← Real.volume_real_Ioc]
  exact measureReal_mono inter_subset_right (by simp)

end BandSource

variable {L d ℓ : ℝ}

theorem integrable_of_components {μ : Measure ℝ} {g : ℝ → Vec}
    (h : ∀ i, Integrable (fun t => g t i) μ) : Integrable g μ := by
  have he (t : ℝ) : (∑ i, g t i • EuclideanSpace.single i (1:ℝ)) = g t := by
    ext j
    rw [show (∑ i, g t i • EuclideanSpace.single i (1:ℝ)) j =
      ∑ i, (g t i • EuclideanSpace.single i (1:ℝ)) j from
      map_sum (EuclideanSpace.proj j : Vec →L[ℝ] ℝ)
        (fun i => g t i • EuclideanSpace.single i (1:ℝ)) Finset.univ]
    simp
  exact (integrable_finsetSum Finset.univ (fun i _ => (h i).smul_const
    (EuclideanSpace.single i (1:ℝ)))).congr (Eventually.of_forall he)

namespace BandSource

theorem integrable_bandPotential (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d) (l : List Axis) (x : Torus)
    (a b : ℝ) :
    IntegrableOn (fun r => partialsSlice l (bandPotential hd hL (F r)) x) (Ioc a b) := by
  apply integrable_of_components
  intro i
  obtain ⟨φ,hφ,he⟩ := bandPotential_test hd hL hℓ hle l x i
  exact (h.integrable hφ a b).congr (ae_restrict_of_ae
    (h.finite_ae.mono fun r hr => (he _ hr).symm))

theorem integral_bandPotential (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d) (l : List Axis) (x : Torus)
    (a b : ℝ) :
    partialsSlice l (bandPotential hd hL (h.integral a b)) x =
    ∫ t in Ioc a b, partialsSlice l (bandPotential hd hL (F t)) x := by
  ext i
  obtain ⟨φ,hφ,he⟩ := bandPotential_test hd hL hℓ hle l x i
  rw [he _ (h.integral_finite _ _), integral_apply h _ _ hφ]
  let P := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  change _ = P (∫ t in Ioc a b, partialsSlice l (bandPotential hd hL (F t)) x)
  rw [← P.integral_comp_comm (h.integrable_bandPotential hd hL hℓ hle l x a b)]
  exact integral_congr_ae (ae_restrict_of_ae (h.finite_ae.mono fun r hr => (he _ hr).symm))

theorem potential_disjoint (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (he : Disjoint (Ioc a b) (Ioc α β)) :
    bandPotential hd hL (h.integral a b) = 0 := by
  refine bandPotential_zero hd hL hℓ hle fun φ hφ => ?_
  rw [h.integral_apply a b hφ]
  refine integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
  filter_upwards [h.supported] with r hr hmem
  rw [hr (fun hmem' => Set.disjoint_left.mp he hmem hmem')]
  rfl

end BandSource
end CriticalNS.Damped
