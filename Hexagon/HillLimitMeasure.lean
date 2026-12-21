module

public import Hexagon.Statement
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# 统一 L¹ 质量下的测度极限

固定同一个超滤子，同时取各连续紧支撑测试函数上的极限。正负部分分别表示，
但在通过极限之前合并二者的质量，保持原始总变差常数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Hill

open MeasureTheory Set Filter
open scoped Topology ENNReal CompactlySupported

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasureSpace X]
    [BorelSpace X]
variable {ι : Type} {U : Ultrafilter ι} {g : ι → X → ℝ} {A : ℝ}

theorem ultralimit_real {v : ι → ℝ}
    (h : ∀ᶠ i in (U : Filter ι), ‖v i‖ ≤ A) :
    Tendsto v (U : Filter ι) (𝓝 (limUnder (U : Filter ι) v)) := by
  have hc : Metric.closedBall (0:ℝ) A ∈ U.map v := by
    rw [← Ultrafilter.mem_coe,Ultrafilter.coe_map,mem_map]
    exact h.mono fun i hi => by simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using hi
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' (U.map v) hc
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩

omit [T2Space X] [LocallyCompactSpace X] in
theorem test_mul_integrable {u : X → ℝ} (hu : Integrable u) (φ : C_c(X,ℝ)) :
    Integrable (fun x => u x * φ x) := by
  have hc : Continuous φ := φ.toContinuousMap.continuous
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous hc
  exact hu.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hC)

theorem limit_positive (hg : ∀ i, Integrable (g i)) (hp : ∀ i x, 0 ≤ g i x)
    (hA : ∀ᶠ i in (U : Filter ι), (∫ x, g i x) ≤ A) :
    ∃ (μ : Measure X) (M : ℝ), μ.Regular ∧ IsFiniteMeasure μ ∧
      Tendsto (fun i => ∫ x, g i x) (U : Filter ι) (𝓝 M) ∧ μ.real univ ≤ M ∧
      ∀ φ : C_c(X,ℝ), Tendsto (fun i => ∫ x, g i x * φ x) (U : Filter ι)
        (𝓝 (∫ x, φ x ∂μ)) := by
  let mass (i : ι) := ∫ x, g i x
  let M := limUnder (U : Filter ι) mass
  have hm : Tendsto mass (U : Filter ι) (𝓝 M) :=
    ultralimit_real (A := A) (hA.mono fun i hi => by
      rwa [Real.norm_of_nonneg (integral_nonneg (hp i))])
  have hM : 0 ≤ M := ge_of_tendsto hm (Eventually.of_forall fun i => integral_nonneg (hp i))
  let F (φ : C_c(X,ℝ)) (i : ι) := ∫ x, g i x * φ x
  let L (φ : C_c(X,ℝ)) := limUnder (U : Filter ι) (F φ)
  have hL (φ : C_c(X,ℝ)) : Tendsto (F φ) (U : Filter ι) (𝓝 (L φ)) := by
    have hc : Continuous φ := φ.toContinuousMap.continuous
    obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous hc
    have hC₀ : 0 ≤ max C 0 := le_max_right _ _
    apply ultralimit_real (A := A * max C 0)
    filter_upwards [hA] with i hi
    refine (norm_integral_le_of_norm_le ((hg i).mul_const (max C 0)) (ae_of_all _ fun x => ?_)).trans ?_
    · rw [norm_mul,Real.norm_of_nonneg (hp i x)]
      exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (hp i x)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hi hC₀
  let Λ : C_c(X,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro φ ψ
        refine tendsto_nhds_unique (hL _) (((hL φ).add (hL ψ)).congr' ?_)
        refine Eventually.of_forall fun i => ?_
        simp only [F,CompactlySupportedContinuousMap.add_apply,mul_add,
          integral_add (test_mul_integrable (hg i) φ) (test_mul_integrable (hg i) ψ)]
      map_smul' := by
        intro a φ
        refine tendsto_nhds_unique (hL _) (((hL φ).const_smul a).congr' ?_)
        refine Eventually.of_forall fun i => ?_
        simp only [F,CompactlySupportedContinuousMap.smul_apply,smul_eq_mul,
          mul_left_comm (g i _) a,integral_const_mul]
      monotone' := by
        intro φ ψ h
        exact le_of_tendsto_of_tendsto (hL φ) (hL ψ) (Eventually.of_forall fun i =>
          integral_mono (test_mul_integrable (hg i) φ) (test_mul_integrable (hg i) ψ)
            (fun x => mul_le_mul_of_nonneg_left (h x) (hp i x))) }
  let μ := RealRMK.rieszMeasure Λ
  have hμ : μ univ ≤ ENNReal.ofReal M := by
    rw [isOpen_univ.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk => ?_
    obtain ⟨φ,hφ,hs,_,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hk isOpen_univ hK
    let ψ : C_c(X,ℝ) := ⟨φ,hs⟩
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ (f := ψ) (fun x => (hb x).1) hk
      (fun _ hx => hφ hx)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_of_tendsto_of_tendsto (hL ψ) hm (Eventually.of_forall fun i =>
      integral_mono (test_mul_integrable (hg i) ψ) (hg i)
        (fun x => mul_le_of_le_one_right (hp i x) (hb x).2))
  refine ⟨μ,M,inferInstance,⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩,hm,?_,fun φ => ?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq (ENNReal.toReal_ofReal hM)
  rw [show (∫ x, φ x ∂μ) = Λ φ from RealRMK.integral_rieszMeasure Λ φ]
  exact hL φ

theorem limit_signed (hg : ∀ i, Integrable (g i))
    (hA : ∀ᶠ i in (U : Filter ι), (∫ x, |g i x|) ≤ A) :
    ∃ μ ν : Measure X, μ.Regular ∧ ν.Regular ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ.real univ + ν.real univ ≤ A ∧
      ∀ φ : C_c(X,ℝ), Tendsto (fun i => ∫ x, g i x * φ x) (U : Filter ι)
        (𝓝 ((∫ x, φ x ∂μ) - ∫ x, φ x ∂ν)) := by
  let p := fun i x => max (g i x) 0
  let q := fun i x => max (-g i x) 0
  have hp (i) : Integrable (p i) := (hg i).pos_part
  have hq (i) : Integrable (q i) := (hg i).neg_part
  have he (i) : (∫ x, p i x) + (∫ x, q i x) = ∫ x, |g i x| := by
    rw [← integral_add (hp i) (hq i)]
    exact integral_congr_ae (ae_of_all _ fun x => posPart_add_negPart (g i x))
  have hA' : ∀ᶠ i in (U : Filter ι), (∫ x, p i x) + (∫ x, q i x) ≤ A :=
    hA.mono fun i hi => (he i).trans_le hi
  have hp₀ (i x) : 0 ≤ p i x := le_max_right _ _
  have hq₀ (i x) : 0 ≤ q i x := le_max_right _ _
  obtain ⟨μ,M,hμ,hi,hM,h₁,hpos⟩ := limit_positive hp hp₀ (hA'.mono fun i h =>
    (le_add_of_nonneg_right (integral_nonneg (hq₀ i))).trans h)
  obtain ⟨ν,N,hν,hj,hN,h₂,hneg⟩ := limit_positive hq hq₀ (hA'.mono fun i h =>
    (le_add_of_nonneg_left (integral_nonneg (hp₀ i))).trans h)
  refine ⟨μ,ν,hμ,hν,hi,hj,(add_le_add h₁ h₂).trans (le_of_tendsto (hM.add hN) hA'),?_⟩
  intro φ
  refine ((hpos φ).sub (hneg φ)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← integral_sub (test_mul_integrable (hp i) φ) (test_mul_integrable (hq i) φ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← sub_mul,show p i x - q i x = g i x from posPart_sub_negPart (g i x)]

end Hexagon.Hill
