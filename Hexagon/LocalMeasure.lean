module

public import Hexagon.BandMeasurable
public import Hexagon.UnitDualBounds
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
对一般有限向量测度，先在局部连续测试空间上延拓转置，再给出支撑于闭球的测度。
不假设测度具有 Lebesgue 密度。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Set Filter Chart Damped
open scoped Topology RealInnerProductSpace ENNReal NNReal

/-- 若连续测试的配对只依赖于闭集上的值，则把极分解底测度限制到闭集保留原配对。 -/
theorem local_polar_integral {K : Set Torus} (hK : IsClosed K)
    {μ : Measure Torus} [IsFiniteMeasure μ] {w : Torus → Vec}
    (hw : Integrable w μ) (hp : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    (f : C(Torus,Vec)) {a : ℝ}
    (hL : ∀ g : C(Torus,Vec), EqOn g f K → (∫ x, ⟪g x,w x⟫ ∂μ) = a) :
    (∫ x in K, ⟪f x,w x⟫ ∂μ) = a := by
  let u (n : ℕ) : C(Torus,Vec) := ⟨fun x => (hK.apprSeq n x : ℝ) • f x,
    (NNReal.continuous_coe.comp (hK.apprSeq n).continuous).smul f.continuous⟩
  let F (n : ℕ) (x : Torus) := ⟪u n x,w x⟫
  have he (n : ℕ) : (∫ x, F n x ∂μ) = a := by
    apply hL (u n)
    intro x hx
    change (hK.apprSeq n x : ℝ) • f x = f x
    rw [HasOuterApproxClosed.apprSeq_apply_eq_one hK n hx,NNReal.coe_one,one_smul]
  have hi (g : C(Torus,Vec)) : Integrable (fun x => ⟪g x,w x⟫) μ :=
    integrable_inner_unit hw hp
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖⟪f x,w x⟫‖ := by
    refine ae_of_all _ fun x => ?_
    change ‖⟪(hK.apprSeq n x : ℝ) • f x,w x⟫‖ ≤ _
    rw [real_inner_smul_left,norm_mul,Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hK n x)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop
      (𝓝 (K.indicator (fun y => ⟪f y,w y⟫) x)) := by
    refine ae_of_all _ fun x => ?_
    have h := (NNReal.continuous_coe.tendsto _).comp
      (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hK) x)
    change Tendsto (fun n => ⟪(hK.apprSeq n x : ℝ) • f x,w x⟫) _ _
    simp only [real_inner_smul_left]
    by_cases hx : x ∈ K <;> simpa [hx, Function.comp_def] using h.mul_const ⟪f x,w x⟫
  have hl := tendsto_integral_of_dominated_convergence _ (fun n => (hi (u n)).aestronglyMeasurable)
    (hi f).norm hdom ht
  rw [integral_indicator hK.measurableSet] at hl
  exact tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))

/-- 局部一致范数控制给出具有相同变差常数和指定支撑的向量测度代表。 -/
theorem exists_local_measure {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : Set Torus} (hK : IsClosed K) (J : V →ₗ[ℝ] C(Torus,Vec)) (L : V →ₗ[ℝ] ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hL : ∀ v M, 0 ≤ M → (∀ x ∈ K, ‖J v x‖ ≤ M) → |L v| ≤ A * M) :
    ∃ σ : VectorMeasure Torus Vec, IsFiniteMeasure σ.variation ∧ σ.variation Kᶜ = 0 ∧
      σ.variation.real univ ≤ A ∧ ∀ v, vectorPairing σ (J v) = L v := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let e : C(K,Torus) := ⟨Subtype.val,continuous_subtype_val⟩
  let R := ContinuousMap.compCLM ℝ Vec e
  let J' := R.toLinearMap.comp J
  have hh : dualSize J' L ≤ ENNReal.ofReal A :=
    dualSize_le_bound hA fun v => hL v _ (norm_nonneg _)
      fun x hx => (J' v).norm_coe_le_norm ⟨x,hx⟩
  obtain ⟨P,hP,hN⟩ := dualSize_extension_le hA hh
  let Q := P.comp R
  have hn : ‖Q‖ ≤ A :=
    Q.opNorm_le_bound hA fun f => (P.le_opNorm (R f)).trans
      (mul_le_mul hN ((R f).norm_le (norm_nonneg _) |>.mpr
        (fun x => f.norm_coe_le_norm x.val)) (norm_nonneg _) hA)
  obtain ⟨μ,hμ,hμeq,w,hw,hp,hrep⟩ := exists_polar_density Q
  have hi := hw.mono_measure (Measure.restrict_le_self (μ := μ) (s := K))
  have hu := ae_restrict_of_ae (s := K) hp
  have hv := variation_polar hi hu
  refine ⟨(μ.restrict K).withDensityᵥ w,by rw [hv];infer_instance,?_,?_,fun v => ?_⟩
  · rw [hv,Measure.restrict_apply hK.measurableSet.compl]
    simp
  · rw [hv,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measureReal_mono (μ := μ) (subset_univ K)).trans (hμeq.trans_le hn)
  rw [vectorPairing_polar hi hu
    ((J v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine local_polar_integral hK hw hp (J v) fun g hg => ?_
  rw [hrep, ← hP v]
  apply congrArg P
  exact ContinuousMap.ext (fun x => hg x.property)

def smoothFields : Submodule ℝ Slice where
  carrier := {φ | SmoothSlice φ}
  zero_mem' := fun _ => contDiff_const
  add_mem' := fun {_ _} hu hv => SmoothSlice.add hu hv
  smul_mem' := fun a _ hv => SmoothSlice.smul hv a

def smoothInclusion : smoothFields →ₗ[ℝ] C(Torus,Vec) where
  toFun φ := ⟨φ.val,SmoothSlice.continuous φ.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {D r b A G : ℝ} {χ : Torus → ℝ}
    (hr : 0 < r) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0)

def unitTestMap : smoothFields →ₗ[ℝ] C(Torus,Vec) where
  toFun φ := ⟨unitTest hr χ φ.val,(unitTest_smooth hr hb hχ hc φ.property).continuous⟩
  map_add' φ ψ := ContinuousMap.ext (congrFun (unitTest_add hr χ φ.property ψ.property))
  map_smul' a φ := ContinuousMap.ext (congrFun (unitTest_smul hr χ a φ.val))

variable (σ : VectorMeasure Torus Vec) [IsFiniteMeasure σ.variation]

/-- 对任意有限测度，局域化的转置可由一个支撑在外球内的测度表示。
    其总变差常数保留物理截断梯度与径向参照密度半径。 -/
theorem exists_local_transpose (hD : 0 < D) (h₀ : r/16 ≤ b)
    (hA : ∀ x, |χ x| ≤ A) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G) :
    ∃ τ : VectorMeasure Torus Vec, ∃ _ : IsFiniteMeasure τ.variation,
      τ.variation {x | b < flatDist x 0} = 0 ∧
      τ.variation.real univ ≤ (A+G*(D*(b+r/16)/2))*σ.variation.real univ ∧
      (∀ φ, SmoothSlice φ → vectorPairing τ φ = vectorPairing σ (unitTest hr χ φ)) ∧
      localizeResidual hr hb hχ hc (measureSource σ) = measureSource τ := by
  let T := unitTestMap hr hb hχ hc
  let L := (vectorFunctional σ).toLinearMap.comp T
  let K := {x | flatDist x 0 ≤ b}
  have hK : IsClosed K := isClosed_le (continuous_flatDist 0) continuous_const
  have hb₀ := (show 0 < r/16 by positivity).trans_le h₀
  have hA₀ := (abs_nonneg _).trans (hA 0)
  have hG₀ := (norm_nonneg _).trans (hG 0)
  have hP : 0 ≤ (A+G*(D*(b+r/16)/2))*σ.variation.real univ :=
    mul_nonneg (by positivity) measureReal_nonneg
  have hL (v : smoothFields) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ x ∈ K, ‖smoothInclusion v x‖ ≤ M) :
      |L v| ≤ (A+G*(D*(b+r/16)/2))*σ.variation.real univ * M := by
    have hu : ‖T v‖ ≤ A*M + G * (M*(D*(b+r/16))/2) :=
      ((T v).norm_le (by positivity)).mpr
        (fun x => unitTest_physical hD hr h₀ hc hA hG (φ := v.val) hv x)
    rw [← Real.norm_eq_abs]
    exact (norm_vectorPairing_le σ (T v)).trans
      ((mul_le_mul_of_nonneg_left hu measureReal_nonneg).trans_eq (by ring))
  obtain ⟨τ,hτ,hs,hn,ht⟩ := exists_local_measure hK smoothInclusion L hP hL
  have he : Kᶜ = {x | b < flatDist x 0} := by ext x; simp [K]
  rw [he] at hs
  exact ⟨τ,hτ,hs,hn,fun φ hφ => ht ⟨φ,hφ⟩,
    LinearMap.ext fun φ => (ht ⟨φ.val,test_smooth φ⟩).symm⟩

theorem localizeResidual_measure_inside {a : ℝ} (ha : 0 < a)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hs : σ.variation {x | a < flatDist x 0} = 0) :
    localizeResidual hr hb hχ hc (measureSource σ) = measureSource σ := by
  refine localizeResidual_eq_of_agree hr hb hχ hc ha hi fun φ ψ he => ?_
  change vectorPairing σ φ.val = vectorPairing σ ψ.val
  unfold vectorPairing
  have h : ∀ᵐ x ∂σ.variation, ¬ a < flatDist x 0 := by simpa [ae_iff] using hs
  exact VectorMeasure.integral_congr_ae (h.mono fun x hx => he x (le_of_not_gt hx))

/-- 在分布意义下，投影后的旋度也支撑于闭球。
    本结论对一般残差成立，无需先取一个测度代表。 -/
theorem localizeResidual_curl_support (h₀ : r/16 ≤ b) (F : Residual)
    {ψ : Slice} (hψ : SmoothSlice ψ) (hs : ∀ x, flatDist x 0 ≤ b → curlX ψ x = 0) :
    localizeResidual hr hb hχ hc F (projectTest (curlX ψ) (smooth_curlX hψ)) = 0 := by
  rw [localizeResidual_apply]
  refine (congrArg F ?_).trans (map_zero F)
  apply Subtype.ext
  change unitTest hr χ (leray (curlX ψ)) = 0
  rw [leray_curlX hψ]
  funext x
  rcases le_or_gt (flatDist x 0) b with hx|hx
  · have hM (z) (hz : flatDist z 0 ≤ b) : ‖curlX ψ z‖ ≤ 0 := by simp [hs z hz]
    have h := norm_unitTest_le hr h₀ χ hM x hx
    simpa [hs x hx] using h
  exact unitTest_outside hr hc _ x hx

theorem exists_local_transpose_of_smooth (h₀ : r/16 ≤ b) :
    ∃ τ : VectorMeasure Torus Vec, ∃ _ : IsFiniteMeasure τ.variation,
      τ.variation {x | b < flatDist x 0} = 0 ∧
      (∀ φ, SmoothSlice φ → vectorPairing τ φ = vectorPairing σ (unitTest hr χ φ)) ∧
      localizeResidual hr hb hχ hc (measureSource σ) = measureSource τ := by
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨G,hG⟩ := isCompact_univ.exists_bound_of_continuousOn
    (smooth_gradientX hχ).continuous.continuousOn
  obtain ⟨τ,hτ,hs,_,ht,he⟩ := exists_local_transpose hr hb hχ hc σ zero_lt_one h₀
    (A := A) (G := G) (fun x => by simpa using hA x (mem_univ _))
    (fun x => by simpa using hG x (mem_univ _))
  exact ⟨τ,hτ,hs,ht,he⟩

end Hexagon.Fourier
