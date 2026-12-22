module

public import CriticalNS.Foundation.Series
public import CriticalNS.Foundation.Tests
public import Mathlib.MeasureTheory.Function.Holder

/-! 线性和二次测试配对的强极限。对时空与固定时刻使用同一组引理。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set
open scoped ENNReal Topology

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ≥0∞}
    {f : ℕ → X → Vec} {u : X → Vec} {ψ : X → ℝ}

theorem memLp_component (hu : MemLp u p μ) (i : Axis) : MemLp (fun x => u x i) p μ :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).comp_memLp' hu

theorem StrongLimit.component [Fact (1 ≤ p)] (h : StrongLimit μ p f u) (i : Axis) :
    Tendsto (fun n => (memLp_component (h.1 n) i).toLp (fun x => f n x i))
      atTop (𝓝 ((memLp_component h.2.1 i).toLp (fun x => u x i))) := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have he {v : X → Vec} (hv : MemLp v p μ) :
      L.compLpL p μ (hv.toLp v) = (memLp_component hv i).toLp (fun x => v x i) := by
    apply Lp.ext
    refine (L.coeFn_compLpL (hv.toLp v)).trans ?_
    exact (hv.coeFn_toLp.fun_comp L).trans (memLp_component hv i).coeFn_toLp.symm
  have ht := ((L.compLpL p μ).continuous.tendsto _).comp h.tendsto
  simp only [Function.comp_def, he] at ht
  exact ht

theorem pairing_eq [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {v : X → ℝ} (hv : MemLp v p μ) (hψ : MemLp ψ q μ) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hv.toLp v) (hψ.toLp ψ) =
      ∫ x, v x * ψ x ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (hv.coeFn_toLp.mul hψ.coeFn_toLp)

theorem StrongLimit.pair [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (h : StrongLimit μ p f u) (i : Axis) (hψ : MemLp ψ q μ) :
    Tendsto (fun n => ∫ x, f n x i * ψ x ∂μ) atTop (𝓝 (∫ x, u x i * ψ x ∂μ)) := by
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q
  have ht := (B.flip (hψ.toLp ψ)).continuous.tendsto _ |>.comp (h.component i)
  simp only [Function.comp_def, ContinuousLinearMap.flip_apply, B, pairing_eq] at ht
  exact ht

theorem product_toLp {v w : X → ℝ} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 (hv.toLp v) (hw.toLp w) =
      (hv.mul (r := 1) hw).toLp (v * w) := by
  apply Lp.ext
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) (hv.toLp v) (hw.toLp w)).trans ?_
  exact (hv.coeFn_toLp.mul hw.coeFn_toLp).trans (hv.mul hw).coeFn_toLp.symm

/-- 强 L² 收敛给出张量积逐分量强 L¹ 收敛。 -/
theorem StrongLimit.product (h : StrongLimit μ 2 f u) (i j : Axis) :
    Tendsto (fun n => ((memLp_component (h.1 n) i).mul (r := 1)
        (memLp_component (h.1 n) j)).toLp (fun x => f n x i * f n x j))
      atTop (𝓝 (((memLp_component h.2.1 i).mul (r := 1) (memLp_component h.2.1 j)).toLp
        (fun x => u x i * u x j))) := by
  let B := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1
  have ht := (B.continuous₂.tendsto _).comp ((h.component i).prodMk_nhds (h.component j))
  simp only [Function.comp_def, Function.uncurry, B, product_toLp] at ht
  exact ht

theorem StrongLimit.quadratic (h : StrongLimit μ 2 f u) (i j : Axis) (hψ : MemLp ψ ∞ μ) :
    Tendsto (fun n => ∫ x, f n x i * f n x j * ψ x ∂μ)
      atTop (𝓝 (∫ x, u x i * u x j * ψ x ∂μ)) := by
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ∞
  have ht := (B.flip (hψ.toLp ψ)).continuous.tendsto _ |>.comp (h.product i j)
  simp only [Function.comp_def, ContinuousLinearMap.flip_apply, B, pairing_eq] at ht
  exact ht

end

section
variable {p : ℝ≥0∞} {f g : ℕ → Slice} {u v : Slice}

/-- 分布导数只需切片上的 L¹ 收敛。 -/
theorem StrongLimit.weakPartial (hf : StrongLimit dx p f u) (hg : StrongLimit dx p g v)
    (hp : 1 ≤ p) (j : Axis) (hw : ∀ n, WeakPartial j (f n) (g n)) :
    WeakPartial j u v := by
  intro i ψ hψ
  have h1 := (hg.mono hp).pair i (hψ.memLp ∞)
  have h2 := ((hf.mono hp).pair i ((hψ.partialX j).memLp ∞)).neg
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall fun n => hw n i ψ hψ)) h2

theorem StrongLimit.mean (hf : StrongLimit dx p f u) (hp : 1 ≤ p)
    (h0 : ∀ n, (∫ x, f n x ∂dx) = 0) : (∫ x, u x ∂dx) = 0 := by
  ext i
  have h := (hf.mono hp).pair i (memLp_const (1 : ℝ) (p := ∞) (μ := dx))
  simp only [mul_one] at h
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have he (n : ℕ) : (∫ x, f n x i ∂dx) = 0 := by
    change (∫ x, L (f n x) ∂dx) = 0
    rw [L.integral_comp_comm ((hf.1 n).integrable hp), h0, map_zero]
  change L (∫ x, u x ∂dx) = 0
  rw [← L.integral_comp_comm (hf.2.1.integrable hp)]
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))

/-- 固定闭集之外的涡量配对为零。可直接由紧支撑输入给出。 -/
def CurlOff (K : Set Torus) (v : Slice) : Prop :=
  ∀ ψ : Torus → ℝ, SmoothScalar ψ → tsupport ψ ⊆ Kᶜ → ∀ i j : Axis,
    (∫ y, v y j * partialX i ψ y ∂dx) = (∫ y, v y i * partialX j ψ y ∂dx)

theorem CurlOff.subset {K : Set Torus} (h : CurlOff K u) (hc : IsClosed K) :
    curlSupport u ⊆ K := by
  intro x hx
  by_contra hnot
  exact hx ⟨Kᶜ, hc.isOpen_compl, hnot, h⟩

theorem partialX_of_notMem_tsupport {ψ : Torus → ℝ} {x : Torus} (hx : x ∉ tsupport ψ)
    (i : Axis) : partialX i ψ x = 0 := by
  have hi : Continuous (fun a : ℝ => (Pi.single i a : Axis → ℝ)) := by
    simpa only [single_direction] using
      (show Continuous (fun a : ℝ => a • (Pi.single i 1 : Axis → ℝ)) from
        continuous_id.smul continuous_const)
  have ht : Tendsto (fun a : ℝ => x + project (Pi.single i a)) (𝓝 0) (𝓝 x) := by
    have hzero : project 0 = 0 := by ext j; rfl
    have hc : Continuous (fun a : ℝ => x + project (Pi.single i a)) :=
      continuous_const.add (project_continuous.comp hi)
    simpa only [Pi.single_zero, hzero, add_zero] using hc.tendsto (0 : ℝ)
  have he : (fun a : ℝ => ψ (x + project (Pi.single i a))) =ᶠ[𝓝 0] fun _ => 0 :=
    (ht.eventually ((isClosed_tsupport ψ).isOpen_compl.eventually_mem hx)).mono
      (fun _ h => image_eq_zero_of_notMem_tsupport h)
  unfold partialX
  rw [he.deriv_eq, deriv_const]

theorem curlOff_of_compact {K : Set Torus} (hu : ∀ x ∉ K, u x = 0) : CurlOff K u := by
  intro ψ _ hψ i j
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · have hs : x ∉ tsupport ψ := fun h => hψ h hx
    simp [partialX_of_notMem_tsupport hs]
  · simp [hu x hx]

theorem StrongLimit.curlOff {K : Set Torus} (hf : StrongLimit dx p f u) (hp : 1 ≤ p)
    (h : ∀ᶠ n in atTop, CurlOff K (f n)) : CurlOff K u := by
  intro ψ hψ hs i j
  have h1 := (hf.mono hp).pair j ((hψ.partialX i).memLp ∞)
  have h2 := (hf.mono hp).pair i ((hψ.partialX j).memLp ∞)
  exact tendsto_nhds_unique (h1.congr' (h.mono fun n hn => hn ψ hψ hs i j)) h2

/-- 第 5.3 节末步，支撑只须在最终各步落入任意严格较小的固定闭球。
当半径为零时用静止性单独处理。 -/
theorem StrongLimit.localized {x₀ : Torus} {r : ℝ}
    (hf : StrongLimit dx p f u) (hp : 1 ≤ p) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, CurlOff {x | flatDist x x₀ ≤ 3 / 4 * r} (f n)) :
    curlSupport u ⊆ closure {x | flatDist x x₀ < r} := by
  have hc : IsClosed {x | flatDist x x₀ ≤ 3 / 4 * r} :=
    isClosed_le (continuous_flatDist x₀) continuous_const
  refine ((hf.curlOff hp h).subset hc).trans (Subset.trans ?_ subset_closure)
  intro x hx
  change flatDist x x₀ ≤ 3 / 4 * r at hx
  change flatDist x x₀ < r
  linarith

end


end CriticalNS
