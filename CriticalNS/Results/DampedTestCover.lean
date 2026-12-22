module

public import CriticalNS.Vortex.RadialCutoff
public import CriticalNS.Foundation.CoreGeometry
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 从局部紧支撑测试到整个开集的测试

每次减去一个邻域上的截断项。剩余测试的支撑被余下的有限族覆盖，
不需要在不同坐标图之间转移分布。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter Fourier
open scoped Topology ContDiff

variable {f : Torus → ℝ} {U : Set Torus} {x : Torus}

/-- 任意开邻域内有光滑截断，且在更小开邻域中恒等于一。 -/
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
