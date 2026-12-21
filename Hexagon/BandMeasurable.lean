module

public import Hexagon.DampedIntegral
public import Hexagon.TimeModes

/-!
一般投影分布只需在有限频谱内逐个测试实、虚 Fourier 模式。
向量测度可直接用任意连续测试的可测性，不要求给投影后的密度。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive UnitAddTorus MeasureTheory Set
open scoped ENNReal

def modeSlice (l : ℂ →L[ℝ] ℝ) (v : Vec) (k : Freq) : Slice :=
  fun x => l (mFourier k x) • v

theorem smooth_modeSlice (l : ℂ →L[ℝ] ℝ) (v : Vec) (k : Freq) :
    SmoothSlice (modeSlice l v k) := by
  intro i
  exact ContDiff.mul (smooth_mFourier k l) (contDiff_const (c := v i))

def modeTest (l : ℂ →L[ℝ] ℝ) (v : Vec) (k : Freq) : SpatialTest :=
  projectTest (modeSlice l v k) (smooth_modeSlice l v k)

def coeffVec (l : ℂ →L[ℝ] ℝ) (φ : SpatialTest) (k : Freq) : Vec :=
  WithLp.toLp 2 fun i => l (coeff (fun x => φ.val x i) k)

variable {S : Finset Freq} {φ : SpatialTest}

theorem bandTest_expansion (hφ : φ ∈ bandTests S) :
    φ = ∑ k ∈ S, (modeTest Complex.reCLM (coeffVec Complex.reCLM φ k) k -
      modeTest Complex.imCLM (coeffVec Complex.imCLM φ k) k) := by
  let f (l : ℂ →L[ℝ] ℝ) (k : Freq) := modeSlice l (coeffVec l φ k) k
  have h (l) (k) : SmoothSlice (f l k) := smooth_modeSlice _ _ _
  have he : φ.val = ∑ k ∈ S, (f Complex.reCLM k - f Complex.imCLM k) := by
    funext x
    ext i
    let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    rw [Finset.sum_apply]
    change φ.val x i = P (∑ k ∈ S, _)
    rw [map_sum]
    have hf := congrArg Complex.re (band_expansion (hφ i) x)
    rw [Complex.ofReal_re, Complex.re_sum] at hf
    refine hf.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Complex.mul_re,mul_comm,mul_comm (coeff _ _).im]
    rfl
  apply Subtype.ext
  calc
    φ.val = leray φ.val := (test_projected φ).symm
    _ = leray (∑ k ∈ S, (f Complex.reCLM k - f Complex.imCLM k)) := congrArg leray he
    _ = _ := by
      rw [leray_sum S (w := fun k => f Complex.reCLM k - f Complex.imCLM k)
        (fun k _ => (h _ k).sub (h _ k)), ← Submodule.subtype_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => leray_sub (h _ k) (h _ k)

theorem measurable_bandTests {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {F : T → Residual}
    (hm : ∀ (v : Vec) k, k ∈ S →
      AEStronglyMeasurable (fun t => F t (modeTest Complex.reCLM v k)) μ ∧
      AEStronglyMeasurable (fun t => F t (modeTest Complex.imCLM v k)) μ)
    (φ) (hφ : φ ∈ bandTests S) : AEStronglyMeasurable (fun t => F t φ) μ := by
  rw [bandTest_expansion hφ]
  simp only [map_sum,map_sub]
  have h := Finset.aestronglyMeasurable_sum S
    (fun k hk => ((hm (coeffVec Complex.reCLM φ k) k hk).1).sub
      ((hm (coeffVec Complex.imCLM φ k) k hk).2))
  exact h.congr (ae_of_all _ fun t => by simp only [Finset.sum_apply,Pi.sub_apply])

def measureSource (σ : VectorMeasure Torus Vec) [IsFiniteMeasure σ.variation] : Residual :=
  (vectorFunctional σ).toLinearMap.comp forceTest

theorem measureSource_apply (σ : VectorMeasure Torus Vec) [IsFiniteMeasure σ.variation]
    (φ : SpatialTest) : measureSource σ φ = vectorPairing σ φ.val := rfl

theorem BandSource.of_measure {α β A : ℝ} {σ : ℝ → VectorMeasure Torus Vec}
    [∀ t, IsFiniteMeasure (σ t).variation] (hm : MeasurableModes σ)
    (hA : 0 ≤ A) (hb : ∀ᵐ t, (σ t).variation univ ≤ ENNReal.ofReal A)
    (hs : ∀ᵐ t, t ∉ Ioc α β → σ t = 0) (S : Finset Freq) :
    BandSource S α β A (fun t => measureSource (σ t)) := by
  refine ⟨hA,fun φ _ => (hm.pair (forceTest φ)).aestronglyMeasurable,?_,?_⟩
  · filter_upwards [hb] with t ht
    exact (dualSize_le_variation (J := forceTest) (σ := σ t) (fun _ => rfl)).trans ht
  filter_upwards [hs] with t ht h
  ext φ
  rw [measureSource_apply, ht h]
  simp [vectorPairing]

end Hexagon.Damped
