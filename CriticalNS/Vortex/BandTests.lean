module

public import CriticalNS.Vortex.ResidualDyadic
public import CriticalNS.Vortex.ShortPaths
public import CriticalNS.Vortex.ChoiceLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 所有频带共用一个有限维投影测试空间。选点只保留该空间上的线性泛函。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open UnitAddTorus

def bandTests (S : Finset Freq) : Submodule ℝ SpatialTest where
  carrier := {φ | ∀ i, (fun x => φ.val x i) ∈ band S}
  add_mem' := by
    intro φ ψ hφ hψ i
    exact (band S).add_mem (hφ i) (hψ i)
  zero_mem' := fun _ => (band S).zero_mem
  smul_mem' := fun c φ hφ i => (band S).smul_mem c (hφ i)

def testEmbedding (S : Finset Freq) : bandTests S →ₗ[ℝ] (Axis → band S) where
  toFun φ i := ⟨fun x => φ.val.val x i, φ.property i⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem testEmbedding_injective (S : Finset Freq) : Function.Injective (testEmbedding S) := by
  intro φ ψ he
  apply Subtype.ext
  apply Subtype.ext
  funext x
  ext i
  exact congrFun (congrArg Subtype.val (congrFun he i)) x

instance tests_finite (S : Finset Freq) : FiniteDimensional ℝ (bandTests S) :=
  FiniteDimensional.of_injective (testEmbedding S) (testEmbedding_injective S)

theorem kernelTest_band {m : Freq → ℂ} (hm : FiniteSymbol m) {S : Finset Freq}
    (hs : ∀ k ∉ S, m (-k) = 0) (x : Torus) (i : Axis) :
    projectTest (kernelTest m x i) (hm.smooth_kernelTest x i) ∈ bandTests S := by
  intro j
  refine ⟨test_smooth _ j, fun k hk => ?_⟩
  have hu : Integrable (fun _ => EuclideanSpace.single i (1:ℝ)) (Measure.dirac x) :=
    integrable_const _
  have hc : sliceCoeff (kernelTest m x i) k = 0 := by
    rw [kernelTest_eq, hm.reflect.coeff_vectorDensity hu, reflectedSymbol, hs k hk, zero_smul]
  have hz (j : Axis) : mFourierCoeff (fun y => (kernelTest m x i y j : ℂ)) k = 0 := congrFun hc j
  change mFourierCoeff (fun y => (leray (kernelTest m x i) y j : ℂ)) k = 0
  simp [mFourierCoeff_leray (hm.smooth_kernelTest x i), hz]

theorem symbol_centered {G : Residual} {m : Freq → ℂ} (hm : FiniteSymbol m) {S : Finset Freq}
    (hs : ∀ k ∉ S, m (-k) = 0) (hg : ∀ φ ∈ bandTests S, G φ = 0) :
    hm.residual G = 0 := by
  ext x i
  rw [hm.residual_apply]
  exact hg _ (kernelTest_band hm hs x i)

theorem band_outside {D d r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (h : r ≤ d) (k : Freq) (hk : k ∉ freqBall (r/D) 2) : bandSymbol (d/D) (-k) = 0 := by
    have hd := hr.trans_le h
    by_contra hn
    have hm := ((bandSymbol_ne_zero_iff _ _).mp hn).2
    rw [norm_scaledFrequency (div_pos hd hD).le,frequency_neg,norm_neg] at hm
    apply hk
    rw [mem_freqBall (div_pos hr hD), norm_scaledFrequency (div_pos hr hD).le]
    exact le_trans (by gcongr) hm.le

theorem band_centered {G : Residual} {D d r : ℝ} (hd : 0 < d) (hD : 0 < D) (hr : 0 < r)
    (h : r ≤ d) (hg : ∀ φ ∈ bandTests (freqBall (r/D) 2), G φ = 0) :
    residualBand hd hD G = 0 := by
  rw [residualBand,FiniteSymbol.physicalResidual,symbol_centered _ (band_outside hD hr h) hg,smul_zero]

end CriticalNS.Scheme
