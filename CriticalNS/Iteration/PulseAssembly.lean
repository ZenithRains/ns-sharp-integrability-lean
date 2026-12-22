module

public import CriticalNS.Iteration.PulseMix
import Mathlib.Tactic.Abel

/-!
时刻固定后的残差组装。旧场及时间修正只通过各自在投影测试场上的方程进入。
理想源与真实振幅源的差单独保留，低通只作用于前者。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Damped CriticalNS.Scheme

variable {ι : Type*} {I : Finset ι} {u v z X Z : Slice} {D ν l ℓ : ℝ}
  {F F₀ G Rz : Residual}

def sliceResidual (D : ℝ) {u : Slice} (hu : SmoothSlice u) : Residual :=
  forceAction (boxVolume D⁻¹) u (smooth_integrable_finite hu)

theorem sliceResidual_apply (D : ℝ) (hu : SmoothSlice u) (φ : SpatialTest) :
    sliceResidual D hu φ = boxPair D φ u := rfl

theorem source_minus_low_sum {S : ι → Slice} (hS : ∀ i ∈ I, SmoothSlice (S i))
    (D : ℝ) (hℓ : 0 < ℓ) (μ : ι → Residual) (hμ : G = ∑ i ∈ I, μ i) :
    sliceResidual D (smoothSlice_sum I hS) - lowResidual hℓ G =
      ∑ i : I, (sliceResidual D (hS i.val i.property) - lowResidual hℓ (μ i.val)) := by
  apply LinearMap.ext
  intro φ
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, sliceResidual_apply, boxPair_finset D φ hS,
    lowResidual, LinearMap.comp_apply, hμ]
  rw [Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (I.sum_attach (fun i => boxPair D φ (S i))).symm
    (I.sum_attach (fun i => μ i (lowTest hℓ φ))).symm

/-- 给定时间修正的弱方程，直接推出迭代后场的弱方程。
F₀ 为投入时间修正的旧残差，G 为理想脉冲源的总和。 -/
theorem assemble {K : ι → Hill.Kernel} {r : ι → ℝ} {ξ : ι → Vec}
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hX : SmoothSlice X) (hZ : SmoothSlice Z) (hl : 0 < l) (hℓ : 0 < ℓ)
    (hr : ∀ i ∈ I, 0 < r i) (hk : ∀ i ∈ I, l*r i*(K i).rOut < 1/2)
    (hξ : ∀ i ∈ I, ‖ξ i‖ = 1) (p : ι → Torus) (A A' : ι → ℝ)
    (hF : StepEquation l⁻¹ ν (u+v) X F)
    (hR : ∀ φ : SpatialTest, boxPair l⁻¹ φ (rawMomentum l⁻¹ ν (u+v) z Z) =
      -lowResidual hℓ F₀ φ - lowResidual hℓ G φ + Rz φ) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (p i)
    let Y := fun i => inputSlope l (r i) (K i) (ξ i) (p i) (A i) (A' i) u
    let S := fun i => A' i • inputProfile l (r i) (K i) (ξ i) (p i)
    let Q := fun i => shiftedError l (r i) (K i) (ξ i) (p i) (A i)
    let hw : ∀ i ∈ I, SmoothSlice (w i) := fun i hi =>
      (smooth_profile hl (hr i hi) (hk i hi) (ξ i) (p i)).smul _
    let hS : ∀ i ∈ I, SmoothSlice (S i) := fun i hi =>
      (inputProfile_smooth hl (hr i hi) (hk i hi) (ξ i) (p i)).smul _
    let hQ : ∀ i ∈ I, SmoothTensor (Q i) := fun i hi =>
      smooth_shiftedError hl (hr i hi) (hk i hi) (hξ i hi) (p i) (A i)
    StepEquation l⁻¹ ν (u+v+z+∑ i ∈ I, w i) (X+Z+∑ i ∈ I, leray (Y i))
      (F - lowResidual hℓ F₀ + Rz +
        stressResidual l⁻¹ (smooth_mixStress hu hv hz p hw) +
        (sliceResidual l⁻¹ (smoothSlice_sum I hS) - lowResidual hℓ G) -
        ν • sliceResidual l⁻¹ (smooth_physicalLaplace (smoothSlice_sum I hw) l⁻¹) +
        stressResidual l⁻¹ (smoothTensor_finset hQ)) := by
  intro w Y S Q hw hS hQ φ
  have he := pulse_momentum_pair hu hv hz hX hZ hl hr hk hξ ν p A A' φ
  dsimp only [w, Y] at *
  rw [he, ← hF φ, hR φ]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, sliceResidual_apply, boxPair_finset l⁻¹ φ hS,
    ← boxPair_Div, S, Q]
  abel

end CriticalNS.Pulse
