module

public import CriticalNS.Iteration.GlobalTrace
public import CriticalNS.Iteration.RawSupport
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从全阶时间正则性和共同导数推出旧残差在每个固定测试场上的可测性。
使用带参数的可测导数定理，不要求时间斜率在例外时刻有任何正则性。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open MeasureTheory Set Filter CriticalNS.Fourier Chart
open scoped Topology NNReal ContDiff ENNReal


open CriticalNS.Scheme
open scoped RealInnerProductSpace
variable {V H : Velocity} {D ν : ℝ} {F : ℝ → Residual}

theorem GlobalTrace.continuous_partials (h : GlobalTrace V H) (l : List Axis) :
    Continuous (fun p : ℝ × Torus => partialsSlice l (V p.1) p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let a := p.1 - 1
  let b := p.1 + 1
  have hp : Icc a b ∈ 𝓝 p.1 := Icc_mem_nhds (by unfold a;linarith) (by unfold b;linarith)
  exact ((h.lip a b).continuous (fun t _ => h.smooth t) l).continuousAt
    (prod_mem_nhds hp univ_mem)

theorem GlobalTrace.continuous (h : GlobalTrace V H) :
    Continuous (fun p : ℝ × Torus => V p.1 p.2) := h.continuous_partials []

theorem GlobalTrace.continuous_laplace (h : GlobalTrace V H) (D : ℝ) :
    Continuous (fun p : ℝ × Torus => physicalLaplace D (V p.1) p.2) := by
  simp only [physicalLaplace,Pi.smul_apply,laplacianSlice,Finset.sum_apply]
  exact (continuous_finsetSum _ fun j _ => h.continuous_partials [j,j]).const_smul ((D^2)⁻¹)

theorem GlobalTrace.continuous_advect (h : GlobalTrace V H) (D : ℝ) :
    Continuous (fun p : ℝ × Torus => physicalAdvection D (V p.1) (V p.1) p.2) := by
  simp only [physicalAdvection,Finset.sum_apply,physicalDiff]
  exact continuous_finsetSum _ fun j _ =>
    ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous.comp h.continuous).smul
      ((h.continuous_partials [j]).const_smul D⁻¹)

theorem GlobalTrace.deriv_measurable (h : GlobalTrace V H) :
    Measurable (fun p : ℝ × Torus => deriv (fun s => V s p.2) p.1) := by
  have hc : Continuous (Function.uncurry (fun x s => V s x)) :=
    h.continuous.comp continuous_swap
  exact (measurable_deriv_with_param hc).comp measurable_swap

theorem GlobalTrace.momentum_measurable (h : GlobalTrace V H)
    (hd : ∀ t, divergenceX (V t) = 0) (D ν : ℝ) (φ : SpatialTest) :
    AEStronglyMeasurable (fun t => boxPair D φ (momentum D ν (V t) (H t))) volume := by
  let X (p : ℝ × Torus) := deriv (fun s => V s p.2) p.1
  let W (p : ℝ × Torus) := X p - ν • physicalLaplace D (V p.1) p.2 +
    physicalAdvection D (V p.1) (V p.1) p.2
  have hw : Measurable W := (h.deriv_measurable.sub
    ((h.continuous_laplace D).const_smul ν).measurable).add (h.continuous_advect D).measurable
  have hm : Measurable (fun p : ℝ × Torus => ⟪φ.val p.2, W p⟫) :=
    continuous_inner.measurable.comp (((test_smooth φ).continuous.measurable.comp measurable_snd).prodMk hw)
  have hi : AEStronglyMeasurable (fun t => ∫ x, ⟪φ.val x, W (t,x)⟫ ∂boxVolume D⁻¹) volume :=
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine hi.congr (h.derivative.mono fun t ht => ?_)
  change (∫ x, ⟪φ.val x, W (t,x)⟫ ∂boxVolume D⁻¹) = boxPair D φ (momentum D ν (V t) (H t))
  rw [boxPair,momentum,physicalDiv_outer (h.smooth t) (h.smooth t) (hd t)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [W,X,(ht x).deriv,Pi.add_apply,Pi.sub_apply,Pi.smul_apply])

theorem GlobalTrace.residual_measurable (h : GlobalTrace V H)
    (hd : ∀ t, divergenceX (V t) = 0) (hf : ∀ᵐ t, StepEquation D ν (V t) (H t) (F t))
    (φ : SpatialTest) : AEStronglyMeasurable (fun t => F t φ) volume :=
  (h.momentum_measurable hd D ν φ).congr (hf.mono fun _ ht => (ht φ).symm)


theorem GlobalTrace.grid_data (h : GlobalTrace V H)
    (hf : ∀ᵐ t, StepEquation D ν (V t) (H t) (F t)) :
    ∀ᵐ t, SmoothSlice (H t) ∧
      (∀ᵐ x ∂boxVolume D⁻¹, HasDerivAt (fun s => V s x) (H t x) t) ∧
      StepEquation D ν (V t) (H t) (F t) := by
  filter_upwards [h.slope,h.derivative,hf] with t ht hd he
  exact ⟨ht,ae_of_all _ hd,he⟩

end CriticalNS.Damped

namespace CriticalNS.Scheme
open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped Scale Radial

theorem LocalSource.of_trace {n : ℕ} {E : ℝ → ℝ} {c b a D ν r : ℝ}
    {F : ℝ → Residual} {W Y : Velocity}
    (hE : Continuous E) (hD : 0 < D) (h : GlobalTrace W Y)
    (he : ∀ t, Equivariant (W t))
    (hs : ∀ t x, beta n * shellRadius E c b a t / D < flatDist x 0 → W t x = 0)
    (hq : ∀ t, energyTime E b a t ≤ 2 → W t = 0)
    (hf : ∀ᵐ t, StepEquation D ν (leray (W t)) (leray (Y t)) (F t))
    (hb : ∀ᵐ t, forceNorm (F t) + stressNorm D (F t) ≤ ENNReal.ofReal r) :
    LocalSource n E c b a D r F :=
  LocalSource.of_input hE hD h.smooth he hs hq (h.slope.and h.derivative) hf
    (h.leray.residual_measurable (fun t => divergenceX_leray (h.smooth t)) hf) hb

end CriticalNS.Scheme
