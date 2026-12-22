module

public import CriticalNS.Results.SpaceTimeTest
public import CriticalNS.Foundation.WeakLimit
import CriticalNS.Correction.HarmonicDirection
import CriticalNS.Vortex.BandStress
import Mathlib.Tactic.Ring

/-! 在时间与空间的分布意义下恢复归一化压力。solvePoisson 反演 Δ，
故压力作用于标量测试的公式带负号。保留对时空 L² 局部性的精确要求。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set CriticalNS.Fourier
open scoped ContDiff

variable {I : Set ℝ} {u φ v : Velocity} {ψ : ℝ → Torus → ℝ}

def doubleDivPair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  ∑ i, ∑ j, u z.1 z.2 i * u z.1 z.2 j * partialX j (partialX i (ψ z.1)) z.2

def pressurePair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  -doubleDivPair u (fun t => solvePoisson (ψ t)) z

def pressure (I : Set ℝ) (u : Velocity) (ψ : ℝ → Torus → ℝ) : ℝ :=
  ∫ z, pressurePair u ψ z ∂timeSpace I

theorem LocalL2.integrable_doubleDivPair (hu : LocalL2 I u) (h : Test I ψ) :
    Integrable (doubleDivPair u ψ) (timeSpace I) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    hu.productTest i j ((h.partialX i).partialX j)

theorem LocalL2.integrable_pressurePair (hu : LocalL2 I u) (h : Test I ψ) :
    Integrable (pressurePair u ψ) (timeSpace I) :=
  (hu.integrable_doubleDivPair h.poisson).neg

theorem laplacianX_sub {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) :
    laplacianX (fun x => f x - g x) = fun x => laplacianX f x - laplacianX g x := by
  funext x
  simp only [laplacianX,partialX_sub hf hg,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => congrFun (partialX_sub (hf.partialX j) (hg.partialX j) j) x

theorem momentumPair_sub (u : Velocity) (h : Test I φ) (hv : Test I v) (z : ℝ × Torus) :
    momentumPair u (fun t => φ t - v t) z = momentumPair u φ z - momentumPair u v z := by
  simp only [momentumPair,Pi.sub_apply,PiLp.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf := h.smoothSlice z.1 i
  have hg := hv.smoothSlice z.1 i
  rw [deriv_fun_sub ((h.component i).timeDifferentiable z.2 z.1)
      ((hv.component i).timeDifferentiable z.2 z.1),laplacianX_sub hf hg]
  simp only [partialX_sub hf hg,mul_sub,Finset.sum_sub_distrib]
  ring

theorem momentumPair_gradient (u : Velocity) (h : Test I ψ) (z : ℝ × Torus) :
    momentumPair u (fun t => gradientX (ψ t)) z =
      divPair u (fun t x => deriv (fun s => ψ s x) t + laplacianX (ψ t) x) z +
      doubleDivPair u ψ z := by
  unfold momentumPair divPair doubleDivPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := h.smoothScalar z.1
  have hd := h.timeDeriv.smoothScalar z.1
  have ha := congrFun (partialX_add hd (smooth_laplacianX hs) i) z.2
  simp only [Pi.add_apply] at ha
  simp only [gradientX,WithLp.ofLp_toLp,h.mixed,HarmonicMean.laplacian_partial hs]
  rw [← ha]
  rfl

theorem SolvesOn.integral_momentumPair_gradient (hu : SolvesOn I u) (h : Test I ψ) :
    (∫ z, momentumPair u (fun t => gradientX (ψ t)) z ∂timeSpace I) =
      ∫ z, doubleDivPair u ψ z ∂timeSpace I := by
  obtain ⟨hd,he⟩ := hu.div_free _ (h.timeDeriv.add h.laplacianX)
  simp_rw [momentumPair_gradient u h]
  rw [integral_add hd (hu.local_l2.integrable_doubleDivPair h),he,zero_add]

theorem SolvesOn.with_pressure (hu : SolvesOn I u) (h : Test I φ) :
    Integrable (momentumPair u φ) (timeSpace I) ∧
    Integrable (pressurePair u (fun t => divergenceX (φ t))) (timeSpace I) ∧
    (∫ z, momentumPair u φ z ∂timeSpace I) + pressure I u (fun t => divergenceX (φ t)) = 0 := by
  have hi := hu.local_l2.integrable_momentumPair h
  refine ⟨hi,hu.local_l2.integrable_pressurePair h.divergenceX,?_⟩
  have hp := h.divergenceX.poisson
  obtain ⟨ht,hs⟩ := h.solenoidalPart
  have he := (hu.momentum _ ht hs).2
  simp_rw [momentumPair_sub u h hp.gradientX] at he
  rw [integral_sub hi (hu.local_l2.integrable_momentumPair hp.gradientX),
    hu.integral_momentumPair_gradient hp] at he
  rw [pressure]
  simp only [pressurePair,integral_neg,← sub_eq_add_neg]
  exact he

/-- 压力归一化，允许随时间变化的任意空间常数。 -/
theorem pressure_const (I : Set ℝ) (u : Velocity) (c : ℝ → ℝ) :
    pressure I u (fun t _ => c t) = 0 := by
  have he (t : ℝ) (x : Torus) : solvePoisson (fun _ => c t) x = 0 := by
    rw [solvePoisson_kernel (show SmoothScalar (fun _ => c t) from contDiff_const)]
    simp [laplacianX,partialX]
  simp [pressure,pressurePair,doubleDivPair,partialX,he]

/-- 分布 Poisson 方程，−Δπ = div div (u ⊗ u)。 -/
theorem pressure_laplacianX (u : Velocity) (h : Test I ψ) :
    pressure I u (fun t => laplacianX (ψ t)) =
      -(∫ z, doubleDivPair u ψ z ∂timeSpace I) := by
  simp only [pressure,pressurePair,doubleDivPair,solvePoisson_laplacianX (h.smoothScalar _),
    partialX_sub_const,integral_neg]

/-- 带压力的全体测试表述等价于只对无散场测试的表述。 -/
theorem solvesOn_iff_pressure :
    SolvesOn I u ↔ LocalL2 I u ∧
      (∀ ψ : ℝ → Torus → ℝ, Test I ψ → (∫ z, divPair u ψ z ∂timeSpace I) = 0) ∧
      (∀ φ : Velocity, Test I φ →
        (∫ z, momentumPair u φ z ∂timeSpace I) + pressure I u (fun t => divergenceX (φ t)) = 0) := by
  constructor
  · intro h
    exact ⟨h.local_l2,fun _ hψ => (h.div_free _ hψ).2,fun _ hφ => (h.with_pressure hφ).2.2⟩
  rintro ⟨hu,hd,hp⟩
  refine solvesOn_iff.mpr ⟨hu,hd,fun φ hφ hs => ?_⟩
  have he : (fun t => divergenceX (φ t)) = fun _ _ => (0:ℝ) := funext fun t => funext (hs t)
  have hm := hp φ hφ
  rw [he,pressure_const,add_zero] at hm
  exact hm

/-- 归一化和 Poisson 方程唯一确定压力。 -/
theorem pressure_unique
    (p : (ℝ → Torus → ℝ) → ℝ)
    (hsub : ∀ f g, Test I f → Test I g → p (fun t x => f t x - g t x) = p f - p g)
    (hz : ∀ c : ℝ → ℝ, Test I (fun t _ => c t) → p (fun t _ => c t) = 0)
    (he : ∀ f, Test I f → p (fun t => laplacianX (f t)) =
      -(∫ z, doubleDivPair u f z ∂timeSpace I)) (h : Test I ψ) :
    p ψ = pressure I u ψ := by
  have hm : Test I (fun t _ => ∫ y, ψ t y ∂dx) := by
    have ht := h.sub h.poisson.laplacianX
    simpa only [laplacianX_solvePoisson (h.smoothScalar _),sub_sub_cancel] using ht
  have hp := he _ h.poisson
  simp only [laplacianX_solvePoisson (h.smoothScalar _)] at hp
  rw [hsub _ _ h hm,hz _ hm,sub_zero] at hp
  simpa only [pressure,pressurePair,integral_neg] using hp

end CriticalNS
