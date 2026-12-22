module

public import CriticalNS.Foundation.FiniteMultiplier
public import CriticalNS.Vortex.WeightedInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 有限频带与路径平移平均

平移的分布可取环面上的任意有限正测度。用有限 Fourier 展开严格证明
频带不增。概率测度的零频率乘子为一，因此每个权重的积分保持不变。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open Fourier MeasureTheory UnitAddTorus
open scoped ComplexConjugate

abbrev Freq := Axis → ℤ

def coeff (f : Torus → ℝ) (k : Freq) := mFourierCoeff (fun x => (f x : ℂ)) k

theorem coeff_add {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) (k : Freq) :
    coeff (f + g) k = coeff f k + coeff g k := by
  simp_rw [coeff, Pi.add_apply, mFourierCoeff_eq_integral_dx, Complex.ofReal_add, add_mul]
  exact integral_add (integrable_mul_mFourier ((hf.memLp 1).integrable le_rfl) _)
    (integrable_mul_mFourier ((hg.memLp 1).integrable le_rfl) _)

theorem coeff_smul (f : Torus → ℝ) (c : ℝ) (k : Freq) :
    coeff (c • f) k = c • coeff f k := by
  rw [Complex.real_smul]
  exact mFourierCoeff_real_const_mul f c k

/-- 包含任意给定有限频率集 S 上的全部实三角多项式。 -/
def band (S : Finset Freq) : Submodule ℝ (Torus → ℝ) where
  carrier := {f | SmoothScalar f ∧ ∀ k ∉ S, coeff f k = 0}
  zero_mem' := by
    refine ⟨contDiff_const, fun k _ => ?_⟩
    change mFourierCoeff (fun _ : Torus => ((0 : ℝ) : ℂ)) k = 0
    rw [mFourierCoeff_real_const]
    simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨ContDiff.add hf hg, fun k hk => by rw [coeff_add hf hg, hf' k hk, hg' k hk, add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨ContDiff.const_smul c hf, fun k hk => by rw [coeff_smul, hf' k hk, smul_zero]⟩

variable {S : Finset Freq} {f : Torus → ℝ}

theorem mem_band : f ∈ band S ↔ SmoothScalar f ∧ ∀ k ∉ S, coeff f k = 0 := Iff.rfl

theorem band_mono {S' : Finset Freq} (hS : S ⊆ S') : band S ≤ band S' :=
  fun _ hf => ⟨hf.1, fun k hk => hf.2 k (fun h => hk (hS h))⟩

def bandCoeffs (S : Finset Freq) : band S →ₗ[ℝ] (S → ℂ) where
  toFun f k := coeff f.val k.val
  map_add' f g := funext fun k => coeff_add f.property.1 g.property.1 k.val
  map_smul' c f := funext fun k => coeff_smul f.val c k.val

theorem bandCoeffs_injective (S : Finset Freq) : Function.Injective (bandCoeffs S) := by
  intro f g he
  refine Subtype.ext (smooth_ext_of_mFourierCoeff f.property.1 g.property.1 ?_)
  intro k
  by_cases hk : k ∈ S
  · exact congrFun he ⟨k, hk⟩
  · exact (f.property.2 k hk).trans (g.property.2 k hk).symm

instance (S : Finset Freq) : FiniteDimensional ℝ (band S) :=
  FiniteDimensional.of_injective (bandCoeffs S) (bandCoeffs_injective S)

theorem finite_coeff (hf : f ∈ band S) : FiniteSymbol (coeff f) := by
  refine ⟨S.finite_toSet.subset ?_, mFourierCoeff_real_neg f⟩
  exact fun k hk => by_contra fun h => hk (hf.2 k h)

theorem band_expansion (hf : f ∈ band S) (x : Torus) :
    (f x : ℂ) = ∑ k ∈ S, coeff f k * mFourier k x := by
  have h : kernel (coeff f) = f := realSynthesis_mFourierCoeff hf.1
  exact (congrArg (fun g : Torus → ℝ => (g x : ℂ)) h.symm).trans
    ((finite_coeff hf).kernel_sum hf.2 x)

def pathMean (μ : Measure Torus) (f : Torus → ℝ) (x : Torus) :=
  ∫ y, f (x - y) ∂μ

def pathSymbol (μ : Measure Torus) (k : Freq) : ℂ := ∫ y, mFourier (-k) y ∂μ

theorem pathSymbol_neg (μ : Measure Torus) (k : Freq) :
    pathSymbol μ (-k) = conj (pathSymbol μ k) := by
  rw [pathSymbol, pathSymbol, ← integral_conj]
  simp only [neg_neg, mFourier_neg, starRingEnd_self_apply]

theorem pathSymbol_zero (μ : Measure Torus) [IsProbabilityMeasure μ] : pathSymbol μ 0 = 1 := by
  rw [pathSymbol, neg_zero, mFourier_zero]
  simp

theorem finite_pathSymbol (μ : Measure Torus) (hf : f ∈ band S) :
    FiniteSymbol (fun k => coeff f k * pathSymbol μ k) :=
  ⟨(finite_coeff hf).1.subset (Function.support_mul_subset_left _ _), fun k => by
    simp only [(finite_coeff hf).2, pathSymbol_neg, map_mul]⟩

theorem pathMean_eq_kernel (μ : Measure Torus) [IsFiniteMeasure μ] (hf : f ∈ band S) :
    pathMean μ f = kernel (fun k => coeff f k * pathSymbol μ k) := by
  have h : kernel (coeff f) = f := realSynthesis_mFourierCoeff hf.1
  funext x
  apply Complex.ofReal_inj.mp
  rw [(finite_pathSymbol μ hf).ofReal_kernel]
  have he := (finite_coeff hf).integral_eq_synthesis (μ := μ) (integrable_const 1) x
  unfold pathMean pathSymbol
  simpa only [h, mul_one, Complex.ofReal_one, one_mul] using he

theorem pathMean_coeff (μ : Measure Torus) [IsFiniteMeasure μ] (hf : f ∈ band S) (k : Freq) :
    coeff (pathMean μ f) k = coeff f k * pathSymbol μ k := by
  rw [pathMean_eq_kernel μ hf]
  exact (finite_pathSymbol μ hf).coeff_kernel k

theorem pathMean_mem_band (μ : Measure Torus) [IsFiniteMeasure μ] (hf : f ∈ band S) :
    pathMean μ f ∈ band S := by
  refine ⟨?_, fun k hk => by rw [pathMean_coeff μ hf, hf.2 k hk, zero_mul]⟩
  rw [pathMean_eq_kernel μ hf]
  exact (finite_pathSymbol μ hf).smooth_kernel

theorem pathMean_integral (μ : Measure Torus) [IsProbabilityMeasure μ] (hf : f ∈ band S) :
    (∫ x, pathMean μ f x ∂dx) = ∫ x, f x ∂dx := by
  apply Complex.ofReal_inj.mp
  rw [← mFourierCoeff_zero_frequency, ← mFourierCoeff_zero_frequency]
  change coeff (pathMean μ f) 0 = coeff f 0
  rw [pathMean_coeff μ hf, pathSymbol_zero, mul_one]

theorem shifted_integrable (μ : Measure Torus) [IsFiniteMeasure μ] (hf : Continuous f)
    (x : Torus) : Integrable (fun y => f (x - y)) μ :=
  (hf.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

def pathMap (S : Finset Freq) (μ : Measure Torus) [IsFiniteMeasure μ] :
    band S →ₗ[ℝ] band S where
  toFun f := ⟨pathMean μ f.val, pathMean_mem_band μ f.property⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact integral_add (shifted_integrable μ f.property.1.continuous x)
      (shifted_integrable μ g.property.1.continuous x)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact integral_const_mul c (fun y => f.val (x - y))

theorem pathMap_apply (μ : Measure Torus) [IsFiniteMeasure μ] (f : band S) :
    (pathMap S μ f).val = pathMean μ f.val := rfl

end CriticalNS.Scheme
