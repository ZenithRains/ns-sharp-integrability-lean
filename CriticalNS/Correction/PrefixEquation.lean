module

public import CriticalNS.Correction.HeatTransport
public import CriticalNS.Correction.DampedWeight
public import CriticalNS.Correction.PrefixIntegral
import CriticalNS.Correction.TimeAtoms
import CriticalNS.Transport.HeatProjection

/-! 第三节。双时间前缀在对角线上的时间分布方程。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {a b t L r₀ d ν : ℝ} {v : Velocity}

theorem dyadic_solution_self (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (f : Slice) :
    solution L (retained L r₀) (wavelength L) v a b t t f = f := by
  obtain ⟨_, _, _, _, _, hfield⟩ := dyadic_coefficients hL h₀ hv
  exact advect_self hfield.isLipschitzFieldOn _ ht f

theorem transportDiffusion_sum_smul {F : ι → Slice}
    (hF : ∀ j ∈ I, SmoothSlice (F j)) (c : ι → ℝ) (ν L r₀ : ℝ) (v : Velocity) (t : ℝ) :
    transportDiffusion ν L r₀ v t (∑ j ∈ I, c j • F j) =
      ∑ j ∈ I, c j • transportDiffusion ν L r₀ v t (F j) := by
  rw [transportDiffusion, physicalGenerator, generatorSlice_sum_smul hF,
    laplacianSlice_sum_smul hF, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transportDiffusion, physicalGenerator, smul_sub, smul_comm _ (c j)]

theorem partialsSlice_add {f g : Slice} (hf : SmoothSlice f) (hg : SmoothSlice g) (l : List Axis) :
    partialsSlice l (f + g) = partialsSlice l f + partialsSlice l g := by
  rw [← sub_neg_eq_add, partialsSlice_sub hf (smooth_negative hg),
    ← neg_one_smul ℝ g, partialsSlice_smul hg, neg_one_smul, sub_neg_eq_add]

theorem partialsSlice_prefixSolution (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (l : List Axis) (x : Torus) :
    partialsSlice l (prefixSolution L r₀ v a b I s ω Y t t) x =
      ∑ j ∈ I.filter (fun j => s j ≤ t), (-ω j t) • partialsSlice l
        (solution L (retained L r₀) (wavelength L) v a b t (s j) (Y j t)) x := by
  let J := I.filter (fun j => s j ≤ t)
  let X (j : ι) := solution L (retained L r₀) (wavelength L) v a b t (s j) (Y j t)
  have hX (j : ι) (hj : j ∈ J) : SmoothSlice (X j) := by
    have hi := (Finset.mem_filter.mp hj).1
    exact smooth_dyadic_solution hL h₀ hv ht (hs j hi) (hY j hi)
  simp only [prefixSolution, ← Finset.sum_neg_distrib, ← neg_smul]
  rw [partialsSlice_sum_smul hX, Finset.sum_apply]
  rfl

theorem commutator_sub_transport (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) :
    commutatorError ν L r₀ v a b I s ω Y t -
      transportDiffusion ν L r₀ v t (prefixSolution L r₀ v a b I s ω Y t t) =
      ∑ j ∈ I.filter (fun j => s j ≤ t), (-ω j t) • solutionSlope ν L r₀ v a b t (s j) (Y j t) := by
  let J := I.filter (fun j => s j ≤ t)
  let X (j : ι) := solution L (retained L r₀) (wavelength L) v a b t (s j) (Y j t)
  have hX (j : ι) (hj : j ∈ J) : SmoothSlice (X j) := by
    have hi := (Finset.mem_filter.mp hj).1
    exact smooth_dyadic_solution hL h₀ hv ht (hs j hi) (hY j hi)
  simp only [prefixSolution, ← Finset.sum_neg_distrib, ← neg_smul]
  rw [transportDiffusion_sum_smul hX, commutatorError, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [solutionSlope_eq, smul_sub, smul_neg, neg_smul, neg_smul, neg_neg, smul_comm ν]

/-- 除原子以外的时间导数。截断和扩散交换项都使用正号。 -/
def prefixSlope (ν L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι) (s : ι → ℝ)
    (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t : ℝ) : Slice :=
  commutatorError ν L r₀ v a b I s ω Y t -
    transportDiffusion ν L r₀ v t (prefixSolution L r₀ v a b I s ω Y t t) +
      cutoffError L r₀ v a b I s ω Y t

theorem smooth_prefixSolution (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) : SmoothSlice (prefixSolution L r₀ v a b I s ω Y t t) := by
  refine smooth_negative (smoothSlice_sum _ fun j hj => ?_)
  have hi := (Finset.mem_filter.mp hj).1
  exact (smooth_dyadic_solution hL h₀ hv ht (hs j hi) (hY j hi)).smul _

theorem partialsSlice_prefixSlope (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (l : List Axis) (x : Torus) :
    partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y t) x =
      ∑ j ∈ I.filter (fun j => s j ≤ t),
        ((-ω j t) • partialsSlice l (solutionSlope ν L r₀ v a b t (s j) (Y j t)) x +
        (-(deriv (ω j) t)) • partialsSlice l
          (solution L (retained L r₀) (wavelength L) v a b t (s j) (Y j t)) x) := by
  let J := I.filter (fun j => s j ≤ t)
  let H (j : ι) := solutionSlope ν L r₀ v a b t (s j) (Y j t)
  have hH (j : ι) (hj : j ∈ J) : SmoothSlice (H j) := by
    have hi := (Finset.mem_filter.mp hj).1
    exact smooth_solutionSlope hL h₀ hv ht (hs j hi) (hY j hi) ν
  have hsum : SmoothSlice (∑ j ∈ J, (-ω j t) • H j) :=
    smoothSlice_sum _ (w := fun j => (-ω j t) • H j) fun j hj => (hH j hj).smul _
  rw [prefixSlope, commutator_sub_transport hL h₀ hv ht hs hY, cutoffError,
    partialsSlice_add hsum (smooth_prefixSolution hL h₀ hv ht hs hY _),
    partialsSlice_sum_smul hH, Pi.add_apply, Finset.sum_apply,
    partialsSlice_prefixSolution hL h₀ hv ht hs hY, Finset.sum_add_distrib]
  rfl

/-- 时间分布方程及积分的实际可积性。左边为 ∫(φD+φ'Ψ)，右边为开关处
的热初值之和，因此分布导数为 D 减去这些初值乘 Dirac 质量。
测试函数只须在右端点为零。允许左端点开启，允许多个源项同刻开启。 -/
theorem prefix_distribution {R : ι → ℝ}
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1)
    (l : List Axis) (x : Torus) :
    let P := fun r => partialsSlice l (prefixSolution L r₀ v a b I s ω Y r r) x
    let D := fun r => partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x
    IntegrableOn P (Icc a b) ∧ IntegrableOn D (Icc a b) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ b = 0 →
        (∫ r in Icc a b, φ r • D r + deriv φ r • P r) =
          ∑ j ∈ I, φ (s j) • partialsSlice l (Y j (s j)) x := by
  let X (j : ι) (r : ℝ) := partialsSlice l
    (solution L (retained L r₀) (wavelength L) v a b r (s j) (Y j r)) x
  let H (j : ι) (r : ℝ) := partialsSlice l (solutionSlope ν L r₀ v a b r (s j) (Y j r)) x
  have he (j : ι) (hj : j ∈ I) : ContinuousOn (H j) (Icc a b) ∧
      ∀ r ∈ Icc a b, HasDerivWithinAt (X j) (H j r) (Icc a b) r :=
    (hY j hj).solution_deriv hd hL h₀ hv (hs j hj) l x
  have hc (j : ι) (hj : j ∈ I) : ContinuousOn (X j) (Icc a b) :=
    fun r hr => ((he j hj).2 r hr).continuousWithinAt
  have hf (r : ℝ) (j : ι) (hj : j ∈ I) := (hY j hj).smooth hd hL r
  have hP (r : ℝ) (hr : r ∈ Icc a b) :=
    partialsSlice_prefixSolution hL h₀ hv hr hs (hf r) ω l x
  have hD (r : ℝ) (hr : r ∈ Icc a b) :=
    partialsSlice_prefixSlope hL h₀ hv hr hs (hf r) ω ν l x
  refine ⟨?_, ?_, fun φ hφ hb => ?_⟩
  · have hF (j : ι) (hj : j ∈ I) :
        ContinuousOn (fun r => (-ω j r) • X j r) (Icc a b) :=
      (hw j hj).continuous.continuousOn.neg.smul (hc j hj)
    exact (integrableOn_time_prefix hF s).congr_fun
      (fun r hr => (hP r hr).symm) measurableSet_Icc
  · have hF (j : ι) (hj : j ∈ I) : ContinuousOn
        (fun r => (-ω j r) • H j r + (-(deriv (ω j) r)) • X j r) (Icc a b) :=
      ((hw j hj).continuous.continuousOn.neg.smul (he j hj).1).add
        ((hw j hj).continuous_deriv_one.continuousOn.neg.smul (hc j hj))
    exact (integrableOn_time_prefix hF s).congr_fun
      (fun r hr => (hD r hr).symm) measurableSet_Icc
  · have hat := integral_time_atoms (X := X) (H := H) hs (fun j hj => (he j hj).1)
      (fun j hj => (he j hj).2) hw hw₀ hφ hb
    refine Eq.trans (setIntegral_congr_fun measurableSet_Icc ?_) (hat.trans ?_)
    · intro r hr
      dsimp only
      rw [hD r hr, hP r hr]
    · refine Finset.sum_congr rfl fun j hj => ?_
      unfold X
      rw [dyadic_solution_self hL h₀ hv (hs j hj)]

theorem residualInput_at_time (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) (G : Residual) :
    residualInput hd hL ν t G t = (L / L^3) • vectorPotential
      ((finite_bandSymbol (div_pos hd hL)).residual G) := by
  rw [residualInput, sub_self, residualPotential]
  have he {m m' : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m) (hm' : FiniteSymbol m')
      (h : m = m') : hm.residual G = hm'.residual G := by
    subst m'
    rfl
  rw [he (finite_heatBandSymbol hd hL ν 0) (finite_bandSymbol (div_pos hd hL))
    (heatBandSymbol_initial L d ν)]

/-- 直接以残差的频带势表示原子。仅需逐列有限，无需一致范数上界。 -/
theorem residual_prefix_distribution {G : ι → Residual}
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hf : ∀ j ∈ I, forceNorm (G j) ≠ ∞) (hm : ∀ j ∈ I, stressNorm L (G j) ≠ ∞)
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1)
    (ν : ℝ) (l : List Axis) (x : Torus) :
    let Y := fun j => residualInput hd hL ν (s j) (G j)
    let P := fun r => partialsSlice l (prefixSolution L r₀ v a b I s ω Y r r) x
    let D := fun r => partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x
    IntegrableOn P (Icc a b) ∧ IntegrableOn D (Icc a b) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ b = 0 →
        (∫ r in Icc a b, φ r • D r + deriv φ r • P r) =
          ∑ j ∈ I, φ (s j) • partialsSlice l ((L / L^3) • vectorPotential
            ((finite_bandSymbol (div_pos hd hL)).residual (G j))) x := by
  let Y := fun j => residualInput hd hL ν (s j) (G j)
  let R := fun j => max (forceNorm (G j)).toReal (stressNorm L (G j)).toReal
  have hY (j : ι) (hj : j ∈ I) : HeatImpulse L d ν (s j) (R j) (Y j) := by
    refine heatImpulse_of_residual hd hL ν _ (le_max_of_le_left ENNReal.toReal_nonneg) ?_ ?_
    · exact (ENNReal.ofReal_toReal (hf j hj)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (ENNReal.ofReal_toReal (hm j hj)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨hP, hD, he⟩ := prefix_distribution hd hL h₀ hv hs hY hw hw₀ l x
  refine ⟨hP, hD, fun φ hφ hb => (he φ hφ hb).trans ?_⟩
  exact Finset.sum_congr rfl fun j _ => by unfold Y; rw [residualInput_at_time]

end CriticalNS.Damped
