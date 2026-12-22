module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.HeatSobolev
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Uniqueness.LorentzSobolev
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time Mollification, Frequency-Cube Projections, and Subcritical Flux Pairings

Monograph chapter `CriticalNS.Uniqueness.WeakRegularity` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_RegularityAverage

/-! Conversion of distributional estimates against nonnegative, unit-mass temporal test functions
into pointwise-in-time bounds without introducing auxiliary distributional representatives. -/
namespace CriticalNS.Regularity

open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology ContDiff Convolution

variable {A : ℝ → ℝ} {M : ℝ}

@[expose] def average (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∫ t, ψ t) = 1

theorem bump_average (φ : ContDiffBump (0:ℝ)) (x : ℝ) :
    average (fun y => φ.normed volume (x-y)) := by
  refine ⟨φ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
    φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x),
    fun y => φ.nonneg_normed _,?_⟩
  rw [integral_sub_left_eq_self]
  exact φ.integral_normed

@[expose] def bumpSeq (n : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

theorem tendsto_bump (hA : Continuous A) (x : ℝ) :
    Tendsto (fun n => ((bumpSeq n).normed volume ⋆[lsmul ℝ ℝ, volume] A) x)
      atTop (𝓝 (A x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    (show Tendsto (fun n => (bumpSeq n).rOut) atTop (𝓝 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat) hA x

theorem bump_value (φ : ContDiffBump (0:ℝ)) (A : ℝ → ℝ) (x : ℝ) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] A) x =
      ∫ y, φ.normed volume (x-y) * A y := by
  rw [← convolution_flip,convolution_def]
  rfl

theorem bump_derivative (φ : ContDiffBump (0:ℝ)) (hA : Continuous A) (x : ℝ) :
    HasDerivAt (φ.normed volume ⋆[lsmul ℝ ℝ, volume] A)
      (-(∫ y, deriv (fun t => φ.normed volume (x-t)) y * A y)) x := by
  have hd := (φ.hasCompactSupport_normed (μ:=volume)).hasDerivAt_convolution_left
    (μ:=volume) (lsmul ℝ ℝ)
    φ.contDiff_normed hA.locallyIntegrable x
  simp_rw [deriv_comp_const_sub,neg_mul,integral_neg,neg_neg]
  rw [← convolution_flip (L:=lsmul ℝ ℝ) (f:=deriv (φ.normed volume)) (g:=A),
    convolution_def] at hd
  exact hd

end CriticalNS.Regularity

end Shard_RegularityAverage

section Shard_RegularityProject

/-! Orthogonal projection onto frequency cubes. Establishing the pairing identity for arbitrary
real `L¹` inputs avoids presupposing `L²` integrability of the weak gradient. -/
namespace CriticalNS.Regularity

open CriticalNS.Fourier MeasureTheory UnitAddTorus
open scoped Real RealInnerProductSpace ComplexConjugate

variable {f : Torus → ℝ} {u : Slice}

@[expose] def cubeSymbol (n : ℕ) (k : Axis → ℤ) : ℂ :=
  if k ∈ frequencyCube n then 1 else 0

theorem cube_finite (n : ℕ) : FiniteSymbol (cubeSymbol n) := by
  refine ⟨(frequencyCube n).finite_toSet.subset ?_,?_⟩
  · intro k hk
    by_contra h
    exact hk (ite_eq_right h)
  intro k
  simp [cubeSymbol,mem_frequencyCube]

@[expose] def project (n : ℕ) := vectorMultiplier (cubeSymbol n)

theorem smooth_project (n : ℕ) (u : Slice) : SmoothSlice (project n u) :=
  (cube_finite n).smooth_vector _

private theorem coeff_project (n : ℕ) (u : Slice) (k : Axis → ℤ) :
    sliceCoeff (project n u) k = if k ∈ frequencyCube n then sliceCoeff u k else 0 := by
  rw [project,(cube_finite n).coeff_vector,cubeSymbol]
  split <;> simp

private theorem scalar_sum (n : ℕ) (f : Torus → ℝ) (x : Torus) :
    (scalarMultiplier (cubeSymbol n) f x : ℂ) =
      ∑ k ∈ frequencyCube n, mFourierCoeff (fun z => (f z : ℂ)) k * mFourier k x := by
  refine (((cube_finite n).apply_real f).kernel_sum (s := frequencyCube n) ?_ x).trans ?_
  · exact fun k hk => by simp [cubeSymbol,hk]
  exact Finset.sum_congr rfl fun k hk => by simp [cubeSymbol,hk]

private theorem scalar_inner (n : ℕ) (hf : Integrable f dx) :
    (∫ x, scalarMultiplier (cubeSymbol n) f x * f x ∂dx) =
      ∑ k ∈ frequencyCube n, ‖mFourierCoeff (fun z => (f z : ℂ)) k‖^2 := by
  let a := mFourierCoeff (fun z => (f z : ℂ))
  have h (x : Torus) :
      ((scalarMultiplier (cubeSymbol n) f x * f x : ℝ) : ℂ) =
      ∑ k ∈ frequencyCube n, a k * ((f x : ℂ) * mFourier k x) := by
    rw [Complex.ofReal_mul, scalar_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by unfold a; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [h]
  rw [integral_finsetSum _ (fun k _ => (integrable_mul_mFourier hf k).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  have hj := mFourierCoeff_eq_integral_dx (fun z => (f z : ℂ)) (-k)
  rw [neg_neg, mFourierCoeff_real_neg] at hj
  rw [← hj,Complex.sq_norm, ← Complex.mul_conj]

private theorem scalar_point (n : ℕ) (f : Torus → ℝ) (x : Torus) :
    (scalarMultiplier (cubeSymbol n) f x)^2 ≤ (frequencyCube n).card *
      ∑ k ∈ frequencyCube n, ‖mFourierCoeff (fun z => (f z : ℂ)) k‖^2 := by
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, scalar_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,norm_mFourier_apply,mul_one]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (frequencyCube n) (fun _ => (1:ℝ))
    (fun k => ‖mFourierCoeff (fun z => (f z : ℂ)) k‖)


@[expose] def squareMass (n : ℕ) (u : Slice) := ∑ k ∈ frequencyCube n, modeEnergy u k

theorem squareMass_nonneg (n : ℕ) (u : Slice) : 0 ≤ squareMass n u :=
  Finset.sum_nonneg fun _ _ => modeEnergy_nonneg _ _

theorem mass_inner (n : ℕ) (hu : Integrable u dx) :
    (∫ x, ⟪u x, project n u x⟫ ∂dx) = squareMass n u := by
  have hi (i : Axis) : Integrable (fun x => u x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hu
  have hh (i : Axis) : Integrable (fun x => project n u x i * u x i) dx :=
    (hi i).smul_of_top_right ((smooth_project n u i).memLp ⊤)
  simp_rw [fun x => real_inner_comm (project n u x) (u x)]
  simp only [PiLp.inner_apply,Real.inner_apply,squareMass,modeEnergy]
  rw [integral_finsetSum _ (fun i _ => hh i),Finset.sum_comm (s:=frequencyCube n)]
  exact Finset.sum_congr rfl fun i _ => scalar_inner n (hi i)

theorem mass_project (n : ℕ) (u : Slice) :
    (∫ x, ‖project n u x‖^2 ∂dx) = squareMass n u := by
  have hs := hasSum_modeEnergy ((smooth_project n u).memLp 2)
  rw [← hs.tsum_eq, tsum_eq_sum (s:= frequencyCube n)]
  · exact Finset.sum_congr rfl fun k hk => by rw [modeEnergy, coeff_project,ite_eq_left hk]; rfl
  · exact fun k hk => by simp [modeEnergy,coeff_project,hk]

private theorem mass_point (n : ℕ) (u : Slice) (x : Torus) :
    ‖project n u x‖^2 ≤ (frequencyCube n).card * squareMass n u := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,squareMass,modeEnergy]
  rw [Finset.sum_comm (s:=frequencyCube n), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => scalar_point n (fun y => u y i) x


theorem project_L2 (n : ℕ) (u : Slice) :
    (eLpNorm (project n u) 2 dx).toReal = √(squareMass n u) := by
  have h := lp_rpow_eq_integral (by norm_num : (0:ℝ) < 2)
    ((smooth_project n u).memLp (ENNReal.ofReal 2))
  simp only [ENNReal.ofReal_ofNat,Real.rpow_ofNat,mass_project] at h
  rw [← h, Real.sqrt_sq ENNReal.toReal_nonneg]

private theorem project_sup (n : ℕ) (u : Slice) (x : Torus) :
    ‖project n u x‖ ≤ √((frequencyCube n).card:ℝ) * √(squareMass n u) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le (mass_point n u x)

end CriticalNS.Regularity

end Shard_RegularityProject

section Shard_RegularityBand

/-! Finite Fourier projections on the unit 3-torus. The frequency cube contains `(2n + 1)³` modes,
and the `Lᵖ`-to-`L²` Bernstein loss is precisely `(2n + 1)³` to the power `1/p - 1/2`. -/
namespace CriticalNS.Regularity

open CriticalNS.Fourier MeasureTheory Filter
open scoped Real RealInnerProductSpace ENNReal Topology

variable {u v : Slice} {p q : ℝ}

theorem integral_inner_le (hpq : Real.HolderConjugate p q)
    (hu : MemLp u (ENNReal.ofReal p) dx) (hv : MemLp v (ENNReal.ofReal q) dx) :
    |∫ x, ⟪u x, v x⟫ ∂dx| ≤
      (eLpNorm u (ENNReal.ofReal p) dx).toReal * (eLpNorm v (ENNReal.ofReal q) dx).toReal := by
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ENNReal.holderConjugate_iff.mpr hpq.inv_add_inv_ennreal
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := dx) hpq
    (f := fun x => ‖u x‖) (g := fun x => ‖v x‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hu.norm hv.norm
  rw [← lp_rpow_eq_integral hpq.pos hu, ← lp_rpow_eq_integral hpq.symm.pos hv,
    one_div,one_div,Real.rpow_rpow_inv ENNReal.toReal_nonneg hpq.ne_zero,
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hpq.symm.ne_zero] at hh
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (hu.norm.integrable_mul hv.norm)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)).trans hh

@[expose] def loss (p : ℝ) := 3 * (1/p-1/2)

private theorem loss_nonneg (hp : 0 < p) (hp' : p ≤ 2) : 0 ≤ loss p :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le hp hp'))

private theorem factor_eq (n : ℕ) (hpq : Real.HolderConjugate p q) :
    (√((frequencyCube n).card:ℝ))^(1-2/q) = (2*(n:ℝ)+1)^loss p := by
  have h : 3 * ((1/2:ℝ) * (1-2/q)) = loss p := by
    rw [loss,one_div p,div_eq_mul_inv 2 q]
    linarith only [hpq.inv_add_inv_eq_one]
  rw [card_frequencyCube,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,h]

private theorem project_Lq (n : ℕ) (hpq : Real.HolderConjugate p q) (hp : p ≤ 2) (u : Slice) :
    (eLpNorm (project n u) (ENNReal.ofReal q) dx).toReal ≤
      (2*(n:ℝ)+1)^loss p * √(squareMass n u) := by
  have hq : 2 ≤ q := by
    rw [hpq.conjugate_eq,le_div_iff₀ hpq.sub_one_pos]
    linarith
  have hs := (smooth_project n u).memLp
  have ht : (eLpNorm (project n u) (ENNReal.ofReal 2) dx).toReal ≤ √(squareMass n u) := by
    rw [ENNReal.ofReal_ofNat, project_L2]
  refine (lp_interpolate zero_lt_two hq (hs _) (Real.sqrt_nonneg _) (by positivity)
    ht (Eventually.of_forall (project_sup n u)) (hs _)).trans_eq ?_
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), factor_eq n hpq,
    mul_left_comm,← Real.rpow_add_of_nonneg (Real.sqrt_nonneg _)
      (div_nonneg zero_le_two hpq.symm.nonneg)
      (sub_nonneg.mpr ((div_le_one hpq.symm.pos).mpr hq)),add_sub_cancel,Real.rpow_one]

private theorem project_Lp_L2 (n : ℕ) (hp : 1 < p) (hp' : p ≤ 2)
    (hu : MemLp u (ENNReal.ofReal p) dx) :
    √(squareMass n u) ≤
      (2*(n:ℝ)+1)^loss p * (eLpNorm u (ENNReal.ofReal p) dx).toReal := by
  have hq : Real.HolderConjugate p (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hm := squareMass_nonneg n u
  rcases hm.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero]
    positivity
  have hh := integral_inner_le hq hu ((smooth_project n u).memLp _)
  rw [mass_inner n (hu.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)),
    abs_of_nonneg hm] at hh
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h)
  rw [← sq, Real.sq_sqrt hm, mul_assoc, mul_left_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (project_Lq n hq hp' u) ENNReal.toReal_nonneg)

end CriticalNS.Regularity

end Shard_RegularityBand

section Shard_RegularityModes

/-! Projected energy and high-frequency bounds for weak gradients assuming only a uniform `Lᵖ` ball bound. -/
namespace CriticalNS.Regularity

open CriticalNS.Fourier MeasureTheory Filter
open scoped Real RealInnerProductSpace ENNReal

variable {u v : Slice} {p q s M : ℝ} {n : ℕ} {k : Axis → ℤ}

@[expose] def gradientControl (p M : ℝ) (u : Slice) : Prop :=
  ∀ j : Axis, ∃ v : Slice, WeakPartial j u v ∧ MemLp v (ENNReal.ofReal p) dx ∧
    (eLpNorm v (ENNReal.ofReal p) dx).toReal ≤ M

private theorem derivative_mass (n : ℕ) (hu : Integrable u dx) (hv : Integrable v dx)
    {j : Axis} (h : WeakPartial j u v) :
    (∑ k ∈ frequencyCube n, (2*π*(k j:ℝ))^2 * modeEnergy u k) = squareMass n v := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [modeEnergy, Finset.mul_sum,sliceCoeff,mFourierCoeff_weakPartial hu hv h,
    norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I,mul_one,Complex.norm_intCast,mul_pow,sq_abs]

private theorem gradient_mass (n : ℕ) (hu : Integrable u dx) (hp : 1 < p) (hp' : p ≤ 2)
    (h : gradientControl p M u) :
    (∑ k ∈ frequencyCube n, frequencySquare k * modeEnergy u k) ≤
      3 * ((2*(n:ℝ)+1)^loss p * M)^2 := by
  simp only [frequencySquare,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => ((2*(n:ℝ)+1)^loss p * M)^2) ?_).trans_eq ?_
  · intro j _
    obtain ⟨v,hv,hm,hM⟩ := h j
    rw [derivative_mass n hu (hm.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)) hv]
    have ht := (project_Lp_L2 n hp hp' hm).trans (mul_le_mul_of_nonneg_left hM (by positivity))
    exact (Real.sq_sqrt (squareMass_nonneg n v)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2)
  · simp [Axis]

@[expose] def mode (s : ℝ) (u : Slice) (k : Axis → ℤ) :=
  (1 + frequencySquare k)^s * modeEnergy u k

theorem mode_nonneg (s : ℝ) (u : Slice) (k : Axis → ℤ) : 0 ≤ mode s u k :=
  mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (frequencySquare_nonneg k)) _)
    (modeEnergy_nonneg _ _)

private theorem frequency_le (hk : k ∈ frequencyCube n) :
    frequencySquare k ≤ (2*π)^2 * (3*(n:ℝ)^2) := by
  rw [frequencySquare_eq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (Finset.sum_le_sum (g := fun _ => (n:ℝ)^2) ?_).trans_eq ?_
  · intro j _
    have hj := (norm_le_pi_norm k j).trans (mem_frequencyCube.mp hk)
    rw [Int.norm_eq_abs] at hj
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hj 2)
  · simp [Axis]


@[expose] def highFactor (s : ℝ) := (1+((2*π)^2)⁻¹)^s * ((2*π)^2)^(s-1)

private theorem highFactor_pos (s : ℝ) : 0 < highFactor s := by unfold highFactor; positivity

private theorem mode_low (hs : 0 ≤ s) (hk : k ∈ frequencyCube n) (u : Slice) :
    mode s u k ≤ (1+(2*π)^2 * (3*(n:ℝ)^2))^s * modeEnergy u k :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (add_nonneg zero_le_one (frequencySquare_nonneg _))
    (add_le_add le_rfl (frequency_le hk)) hs) (modeEnergy_nonneg _ _)

private theorem mode_high (hs : 0 ≤ s) (hs' : s ≤ 1) (hn : 1 ≤ n)
    (hk : k ∉ frequencyCube n) (u : Slice) :
    mode s u k ≤ highFactor s * (n:ℝ)^(2*(s-1)) * (frequencySquare k * modeEnergy u k) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (2*π)^2 := by positivity
  have h₁ : (2*π)^2 * (n:ℝ)^2 ≤ frequencySquare k := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (not_le.mp (mt mem_frequencyCube.mpr hk)).le (by positivity)) 2).trans
        (frequencySquare_lower k)
  have h₂ := (le_mul_of_one_le_right h₀.le (one_le_pow₀ hn')).trans h₁
  have h₃ := h₀.trans_le h₂
  have hinv := one_div_le_one_div_of_le h₀ h₂
  simp only [one_div] at hinv
  have h₄ := Real.rpow_le_rpow (by positivity : 0 ≤ 1+(frequencySquare k)⁻¹)
    (add_le_add le_rfl hinv) hs
  have h₅ := Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (sub_nonpos.mpr hs')
  have h₆ := mul_le_mul h₄ h₅ (by positivity) (by positivity)
  have hpow : (n:ℝ)^(2*(s-1)) = ((n:ℝ)^2)^(s-1) := by
    simpa using Real.rpow_natCast_mul (Nat.cast_nonneg n) 2 (s-1)
  rw [mode,← mul_assoc,highFactor,mul_assoc _ (((2*π)^2)^(s-1)),
    hpow,
    ←Real.mul_rpow h₀.le (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right h₆ h₃.le))
    (modeEnergy_nonneg _ _)
  apply le_of_eq
  rw [mul_assoc,Real.rpow_sub_one h₃.ne',div_mul_cancel₀ _ h₃.ne',
    ← Real.mul_rpow (by positivity) h₃.le,add_mul,one_mul,inv_mul_cancel₀ h₃.ne',add_comm]

end CriticalNS.Regularity

end Shard_RegularityModes

section Shard_RegularityControl

/-! Uniform `Lᵖ` control for time-continuous families; compact time support is used only for the
global bound, and weak derivatives may be chosen to vanish whenever the velocity does. -/
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier
open scoped ENNReal Topology Real

variable {u : Velocity} {f g v w : Slice} {p M C : ℝ} {j : Axis}

private theorem sub_lp (hf : MemLp f (ENNReal.ofReal p) dx)
    (hg : MemLp g (ENNReal.ofReal p) dx) (hp : 1 ≤ p) :
    (eLpNorm (f-g) (ENNReal.ofReal p) dx).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) dx).toReal + (eLpNorm g (ENNReal.ofReal p) dx).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal hp))

theorem integrable_test (hf : Integrable f dx) (i : Axis) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    Integrable (fun x => f x i * ψ x) dx := by
  have hi : Integrable (fun x => f x i) dx :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hf
  simp_rw [mul_comm]
  exact hi.smul_of_top_right (hψ.memLp ⊤)

theorem weak_sub (hf : Integrable f dx) (hg : Integrable g dx)
    (hv : Integrable v dx) (hw : Integrable w dx)
    (h₁ : WeakPartial j f v) (h₂ : WeakPartial j g w) :
    WeakPartial j (f-g) (v-w) := by
  intro i ψ hψ
  simp only [Pi.sub_apply,PiLp.sub_apply,sub_mul]
  rw [integral_sub (integrable_test hv i hψ) (integrable_test hw i hψ),
    integral_sub (integrable_test hf i (hψ.partialX j)) (integrable_test hg i (hψ.partialX j)),
    h₁ i ψ hψ,h₂ i ψ hψ, neg_sub_neg,neg_sub]

theorem gradientControl.sub (h : gradientControl p M f) (h' : gradientControl p C g)
    (hp : 1 ≤ p) (hf : Integrable f dx) (hg : Integrable g dx) :
    gradientControl p (M+C) (f-g) := by
  intro i
  obtain ⟨v,hv,hm,hM⟩ := h i
  obtain ⟨w,hw,hn,hC⟩ := h' i
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  exact ⟨v-w,weak_sub hf hg (hm.integrable hp') (hn.integrable hp') hv hw,
    hm.sub hn,(sub_lp hm hn hp).trans (add_le_add hM hC)⟩

theorem diff_norm_limit (h : ContinuousLp p u) (t : ℝ) :
    Tendsto (fun s => (eLpNorm (u s - u t) (ENNReal.ofReal p) dx).toReal)
      (𝓝 t) (𝓝 0) := by
  simpa only [Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.tendsto t)

private theorem continuous_norm (h : ContinuousLp p u) (hp : 1 ≤ p) :
    Continuous (fun t => (eLpNorm (u t) (ENNReal.ofReal p) dx).toReal) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let F (t : ℝ) := (h.memLp t).toLp (u t)
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    simpa only [F,dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp] using diff_norm_limit h t
  simpa only [F,Lp.norm_toLp] using hc.norm

private theorem compact_norm (h : ContinuousLp p u) (hp : 1 ≤ p)
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ S, (eLpNorm (u t) (ENNReal.ofReal p) dx).toReal ≤ M := by
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (continuous_norm h hp).continuousOn
  exact ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),fun t ht =>
    (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))⟩

theorem compact_control (h : ContinuousW1p p u) (hp : 1 ≤ p)
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ S, gradientControl p M (u t) := by
  choose v hv hg using h.weak_partials
  choose M hM hb using fun j => compact_norm (hv j) hp hS
  let A := Finset.univ.sup' Finset.univ_nonempty M
  have hm (j : Axis) : M j ≤ A :=
    Finset.le_sup' M (Finset.mem_univ j)
  exact ⟨A,(hM 0).trans_le (hm 0),fun t ht i =>
    ⟨v i t,hg i t,(hv i).memLp t,(hb i t ht).trans (hm i)⟩⟩

end CriticalNS.Regularity

end Shard_RegularityControl

section Shard_RegularityCubes

/-! Exact geometric tail bound for nonnegative frequency sums outside a cube, yielding
`C n^(-a) / (1 - 2^(-a))`. -/
namespace CriticalNS.Regularity

open CriticalNS.Fourier Filter MeasureTheory
open scoped Real Topology

variable {f : (Axis → ℤ) → ℝ} {n : ℕ} {a C : ℝ}

private theorem cube_exhaust (hn : 1 ≤ n) (s : Finset (Axis → ℤ)) :
    ∃ j : ℕ, s ⊆ frequencyCube (2^j*n) := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ k ∈ s, ‖k‖ ≤ (j:ℝ) :=
    (eventually_all_finset s).mpr fun k _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨j,hj⟩ := h.exists
  exact ⟨j,fun k hk => mem_frequencyCube.mpr
    ((hj k hk).trans (Nat.cast_le.mpr (j.lt_two_pow_self.le.trans
      (le_mul_of_one_le_right (Nat.zero_le _) hn))))⟩

@[expose] def tailCost (a C : ℝ) := C/(1-(2:ℝ)^(-a))

private theorem tailCost_nonneg (ha : 0 < a) (hC : 0 ≤ C) : 0 ≤ tailCost a C :=
  div_nonneg hC (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr ha.le)))

private theorem tailCost_step (ha : 0 < a) (C : ℝ) (n : ℕ) :
    tailCost a C * (n:ℝ)^(-a) =
      C * (n:ℝ)^(-a) + tailCost a C * ((2*n:ℕ):ℝ)^(-a) := by
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ)<2) (neg_neg_of_pos ha))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg n),tailCost]
  field_simp
  ring

private theorem cube_geometric (hf : ∀ k, 0 ≤ f k) (ha : 0 < a) (hC : 0 ≤ C)
    (hs : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ frequencyCube (2*n) \ frequencyCube n, f k) ≤ C*(n:ℝ)^(-a))
    (hn : 1 ≤ n) :
    Summable f ∧ ∑' k, f k ≤ (∑ k ∈ frequencyCube n, f k) + tailCost a C * (n:ℝ)^(-a) := by
  let W (m : ℕ) := (∑ k ∈ frequencyCube m, f k) + tailCost a C * (m:ℝ)^(-a)
  have step (m : ℕ) (hm : 1 ≤ m) : W (2*m) ≤ W m := by
    have hm' := frequencyCube_mono (by omega : m ≤ 2*m)
    have h := hs m hm
    unfold W
    rw [← Finset.sum_sdiff hm',tailCost_step ha C m]
    linarith
  have bound (j : ℕ) : W (2^j*n) ≤ W n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (step _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by decide)) hn)).trans ih
  have hb (s : Finset (Axis → ℤ)) : ∑ k ∈ s, f k ≤ W n := by
    obtain ⟨j,hj⟩ := cube_exhaust hn s
    refine (Finset.sum_le_sum_of_subset_of_nonneg hj (fun k _ _ => hf k)).trans ?_
    exact (le_add_of_nonneg_right (mul_nonneg (tailCost_nonneg ha hC)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans (bound j)
  exact ⟨summable_of_sum_le hf hb,Real.tsum_le_of_sum_le hf hb⟩


@[expose] def decay (p s : ℝ) := 2*(1-s-loss p)

@[expose] def shellCost (p s M : ℝ) := highFactor s * (3 * ((5:ℝ)^loss p * M)^2)

private theorem shellCost_nonneg (p s M : ℝ) : 0 ≤ shellCost p s M :=
  mul_nonneg (highFactor_pos _).le (mul_nonneg (by norm_num) (sq_nonneg _))

variable {p s M : ℝ} {u : Slice}

private theorem shell_exact (hs : 0 ≤ s) (hs' : s ≤ 1) (hn : 1 ≤ n)
    (hu : Integrable u dx) (hp : 1 < p) (hp' : p ≤ 2) (h : gradientControl p M u) :
    (∑ k ∈ frequencyCube (2*n) \ frequencyCube n, mode s u k) ≤
       highFactor s * (n:ℝ)^(2*(s-1)) * (3 * ((4*(n:ℝ)+1)^loss p * M)^2) := by
  have ht := gradient_mass (2*n) hu hp hp' h
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (2:ℝ) 2,
    show (2:ℝ)*2 = 4 by norm_num] at ht
  refine (Finset.sum_le_sum fun k hk => mode_high hs hs' hn
    (Finset.mem_sdiff.mp hk).2 u).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ht)
    (mul_nonneg (highFactor_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun k _ _ => mul_nonneg (frequencySquare_nonneg k) (modeEnergy_nonneg _ _))

private theorem shell_bound (hs : 0 ≤ s) (hs' : s ≤ 1) (hn : 1 ≤ n)
    (hu : Integrable u dx) (hp : 1 < p) (hp' : p ≤ 2) (h : gradientControl p M u) :
    (∑ k ∈ frequencyCube (2*n) \ frequencyCube n, mode s u k) ≤
      shellCost p s M * (n:ℝ)^(-decay p s) := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hy := zero_lt_one.trans_le hx
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans (h 0).choose_spec.2.2
  have hn₀ := highFactor_pos s
  refine (shell_exact hs hs' hn hu hp hp' h).trans ?_
  have ht := Real.rpow_le_rpow (by positivity)
    (show 4*(n:ℝ)+1 ≤ 5*(n:ℝ) by linarith) (loss_nonneg (zero_lt_one.trans hp) hp')
  rw [Real.mul_rpow (by norm_num) hy.le] at ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht hM) 2)
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity)).trans_eq ?_
  rw [shellCost, show -decay p s = 2*(s-1) + (loss p+loss p) by unfold decay;ring,
    Real.rpow_add hy,Real.rpow_add hy]
  ring

theorem mode_bound (hs : 0 ≤ s) (ha : 0 < decay p s) (hn : 1 ≤ n)
    (hu : Integrable u dx) (hp : 1 < p) (hp' : p ≤ 2) (h : gradientControl p M u) :
    Summable (mode s u) ∧ ∑' k, mode s u k ≤
      (∑ k ∈ frequencyCube n, mode s u k) +
      tailCost (decay p s) (shellCost p s M) * (n:ℝ)^(-decay p s) := by
  have hs' : s ≤ 1 := by
    unfold decay at ha
    linarith [loss_nonneg (zero_lt_one.trans hp) hp']
  exact cube_geometric (mode_nonneg s u) ha (shellCost_nonneg p s M)
    (fun _ hn' => shell_bound hs hs' hn' hu hp hp' h) hn

theorem hasSum_L2 (hu : MemLp u 2 dx) :
    HasSum (modeEnergy u) ((eLpNorm u 2 dx).toReal^2) := by
  have h₂ : MemLp u (ENNReal.ofReal 2) dx := by simpa using hu
  have hh := lp_rpow_eq_integral (by norm_num : (0:ℝ)<2) h₂
  simp only [ENNReal.ofReal_ofNat,Real.rpow_ofNat] at hh
  rw [hh]
  exact hasSum_modeEnergy hu

theorem mode_low_sum (hs : 0 ≤ s) (hu : MemLp u 2 dx) (n : ℕ) :
    (∑ k ∈ frequencyCube n, mode s u k) ≤
      (1+(2*π)^2 * (3*(n:ℝ)^2))^s * (eLpNorm u 2 dx).toReal^2 := by
  refine (Finset.sum_le_sum fun k hk => mode_low hs hk u).trans ?_
  rw [← Finset.mul_sum]
  have ht := hasSum_L2 hu
  exact mul_le_mul_of_nonneg_left ((ht.summable.sum_le_tsum _
    (fun k _ => modeEnergy_nonneg _ _)).trans_eq ht.tsum_eq) (by positivity)

end CriticalNS.Regularity

end Shard_RegularityCubes

section Shard_RegularityTest

/-! Tensor-product spacetime testing, recovering the pointwise-in-time divergence-free condition by continuity. -/
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier Set
open scoped ENNReal Topology Real RealInnerProductSpace ContDiff

variable {u : Velocity} {f g w : Slice} {ψ : ℝ → ℝ} {a : Torus → ℝ}

@[expose] def pair (f w : Slice) : ℝ := ∫ x, ⟪f x,w x⟫ ∂dx

theorem inner_coords (f w : Vec) : ⟪f,w⟫ = ∑ i : Axis, f i * w i := by
  simp only [PiLp.inner_apply,Real.inner_apply]

theorem integrable_pair (hf : Integrable f dx) (hw : SmoothSlice w) :
    Integrable (fun x => ⟪f x,w x⟫) dx := by
  simp_rw [inner_coords]
  exact integrable_finsetSum _ fun i _ => integrable_test hf i (hw i)

theorem pair_sum (hf : Integrable f dx) (hw : SmoothSlice w) :
    pair f w = ∑ i, ∫ x, f x i * w x i ∂dx := by
  unfold pair
  simp_rw [inner_coords]
  exact integral_finsetSum _ fun i _ => integrable_test hf i (hw i)

theorem pair_sub (hf : Integrable f dx) (hg : Integrable g dx) (hw : SmoothSlice w) :
    pair (f-g) w = pair f w - pair g w := by
  unfold pair
  simp_rw [Pi.sub_apply,inner_sub_left]
  exact integral_sub (integrable_pair hf hw) (integrable_pair hg hw)

theorem test_solenoidal (ψ : ℝ → ℝ) (hw : SmoothSlice w) (hd : divergenceX w = 0) :
    SolenoidalTest (fun t x => ψ t • w x) := by
  intro t x
  simp only [PiLp.smul_apply,smul_eq_mul,partialX_const_mul (hw _),← Finset.mul_sum]
  change ψ t * divergenceX w x = 0
  rw [hd,Pi.zero_apply,mul_zero]

theorem solenoidal_multiplier {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hf : Integrable f dx) (hd : ∀ b : Torus → ℝ, SmoothScalar b → pair f (gradientX b) = 0) :
    divergenceX (vectorMultiplier m f) = 0 := by
  funext x
  let b (y : Torus) := kernelTest m x 0 y 0
  have hb : SmoothScalar b := hm.smooth_kernelTest x 0 0
  have hder (i : Axis) (y : Torus) : partialX i b y = -kernel (derivSymbol i m) (x-y) := by
    change partialSlice i (kernelTest m x 0) y 0 = _
    rw [hm.partial_kernelTest]
    simp [kernelTest]
  rw [Pi.zero_apply,← neg_zero,← hd b hb,pair_sum hf (smooth_gradientX hb),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change partialSlice i (vectorMultiplier m f) x i = -(∫ y, f y i * partialX i b y ∂dx)
  rw [hm.partialSlice_vector,vectorMultiplier_apply,
    (hm.deriv i).scalar_eq_integral (integrable_coord hf i),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [hder,mul_neg,neg_neg,mul_comm])

end CriticalNS.Regularity

end Shard_RegularityTest

section Shard_SobolevContinuity

/-! Time continuity in Sobolev embeddings and exclusion of critical regularity at positive-energy times, using limits in the subspace topology of arbitrary time sets. -/
namespace CriticalNS.Sobolev

open CriticalNS.Distribution MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {J : Set ℝ} {u : Velocity} {p : ℝ}

private theorem strongOn_embedding (hp : 1 ≤ p) (ht : p < 3)
    (hu : StrongOn dx J u (ENNReal.ofReal p))
    (hg : ∀ j, ∃ g : Velocity, StrongOn dx J g (ENNReal.ofReal p) ∧
      ∀ t ∈ J, WeakPartial j (u t) (g t)) :
    StrongOn dx J u (ENNReal.ofReal (3*p/(3-p))) := by
  choose g hgm hgd using hg
  refine ⟨fun t h => embedded_memLp (g := fun j => g j t) hp ht (hu.1 t h)
    (fun j => (hgm j).1 t h) (fun j => hgd j t h), ?_⟩
  intro t h
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hsum : Tendsto (fun s => ∑ j, eLpNorm (g j s - g j t) (ENNReal.ofReal p) dx)
      (𝓝[J] t) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset Axis) (fun j _ => (hgm j).2 t h)
  have hl := (hu.2 t h).add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (p/(3-p)))
    hsum (.inr ENNReal.ofReal_ne_top))
  simp only [mul_zero, add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine embedding (g := fun j => g j s - g j t) hp ht ((hu.1 s hs).sub (hu.1 t h))
    (fun j => ((hgm j).1 s hs).sub ((hgm j).1 t h)) fun j => ?_
  exact Regularity.weak_sub ((hu.1 s hs).integrable hp') ((hu.1 t h).integrable hp')
    (((hgm j).1 s hs).integrable hp') (((hgm j).1 t h).integrable hp')
    (hgd j s hs) (hgd j t h)

private theorem continuous_embedding (hp : 1 ≤ p) (ht : p < 3) (hu : ContinuousW1p p u) :
    ContinuousLp (3*p/(3-p)) u := by
  have h := strongOn_embedding (J := univ) (u := u) hp ht
    ⟨fun t _ => hu.continuous_lp.memLp t,
      fun t _ => (hu.continuous_lp.tendsto t).mono_left nhdsWithin_le_nhds⟩
    (fun j => by
      obtain ⟨g, hg, hpart⟩ := hu.weak_partials j
      exact ⟨g, ⟨fun t _ => hg.memLp t, fun t _ => (hg.tendsto t).mono_left nhdsWithin_le_nhds⟩,
        fun t _ => hpart t⟩)
  exact ⟨fun t => h.1 t (mem_univ _), fun t => by simpa only [nhdsWithin_univ] using h.2 t (mem_univ _)⟩

private theorem cubic_level {v : Slice} (hv : MemLp v 3 dx) :
    WeakThreeBound v ((eLpNorm v 3 dx).toReal ^ 3) := by
  intro r hr
  simpa only [superlevel, ENNReal.ofReal_ofNat, Real.rpow_ofNat] using
    Tail.strict_level (p := 3) (f := v) (μ := dx) (by norm_num) hr (by simpa using hv)

theorem strongOn_weakThree (hu : StrongOn dx J u 3) : ContinuousWeakThreeOn J u := by
  refine ⟨fun t ht => ⟨(hu.1 t ht).aestronglyMeasurable, _, cubic_level (hu.1 t ht)⟩,
    fun t ht ε hε => ?_⟩
  have hl := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.2 t ht)).pow 3
  simp only [Function.comp_def, ENNReal.toReal_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with s h hs
  intro r hr
  exact (cubic_level ((hu.1 s hs).sub (hu.1 t ht)) r hr).trans (le_of_lt h)

theorem endpoint (hu : StrongOn dx J u (3/2))
    (hg : ∀ j, ∃ g : Velocity, StrongOn dx J g (3/2) ∧ ∀ t ∈ J, WeakPartial j (u t) (g t)) :
    ContinuousWeakThreeOn J u := by
  have he : ENNReal.ofReal (3/2) = 3/2 := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [← he] at hu hg
  have hs := strongOn_embedding (p := 3/2) (by norm_num) (by norm_num) hu hg
  rw [show (3:ℝ)*(3/2)/(3-3/2)=3 by norm_num, ENNReal.ofReal_ofNat] at hs
  exact strongOn_weakThree hs

theorem continuous_three (hu : ContinuousW1p (3/2) u) : ContinuousLp 3 u := by
  simpa only [show (3:ℝ)*(3/2)/(3-3/2)=3 by norm_num] using
    continuous_embedding (by norm_num) (by norm_num) hu

theorem continuous_weakThree (hu : ContinuousLp 3 u) (J : Set ℝ) : ContinuousWeakThreeOn J u := by
  have h3 : ENNReal.ofReal 3 = 3 := by norm_num
  refine strongOn_weakThree ⟨fun t _ => by simpa only [h3] using hu.memLp t, fun t _ => ?_⟩
  have ht : Tendsto (fun s => eLpNorm (u s - u t) 3 dx) (𝓝 t) (𝓝 0) := by
    simpa only [h3] using hu.tendsto t
  exact ht.mono_left nhdsWithin_le_nhds

end CriticalNS.Sobolev

end Shard_SobolevContinuity

section Shard_RegularityFlux

/-! Combining the viscous and convective terms along a single spatial direction, with constant depending only on `‖u‖_{L^{2p}}^2` and `‖∇u‖_{L^p}`. -/
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier Set
open scoped ENNReal Topology Real RealInnerProductSpace ContDiff

variable {f g w : Slice} {p q M U N : ℝ} {j : Axis}

@[expose] def flux (f : Slice) (j : Axis) : Slice := (fun x => f x j) • f

private theorem double_holder (hp : 0 < p) : Real.HolderTriple (2*p) (2*p) p := by
  refine ⟨?_,by positivity,by positivity⟩
  field_simp
  ring

theorem flux_mem (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal (2*p)) dx) (j : Axis) :
    MemLp (flux f j) (ENNReal.ofReal p) dx := by
  let _ := (double_holder hp).ennrealOfReal
  exact (memLp_component hf j).smul hf

theorem flux_norm (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal (2*p)) dx) (j : Axis) :
    (eLpNorm (flux f j) (ENNReal.ofReal p) dx).toReal ≤
      (eLpNorm f (ENNReal.ofReal (2*p)) dx).toReal ^ 2 := by
  let _ := (double_holder hp).ennrealOfReal
  rw [sq,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hf.eLpNorm_ne_top) ?_
  apply (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2*p)) (q := ENNReal.ofReal (2*p))
    (memLp_component hf j).aestronglyMeasurable hf.aestronglyMeasurable).trans
  exact mul_le_mul_left (eLpNorm_mono (memLp_component hf j).aestronglyMeasurable fun x => PiLp.norm_apply_le (f x) j) _

@[expose] def directionalPair (f w : Slice) (j : Axis) : ℝ :=
  pair f (partialSlice j (partialSlice j w)) + pair (flux f j) (partialSlice j w)

end CriticalNS.Regularity

end Shard_RegularityFlux

section Shard_RegularityMomentum

/-! Tensor-product spacetime testing directly from the weak Navier–Stokes equation; after spatial
integration the resulting time function is integrable, avoiding joint measurability assumptions on
slice-wise weak gradients. -/
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier Set
open scoped ENNReal Topology Real RealInnerProductSpace ContDiff

variable {u : Velocity} {w : Slice} {p q M U N : ℝ} {ψ : ℝ → ℝ}

@[expose] def directionalValue (f w : Slice) (j : Axis) (x : Torus) : ℝ :=
  ⟪f x,partialSlice j (partialSlice j w) x⟫ + ⟪flux f j x,partialSlice j w x⟫

end CriticalNS.Regularity

end Shard_RegularityMomentum
