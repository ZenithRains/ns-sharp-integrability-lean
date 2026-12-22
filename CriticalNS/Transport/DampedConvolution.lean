module

public import CriticalNS.Transport.DampedFrequency
public import CriticalNS.Transport.DampedEnvelope
public import CriticalNS.Transport.DampedComparison
public import CriticalNS.Transport.KernelCompare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 从正卷积核构造单带包络

空间尺度为 r/L。由正核的慢变界直接推出非负卷积的慢变界，再生核的
逐点支配给出原速度带的上界。绝对值只进入卷积输入，避免对它求空间导数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory UnitAddTorus Rotations
open scoped Real FourierTransform

variable {L r h A B C Q a b : ℝ} {p : ℕ} {σ : (Axis → ℤ) → ℂ}
  {v : Slice} {f : Torus → ℝ}

theorem nonneg_convolution (hσ : FiniteSymbol σ) (hn : ∀ x, 0 ≤ kernel σ x)
    (hf : Integrable f dx) (hf' : ∀ x, 0 ≤ f x) (x : Torus) :
    0 ≤ scalarMultiplier σ f x := by
  rw [hσ.scalar_eq_integral hf]
  exact integral_nonneg fun y => mul_nonneg (hn _) (hf' y)

theorem slow_convolution (hσ : FiniteSymbol σ)
    (hs : ∀ x y, kernel σ y ≤ (1 + flatDist x y / h) ^ p * (A * kernel σ x))
    (hf : Integrable f dx) (hf' : ∀ x, 0 ≤ f x) (x y : Torus) :
    scalarMultiplier σ f y ≤ (1 + flatDist x y / h) ^ p * (A * scalarMultiplier σ f x) := by
  have hi (z : Torus) : Integrable (fun w => kernel σ (z-w) * f w) dx :=
    integrable_smul_convolution hσ.smooth_kernel.continuous hf z
  rw [hσ.scalar_eq_integral hf, hσ.scalar_eq_integral hf,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hi y) (((hi x).const_mul A).const_mul _) (fun z => ?_)
  have h' := hs (x-z) (y-z)
  rw [flatDist_sub] at h'
  exact (mul_le_mul_of_nonneg_right h' (hf' z)).trans_eq (by ring)

theorem low_reproduces_band (hh : 0 < h) (v : Slice) :
    vectorMultiplier (lowSymbol (h/2)) (vectorMultiplier (bandSymbol h) v) =
      vectorMultiplier (bandSymbol h) v := by
  ext x i
  rw [vectorMultiplier_apply]
  exact congrFun (reproduced_of_bound hh (by norm_num : (0 : ℝ) < 2)
    ((finite_bandSymbol hh).smooth_vector v i) (band_coord_support hh v i)) x

/-- 以原始物理速度带的模除以物理波长，再施加正核。 -/
def envelope (σ : (Axis → ℤ) → ℂ) (r : ℝ) (v : Slice) : Torus → ℝ :=
  scalarMultiplier σ (fun y => r⁻¹ * ‖v y‖)

theorem envelope_smooth (hσ : FiniteSymbol σ) (r : ℝ) (v : Slice) :
    SmoothScalar (envelope σ r v) :=
  hσ.smooth_scalar _

theorem envelope_eq (hσ : FiniteSymbol σ) (r : ℝ) (v : Slice) (y : Torus) :
    envelope σ r v y = r⁻¹ * scalarMultiplier σ (fun z => ‖v z‖) y :=
  congrFun (hσ.scalar_const_mul _ _) y

theorem envelope_nonneg (hσ : FiniteSymbol σ) (hn : ∀ x, 0 ≤ kernel σ x)
    (hr : 0 < r) (hv : Integrable v dx) (x : Torus) :
    0 ≤ envelope σ r v x :=
  nonneg_convolution hσ hn (hv.norm.const_mul r⁻¹) (fun _ => by positivity) x

theorem envelope_slow (hσ : FiniteSymbol σ) (hr : 0 < r) (hv : Integrable v dx)
    (hs : ∀ x y, kernel σ y ≤ (1 + flatDist x y / h) ^ p * (A * kernel σ x))
    (x y : Torus) :
    envelope σ r v y ≤ (1 + flatDist x y / h) ^ p * (A * envelope σ r v x) :=
  slow_convolution hσ hs (hv.norm.const_mul r⁻¹) (fun _ => by positivity) x y

theorem envelope_band (hσ : FiniteSymbol σ)
    (hs : ∀ k, Q < ‖scaledFrequency h k‖ → σ k = 0)
    (r : ℝ) (v : Slice) (k : Axis → ℤ) (hk : Q < ‖scaledFrequency h k‖) :
    mFourierCoeff (fun x => (envelope σ r v x : ℂ)) k = 0 := by
  rw [envelope, hσ.coeff_scalar, hs k hk, zero_mul]

theorem envelope_dominates (hσ : FiniteSymbol σ) (hr : 0 < r) (hh : 0 < h)
    (hlow : ∀ x, |kernel (lowSymbol (h/2)) x| ≤ C * kernel σ x)
    (v : Slice) (x : Torus) :
    ‖vectorMultiplier (bandSymbol h) v x‖ ≤
      C * (r * envelope σ r (vectorMultiplier (bandSymbol h) v) x) := by
  let w := vectorMultiplier (bandSymbol h) v
  have hw : Integrable w dx := ((finite_bandSymbol hh).smooth_vector v).integrable
  have hl := finite_lowSymbol (half_pos hh)
  have hrep : w x = ∫ y, kernel (lowSymbol (h/2)) (x-y) • w y ∂dx :=
    (congrFun (low_reproduces_band hh v) x).symm.trans (hl.vector_eq_integral hw x)
  rw [envelope_eq hσ, mul_inv_cancel_left₀ hr.ne', hσ.scalar_eq_integral hw.norm,
    ← integral_const_mul]
  change ‖w x‖ ≤ _
  rw [hrep]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_smul_convolution hl.smooth_kernel.continuous hw x).norm
      ((integrable_smul_convolution hσ.smooth_kernel.continuous hw.norm x).const_mul C) ?_)
  intro y
  simp only [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hlow _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- 物理波长 r 对应 h=r/L。再生波长 h/2 的推前因子等于 πh。 -/
theorem low_compare_scaled {W : Vec → ℝ} {c : ℝ}
    (hσ : FiniteSymbol σ) (hh : 0 < h) (hW : Integrable W)
    (ht : ∀ k, 𝓕 (fun y => (W y : ℂ)) (h • frequency k) = σ k)
    (hc : 0 < c) (hl : ∀ z, c / (1 + ‖z‖) ^ p ≤ W z) (x : Torus) :
    |kernel (lowSymbol (h/2)) x| ≤ comparisonCost p c * kernel σ x := by
  obtain ⟨hi, hF⟩ := Kernel.inverse_kernel smooth_lowProfile compactSupport_lowProfile
  refine (finite_lowSymbol (half_pos hh)).compare_scaled hσ hi hW
    (mul_pos Real.pi_pos hh) hh ?_ ht ?_ x
  · intro k
    rw [hF, show π * h = 2 * π * (h / 2) by ring]
    rfl
  · intro z
    rw [mul_div_cancel_right₀ _ hh.ne']
    exact low_dominated hc hl z

theorem envelope_mass_le (hσ : FiniteSymbol σ) (hr : 0 < r) (hv : Integrable v dx) :
    (∫ x, |envelope σ r v x| ∂dx) ≤
      (∫ x, |kernel σ x| ∂dx) * (r⁻¹ * ∫ y, ‖v y‖ ∂dx) := by
  have h := hσ.integral_abs_scalar_le (hv.norm.const_mul r⁻¹)
  simpa only [envelope, abs_mul, abs_of_pos (inv_pos.mpr hr), abs_norm, integral_const_mul] using h

theorem envelope_sup_le (hσ : FiniteSymbol σ) (hr : 0 < r) (hv : Integrable v dx)
    (hb : ∀ᵐ y ∂dx, ‖v y‖ ≤ B) (x : Torus) :
    |envelope σ r v x| ≤ (∫ z, |kernel σ z| ∂dx) * (r⁻¹ * B) := by
  refine hσ.abs_scalar_le (hv.norm.const_mul r⁻¹) ?_ x
  filter_upwards [hb] with y hy
  rw [abs_mul, abs_of_pos (inv_pos.mpr hr), abs_norm]
  exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr hr).le


/-- 包络的总质量可由零频精确读出。 -/
theorem envelope_mass (hσ : FiniteSymbol σ) (r : ℝ) (v : Slice) :
    (∫ x, envelope σ r v x ∂dx) =
      (∫ x, kernel σ x ∂dx) * (r⁻¹ * ∫ y, ‖v y‖ ∂dx) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hσ.integral_kernel, ← mFourierCoeff_zero_frequency,
    ← integral_const_mul, ← mFourierCoeff_zero_frequency]
  exact hσ.coeff_scalar _ _

/-- 包络取模在投影之前完成。每一阶空间偏导与时间仍联合连续。 -/
theorem smooth_envelope_band {v : Velocity}
    (hσ : FiniteSymbol σ) (hh : 0 < h) (r : ℝ)
    (hv : ∀ k, bandSymbol h k ≠ 0 → ∀ i, ContinuousOn
      (fun t => mFourierCoeff (fun y => (v t y i : ℂ)) k) (Icc a b)) :
    SpatiallySmooth (fun t => envelope σ r (vectorMultiplier (bandSymbol h) (v t)) ∘ wrap)
      (Icc a b) := by
  let f (t : ℝ) (x : Torus) := r⁻¹ * ‖vectorMultiplier (bandSymbol h) (v t) x‖
  have hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_vector_multiplier (finite_bandSymbol hh) hv).norm
  exact smooth_scalar_multiplier (f := f) hσ (fun k _ => continuousOn_coeff hf k)

end CriticalNS.Damped
