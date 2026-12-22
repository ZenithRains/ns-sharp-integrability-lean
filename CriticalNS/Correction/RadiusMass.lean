module

public import CriticalNS.Correction.HarmonicOuter
public import CriticalNS.Correction.DampedEnergy
public import CriticalNS.Correction.RadiusWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旧速度的内球质量。先对任意集合保留真实体积，再代入三维球体积和本时刻能量。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Metric
open scoped ENNReal
variable {D R b a c t : ℝ} {u : Slice} {E : ℝ → ℝ}

theorem mass_by_energy {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → V} (hf : MemLp f 2 μ) (s : Set X) :
    (∫ x in s, ‖f x‖ ∂μ) ≤
      Real.sqrt (μ.real s) * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h1 : MemLp (fun _ : X => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict s) :=
    memLp_const 1
  have hg : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) (μ.restrict s) := by
    simpa using hf.norm.restrict s
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict s) hpq
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun x => norm_nonneg (f x))
    h1 hg
  have hstep1 : (∫ x in s, ‖f x‖ ∂μ) ≤
      Real.sqrt (μ.real s) * Real.sqrt (∫ x in s, ‖f x‖ ^ 2 ∂μ) := by
    simpa [Real.sqrt_eq_rpow] using hholder
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    simpa using hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hle : (∫ x in s, ‖f x‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)
  exact hstep1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _))

theorem box_ball (hD : 0 < D) (hR : 0 ≤ R) (hs : R / D < 1/2) (x : Torus) :
    (boxVolume D⁻¹).real {z | flatDist z x ≤ R / D} = R^3 * (π * 4 / 3) := by
  rw [boxVolume,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),
    flatBall_volume_eq x hs,Measure.addHaar_real_closedBall volume _ (div_nonneg hR hD.le),
    finrank_euclideanSpace_fin,Hill.ball_volume]
  field_simp

theorem energy_radius_eq (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (a t : ℝ) :
    energyTime E b a t = √(E (timeUnit b (a/b)*t)) / (c*b) * shellRadius E c b a t := by
  rw [energyTime,shellRadius,div_mul_eq_mul_div,← mul_assoc,
    mul_comm _ (c * _),mul_assoc,← sq,Real.sq_sqrt (he _)]
  by_cases ha : a = 0
  · simp [ha]
  field_simp

theorem physicalEnergy_eq (hD : 0 < D) (u : Slice) :
    physicalEnergy D u = D^3 * ∫ z, ‖u z‖^2 ∂dx := by
  rw [physicalEnergy,integral_boxVolume (inv_pos.mpr hD),inv_pow,inv_inv]

theorem vradius {A : ℝ} (hD : 0 < D) (hR : 0 < R) (hs : R/D < 1/2)
    (hu : Continuous u) (hA : 0 ≤ A) (he : physicalEnergy D u ≤ A * R) :
    (∫ z in {z | flatDist z 0 ≤ R/D}, ‖u z‖ ∂boxVolume D⁻¹) ≤
      √(π * 4 / 3 * A) * R^2 := by
  have h := mass_by_energy (μ := boxVolume D⁻¹)
    (hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    {z | flatDist z 0 ≤ R/D}
  rw [box_ball hD hR.le hs] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← Real.sqrt_mul (by positivity),show R^3 * (π*4/3) * (A*R) = π*4/3*A*(R^2)^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (sq_nonneg _)]


open HarmonicMean Radial

theorem harmonic_weight_loss {m z C H : ℝ} (hm : 0 ≤ m) (hz : 0 < z)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (h : z⁻¹ ≤ 160 * m^2) :
    (C + z⁻¹ * H) / √(z ^ 3) ≤
      C * √160 ^ 3 * m^3 + H * √160 ^ 5 * m^5 := by
  have hs : (√(z^3))⁻¹ ≤ (√160 * m)^3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [inv_pow,Real.sq_sqrt (by positivity),← inv_pow,pow_right_comm,
      mul_pow,Real.sq_sqrt (by norm_num)]
    exact pow_le_pow_left₀ (by positivity) h 3
  rw [div_eq_mul_inv]
  refine (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hh))
    hs (by positivity) (by positivity)).trans_eq ?_
  have he : √160 ^ 5 = 160 * √160 ^ 3 := by
    rw [show (5:ℕ) = 2 + 3 by decide,pow_add,Real.sq_sqrt (by norm_num)]
  rw [he]
  ring

theorem outerConstant_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    outerConstant n ≤ profileL2 weight * √160 ^ 3 * m N n ^ 3 +
      gradL2 weight * √160 ^ 5 * m N n ^ 5 :=
  harmonic_weight_loss (m_nonneg N n) (zeta_pos n) (profileL2_nonneg _)
    (gradL2_nonneg _) (inv_zeta_le hN n)

theorem radius_both (n : ℕ) (hE : LipEnergy E) (hc : 0 < c) (hb : 0 < b)
    (hD : 0 < D) (hR : 0 < R) (hs : R ≤ D/40)
    (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (hω : ∀ z, beta n * R / D < flatDist z 0 → curlX u z = 0)
    (he : physicalEnergy D u ≤ energyTime E b a t)
    (hr : R = shellRadius E c b a t) :
    let A := √(E (timeUnit b (a/b)*t)) / (c*b)
    (∫ z in {z | flatDist z 0 ≤ R/D}, ‖u z‖ ∂boxVolume D⁻¹) ≤ √(π * 4 / 3 * A) * R^2 ∧
      ∀ x, layer n R 2 ≤ D * flatDist x 0 →
        ‖u x‖ + R * ‖spatialGradient D u x‖ ≤ outerConstant n * √A / R := by
  rw [energy_radius_eq hE.nonneg hc hb,← hr] at he
  have hs' : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  refine ⟨vradius hD hR hs' hu.continuous (by positivity) he,fun x hx => ?_⟩
  rw [physicalEnergy_eq hD] at he
  refine vouter_energy n hR hs hu hd (fun z hz => hω z (lt_of_le_of_lt ?_ hz)) hx he
  rw [← layer_zero]
  exact div_le_div_of_nonneg_right ((layer_strict n hR).monotone zero_le_one) hD.le


end CriticalNS.Scheme
