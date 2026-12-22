module

public import CriticalNS.Correction.RadiusMass
public import CriticalNS.Correction.LocalNumbers
public import CriticalNS.Correction.DampedPoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 球内各阶导数的物理质量

r 为单位环面半径。取 r = R/D 后，球体积恰为 (4π/3) R³。
局部估计先保留全局质量与点值乘体积的最小值，再给统一常数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart MeasureTheory Set Filter Scale
open scoped Real ENNReal

variable {D R d B P Q r s : ℝ} {u v : Slice}

namespace Fourier

def localBoxMass (D r : ℝ) (u : Slice) : ℝ :=
  ∫ x in {x | flatDist x 0 ≤ r}, ‖u x‖ ∂boxVolume D⁻¹

theorem localBoxMass_nonneg (D r : ℝ) (u : Slice) : 0 ≤ localBoxMass D r u :=
  integral_nonneg fun _ => norm_nonneg _

theorem localBoxMass_mono (hu : SmoothSlice u) (hrs : r ≤ s) :
    localBoxMass D r u ≤ localBoxMass D s u :=
  setIntegral_mono_set ((smooth_integrable_finite hu).norm.integrableOn)
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ h => le_trans h hrs)

theorem localBoxMass_le (hD : 0 < D) (hu : SmoothSlice u) (r : ℝ) :
    localBoxMass D r u ≤ physicalL1 D u := by
  rw [physicalL1_boxVolume hD]
  exact setIntegral_le_integral (smooth_integrable_finite hu).norm (.of_forall fun _ => norm_nonneg _)

theorem localBoxMass_peak (hD : 0 < D) (hR : 0 ≤ R) (hs : R/D < 1/2)
    (hu : ∀ x, ‖u x‖ ≤ P) :
    localBoxMass D (R/D) u ≤ (R^3 * (π*4/3)) * P := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (integrable_const P) (.of_forall hu)).trans_eq ?_
  rw [setIntegral_const,Scheme.box_ball hD hR hs,smul_eq_mul]

theorem localBoxMass_smul (D r c : ℝ) (u : Slice) :
    localBoxMass D r (c • u) = |c| * localBoxMass D r u := by
  simp only [localBoxMass,Pi.smul_apply,norm_smul,Real.norm_eq_abs,integral_const_mul]

theorem localBoxMass_physicalPartial (hD : 0 < D) (r : ℝ) (l : List Axis) (v : Slice) :
    localBoxMass D r (physicalPartial D l v) =
      D^3 * ((D^l.length)⁻¹ * ∫ x in {x | flatDist x 0 ≤ r}, ‖partialsSlice l v x‖ ∂dx) := by
  rw [physicalPartial,localBoxMass_smul,abs_of_pos (by positivity),localBoxMass,boxVolume,
    Measure.restrict_smul,integral_smul_measure,inv_pow,inv_inv,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_left_comm]

theorem physicalL1_le_localBoxMass (hD : 0 < D) (hu : SmoothSlice u)
    (hv : ∀ x, r < flatDist x 0 → v x = 0) (h : ∀ x, ‖v x‖ ≤ P * ‖u x‖) :
    physicalL1 D v ≤ P * localBoxMass D r u := by
  rw [physicalL1_boxVolume hD,localBoxMass,← integral_const_mul]
  have he (x) (hx : x ∉ {x : Torus | flatDist x 0 ≤ r}) : ‖v x‖ = 0 := by
    rw [hv x (lt_of_not_ge hx),norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (((smooth_integrable_finite hu).norm).const_mul P) (.of_forall h)

end Fourier

namespace Damped

theorem physicalPartial_le_jetMass (D : ℝ) (hd : 0 ≤ d) (u : Slice)
    {k : ℕ} (l : List Axis) (hl : l.length ≤ k) (x : Torus) :
    d^l.length * ‖physicalPartial D l u x‖ ≤
      jetMass (d/D) k (fun i => partialsSlice i u) x := by
  unfold jetMass
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => norm_nonneg _) (mem_words.mpr hl))
  rw [physicalPartial,Pi.smul_apply,div_pow,div_eq_mul_inv,mul_smul,norm_smul (d^l.length),
    Real.norm_of_nonneg (pow_nonneg hd _)]

namespace VelocityBounds

theorem physicalPartial_point (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (l : List Axis) (hl : l.length ≤ 2) (x : Torus) :
    ‖physicalPartial D l u x‖ ≤ P * bandPeak B d / d^l.length := by
  have ht := τ_pos hB
  rw [le_div_iff₀ (by positivity),mul_comm,bandPeak,div_eq_mul_inv,← mul_assoc]
  exact (physicalPartial_le_jetMass D hd.le u l hl x).trans
    (jetMass_le_top hD hd.le h.smooth (by positivity) h.top x)

theorem physicalPartial_mass (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hQ : 0 ≤ Q) (l : List Axis) (hl : l.length ≤ 2) :
    physicalL1 D (physicalPartial D l u) ≤ Q * bandMass B d / d^l.length := by
  have hs := sigma_pos hd
  have hj := h.one
  rw [jetMass_box hD hd.le h.smooth,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hj
  rw [le_div_iff₀ (by positivity),mul_comm,physicalL1_boxVolume hD,← integral_const_mul]
  exact (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (by positivity) (norm_nonneg _))
    ((continuous_jetMass h.smooth (d/D) 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall (physicalPartial_le_jetMass D hd.le u l hl))).trans hj

theorem localBox_exact (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R/D < 1/2)
    (l : List Axis) (hl : l.length ≤ 2) :
    localBoxMass D (R/D) (physicalPartial D l u) ≤
      min (Q * bandMass B d) (π*4/3*P * (R^3 * bandPeak B d)) / d^l.length := by
  rw [le_div_iff₀ (by positivity)]
  refine le_min ?_ ?_
  · exact (le_div_iff₀ (by positivity)).mp ((localBoxMass_le hD
      ((smooth_partialsSlice h.smooth l).smul _) _).trans (h.physicalPartial_mass hD hd hQ l hl))
  refine (le_div_iff₀ (by positivity)).mp ?_
  exact (localBoxMass_peak hD hR.le hs (h.physicalPartial_point hD hd hB hP l hl)).trans_eq
    (by ring)

theorem localBox (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R/D < 1/2)
    (l : List Axis) (hl : l.length ≤ 2) :
    localBoxMass D (R/D) (physicalPartial D l u) ≤
      max Q (π*4/3*P) * localMass B R d / d^l.length := by
  refine (h.localBox_exact hD hd hB hP hQ hR hs l hl).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [localMass,mul_min_of_nonneg _ _ (le_max_of_le_left hQ)]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) (bandMass_pos hB hd).le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) (bandPeak_pos hB hd).le))

end VelocityBounds
end Damped
end CriticalNS
