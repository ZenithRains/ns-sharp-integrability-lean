module

public import CriticalNS.Correction.LocalizedCut
public import CriticalNS.Correction.RadiusMass
public import CriticalNS.Iteration.InnerComponents
public import CriticalNS.Iteration.MixLocal
public import CriticalNS.Iteration.AdvectionBounds
public import CriticalNS.Iteration.LocalVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 局域化对流项的旧场数据与两类实际频带。局部质量保留能量给出的 B^(-1/2)，
全局质量和梯度只消耗拉普拉斯质量所给的 B^(1/2)。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale CriticalNS.Scheme HarmonicMean
open scoped Real

variable {D R B C d P Q : ℝ} {n : ℕ} {u v z : Slice}

def innerOldCost (C : ℝ) := √(π * 4/3 * C)
def outerOldCost (n : ℕ) (C : ℝ) := outerConstant n * √C

theorem innerOldCost_nonneg (C : ℝ) : 0 ≤ innerOldCost C := Real.sqrt_nonneg _

theorem outerOldCost_nonneg (n : ℕ) (C : ℝ) : 0 ≤ outerOldCost n C :=
  mul_nonneg (outerConstant_nonneg n) (Real.sqrt_nonneg _)

structure AdvectionBase (n : ℕ) (D R B C : ℝ) (v : Slice) : Prop where
  smooth : SmoothSlice v
  mean : (∫ x, v x ∂dx) = 0
  div : divergenceX v = 0
  mass : physicalL1 D v ≤ localVelocityCost D R * √B * R^2
  slope : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ velocityGradientCost * √B * R
  inner : localBoxMass D (R/D) v ≤ innerOldCost C * (√B)⁻¹ * R^2
  outer : ∀ x, layer n R 2 ≤ D * flatDist x 0 →
    ‖v x‖ + R * ‖spatialGradient D v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R

theorem advectionBase_of_energy (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B)
    (hc : 0 ≤ C) (hv : SmoothSlice v) (hvμ : (∫ x, v x ∂dx) = 0) (hv₀ : divergenceX v = 0)
    (hω : ∀ x, layer n R 1 / D < flatDist x 0 → curlX v x = 0)
    (hΔ : physicalL1 D (physicalLaplace D v) ≤ √B) (he : physicalEnergy D v ≤ C/B * R) :
    AdvectionBase n D R B C v := by
  have hD : 0 < D := by linarith
  have hs : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have h₁ := (layer_bounds n hR hD (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).2
  obtain ⟨hm,hg⟩ := vlocalone hD hR hs hv hvμ hv₀ (fun x hx => hω x (h₁.trans_lt hx)) hΔ
  refine ⟨hv,hvμ,hv₀,hm,hg,?_,?_⟩
  · refine (vradius hD hR hs hv.continuous (div_nonneg hc hb.le) he).trans_eq ?_
    rw [innerOldCost,← mul_div_assoc,Real.sqrt_div (by positivity),div_eq_mul_inv]
  · intro x hx
    rw [physicalEnergy_eq hD] at he
    refine (vouter_energy n hR hr hv hv₀ hω hx he).trans_eq ?_
    rw [Real.sqrt_div hc]
    simp only [outerOldCost,div_eq_mul_inv,mul_assoc]

theorem band_unprojected (hD : 0 < D) (hd : 0 < d) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : VelocityBounds D d B P Q z) :
    LocalizedBounds D d (P * bandPeak B d) (Q * bandMass B d) z where
  smooth := h.smooth
  mean := h.mean
  solenoidal := h.solenoidal
  value x := (h.value hD hd hB hP x).trans_eq (by rw [bandPeak,div_eq_mul_inv,mul_assoc])
  gradient x := (h.gradient hD hd hB hP x).trans_eq (by rw [bandPeak]; field_simp)
  mass := (le_add_of_nonneg_right (mul_nonneg hd.le (directionalMass_nonneg hD _))).trans
    (h.one_mass hD hd hQ)
  gradientMass := (integral_gradient_le D hD h.smooth).trans
    ((h.gradient_one hD hd hQ).trans_eq (by rw [bandMass]; field_simp))
  laplace := (h.laplace_one hD hd hQ).trans_eq (by rw [bandMass]; field_simp)

theorem band_localized_small (hh : LocalizedBand D R B d P Q u) (hd : 0 < d) (hdR : d ≤ R)
    (hQ : 0 ≤ Q) : LocalizedBounds D d (P * bandPeak B d) (Q * bandMass B d) u := by
  unfold LocalizedBand at hh
  rw [min_eq_left hdR] at hh
  exact hh.mono hd le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hQ)

theorem advectionBase_of_shell (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B)
    {E : ℝ → ℝ} {a c t : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hv : SmoothSlice v) (hvμ : (∫ x, v x ∂dx) = 0) (hv₀ : divergenceX v = 0)
    (hω : ∀ x, beta n * R / D < flatDist x 0 → curlX v x = 0)
    (hΔ : physicalL1 D (physicalLaplace D v) ≤ √B)
    (he : physicalEnergy D v ≤ energyTime E B a t) (hs : R = shellRadius E c B a t) :
    AdvectionBase n D R B (√(supEnergy E) / c) v := by
  refine advectionBase_of_energy n hR hr hb (by positivity) hv hvμ hv₀ ?_ hΔ ?_
  · intro x hx
    apply hω
    rw [← layer_zero]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right ((layer_strict n hR).monotone zero_le_one)
      (by linarith)) hx
  · rw [energy_radius_eq hE.nonneg hc hb,← hs] at he
    rw [div_div]
    exact he.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (le_supEnergy hE _)) (by positivity)) hR.le)

end CriticalNS.Fourier
