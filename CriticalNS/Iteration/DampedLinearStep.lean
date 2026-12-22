module

public import CriticalNS.Iteration.DampedMovingLinear
public import CriticalNS.Iteration.LocalDyadic
import Mathlib.Tactic.Positivity

/-!
# 一步内所有频带的线性误差

应力和不含频带数。力的导数项取频带计数和几何求和两条上界的最小值。
投影前后方程与每个空间点的时间微分在同一满测集上成立。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations MeasureTheory Set Filter Scale
open scoped Real ENNReal NNReal

variable {D b a c q R s α β P Q A T : ℝ} {k n : ℕ}

namespace Scale

def linearStressSeries (b R : ℝ) := 22/7 * ((√b)⁻¹ * R^(-(1/4:ℝ)))

def linearForceSeries (b R : ℝ) (k : ℕ) :=
  linearStressSeries b R / R +
    min (((k:ℝ)+1) / R) (4 * √(((√b)⁻¹ * R^(-(1/4:ℝ)))/R))

theorem linearStressSeries_nonneg (hb : 0 < b) (hR : 0 < R) : 0 ≤ linearStressSeries b R := by
  unfold linearStressSeries
  positivity

theorem linearForceSeries_nonneg (hb : 0 < b) (hR : 0 < R) (k : ℕ) :
    0 ≤ linearForceSeries b R k := by
  unfold linearForceSeries linearStressSeries
  positivity

theorem retained_linearForce (hb : 0 < b) (hR : 0 < R) (hD : 0 < D) (k : ℕ) :
    (∑ w : Bands D (wavelength D k), linearForce b R (wavelength D w)) ≤
      linearForceSeries b R k := by
  have hc : (retained D (wavelength D k)).card = k+1 :=
    (Fintype.card_coe _).symm.trans (bands_card hD k)
  rw [Finset.sum_coe_sort _ (fun i => linearForce b R (wavelength D i))]
  have hh := sum_linearForce hb hR hD (retained D (wavelength D k))
  simpa only [hc,Nat.cast_add,Nat.cast_one,linearForceSeries,linearStressSeries] using hh

theorem retained_linearStress (hb : 0 < b) (hR : 0 < R) (hD : 0 < D) (k : ℕ) :
    (∑ w : Bands D (wavelength D k), linearStress b R (wavelength D w)) ≤
      linearStressSeries b R := by
  rw [Finset.sum_coe_sort _ (fun i => linearStress b R (wavelength D i))]
  exact sum_linearStress hb hR hD _

end Scale

namespace Fourier.LinearBounds

theorem bands {U : Bands D (wavelength D k) → Slice}
    (hD : 0 < D) (hb : 0 < b) (hR : 0 < R) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (h : ∀ w : Bands D (wavelength D k), LinearBounds D s (A * linearForce b R (wavelength D w))
      (T * linearStress b R (wavelength D w)) (U w)) :
    LinearBounds D s (A * linearForceSeries b R k) (T * linearStressSeries b R) (∑ w, U w) := by
  refine (sum hD (fun w : Bands D (wavelength D k) => mul_nonneg hT
    (linearStress_pos hb hR (wavelength_pos hD w)).le) h).mono le_rfl ?_ ?_
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (retained_linearForce hb hR hD k) hA
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (retained_linearStress hb hR hD k) hT

end Fourier.LinearBounds

namespace Damped.TimeCorrection

variable {E : ℝ → ℝ} {K : ℝ≥0} {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual}
  {hD : 0 < D} {U X Y : Bands D (wavelength D k) → Velocity}

theorem linear_step (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (hX : ∀ w, BoundedPartialsOn (X w) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ w, Equivariant (physicalCurl D (U w t)))
    (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (heq : D = b/a) :
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    let ν := (√b)⁻¹
    let Z := totalVelocity D U
    let H := totalVelocity D X
    ∀ᵐ t ∂volume.restrict (Icc α β),
      LinearBounds D (layer n (R t) 17 / D)
        (linearForceFactor n c K P Q * linearForceSeries b (R t) k)
        (linearStressFactor n c K P Q * linearStressSeries b (R t))
        (m.linear D ν Z t) ∧
      m.slope Z H t - ν • physicalLaplace D (m.localInput Z t) =
        m.localInput (fun s => H s - ν • physicalLaplace D (Z s)) t + m.linear D ν Z t ∧
      m.projectedSlope Z H t - ν • physicalLaplace D (m.projected Z t) =
        m.projected (fun s => H s - ν • physicalLaplace D (Z s)) t + leray (m.linear D ν Z t) ∧
      (∀ x, HasDerivAt (fun s => m.localInput Z s x) (m.slope Z H t x) t) ∧
      (∀ x, HasDerivAt (fun s => m.projected Z s x) (m.projectedSlope Z H t x) t) := by
  subst D
  intro R m ν Z H
  have hz := h.trace_total hX
  have ha₀ := linearForceFactor_nonneg n c K P hQ
  have ht₀ := linearStressFactor_nonneg n c P K.coe_nonneg hQ
  filter_upwards [moving_linear n hE hK hc hsmall hb ha hq hδ hP hQ α β,
    h.linear_sum hX hab m ν,ae_restrict_mem measurableSet_Icc,hz.slope,
    m.linear_projected (b/a) ν hz.smooth hz.slope,(hz.localize m).derivative,
    (hz.projected hab m).derivative] with t hbd hsum ht hxt hp h₁ h₂
  refine ⟨?_,m.linear_raw (b/a) ν ht (hz.smooth t ht) hxt,hp,h₁,h₂⟩
  have hr := extendedRadius_floor hc hb ha hq E t
  have hr₀ : 0 < R t := hr.1.trans_le hr.2
  rw [hsum]
  exact LinearBounds.bands hD hb hr₀ ha₀ ht₀ fun w =>
    hbd _ (wavelength_pos hD w) (fun s => physicalCurl (b/a) (U w s)) (h.zall w ht).2 (he t ht w)

end Damped.TimeCorrection
end CriticalNS
