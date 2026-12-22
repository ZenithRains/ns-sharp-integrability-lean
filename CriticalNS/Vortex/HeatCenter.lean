module

public import CriticalNS.Vortex.FiniteOptions
public import CriticalNS.Vortex.DampedResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对原分布中心化之后，有限选项在任意热龄的带限势上仍精确中心化。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {G : ι → Residual}
  {D r d : ℝ}

theorem weighted_symbol {m : Freq → ℂ} (hm : FiniteSymbol m) (p : ι → ℝ) (G : ι → Residual) :
    hm.residual (∑ i, p i • G i) = ∑ i, p i • hm.residual (G i) := by
  funext x
  ext j
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  rw [Finset.sum_apply]
  change _ = L (∑ i, _)
  rw [map_sum]
  simp only [hm.residual_apply,LinearMap.sum_apply,LinearMap.smul_apply,Pi.smul_apply,map_smul]
  rfl

theorem weighted_band (hd : 0 < d) (hD : 0 < D) (p : ι → ℝ) (G : ι → Residual) :
    residualBand hd hD (∑ i, p i • G i) = ∑ i, p i • residualBand hd hD (G i) := by
  simp only [residualBand,FiniteSymbol.physicalResidual,weighted_symbol,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem weighted_potential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ)
    (p : ι → ℝ) (hf : ∀ i, forceNorm (G i) ≠ ⊤) :
    residualPotential hd hD ν (∑ i, p i • G i) t =
      ∑ i, p i • residualPotential hd hD ν (G i) t := by
  have hm := finite_heatBandSymbol hd hD ν t
  have hs (i) := hm.smooth_residual_of_force (heatBandSymbol_zero _ _ _ _) (hf i)
  simp only [residualPotential,weighted_symbol]
  rw [vectorPotential_sum (V := fun i => p i • hm.residual (G i)) (fun i => (hs i).smul _),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vectorPotential_smul (hs i),smul_comm]

theorem weighted_band_center (hd : 0 < d) (hD : 0 < D) (hr : 0 < r) (hrd : r ≤ d)
    (hc : ∀ φ ∈ bandTests (freqBall (r/D) 2), (∑ i, p i • G i) φ = 0) :
    (∑ i, p i • residualBand hd hD (G i)) = 0 := by
  rw [← weighted_band, band_centered hd hD hr hrd hc]

theorem weighted_heat_center (hd : 0 < d) (hD : 0 < D) (hr : 0 < r) (hrd : r ≤ d)
    (hc : ∀ φ ∈ bandTests (freqBall (r/D) 2), (∑ i, p i • G i) φ = 0)
    (hf : ∀ i, forceNorm (G i) ≠ ⊤) (ν s t : ℝ) :
    (∑ i, p i • residualInput hd hD ν s (G i) t) = 0 := by
  have hm := finite_heatBandSymbol hd hD ν (t-s)
  have hz (k) (hk : k ∉ freqBall (r/D) 2) : heatBandSymbol D d ν (t-s) (-k) = 0 := by
    rw [heatBandSymbol_eq hd, band_outside hD hr hrd k hk, smul_zero]
  simp only [residualInput]
  rw [← weighted_potential hd hD ν (t-s) p hf, residualPotential,
    symbol_centered hm hz hc, vectorPotential_zero, smul_zero]

end CriticalNS.Scheme
