module

public import CriticalNS.Iteration.DampedDerivativeGrid
public import CriticalNS.Iteration.EnergyPairSum
public import CriticalNS.Iteration.GridEnergyBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 旧场与局域修正的能量配对

活动时取旧场的局部质量与远场调和界，使用两条路径的加权几何和。
旧场静止时内积直接为零。证明逐时成立，包含选取区间端点。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Pulse Radial Scale MeasureTheory Set
open scoped Real

variable {n k : ℕ} {b D R ℓ c P Q C : ℝ}

namespace Fourier

def activePairPrice (n : ℕ) (D ℓ b R C P Q : ℝ) :=
  let K := layerCutCost n 13 17
  let p := loczPeakCost D ℓ P K
  let q := loczMassCost D ℓ P Q K
  pairPrice b R (energyShortCost n C Q q) (energyLongCost D R P p)

theorem AdvectionBase.total_pair {Z : Bands D ℓ → Slice} {u w : Slice}
    (V : AdvectionBase n D R b C u)
    (hb : 0 < b) (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hw : w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (∑ i, Z i))) :
    |energyPair D⁻¹ u w| ≤ |energyPair D⁻¹ u (∑ i, Z i)| + activePairPrice n D ℓ b R C P Q := by
  have hD : 0 < D := by linarith
  have hℓD : ℓ ≤ D := by linarith
  let K := layerCutCost n 13 17
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  let W i := leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (Z i))
  have hu (i : Bands D ℓ) : LocalizedBand D R b (wavelength D i)
      (loczPeakCost D ℓ P K) (loczMassCost D ℓ P Q K) (W i) := by
    simpa only [one_smul] using loczd_bands n (by norm_num : (0:ℝ) ≤ 13)
      (by norm_num : (13:ℝ) < 17) (by norm_num) hR hr hℓ hℓR hb hp hq h
      (by norm_num : |(1:ℝ)| ≤ 1) i
  have he : w = ∑ i, W i := hw.trans (by
    simpa only [one_smul] using projected_active_sum n hD hR hr (fun i => (h i).smooth) 1)
  rw [he]
  exact V.pair_sum hb hR hr hp hq (loczPeakCost_nonneg hℓ hℓD hp hK)
    (loczMassCost_nonneg D ℓ P hq hK) h hu (fun _ => rfl)

end Fourier

namespace Scheme

variable {l a q r α β T t ρ J : ℝ} {W H : Velocity} {A F G : ℝ → Residual}
  {E : ℝ → ℝ} {V X Y : Bands (1/l) (wavelength (1/l) k) → Velocity}

theorem LocatedInput.advection_base (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hc : 0 < c) (hb : 0 < b) (hl : 0 < l) (heq : b*l = a)
    (hR : 0 < R) (hr : R ≤ (1/l)/40) (hs : R = shellRadius E c b a t) :
    AdvectionBase n (1/l) R b (√(supEnergy E)/c)
      (rescaledVelocity b l (projectVelocity W) t) := by
  have hv := h.trace.leray.rescale hb hl
  have hw := h.trace.rescale hb hl
  refine advectionBase_of_shell n hR hr hb hE hc (hv.smooth t) ?_ ?_ ?_ ?_
    (g.rescaled_energy hE.nonneg hb hl heq t) hs
  · rw [rescale_project h.trace.smooth]
    exact integral_leray (hw.smooth t)
  · rw [rescale_project h.trace.smooth]
    exact divergenceX_leray (hw.smooth t)
  · rw [hs]
    exact h.rescaled_curl hb hl heq t
  rw [physicalL1_laplace (one_div_pos.mpr hl)]
  exact rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _)

theorem LocatedInput.projected_pair (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (ha : 0 < a)
    (hq : 0 < q) (h₀ : 5*q ≤ 2) (hδ : a*q ≤ 1+supEnergy E)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (Z : TimeCorrection (one_div_pos.mpr hl) k b ρ P Q J α β
      (rescaledVelocity b l (projectVelocity W)) F G V X Y)
    (t : ℝ) (hℓR : wavelength (1/l) k ≤ extendedRadius E c b a q t) :
    let D := 1/l
    let ℓ := wavelength D k
    let R := extendedRadius E c b a q t
    let M := moving_cut n hE hc hsmall hb ha hq hδ α β
    let v := rescaledVelocity b l (projectVelocity W) t
    let y := M.projected (totalVelocity D V) t
    energyPair l v y = 0 ∨
      (2 < energyTime E b a t ∧ R = shellRadius E c b a t ∧
        |energyPair l v y| ≤ totalPairPrice D ℓ b ρ P Q +
          activePairPrice n D ℓ b R (√(supEnergy E)/c) P Q) := by
  intro D ℓ R M v y
  rcases le_or_gt (energyTime E b a t) 2 with hq'|hact
  · left
    have he : v = 0 := h.rescaled_quiet hb hl heq t hq'
    simp [energyPair,he]
  obtain ⟨hg,hs⟩ := active_gate_radius ha hq h₀ hact.le c
  refine Or.inr ⟨hact,hs,?_⟩
  have ht : t ∈ Icc α β := by
    apply Ioo_subset_Icc_self
    by_contra ht
    have hzero := energyTime_external hb ha hT hwin ht
    linarith
  have hD := one_div_pos.mpr hl
  have hD' : D = b/a := by rw [← heq]; unfold D; field_simp
  have hℓ := wavelength_pos hD k
  have hR : 0 < R := hℓ.trans_le hℓR
  have hu := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D/40 := (hu.1.trans hu.2.le).trans_eq (by rw [hD'])
  have hbase := h.advection_base g hE hc hb hl heq hR hr hs
  have hw := moving_projected_at n hE hc hsmall hb ha hq hδ α β
    (Z := totalVelocity D V) (t := t) (Z.total t ht).smooth hR hD hD'
  dsimp only at hw
  rw [hg,one_smul] at hw
  have hp := hbase.total_pair hb hR hr hℓ hℓR hP hQ (fun i => (Z.zall i ht).2) hw
  have hh : |energyPair D⁻¹ v y| ≤ totalPairPrice D ℓ b ρ P Q +
      activePairPrice n D ℓ b R (√(supEnergy E)/c) P Q :=
    hp.trans (add_le_add (Z.total t ht).pair le_rfl)
  rwa [show D⁻¹ = l by rw [show D = 1/l from rfl,one_div,inv_inv]] at hh

end Scheme
end CriticalNS
