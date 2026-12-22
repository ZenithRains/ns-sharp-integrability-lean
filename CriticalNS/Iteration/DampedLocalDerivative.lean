module

public import CriticalNS.Iteration.DampedLocalSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 投影后的梯度和 Laplacian 质量

对每带分别使用输入总质量和闭球体积乘峰值。二阶组合 ΔP
直接写成二阶微分算子，省去 Leray 投影的对数因子。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Bogovskii Rotations Scale CriticalNS.Scheme MeasureTheory Set
open scoped Real

variable {D R d b ℓ P Q c a q α β T t g : ℝ} {n k : ℕ} {E : ℝ → ℝ}

namespace Fourier

theorem RawCut.leray_laplace_smul {u : Slice} (h : RawCut D d P Q u)
    (hD : 0 < D) (hg : |g| ≤ 1) :
    physicalL1 D (physicalLaplace D (g • leray u)) ≤ 9 * Q / d^2 := by
  have he : physicalLaplace D (g • leray u) = g • physicalLaplace D (leray u) := by
    rw [physicalLaplace,laplacianSlice_smul (smooth_leray h.smooth),smul_comm,physicalLaplace]
  rw [he,physicalL1_smul_eq]
  exact (mul_le_of_le_one_left (physicalL1_nonneg hD _) hg).trans (h.leray_laplace hD)

def activeJet (n : ℕ) := rawJetMax (layerCutCost n 13 17) curlMassFactor

theorem activeJet_nonneg (n : ℕ) : 0 ≤ activeJet n :=
  rawJetMax_nonneg (layerCutCost_nonneg n (by norm_num)) curlMassFactor_nonneg

theorem projected_derivatives_exact {Z : Bands D ℓ → Slice} {u : Slice}
    (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hr : R ≤ D/40)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hb : 0 < b) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hg : |g| ≤ 1)
    (hu : u = g • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (∑ i, Z i))) :
    (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹) ≤
      rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1 ∧
    physicalL1 D (physicalLaplace D u) ≤ 9 * activeJet n * clipSeries D ℓ b R P Q 2 := by
  have hRD : R ≤ D := by linarith
  have hsmall : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hχ := layerCut_jet n hR hr (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)
  have hc (i : Bands D ℓ) := hχ.raw_exact hD hR (wavelength_pos hD i) hsmall hb hp hq (h i)
  have hw (i : Bands D ℓ) := (hc i).project_minimum_smul hℓ
    (le_min ((mem_retained hℓ).mp i.property) hℓR) ((min_le_right _ _).trans hRD) hg
  have hs (i) := (hw i).smooth
  rw [hu,projected_active_sum n hD hR hr (fun i => (h i).smooth),
    spatialGradient_sum hs,physicalLaplace_sum hs]
  constructor
  · simp only [Finset.sum_apply]
    refine (integral_norm_sum_le (fun i => continuous_spatialGradient D (hs i)) _).trans ?_
    rw [clipSeries,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (hw i).gradientMass.trans_eq ?_
    rw [pow_one,activeJet,clipMass]
    ring
  refine (physicalL1_sum_le hD (fun i => (smooth_physicalLaplace (hs i) D).integrable)).trans ?_
  rw [clipSeries,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ((hc i).leray_laplace_smul hD hg).trans_eq ?_
  rw [activeJet,clipMass]
  ring

end Fourier

namespace Damped.TimeCorrection

variable {ρ J : ℝ} {v : Velocity} {hD : 0 < D} {F G : ℝ → Residual}
  {V X Y : Bands D (wavelength D k) → Velocity}

theorem projected_derivatives (h : TimeCorrection hD k b ρ P Q J α β v F G V X Y)
    (n : ℕ) (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E)
    (heq : D = b/a) (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hp : 0 ≤ P) (hh : 0 ≤ Q) (t : ℝ) (hℓR : wavelength D k ≤ extendedRadius E c b a q t) :
    let ℓ := wavelength D k
    let R := extendedRadius E c b a q t
    let M := moving_cut n hE hc hsmall hb ha hq hδ α β
    let u := M.projected (totalVelocity D V) t
    (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹) ≤
      rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1 ∧
    physicalL1 D (physicalLaplace D u) ≤ 9 * activeJet n * clipSeries D ℓ b R P Q 2 := by
  intro ℓ R M u
  have hℓ := wavelength_pos hD k
  have hR : 0 < R := hℓ.trans_le hℓR
  have hD' := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D/40 := (hD'.1.trans hD'.2.le).trans_eq (by rw [heq])
  by_cases ht : t ∈ Icc α β
  · have he := moving_projected_at n hE hc hsmall hb ha hq hδ α β
      (Z := totalVelocity D V) (t := t) (h.total t ht).smooth hR hD heq
    exact projected_derivatives_exact n hD hR hr hℓ hℓR hb hp hh
      (fun i => (h.zall i ht).2) (gateTime_abs E b a q t) he
  have hz : u = 0 := projected_off n hE hc hsmall hb ha hq hδ hT hwin
    (fun h' => ht (Ioo_subset_Icc_self h')) _
  rw [hz,spatialGradient_null,physicalLaplace_zero]
  have h₀ := clipSeries_nonneg hD hb hR hp hh ℓ
  have h₁ := activeJet_nonneg n
  have h₂ := rawMassCost_nonneg D ℓ
  simpa [physicalL1] using And.intro (mul_nonneg (mul_nonneg h₂ h₁) (h₀ 1))
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) h₁) (h₀ 2))

end Damped.TimeCorrection
end CriticalNS
