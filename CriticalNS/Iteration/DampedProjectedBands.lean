module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedInputResidual
public import CriticalNS.Iteration.MovingTrace
public import CriticalNS.Correction.LocalizedCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# 全时间的局域修正分解

即使势在选取区间外没有正则性，开关也使每带投影恒为零。
按真实移动算子逐带分解后，可以在每一个时间直接使用空间估计。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale CriticalNS.Scheme MeasureTheory Set
open scoped Real

variable {D R d b ℓ P Q c a q α β T t : ℝ} {n k : ℕ} {E : ℝ → ℝ}

namespace Fourier

theorem spatialGradient_null (D : ℝ) : spatialGradient D 0 = 0 := by
  have hs : SmoothSlice 0 := fun _ => contDiff_const
  funext x
  simpa only [zero_smul,Pi.zero_apply] using spatialGradient_smul hs D 0 x

theorem LocalizedBounds.zero (hd : 0 < d) (hp : 0 ≤ P) (hq : 0 ≤ Q) (D : ℝ) :
    LocalizedBounds D d P Q 0 := by
  have hs : SmoothSlice 0 := fun _ => contDiff_const
  have hz : divergenceX 0 = 0 := by simpa only [leray_null] using divergenceX_leray hs
  refine ⟨hs,by simp,hz,fun _ => by simpa using hp,fun _ => ?_,?_,?_,?_⟩
  · simpa [spatialGradient_null] using div_nonneg hp hd.le
  · simpa [physicalL1] using hq
  · simpa [spatialGradient_null] using div_nonneg hq hd.le
  simpa [physicalLaplace_zero,physicalL1] using div_nonneg hq (sq_nonneg d)

theorem projected_top {W : Bands D ℓ → Slice} {u : Slice}
    (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 0 < b) (hr : ℓ ≤ R) (hp : 0 ≤ P)
    (he : u = ∑ i, W i)
    (h : ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) P Q (W i)) (x y : Torus) :
    ‖u x‖ ≤ P * τ b * (inverseBandFactor 3 * (ℓ^3)⁻¹) ∧
    ‖spatialGradient D u y‖ ≤ P * τ b * (inverseBandFactor 3 * (ℓ^4)⁻¹) := by
  subst u
  refine ⟨(local_top_sum hD hℓ hb hr hp h x).1,?_⟩
  apply (mul_le_mul_iff_right₀ hℓ).mp
  exact (local_top_sum hD hℓ hb hr hp h y).2.trans_eq (by field_simp)

end Fourier

namespace Scale

theorem projected_off (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (ht : t ∉ Ioo α β) (Z : Velocity) :
    (moving_cut n hE hc hsmall hb ha hq hδ α β).projected Z t = 0 := by
  have hp := extendedRadius_floor hc hb ha hq E t
  have hr := extendedRadius_upper hE hc hsmall hb ha hδ t
  let M := moving_cut n hE hc hsmall hb ha hq hδ α β
  have hzero := localInput_quiet M hq (hp.1.trans_le hp.2) (hr.1.trans hr.2.le) Z
    ((energyTime_external hb ha hT hwin ht).trans_le (by positivity))
  exact (congrArg leray hzero).trans leray_null

end Scale

namespace Damped.TimeCorrection

variable {ρ J : ℝ} {v : Velocity} {hD : 0 < D} {F G : ℝ → Residual}
  {V X Y : Bands D (wavelength D k) → Velocity}

theorem projected_bands (h : TimeCorrection hD k b ρ P Q J α β v F G V X Y)
    (n : ℕ) (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E)
    (heq : D = b/a) (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hp : 0 ≤ P) (hh : 0 ≤ Q) (t : ℝ) (hℓR : wavelength D k ≤ extendedRadius E c b a q t) :
    let ℓ := wavelength D k
    let R := extendedRadius E c b a q t
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q' := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let M := moving_cut n hE hc hsmall hb ha hq hδ α β
    let Z := totalVelocity D V
    let W := fun i => M.projected (fun s => physicalCurl D (V i s)) t
    M.projected Z t = ∑ i, W i ∧
      ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) p q' (W i) := by
  intro ℓ R p q' M Z W
  have hℓ := wavelength_pos hD k
  have hR : 0 < R := hℓ.trans_le hℓR
  have hD' := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hr : R ≤ D/40 := (hD'.1.trans hD'.2.le).trans_eq (by rw [heq])
  by_cases ht : t ∈ Icc α β
  · let U := fun i s => physicalCurl D (V i s)
    have hu (i) := (h.zall i ht).2
    refine ⟨M.projected_sum (Z := U) ht (fun i => (hu i).smooth),?_⟩
    intro i
    have he := moving_projected_at n hE hc hsmall hb ha hq hδ α β
      (Z := U i) (t := t) (hu i).smooth hR hD heq
    change LocalizedBand _ _ _ _ _ _ (M.projected (U i) t)
    rw [he]
    exact loczd_bands n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
      (by norm_num) hR hr hℓ hℓR hb hp hh hu (gateTime_abs E b a q t) i
  have hz := projected_off n hE hc hsmall hb ha hq hδ hT hwin (fun h' => ht (Ioo_subset_Icc_self h'))
  have h₀ (i) : W i = 0 := hz _
  constructor
  · rw [show M.projected Z t = 0 from hz Z,Finset.sum_eq_zero (fun i _ => h₀ i)]
  intro i
  rw [h₀ i]
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hd := wavelength_pos hD i
  exact LocalizedBounds.zero (lt_min hd hR) (mul_nonneg
    (loczPeakCost_nonneg hℓ (wavelength_le hD.le k) hp hK) (bandPeak_pos hb hd).le)
    (mul_nonneg (loczMassCost_nonneg D ℓ P hh hK) (localMass_pos hb hR hd).le) D
theorem projected_bands_step {N : ℕ} (h : TimeCorrection hD k (pace.B N n) ρ P Q J α β v F G V X Y)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (heq : D = 1/pace.L (1+supEnergy E) γ₁ N n)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : let b := pace.B N n
      let a := pace.δ (1+supEnergy E) γ₁ N n
      let u := gridEnd b (T/spacing b a)
      Icc (-u) u ⊆ Icc α β) (hp : 0 ≤ P) (hh : 0 ≤ Q) (t : ℝ)
    (hℓR : wavelength D k ≤ extendedRadius E c (pace.B N n) (pace.δ (1+supEnergy E) γ₁ N n)
      (η (pace.B N n) γ₁) t) :
    let b := pace.B N n
    let ℓ := wavelength D k
    let R := extendedRadius E c b (pace.δ (1+supEnergy E) γ₁ N n) (η b γ₁) t
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q' := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
    let W := fun i => M.projected (fun s => physicalCurl D (V i s)) t
    M.projected (totalVelocity D V) t = ∑ i, W i ∧
      ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) p q' (W i) := by
  have hd := start_pos hE
  have hb := pace.B_pos N n
  have hl := pace.L_pos hd γ₁ N n
  have ha := pace.δ_pos hd γ₁ N n
  have hδ := (pace.δ_succ _ γ₁ N n).symm.trans_le (pace.δ_le_start hd γ₁_pos.le N (n+1))
  have hD' : D = pace.B N n / pace.δ (1+supEnergy E) γ₁ N n := by
    rw [heq,← pace.B_mul_L]
    field_simp
  exact h.projected_bands n hE hc hsmall hb ha (η_pos hb γ₁) hδ hD' hT hwin hp hh t hℓR

end Damped.TimeCorrection
end CriticalNS
