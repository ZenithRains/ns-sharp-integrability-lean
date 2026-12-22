module

public import CriticalNS.Iteration.GridWaveEnergy
public import CriticalNS.Iteration.GridViscosity
public import CriticalNS.Iteration.PulseMixCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 剖面误差按每条轨道的名义能量计费。总量和散度共用预算，保留平滑项与周期副本的不同幂次。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {M C σ L : ℝ}

def profileDefectFactor (b γ D C L : ℝ) :=
  defectSmoothingCost * b^(-(8:ℝ)) + defectPeriodicCost * ((D*C)^3 * b^(-6+γ)) * L

theorem orbit_energy_weight {κ : Type*} (I : Finset κ) (r A : κ → ℝ) :
    (∑ p ∈ copies I, A p.1 ^ 2 * r p.1 ^ 3) =
      (∑ i ∈ I, nominal orbitCount CV (r i) (A i)) / CV := by
  rw [orbit_sum_nominal,Finset.sum_div]
  have h := CV_pos
  refine Finset.sum_congr rfl fun p _ => ?_
  field_simp

theorem gridSelfStress_weight (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3)) :
    let T := gridSelfStress l Q d b m e G z K X t
    let M := (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t))
    stressWeight l 1 (gridRadiusLower Q/b) T ≤
      M / CV * profileDefectFactor b γ D (gridRadiusUpper Q) (gridProfileLog l b Q) := by
  intro T M
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  let I := copies (openOrbits b z t)
  let A := fun i => gridAmplitude Q d b m e G z i t
  let r := gridRadius Q d b z
  let W := fun p : GridCopy J => shiftedError l (r p.1) K (gridCopyDir z p)
    (gridCopyPos l X t p) (A p.1)
  have hi (p) (hp : p ∈ I) := (mem_openOrbits.mp (copies_mem.mp hp)).1
  have hr (p) (hp : p ∈ I) : 0 < r p.1 := gridRadius_pos hb' hd' Q (hi p hp)
  have hsmall (p) (hp : p ∈ I) : l*r p.1 ≤ 1/100 :=
    gridRadius_small hb hl hl' hg hd hs (hi p hp)
  have hW (p) (hp : p ∈ I) : SmoothTensor (W p) :=
    smooth_shiftedError hl (hr p hp) ((mul_le_of_le_one_right (mul_pos hl (hr p hp)).le
      (kernel_radius_le_one hb hK)).trans_lt ((hsmall p hp).trans_lt (by norm_num)))
      (gridCopyDir_norm _ _) _ _
  have hM : M/CV = ∑ p ∈ I, A p.1 ^ 2 * r p.1 ^ 3 :=
    (orbit_energy_weight (openOrbits b z t) r A).symm
  rw [hM,Finset.sum_mul]
  refine (stressWeight_sum hl zero_le_one (div_pos (gridRadiusLower_pos Q) hb').le hW).trans ?_
  refine Finset.sum_le_sum fun p hp => ?_
  have h := shifted_error_rate (A := A p.1) hl (hr p hp) hb (hsmall p hp) hl'
    (gridRadius_upper hb hg hd (hi p hp)) hK (gridCopyDir_norm z p)
    le_rfl (gridProfileLog_ge l b Q) (gridProfileLog_bound hb' hl hd' (hi p hp) (hsmall p hp))
    (gridCopyPos l X t p)
  rw [stressWeight,one_mul]
  refine le_trans (add_le_add le_rfl ?_) h
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hb').mpr (gridRadius_lower hb' hd' (hi p hp)))
    (physicalL1_nonneg (inv_pos.mpr hl) _)

theorem stressWeight_price {T : TensorField} (hl : 0 < l) (hb : 0 < b) (hc : 0 < C)
    (hT : SmoothTensor T) (h : stressWeight l 1 (C/b) T ≤ M) :
    StressPrice l⁻¹ T M (M / C * b) := by
  rw [stressWeight,one_mul] at h
  have hn := physicalL1_nonneg (inv_pos.mpr hl) (physicalDiv l⁻¹ T)
  refine ⟨hT,?_,?_⟩
  · rw [inv_inv]
    exact (le_add_of_nonneg_right (mul_nonneg (div_pos hc hb).le hn)).trans h
  · have hx := (le_add_of_nonneg_left (tensorMass_nonneg _ _)).trans h
    exact ((le_div_iff₀' (div_pos hc hb)).mpr hx).trans_eq (by field_simp)

theorem gridSelfStress_price (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3))
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ M)
    (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) :
    let T := gridSelfStress l Q d b m e G z K X t
    let C := defectPrice (M/CV) D (gridRadiusUpper Q) (gridProfileLog l b Q)
    StressPrice l⁻¹ T (C * b^(-σ)) (C / gridRadiusLower Q * b^(1-σ)) := by
  intro T C
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hT : SmoothTensor T := by
    refine gridSelfStress_smooth hb' hl hd' ?_
    intro i hi
    have hi' := (mem_openOrbits.mp hi).1
    exact (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb' hd' Q hi')).le
      (kernel_radius_le_one hb hK)).trans_lt
      ((gridRadius_small hb hl hl' hg hd hs hi').trans_lt (by norm_num))
  have hD : 0 < D := (mul_pos hl hb').trans_le ((le_div_iff₀ hb').mp hl')
  have hL := zero_lt_one.trans_le (gridProfileLog_ge l b Q)
  have hr := gridRadiusUpper_pos Q
  have hp := defectSmoothingCost_pos
  have hq := defectPeriodicCost_pos
  have hx := defect_rate_le hb hp.le hq.le (show 0 ≤ (D*gridRadiusUpper Q)^3 by positivity)
    hL.le hσ hγ
  have hM : 0 ≤ M := by
    refine le_trans (Finset.sum_nonneg ?_) hn
    intro i hi
    have h := gridRadius_pos hb' hd' Q (mem_openOrbits.mp hi).1
    have hc := CV_pos
    unfold nominal
    positivity
  have h : stressWeight l 1 (gridRadiusLower Q / b) T ≤ C * b^(-σ) := by
    refine (gridSelfStress_weight hb hl hl' hK hg hd hs).trans ?_
    unfold C defectPrice
    rw [mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right hn CV_pos.le) hx
      (by unfold profileDefectFactor; positivity) (div_nonneg hM CV_pos.le)
  rw [show C / gridRadiusLower Q * b^(1-σ) = C * b^(-σ) / gridRadiusLower Q * b by
    rw [sub_eq_add_neg,Real.rpow_add hb',Real.rpow_one]; ring]
  exact stressWeight_price hl hb' (gridRadiusLower_pos _) hT h

theorem gridSelfStress_public (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hd : ∀ k, b^(-γ₂) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ₂/3))
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ M)
    (hT : SmoothTensor (gridSelfStress l Q d b m e G z K X t)) :
    let C := defectPrice (M / CV) D (gridRadiusUpper Q) (gridProfileLog l b Q)
    DualPrice l⁻¹ (stressResidual l⁻¹ hT) (C / gridRadiusLower Q * b ^ (-selfForceDecay))
      (C * b ^ (-selfStressDecay)) := by
  intro C
  have h := gridSelfStress_price (X := X) hb hl hl' hK γ₂_nonneg hd hs hn
    selfStressDecay_le_eight (by unfold selfStressDecay; linarith)
  rw [show (1 : ℝ) - selfStressDecay = -selfForceDecay by
    unfold selfStressDecay selfForceDecay; ring] at h
  exact DualPrice.of_stress (inv_pos.mpr hl) h

theorem gridNominal_le_ten (hm : 0 < m) (hG : G s ≤ 10)
    (hn : (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) = Energy.target m (e s) (G s)^2) :
    (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) ≤ 10 := by
  rw [hn]
  exact (pow_le_pow_left₀ (Energy.target_nonneg _ _ _) (Energy.target_le hm hG _) 2).trans_eq
    (Real.sq_sqrt (by norm_num))

end CriticalNS.Scheme
