module

public import Hexagon.SingleSelfStress
public import Hexagon.SingleViscosity
public import Hexagon.SingleModulation
public import Hexagon.GridResidual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 全环面脉冲加入已有修正后的精确单步方程与两项代价。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

variable {V : Velocity} {u v y U : Slice} {H : Residual} {ℓ ν : ℝ}
    {A₀ S₀ A₁ S₁ : ℝ}

theorem singleWave_after_correction
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*K.rOut < 1/2) (hℓ : 0 < ℓ)
    (hu : SmoothSlice (V t)) (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hU : SmoothSlice U) (hH : StepEquation l⁻¹ ν (V t + v + y) U H) :
    let g := impulseSum (fun j : ↥J => singleRaw l⁻¹ b Q m d e G j) z t
    let w := singleWave l Q d b m e G z K X t
    let hW : SmoothSlice w := singleWave_smooth hb hl hd hk
    let hS : ∀ i ∈ openOrbits b z t, SmoothSlice (singleSource l Q d b m e G z K X t i) :=
      singleSource_smooth hb hl hd hk
    let hM : SmoothTensor (singleMixStress l Q d b m e G z K X t (V t) v y) :=
      singleMixStress_smooth hb hl hd hk hu hv hy
    let hT : SmoothTensor (singleSelfStress l Q d b m e G z K X t) :=
      singleSelfStress_smooth hb hl hd hk
    StepEquation l⁻¹ ν (V t + v + y + w)
      (U + leray (singleWaveRate l Q d b m e G z K X V t))
      (waveResidual l⁻¹ ν (H + lowResidual hℓ g)
        (singleModulation l Q d b m e G z K X t hℓ hS) hM hW hT) := by
  intro g w hW hS hM hT φ
  have hz : SmoothSlice (0 : Slice) := fun _ => contDiff_const
  have hr (i) (hi : i ∈ openOrbits b z t) :=
    singleRadius_pos hb hd Q (mem_openOrbits.mp hi).1
  have h := pulse_momentum_pair (K := fun _ => K) (r := singleRadius Q d b z)
    (ξ := gridDir z) hu hv hy hU hz hl hr hk (fun i _ => gridDir_norm z i) ν
    (fun i => scaledWrap l (X i t)) (fun i => gridAmplitude Q d b m e G z i t)
    (fun i => deriv (gridAmplitude Q d b m e G z i) t) φ
  have hm := momentum_update l⁻¹ ν (hu.add hv) hy U 0
  rw [add_zero] at hm
  dsimp only at h
  rw [add_zero] at h
  simp only [waveResidual,singleModulation,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,sliceResidual_apply,hH φ,hm,
    boxPair_add _ _ (momentum_smooth (hu.add hv) hU _ _)
      (smooth_rawMomentum (hu.add hv) hy hz _ _),boxPair_finset l⁻¹ φ hS,← boxPair_Div]
  unfold w
  simp only [singleWaveRate,movingRate]
  rw [singleWave_open hb,leray_sum _ (fun i hi =>
    smooth_inputSlope hl (hr i hi) (hk i hi) _ _ _ _ _),h]
  unfold singleMixStress singleItem singleSelfStress singleSource g
  abel

def singleForcePrice (Q l b a M U A₀ A₁ : ℝ) :=
  A₀ + A₁ + (1+lowMass)*switchBudget U + 2*singleLaplaceCost Q +
    defectPrice (M/CV) a (radiusMultiplier*gridRadiusUpper Q) (gridProfileLog l b Q) /
      (radiusMultiplier*gridRadiusLower Q) * b^(-(499/100:ℝ))

def singleStressPrice (Q l b a M U ℓ S₀ S₁ : ℝ) :=
  S₀ + S₁ + (5/2+lowMoment)*switchBudget U*ℓ + 2*singleGradientCost Q*b⁻¹ +
    defectPrice (M/CV) a (radiusMultiplier*gridRadiusUpper Q) (gridProfileLog l b Q) *
      b^(-(599/100:ℝ))

theorem singleWave_step {N c : ℝ}
    (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ a/b)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hK : K.rOut ≤ 1/b^4)
    (hs : 100*(a*(radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ₂/3))
    (hgap : 4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ₂/3))
    (hℓ : b^(-γ₂) ≤ ℓ) (hh : 0 < ℓ/l⁻¹)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10)
    (hc : 0 ≤ c) (hL : ∀ j : ↥J, LipschitzWith (c / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1)))
    (hmove : ∀ i ∈ openOrbits b z t,
      dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) ≤ ℓ + separation b)
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ N)
    (hu : SmoothSlice (V t)) (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hU : SmoothSlice U) (hH : StepEquation l⁻¹ (√b)⁻¹ (V t + v + y) U H)
    (hp : DualPrice l⁻¹ (H +
      lowResidual hh (impulseSum (fun j : ↥J => singleRaw l⁻¹ b Q m d e G j) z t)) A₀ S₀)
    (hMix : StressPrice l⁻¹ (singleMixStress l Q d b m e G z K X t (V t) v y) S₁ A₁) :
    let w := singleWave l Q d b m e G z K X t
    ∃ B : Residual, StepEquation l⁻¹ (√b)⁻¹ (V t + v + y + w)
        (U + leray (singleWaveRate l Q d b m e G z K X V t)) B ∧
      DualPrice l⁻¹ B (singleForcePrice Q l b a N c A₀ A₁) (singleStressPrice Q l b a N c ℓ S₀ S₁) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hk := kernel_radius_le_one hb hK
  have hsmall (i : GridIndex J) (hi : i ∈ selectedOrbits z) :
      l*singleRadius Q d b z i ≤ 1/100 :=
    singleRadius_small hb hl hl' (by norm_num [γ₂]) hd hs hi
  have h₀ (i) (hi : i ∈ openOrbits b z t) : l*singleRadius Q d b z i*K.rOut < 1/2 ∧
      l*singleRadius Q d b z i*(1+K.rOut) < 1/2 := by
    have hi' := (mem_openOrbits.mp hi).1
    constructor <;> nlinarith [mul_pos hl (singleRadius_pos hb' hd' Q hi'),hsmall i hi']
  have h₁ := fun i hi => (h₀ i hi).1
  have h₂ := fun i hi => (h₀ i hi).2
  have hw := singleWave_smooth (X := X) (m := m) (e := e) (G := G) hb' hl hd' h₁
  have hS := singleSource_smooth (X := X) (m := m) (e := e) (G := G) hb' hl hd' h₁
  have hν := singleWave_viscosity hb' hl hd' hk (fun i hi =>
    hsmall i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hm hG hw
  have hT := singleSelfStress_price (X := X) hb hl hl' hK (by norm_num [γ₂] : 0 ≤ γ₂) hd hs hn
    (by norm_num : (599/100:ℝ) ≤ 8) (by norm_num [γ₂])
  rw [show (1:ℝ)-599/100 = -(499/100) by norm_num] at hT
  obtain ⟨hforce,hstress⟩ := singleModulation_placement hb hl hd hk hgap h₂ hℓ hh hS hc hL hmove
  have hs₀ := switchBudget_nonneg hc
  have hs₁ := lowMass_pos
  have hs₂ := lowMoment_pos
  have hs₃ := (Real.rpow_pos_of_pos hb' _).trans_le hℓ
  have hM : DualPrice l⁻¹ (singleModulation l Q d b m e G z K X t hh hS)
      ((1+lowMass)*switchBudget c) ((5/2+lowMoment)*switchBudget c*ℓ) :=
    ⟨hforce,hstress.trans (ENNReal.ofReal_le_ofReal (gridModulation_price hb hℓ hc)),
      by positivity,by positivity⟩
  exact ⟨_,singleWave_after_correction (X := X) hb' hl hd' h₁ hh hu hv hy hU hH,
    waveResidual_price (inv_pos.mpr hl) hp hMix hM hw hν hT⟩

end Hexagon.Positive.Plain
