module

public import CriticalNS.Iteration.GridWaveEquation
public import CriticalNS.Iteration.GridMixStress
public import CriticalNS.Iteration.GridSelfStress
public import CriticalNS.Iteration.GridModulation
public import CriticalNS.Iteration.DampedLocalResidual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从加入时间修正之后的方程一步加入整族网格脉冲。门控和未门控两种校正都只需提供原残差加低通点力的总预算。 -/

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

variable {V : Velocity} {v y U w : Slice} {F H M : Residual} {ℓ ν : ℝ}
    {R T : TensorField} {A₀ S₀ A₁ S₁ A₂ S₂ A₃ S₃ A₄ S₄ : ℝ}

def waveResidual (D ν : ℝ) (H M : Residual) {R T : TensorField} {w : Slice}
    (hR : SmoothTensor R) (hw : SmoothSlice w) (hT : SmoothTensor T) : Residual :=
  H + stressResidual D hR + M - ν • sliceResidual D (smooth_physicalLaplace hw D) +
    stressResidual D hT

theorem waveResidual_price (hD : 0 < D) (hH : DualPrice D H A₀ S₀)
    (hR : StressPrice D R S₁ A₁) (hM : DualPrice D M A₂ S₂)
    (hw : SmoothSlice w) (hν : DualPrice D (ν • sliceResidual D
      (smooth_physicalLaplace hw D)) A₃ S₃)
    (hT : StressPrice D T S₄ A₄) :
    DualPrice D (waveResidual D ν H M hR.smooth hw hT.smooth)
      (A₀+A₁+A₂+A₃+A₄) (S₀+S₁+S₂+S₃+S₄) :=
  (((hH.add (.of_stress hD hR)).add hM).sub hν).add (.of_stress hD hT)

theorem gridWave_after_correction
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) (hℓ : 0 < ℓ)
    (hu : SmoothSlice (V t)) (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hU : SmoothSlice U) (hH : StepEquation l⁻¹ ν (V t + v + y) U H) :
    let g := impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t
    let w := gridWave l Q d b m e G z K X t
    let hW : SmoothSlice w := gridWave_smooth hb hl hd hk
    let hS : ∀ p ∈ copies (openOrbits b z t), SmoothSlice (gridCopySource l Q d b m e G z K X t p) :=
      gridCopySource_smooth hb hl hd hk
    let hM : SmoothTensor (gridMixStress l Q d b m e G z K X t (V t) v y) :=
      gridMixStress_smooth hb hl hd hk hu hv hy
    let hT : SmoothTensor (gridSelfStress l Q d b m e G z K X t) := gridSelfStress_smooth hb hl hd hk
    StepEquation l⁻¹ ν (V t + v + y + w)
      (U + leray (gridWaveRate l Q d b m e G z K X V t))
      (waveResidual l⁻¹ ν (H + lowResidual hℓ g)
        (gridModulation l Q d b m e G z K X t hℓ hS) hM hW hT) := by
  intro g w hW hS hM hT
  have hz : SmoothSlice (0 : Slice) := fun _ => contDiff_const
  let P := sliceResidual l⁻¹ (momentum_smooth (hu.add hv) hU l⁻¹ ν)
  have hp : StepEquation l⁻¹ ν (V t + v) U P := fun _ => rfl
  have hzero : lowResidual hℓ 0 = 0 := rfl
  have hR (φ : SpatialTest) : boxPair l⁻¹ φ (rawMomentum l⁻¹ ν (V t + v) y 0) =
      -lowResidual hℓ 0 φ - lowResidual hℓ g φ + (H - P + lowResidual hℓ g) φ := by
    have hm := momentum_update l⁻¹ ν (hu.add hv) hy U 0
    rw [add_zero] at hm
    rw [hzero,LinearMap.zero_apply,LinearMap.add_apply,LinearMap.sub_apply,hH φ,hp φ,hm,
      boxPair_add _ _ (momentum_smooth (hu.add hv) hU _ _)
        (smooth_rawMomentum (hu.add hv) hy hz _ _)]
    ring
  have ha := gridWave_assemble (X := X) hb hl hd hk hℓ hu hv hy hU hz hp hR
  dsimp only at ha
  have he : P - lowResidual hℓ 0 + (H - P + lowResidual hℓ g) = H + lowResidual hℓ g := by
    rw [hzero]
    abel
  rw [add_zero,he] at ha
  exact ha

def gridForcePrice (Q l b a M U A₀ A₁ : ℝ) :=
  A₀ + A₁ + (1+lowMass)*switchBudget U + 48*gridLaplaceCost Q +
    defectPrice (M/CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) /
      gridRadiusLower Q * b ^ (-selfForceDecay)

def gridStressPrice (Q l b a M U ℓ S₀ S₁ : ℝ) :=
  S₀ + S₁ + (5/2+lowMoment)*switchBudget U*ℓ + 48*gridGradientCost Q*b⁻¹ +
    defectPrice (M / CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) * b ^ (-selfStressDecay)

theorem gridWave_step {N c : ℝ}
    (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ a/b)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hK : K.rOut ≤ 1/b^4)
    (hs : 100*(a*gridRadiusUpper Q) ≤ b^(2-γ₂/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(9/10-γ₂/3))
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
      lowResidual hh (impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t)) A₀ S₀)
    (hMix : StressPrice l⁻¹ (gridMixStress l Q d b m e G z K X t (V t) v y) S₁ A₁) :
    let w := gridWave l Q d b m e G z K X t
    ∃ B : Residual, StepEquation l⁻¹ (√b)⁻¹ (V t + v + y + w)
        (U + leray (gridWaveRate l Q d b m e G z K X V t)) B ∧
      DualPrice l⁻¹ B (gridForcePrice Q l b a N c A₀ A₁) (gridStressPrice Q l b a N c ℓ S₀ S₁) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hk := kernel_radius_le_one hb hK
  have hsmall (i : GridIndex J) (hi : i ∈ selectedOrbits z) :
      l*gridRadius Q d b z i ≤ 1/100 :=
    gridRadius_small hb hl hl' γ₂_nonneg hd hs hi
  have h₀ (i) (hi : i ∈ openOrbits b z t) : l*gridRadius Q d b z i*K.rOut < 1/2 ∧
      l*gridRadius Q d b z i*(1+K.rOut) < 1/2 := by
    have hi' := (mem_openOrbits.mp hi).1
    constructor <;> nlinarith [mul_pos hl (gridRadius_pos hb' hd' Q hi'),hsmall i hi']
  have h₁ := fun i hi => (h₀ i hi).1
  have h₂ := fun i hi => (h₀ i hi).2
  have hw := gridWave_smooth (X := X) (m := m) (e := e) (G := G) hb' hl hd' h₁
  have hS := gridCopySource_smooth (X := X) (m := m) (e := e) (G := G) hb' hl hd' h₁
  have hν := gridWave_viscosity hb' hl hd' hk (fun i hi =>
    hsmall i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hm hG hw
  have hT := gridSelfStress_price (X := X) hb hl hl' hK γ₂_nonneg hd hs hn
    selfStressDecay_le_eight (by unfold selfStressDecay; linarith)
  rw [show (1 : ℝ) - selfStressDecay = -selfForceDecay by
    unfold selfStressDecay selfForceDecay; ring] at hT
  obtain ⟨hforce,hstress⟩ := gridModulation_placement hb hl hd hk hgap h₂ hℓ hh hS hc hL hmove
  have hs₀ := switchBudget_nonneg hc
  have hs₁ := lowMass_pos
  have hs₂ := lowMoment_pos
  have hs₃ := (Real.rpow_pos_of_pos hb' _).trans_le hℓ
  have hM : DualPrice l⁻¹ (gridModulation l Q d b m e G z K X t hh hS)
      ((1+lowMass)*switchBudget c) ((5/2+lowMoment)*switchBudget c*ℓ) :=
    ⟨hforce,hstress.trans (ENNReal.ofReal_le_ofReal (gridModulation_price hb hℓ hc)),
      by positivity,by positivity⟩
  exact ⟨_,gridWave_after_correction (X := X) hb' hl hd' h₁ hh hu hv hy hU hH,
    waveResidual_price (inv_pos.mpr hl) hp hMix hM hw hν hT⟩

end CriticalNS.Scheme
