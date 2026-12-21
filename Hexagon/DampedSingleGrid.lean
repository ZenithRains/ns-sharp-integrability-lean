module

public import Hexagon.DampedSingleCorrection
public import Hexagon.DampedSingleInput
public import Hexagon.DampedSingleStep
public import Hexagon.SingleCellLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 无空间局域条件的单步网格

从物理输入和逐格平均取得同一列主选项与补偿选项、修正的全时间斜率，
以及门函数作用后的实际对偶估计。可变频带深度不进入格误差常数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Hexagon.Fourier Chart Damped Scale Pulse ChoiceSpace
open scoped Real NNReal ENNReal

def sourceBound := 2 + lowMass

def sourceForce := (1+lowMass) * (3+lowMass)

def sourceStress := lowMoment * (3+lowMass)

theorem sourceBound_pos : 0 < sourceBound := by
  have h := lowMass_pos
  unfold sourceBound
  positivity

theorem sourceForce_pos : 0 < sourceForce := by
  have h := lowMass_pos
  unfold sourceForce
  positivity

theorem sourceStress_pos : 0 < sourceStress := by
  have hm := lowMass_pos
  have hl := lowMoment_pos
  unfold sourceStress
  positivity

variable {E : ℝ → ℝ} {u H : Velocity} {F : ℝ → Residual}
    {D b a l r C T p κ ρ₀ α β : ℝ} {k : ℕ}

theorem off_grid (hb : 0 < b) (ha : 0 < a) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hz : ∀ᵐ t, energyTime E b a t ≤ 2 → F t = 0) :
    ∀ᵐ t, (∀ j : ↥(timeCells (T/spacing b a)), t ∉ cell (τ b) (midpoint b j)) → F t = 0 := by
  filter_upwards [hz] with t ht hout
  apply ht
  by_contra! hpos
  rw [energyTime_eq E hb ha,energyAt] at hpos
  have hn : E (spacing b a * (t / τ b)) ≠ 0 := fun he => by rw [he,zero_div] at hpos; linarith
  have hp := spacing_pos hb ha
  have hu := hT _ hn
  rw [abs_mul,abs_of_pos hp] at hu
  obtain ⟨j,hj⟩ := timeCells_cover hb (show |t / τ b| ≤ T / spacing b a from
    (le_div_iff₀ hp).mpr (by linarith))
  exact hout j hj

theorem source_price (hb : 0 < b) (ha : 0 < a) (hD : 0 < D) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r)
    (hz : ∀ᵐ t, energyTime E b a t ≤ 2 → F t = 0)
    {A : ↥(timeCells (T/spacing b a)) → Residual}
    (hA : ∀ i, forceNorm (A i) ≤ ENNReal.ofReal ((1+lowMass)*r))
    (hS : ∀ i, stressNorm D (A i) ≤ ENNReal.ofReal (lowMoment*r*wavelength D k)) :
    let F' := corrected (τ b) (midpoint b) F A
    let ℓ := wavelength D k
    let hh := div_pos (wavelength_pos hD k) hD
    (∀ᵐ t, forceNorm (F' t) ≤ ENNReal.ofReal sourceBound) ∧
    (∀ᵐ t, DualPrice D (F t - lowResidual hh (F' t)) (sourceForce*r) (sourceStress*r*ℓ)) := by
  intro F' ℓ hh
  have hm := lowMass_pos
  have hp := lowMoment_pos
  have hℓ := wavelength_pos hD k
  have h₀ : 0 ≤ (1+lowMass)*r := by positivity
  have h₁ : 0 ≤ lowMoment*r*wavelength D k := by positivity
  have hv : ∀ᵐ t, forceNorm (F' t) ≤ ENNReal.ofReal (r+(1+lowMass)*r) :=
    hf.mono fun _ hx => corrected_dual (midpoint_spaced hb _) hr h₀ hx hA
  have ho := off_grid hb ha hT hz
  constructor
  · filter_upwards [hv] with t ht
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold sourceBound
    nlinarith
  filter_upwards [hv,difference_dual hb h₀ hA ho,difference_dual hb h₁ hS ho]
    with t ht h₂ h₃
  have hd : DualPrice D (F t - F' t) ((1+lowMass)*r) (lowMoment*r*ℓ) := ⟨h₂,h₃,h₀,h₁⟩
  refine (single_filtered_price hD hℓ (add_nonneg hr h₀) ht hd).mono ?_ ?_
  · unfold sourceForce
    exact le_of_eq (by ring)
  unfold sourceStress ℓ
  exact le_of_eq (by ring)

def gridTop (b D T U p : ℝ) (k : ℕ) (hκ : κ < 1/4) :=
  potentialTop (selectionP (timeCells T).card b D (wavelength D k))
    (2*orbitBudget U) p hκ none (sourceBound+rawBudget U)

def gridOne (b U : ℝ) (hκ : κ < 1/4) :=
  potentialOne b γ₂ (2*orbitBudget U) hκ (sourceBound+rawBudget U)

def gridErr (b D T U p ρ₀ : ℝ) (k : ℕ) (hκ : κ < 1/4) :=
  errorConstant (sourceBound+rawBudget U) 0 0 (longConstant b
    (selectionP (timeCells T).card b D (wavelength D k)) (2*orbitBudget U) p hκ none ρ₀)

theorem Input.grid (h : Input E a u H) (g : PhysicalBounds E b a r u H F)
    (hb : 1 ≤ b) (hl : 0 < l) (ha : 0 < a) (heq : b*l = a)
    (hℓ : b^(-γ₂) ≤ wavelength (1/l) k)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 0 ≤ C)
    (hp : 0 < p) (hκ₀ : 2*p ≤ κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀)
    (hT : 0 ≤ T) (hbound : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (htop : ∀ t x, ‖u t x‖ ≤ C * (b^2/l))
    (ho : ∀ J, forceNorm J ≤ ENNReal.ofReal r → stressNorm (1/l) J ≤ ENNReal.ofReal r →
      occupation (one_div_pos.mpr hl) amplitudeFactor k J ≤ 1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β) :
    let D := 1/l
    let hD := one_div_pos.mpr hl
    let v := rescaledVelocity b l u
    let F₀ := rescaledResidual b l F
    let e := energyAt E b a
    let G := gapAt E u b a
    let t₀ := T/spacing b a
    let I := timeCells t₀
    let U := amplitudePrice C
    let ℓ := wavelength D k
    let hh := div_pos (wavelength_pos hD k) hD
    let V := fun i : ↥I => singleRaw D b 2 (η b γ₁) (gridBand D k) e G i
    ∃ z : ↥I → OptionSpace (Fin (k+1)), SupportedOptions e z ∧
      ∃ F' : ℝ → Residual,
        (∀ᵐ t, DualPrice D (F₀ t - lowResidual hh (F' t)) (sourceForce*r) (sourceStress*r*ℓ)) ∧
        ∃ W X Y : Bands D ℓ → Velocity,
          TimeCorrection hD k b ρ₀ (gridTop b D t₀ U p k hκ) (gridOne b U hκ)
            (gridErr b D t₀ U p ρ₀ k hκ) α β v F' (impulseSum V z) W X Y ∧
          ∀ w, BoundedPartialsOn (X w) α β := by
  intro D hD v F₀ e G t₀ I U ℓ hh V
  have hb' := zero_lt_one.trans_le hb
  have hv := h.trace.rescale hb' hl
  have hm := hv.residual_measurable (h.rescaled_div b l) (h.rescaled_eqn g hb' hl)
  have hf : ∀ᵐ t, forceNorm (F₀ t) ≤ ENNReal.ofReal r :=
    (rescaled_budget g hb' hl heq).mono fun _ ht => le_trans le_self_add ht
  have hs : ∀ᵐ t, stressNorm D (F₀ t) ≤ ENNReal.ofReal r :=
    (rescaled_budget g hb' hl heq).mono fun _ ht => le_trans le_add_self ht
  have hz := h.quiet_source g hb' hl heq
  have hi (i : ↥I) : CellIntegrable (τ b) (midpoint b i) F₀ :=
    cell_integrable hr hm hf _ _
  obtain ⟨μ,hμ,A,hA⟩ := single_cells hD hb' ha hr hi hf hs hz ho
  obtain ⟨hF,hprice⟩ := source_price hb' ha hD hr hr' hbound hf hz (A := A)
    (fun i => (hA i).2.2.1) (fun i => (hA i).2.2.2)
  have hG := h.gap_rate g hb' hl heq hC hη hr hr' he htop
  have ht : TransportOn v α β := (hv.lip α β).transport (fun t _ => hv.smooth t)
    (fun t _ => h.rescaled_div b l t)
  obtain ⟨z,hsupp,_,W,X,Y,hZ,hX⟩ := single_grid_correction k ht hb hD hD hℓ (η_pos hb' γ₁)
    hp hκ₀ hκ hρ (div_nonneg hT (spacing_pos hb' ha).le)
    (fun t _ => h.rescaled_mean b l t)
    (fun _ _ => rescaledVelocity_laplace hb' hl (h.trace.smooth _) (g.laplace _))
    hwin (amplitudePrice_nonneg hC) (fun s => (gapAt_mem ha g.energy_gap s).2.1)
    (fun i => cellAmp_uniform (gridBand_pos hD k) hb' ha hη g.energy_gap he hG 2 i)
    μ hi (A := A) (fun i => (hA i).2.1) sourceBound_pos.le
    (fun φ => corrected_measurable (hm φ) _ _ _) hF
  exact ⟨z,⟨μ,hμ,fun i => (hA i).1,hsupp⟩,_,hprice,W,X,Y,hZ,hX⟩

end Hexagon.Positive.Plain
