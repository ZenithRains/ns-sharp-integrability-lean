module

public import CriticalNS.Correction.DampedRaw
public import CriticalNS.Correction.DampedCell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 完整选项逐时产生的理想点源

主脉冲的移动长度与半径在 r³A' 中精确抵消。
补偿项只使用所选类型的 Lipschitz 常数。
先在投影之前给出一致总变差界，积分之后恢复原始完整选项。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme CriticalNS.Rotations Pulse Directions ChoiceSpace
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Real NNReal

variable {ι : Type*} {a b s D τ γ ℓ R : ℝ} {d : ι → ℝ} {A : Unit ⊕ ι → ℝ → ℝ}

def primaryPeak := sSup (Set.range fun t => |deriv primaryWindow t|)

theorem primaryPeak_nonneg : 0 ≤ primaryPeak :=
  Real.sSup_nonneg (by rintro _ ⟨t,rfl⟩; exact abs_nonneg _)

theorem primaryPeak_bound (t : ℝ) : |deriv primaryWindow t| ≤ primaryPeak := by
  have hc := primaryWindow_smooth.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := primaryWindow_compact.deriv.exists_bound_of_continuous hc
  exact le_csSup (show BddAbove (Set.range fun t => |deriv primaryWindow t|) from
    ⟨C, by rintro _ ⟨x,rfl⟩; exact (Real.norm_eq_abs _).symm.trans_le (hC x)⟩) ⟨t,rfl⟩

theorem primary_rate (hγ : 0 < γ) (hτ : 0 < τ) (hℓ : 0 < ℓ) (s t : ℝ) :
    primaryRadius γ τ ℓ ^ 3 * |deriv (waveAmplitude ℓ τ s) t| =
      γ * |deriv primaryWindow ((t-s)/τ)| := by
  rw [primary_cube hγ hτ hℓ,wave_deriv,abs_mul,abs_of_pos (by positivity : 0 < ℓ/τ^2)]
  field_simp

def rawPrimary (a b s D γ Q τ : ℝ) (d : ι → ℝ) : Primary ι → ℝ → RawForce :=
  value 0 fun p y =>
    let ℓ := travelLength Q (d p.1)
    pointImpulse a b D (primaryRadius γ τ ℓ) y (direction p.2)
      (wavePath ℓ τ s p.2 0) (waveAmplitude ℓ τ s)

theorem primary_raw (hγ : 0 < γ) (hτ : 0 < τ) (hd : ∀ i, 0 < d i)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (D Q : ℝ) (o : Primary ι) :
    RawImpulse a b (2*π*(γ*primaryPeak)) (rawPrimary a b s D γ Q τ d o)
      (primarySource D γ Q τ d o) := by
  have hp := primaryPeak_nonneg
  rcases o with ⟨⟩ | ⟨⟨k,e⟩,y⟩
  · exact RawImpulse.zero a b (by positivity)
  let ℓ := travelLength Q (d k)
  have hℓ : 0 < ℓ := travelLength_pos Q (hd k)
  change RawImpulse a b _ (pointImpulse a b D (primaryRadius γ τ ℓ) y
    (direction e) (wavePath ℓ τ s e 0) (waveAmplitude ℓ τ s)) (singleSource D γ ℓ τ e y)
  rw [single_window D hγ hℓ hτ e y ha hb]
  apply pointImpulse_raw _ _ _ (primaryRadius_pos hγ hℓ hτ).le (direction_norm e)
    (mul_nonneg hγ.le hp)
  intro t _
  rw [primary_rate hγ hτ hℓ]
  exact mul_le_mul_of_nonneg_left (primaryPeak_bound _) hγ.le

def rawCompensation (a b D R : ℝ) (A : Unit ⊕ ι → ℝ → ℝ) (o : OptionSpace ι) :=
  pointImpulse a b D R 0 o.2.val (idealPath a 0 o.2.val (A (kind o.1))) (A (kind o.1))

def rawOption (a b s D γ Q τ R : ℝ) (A : Unit ⊕ ι → ℝ → ℝ) (d : ι → ℝ)
    (o : OptionSpace ι) (t : ℝ) : RawForce :=
  rawOrbit (rawPrimary a b s D γ Q τ d o.1 t + rawCompensation a b D R A o t)

def optionRate (γ R K : ℝ) := 24 * (2*π*(γ*primaryPeak) + 2*π*(R^3*K))

theorem option_raw (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (hγ : 0 < γ) (hτ : 0 < τ) (hR : 0 ≤ R) (hd : ∀ i, 0 < d i)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (D Q : ℝ) (o : OptionSpace ι)
    {K : ℝ≥0} (hl : LipschitzWith K (A (kind o.1))) :
    RawImpulse a b (optionRate γ R K) (rawOption a b s D γ Q τ R A d o)
      (orbitOption hab hA hac D γ Q τ R d o) := by
  have h₁ := primary_raw hγ hτ hd ha hb D Q o.1
  have h₂ := pointImpulse_lipschitz hab
    (idealPath_motion (hA (kind o.1)).continuousOn 0 o.2.val) (hac _) hR (vector_norm o.2) hl D 0
  exact (h₁.add h₂).orbit

theorem option_projected (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (hγ : 0 < γ) (hτ : 0 < τ) (hR : 0 ≤ R) (hd : ∀ i, 0 < d i)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (D Q : ℝ) (o : OptionSpace ι)
    {K : ℝ≥0} (hl : LipschitzWith K (A (kind o.1))) (S : Finset Freq) :
    let μ := fun t => projectForce (rawOption a b s D γ Q τ R A d o t)
    BandSource S a b (optionRate γ R K) μ ∧
    (∀ φ : SpatialTest, (∫ t in Ioc a b, μ t φ) = orbitOption hab hA hac D γ Q τ R d o φ) ∧
    (∀ t, EquivariantResidual (μ t)) ∧
    (∀ t z, rawOption a b s D γ Q τ R A d o t (fun _ => z) = 0) := by
  have h := option_raw hab hA hac hγ hτ hR hd ha hb D Q o hl
  refine ⟨h.source S,h.moment,fun t => ?_,fun t z => rawOrbit_const _ z⟩
  dsimp only [rawOption]
  rw [projectForce_orbit]
  exact residualOrbit_equivariant _


variable {S : Finset Freq} {U K a₀ b₀ : ℝ} {F : ℝ → Residual} {H : ℝ → RawForce}
  {q m : Residual}

theorem RawImpulse.cell (h : RawImpulse a b K H q)
    (hU : 0 ≤ U)
    (hF : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal U)
    (hsub : Damped.cell τ s ⊆ Ioc a b)
    (hw : Ioc a b ⊆ Ioc a₀ b₀)
    (hmean : ∀ φ ∈ bandTests S, m φ = -(∫ r in Damped.cell τ s, F r φ)) :
    let Z := cellSource τ s F (fun t => projectForce (H t))
    BandSource S a b (U+K) Z ∧
    ∀ φ ∈ bandTests S, (∫ t in Ioc a₀ b₀, Z t φ) = (q-m) φ :=
  ⟨cellSource_band hU hF hb (h.source S) hsub,
    cellSource_centered hU hF hb (h.source S) hsub hw hmean (fun φ _ => h.moment φ)⟩

theorem optionRate_nonneg (hγ : 0 ≤ γ) (hR : 0 ≤ R) (hK : 0 ≤ K) : 0 ≤ optionRate γ R K := by
  have hp := primaryPeak_nonneg
  unfold optionRate
  positivity

theorem optionRate_le (hK : R^3*K ≤ U) (γ : ℝ) :
    optionRate γ R K ≤ 24 * (2*π*(γ*primaryPeak) + 2*π*U) := by
  unfold optionRate
  gcongr

theorem option_raw_scaled (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (hγ : 0 < γ) (hτ : 0 < τ) (hR : 0 ≤ R) (hd : ∀ i, 0 < d i)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (D Q : ℝ) (o : OptionSpace ι)
    {N : ℝ≥0} (hl : LipschitzWith N (A (kind o.1))) (hN : R^3*N ≤ U) :
    RawImpulse a b (24 * (2*π*(γ*primaryPeak) + 2*π*U))
      (rawOption a b s D γ Q τ R A d o) (orbitOption hab hA hac D γ Q τ R d o) :=
  (option_raw hab hA hac hγ hτ hR hd ha hb D Q o hl).mono (optionRate_le hN γ)

end CriticalNS.Damped
