module

public import CriticalNS.Correction.DampedOption
public import CriticalNS.Correction.FiniteJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 从实际选项到无跳跃修正势

同一次支撑内的选择同时给出长项抵消、每格投影前总变差、短项源、
全部空间偏导的时间原函数和物理旋度后的原始源项。
均值在原来的概率律下取，有限化不会改写它。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter
open scoped ENNReal

variable {o q : ℤ} {L ℓ B A U K a b c p : ℝ} {s : ℤ → ℝ} {v : Velocity}
    {F : ℝ → Residual}
    {X : ↥(Finset.Ico o q) → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)] [∀ j, SecondCountableTopology (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, OpensMeasurableSpace (X j)]
    {ν : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (ν j)]
    {G : ∀ j, X j → Residual} {V : ∀ j, X j → ℝ → RawForce}

def lowerEdge (B s : ℝ) := s - 2*Scale.τ B/3
def upperEdge (B s : ℝ) := s + 2*Scale.τ B/3

def selectedSource {I : Finset ℤ} {X : ↥I → Type}
    (B : ℝ) (s : ℤ → ℝ) (F : ℝ → Residual) (V : ∀ j, X j → ℝ → RawForce)
    (k : ∀ j, X j) (j : ↥I) :=
  cellSource (Scale.τ B) (s j) F (fun t => projectForce (V j (k j) t))

theorem select_primitive (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hU : 0 ≤ U)
    (hF : ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal U)
    (hgrid : ∀ᵐ t, (∀ j : ↥(Finset.Ico o q), t ∉ cell (Scale.τ B) (s j)) → F t = 0)
    (hcont : ∀ j (φ : SpatialTest), Continuous fun x => G j x φ)
    (hf : ∀ j x, x ∈ (ν j).support → forceNorm (G j x) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j x, x ∈ (ν j).support → stressNorm L (G j x) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hraw : ∀ j x, x ∈ (ν j).support →
      RawImpulse (lowerEdge B (s j)) (upperEdge B (s j)) K (V j x) (G j x))
    (hmean : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ x, G j x φ ∂ν j) = -(∫ r in cell (Scale.τ B) (s j), F r φ)) :
    let I := Finset.Ico o q
    let G₀ := fun j x => G j x - meanResidual (ν j) (G j) (hcont j)
    ∃ k : ∀ j, X j,
      (∀ j, k j ∈ (ν j).support) ∧
      (∀ j : ↥I, RawImpulse (lowerEdge B (s j)) (upperEdge B (s j)) K (V j (k j)) (G j (k j))) ∧
      (∀ j, forceNorm (G₀ j (k j)) ≤ ENNReal.ofReal (2*A*Scale.τ B)) ∧
      (∀ j, stressNorm L (G₀ j (k j)) ≤ ENNReal.ofReal (2*A*Scale.τ B)) ∧
      ∃ h : ∀ j : ↥I, BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j))
        (U + K) (selectedSource B s F V k j), ∀ w : Bands L ℓ,
      let hd := wavelength_pos hL w
      let d := wavelength L w
      let Y := selectedInput (dyadicInput hL ℓ B s G₀) k w
      let Z := selectedSource B s F V k
      let r₀ := coarseRadius B d
      JointBound o q L ℓ B (2*A) p hc' v a b s w Y ∧
      (∀ᵐ t, L⁻¹ • curlX (bandSourceSum hd hL Z t) =
        residualBand hd hL (F t) + residualBand hd hL (∑ j : ↥I, projectForce (V j (k j) t))) ∧
      (∀ T l x,
        TimePrimitive (fun t => partialsSlice l
          (correctedPotential hd hL r₀ v a b s (timeWeights T s) Y h t) x)
          (fun t => partialsSlice l
            (correctedSlope hd hL (√B)⁻¹ r₀ v a b s (timeWeights T s) Y Z t) x) a b) := by
  intro I G₀
  obtain ⟨k,hk,hf',hM',hj⟩ := select_supported hv hB hL hℓ hA hp hc hc' hs hm hcont hf hM
  have hτ := Scale.τ_pos (zero_lt_one.trans_le hB)
  have hr (j : ↥I) := hraw j (k j) (hk j)
  have he (j : ↥I) := (hr j).cell hU hF hb (cell_sub_enlarged hτ.le (s j))
    (hw j) (m := meanResidual (ν j) (G j) (hcont j)) (hmean j)
  let h (j : ↥I) := (he j).1
  refine ⟨k,hk,hr,hf',hM',h,fun w => ?_⟩
  have h₁ := hsp.curl_cellSource (wavelength_pos hL w) hL hgrid
    (μ := fun j t => projectForce (V j (k j) t)) h
  have h₂ := selectedInput_jump (G := G₀) hL hℓ B s k h (a := a) (b := b)
    (fun j => (he j).2) w
  exact ⟨hj w,h₁,fun T l x => (hj w).primitive hv hB hL hℓ hs h h₂ T l x⟩

end CriticalNS.Damped
