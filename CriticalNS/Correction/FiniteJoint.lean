module

public import CriticalNS.Correction.OptionSupport
public import CriticalNS.Correction.DampedJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从连续的完整选项直接得到同时选取需要的有限输入。每格使用原概率的中心。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped ENNReal
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {D ℓ B : ℝ} {μ : Measure X}
    [IsProbabilityMeasure μ] {q : X → Residual}

theorem finite_centered (hD : 0 < D) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (hf : ∀ x ∈ μ.support, forceNorm (q x) ≤ ENNReal.ofReal B)
    (hs : ∀ x ∈ μ.support, stressNorm D (q x) ≤ ENNReal.ofReal B) :
    let G := fun x => q x - meanResidual μ q hc
    ∃ (n : ℕ) (o : Fin n → X) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ (bandTests (freqBall (ℓ/D) 2)) + 1 ∧
      (∀ i, o i ∈ μ.support) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, forceNorm (G (o i)) ≤ ENNReal.ofReal (2*B)) ∧
      (∀ i, stressNorm D (G (o i)) ≤ ENNReal.ofReal (2*B)) ∧
      ∀ φ ∈ bandTests (freqBall (ℓ/D) 2), (∑ i, p i • G (o i)) φ = 0 := by
  obtain ⟨n,o,p,hn,ho,hp,ht,hc₀,_⟩ := finite_band_options (q := q) (μ := μ)
    (G := meanResidual μ q hc) hD hℓ hc (fun _ => rfl)
  have hf' : ∀ᵐ x ∂μ, forceNorm (q x) ≤ ENNReal.ofReal B :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono hf
  have hs' : ∀ᵐ x ∂μ, stressNorm D (q x) ≤ ENNReal.ofReal B :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono hs
  exact ⟨n,o,p,hn,ho,hp,ht,
    fun i => center_dualSize hc hB hf' (hf _ (ho i)),
    fun i => center_dualSize hc hB hs' (hs _ (ho i)),hc₀⟩


section Families
variable [Scale.Exponents] {o q₀ : ℤ} {Z : ↥(Finset.Ico o q₀) → Type}
    [∀ j, TopologicalSpace (Z j)] [∀ j, CompactSpace (Z j)] [∀ j, SecondCountableTopology (Z j)]
    [∀ j, MeasurableSpace (Z j)] [∀ j, OpensMeasurableSpace (Z j)]
    {ν : ∀ j, Measure (Z j)} [∀ j, IsProbabilityMeasure (ν j)]
    {F : ∀ j, Z j → Residual} {s : ℤ → ℝ} {v : Velocity} {a b c p A : ℝ}

theorem select_supported (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hD : 0 < D) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q₀, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q₀) : Set ℤ))
    (hcont : ∀ j (φ : SpatialTest), Continuous fun x => F j x φ)
    (hf : ∀ j x, x ∈ (ν j).support → forceNorm (F j x) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j x, x ∈ (ν j).support → stressNorm D (F j x) ≤ ENNReal.ofReal (A * Scale.τ B)) :
    let G := fun j x => F j x - meanResidual (ν j) (F j) (hcont j)
    ∃ k : ∀ j, Z j, (∀ j, k j ∈ (ν j).support) ∧
      (∀ j, forceNorm (G j (k j)) ≤ ENNReal.ofReal (2*A*Scale.τ B)) ∧
      (∀ j, stressNorm D (G j (k j)) ≤ ENNReal.ofReal (2*A*Scale.τ B)) ∧
      ∀ w : Bands D ℓ, JointBound o q₀ D ℓ B (2*A) p hc' v a b s w
        (selectedInput (dyadicInput hD ℓ B s G) k w) := by
  intro G
  have ht := Scale.τ_pos (zero_lt_one.trans_le hB)
  have h (j : ↥(Finset.Ico o q₀)) :=
    finite_centered (μ := ν j) hD hℓ (mul_nonneg hA ht.le) (hcont j) (hf j) (hM j)
  simp only [← mul_assoc 2 A] at h
  choose n r P hn hr hP hP' hf' hM' hzero using h
  obtain ⟨k,hk⟩ := lemma_3_3_tests (G := fun j i => G j (r j i)) (P := P) hv hB hD hℓ
    (mul_nonneg (by norm_num) hA) hp hc hc' hs hm (fun j i => (hP j i).le) hP' hf' hM' hzero
  exact ⟨fun j => r j (k j), fun j => hr j (k j), fun j => hf' j (k j),
    fun j => hM' j (k j),hk⟩

end Families

end CriticalNS.Scheme
