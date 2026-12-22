module

public import CriticalNS.Iteration.DampedRawAverage
import Mathlib.Tactic.Positivity

/-!
# 局域构造的无截断时间修正

直接复用已选格点、原始冲量、中心化冲量界及 AppliedCorrection。
平均的是势与其时间导数、误差。既不改变选择，也不再施加一次低通。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter Rotations
open scoped ENNReal NNReal Real

variable {L B ρ P Q K a b : ℝ} {hL : 0 < L} {n : ℕ}
  {v : Velocity} {F G : ℝ → Residual}
  {V H E : Bands L (wavelength L n) → Velocity}

theorem BoundedPartialsOn.average {X : Velocity}
    (h : BoundedPartialsOn X a b) (hs : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (X t)) :
    BoundedPartialsOn (averageVelocity X) a b := by
  choose C hC using h
  intro l
  refine ⟨(‖(24:ℝ)⁻¹‖ * ∑ g : Gamma, (C (l.map g.perm) : ℝ)).toNNReal,?_⟩
  filter_upwards [hs,ae_all_iff.mpr (fun g : Gamma => hC (l.map g.perm))] with t ht hc
  intro x
  rw [averageVelocity,partialsSlice_average ht,norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)).trans
    (Real.le_coe_toNNReal _)
  exact Finset.sum_le_sum fun g _ => by
    rw [norm_smul,norm_axisSign,one_mul,LinearIsometryEquiv.norm_map]
    exact hc g _

theorem TimeCorrection.regularity (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hH : ∀ w, BoundedPartialsOn (H w) a b) :
    (∀ w, TimeLipschitzOn (V w) a b ∧
      TimeLipschitzOn (fun t => physicalCurl L (V w t)) a b) ∧
    BoundedPartialsOn (totalVelocity L H) a b ∧
    TimeLipschitzOn (totalVelocity L V) a b ∧
    TransportOn (totalVelocity L V) a b := by
  have hh (w) := (h.evolution w).slope
  have hp (w) := (h.evolution w).primitive
  have hs (w) := (h.evolution w).smooth
  have hz := BoundedPartialsOn.total hH hh L
  have ht := hz.lipschitz h.primitive
  refine ⟨fun w => ⟨(hH w).lipschitz (hp w),?_⟩,hz,ht,
    ht.transport (fun t hx => (h.total t hx).smooth) (fun t hx => (h.total t hx).solenoidal)⟩
  exact ((hH w).curl (hh w) L).lipschitz fun l x =>
    physicalCurl_primitive_partials L x (hs w) (hh w) (fun j => hp w j x) l

/-- 只需已选列的双范数界即可恢复斜率的定性正则性。 -/
theorem selectedSlope_bounded {o q : ℤ} {s : ℤ → ℝ} {A U ℓ : ℝ}
    {X : ↥(Finset.Ico o q) → Type} {G₀ : ∀ i, X i → Residual}
    {z : ∀ i, X i} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
    (hL : 0 < L) (hv : TransportOn v a b) (hB : 1 ≤ B)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hf : ∀ i, forceNorm (G₀ i (z i)) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hg : ∀ i, stressNorm L (G₀ i (z i)) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hA : 0 ≤ A)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) :
    let Y := fun w => selectedInput (dyadicInput hL ℓ B s G₀) z w
    BoundedPartialsOn (appliedSlope hL B v a b s Y Z T w) a b := by
  intro Y
  have hd := wavelength_pos hL w
  have hY (j : ℤ) (hj : j ∈ Finset.Ico o q) :
      HeatImpulse L (wavelength L w) (√B)⁻¹ (s j) (A * Scale.τ B) (Y w j) := by
    rw [show Y w j = _ from selectedInput_apply _ _ _ (⟨j,hj⟩ : ↥(Finset.Ico o q))]
    exact heatImpulse_of_residual hd hL _ _
      (mul_nonneg hA (Scale.τ_pos (zero_lt_one.trans_le hB)).le) (hf _) (hg _)
  exact fun l => correctedSlope_bound hd hL (hd.trans_le (coarseRadius_ge hB hd))
    hv.continuous hs (R := fun _ => A * Scale.τ B) hY (fun j _ => timeWeights_smooth (T w) s j) hZ l

end CriticalNS.Damped


namespace CriticalNS.Scheme

open CriticalNS.Fourier CriticalNS.Damped CriticalNS.Rotations Pulse Scale ChoiceSpace MeasureTheory Set Filter
open scoped Real ENNReal

variable {ι : Type} {n : ℕ} {D b T m₀ U M α β p c ρ : ℝ} {v : Velocity}
  {F : ℝ → Residual} {d : ι → ℝ} {e g : ℝ → ℝ}
  {z : ↥(timeCells T) → OptionSpace ι} {G : ↥(timeCells T) → Residual}
  {G₀ : ↥(timeCells T) → OptionSpace ι → Residual}
  {Z : ↥(timeCells T) → ℝ → Residual}

theorem grid_average (hD : 0 < D) (hv : TransportOn v α β) (hb : 1 ≤ b)
    (hℓ : b ^ (-γ₂) ≤ wavelength D n) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hρ : 0 < ρ) (hu : 0 ≤ U) (hM : 0 ≤ M)
    (ht : Icc (-gridEnd b T) (gridEnd b T) ⊆ Icc α β)
    (hz : ∀ t ∈ Icc α β, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc α β, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (he : ∀ t ∈ Icc α β, Equivariant (v t))
    (hF : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal M)
    (heF : ∀ᵐ t, EquivariantResidual (F t))
    (hr : ∀ i : ↥(timeCells T), RawImpulse (lowerEdge b (midpoint b i))
      (upperEdge b (midpoint b i)) (rawBudget U) (rawCell D b 2 m₀ d e g i (z i)) (G i))
    (hf : ∀ i, forceNorm (G₀ i (z i)) ≤ ENNReal.ofReal (2*orbitBudget U*τ b))
    (hg : ∀ i, stressNorm D (G₀ i (z i)) ≤ ENNReal.ofReal (2*orbitBudget U*τ b))
    (hZ : ∀ j : ↥(timeCells T), BandSource (freqBall (wavelength D n/D) 2)
      (lowerEdge b (midpoint b j)) (upperEdge b (midpoint b j)) (M+rawBudget U) (Z j))
    (h :
      let V := fun i : ↥(timeCells T) => rawCell D b 2 m₀ d e g i
      let Y := fun w => selectedInput (dyadicInput hD (wavelength D n) b (midpoint b) G₀) z w
      AppliedCorrection hD n (2*orbitBudget U) p hc v α β F (impulseSum V z) (midpoint b)
        Y hZ (fun _ => none) none 0 0 ρ) :
    let ℓ := wavelength D n
    let s := midpoint b
    let V := fun i : ↥(timeCells T) => rawCell D b 2 m₀ d e g i
    let Y := fun w => selectedInput (dyadicInput hD ℓ b s G₀) z w
    let W := fun _ : Bands D ℓ => (none : Option ℝ)
    let P := fun w => averageVelocity (appliedPotential hD v α β s Y hZ W w)
    let H := fun w => averageVelocity (appliedSlope hD b v α β s Y Z W w)
    let E := fun w => averageVelocity (appliedError hD v α β s Y hZ W w)
    let S := selectionP (timeCells T).card b D ℓ
    let A := 2*orbitBudget U
    let R := M+rawBudget U
    let P₀ := potentialTop S A p hc none R
    let Q₀ := potentialOne b γ₂ A hc R
    let K := errorConstant R 0 0 (longConstant b S A p hc none ρ)
    ∃ h₀ : TimeCorrection hD n b ρ P₀ Q₀ K α β v F (impulseSum V z) P H E,
      (∀ w, BoundedPartialsOn (H w) α β) ∧
      (∀ t ∈ Icc α β, (∀ w, Equivariant (physicalCurl D (P w t))) ∧
        Equivariant (totalVelocity D P t)) ∧
      (∀ t, EquivariantResidual (h₀.residual t)) := by
  intro ℓ s V Y W P H E S A R P₀ Q₀ K
  have hb' := zero_lt_one.trans_le hb
  have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hu)
  have hR := add_nonneg hM (rawBudget_nonneg hu)
  have hs (j : ℤ) (hj : j ∈ timeCells T) : s j ∈ Icc α β := ht (timeCells_range hb' hj).1
  have hP := potentialTop_nonneg S hA hp hc none hR
  have hQ := potentialOne_nonneg hb' γ₂ hA hc₀ hc hR
  have hK := errorConstant_nonneg hR (le_refl 0) (longConstant_nonneg hb hA hp hc₀ hc hρ S none) 0
  have h₁ : ∀ᵐ t, forceNorm (impulseSum V z t) ≠ ∞ :=
    Eventually.of_forall (impulseSum_finite (V := V) (z := z)
      (lo := fun i => lowerEdge b (s i)) (hi := fun i => upperEdge b (s i)) (G := G) hr)
  have h₂ : ∀ t, EquivariantResidual (impulseSum V z t) :=
    fun t => (rawCell_sum (timeCells T) D b 2 m₀ d e g z t).2.2
  have h₃ : TimeCorrection hD n b ρ P₀ Q₀ K α β v F (impulseSum V z)
      (appliedPotential hD v α β s Y hZ W) (appliedSlope hD b v α β s Y Z W)
      (appliedError hD v α β s Y hZ W) := h
  have h₄ := h₃.average hv he hb hℓ hρ hP hQ hK hz hΔ
    (hF.mono fun _ hi => (hi.trans_lt ENNReal.ofReal_lt_top).ne) h₁
    (ae_restrict_of_ae heF) (Eventually.of_forall h₂)
  refine ⟨h₄,fun w => ?_,h₄.average_equivariant hv he⟩
  exact (selectedSlope_bounded (G₀ := G₀) (z := z) hD hv hb hs hf hg hA hZ W w).average
    (h₃.evolution w).slope

end CriticalNS.Scheme
