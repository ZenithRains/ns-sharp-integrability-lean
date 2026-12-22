module

public import CriticalNS.Iteration.DampedLocalResidual

/-!
# 一步的局域化方程

低频截断始终先于移动局域化，两个待抵消源各自保留。
总场等式和逐带交换子的等式使用相同的时间代表。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations CriticalNS.Scheme Scale MeasureTheory Set Filter
open scoped Real ENNReal NNReal

variable {D b a c q α β P Q : ℝ} {k n : ℕ} {E : ℝ → ℝ} {K : ℝ≥0}
  {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual}
  {hD : 0 < D} {U X Y : Bands D (wavelength D k) → Velocity}

theorem Scale.gate_or_quiet {t : ℝ} (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (hv : energyTime E b a t ≤ 2 → v t = 0) :
    gateTime E b a q t = 1 ∨ v t = 0 := by
  rcases le_total (5*q) (energyTime E b a t) with ht | ht
  · exact Or.inl (switch_one hq ht)
  exact Or.inr (hv (ht.trans h₀))

namespace Damped.TimeCorrection

theorem localres (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (hX : ∀ w, BoundedPartialsOn (X w) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ w, Equivariant (physicalCurl D (U w t)))
    (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (heq : D = b/a)
    (hv : ∀ t ∈ Icc α β, SmoothSlice (v t))
    (hg : ∀ᵐ t ∂volume.restrict (Icc α β), gateTime E b a q t = 1 ∨ v t = 0) :
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    let ν := (√b)⁻¹
    let Z := totalVelocity D U
    let H := totalVelocity D X
    let W := m.projected Z
    let W' := m.projectedSlope Z H
    let hℓ := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      ∃ (hR : 0 < R t) (hL : R t ≤ D/40) (hv₀ : SmoothSlice (v t))
        (hz : SmoothSlice (Z t)) (hw : SmoothSlice (W t)) (_ : SmoothSlice (W' t))
        (hy : LinearBounds D (layer n (R t) 17 / D)
          (linearForceFactor n c K P Q * linearForceSeries b (R t) k)
          (linearStressFactor n c K P Q * linearStressSeries b (R t))
          (m.linear D ν Z t)),
        let S := localResidual n hR hL hℓ (gateTime E b a q t) hv₀ hz hw hy.smooth
          (F t) (G t) (h.residual t)
        (∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν (v t) (W t) (W' t)) = S φ) ∧
        (∀ A X₀, SmoothSlice X₀ → StepEquation D ν (v t) X₀ A →
          StepEquation D ν (v t+W t) (X₀+W' t) (A+S)) ∧
        (∀ x, HasDerivAt (fun s => W s x) (W' t x) t) := by
  subst D
  intro R m ν Z H W W' hℓ
  have hz := h.trace_total hX
  have hw := hz.projected hab m
  filter_upwards [h.linear_step hX hab he n hE hK hc hsmall hb ha hq hδ hP hQ rfl,
    h.zeq,ae_restrict_mem measurableSet_Icc,hz.slope,hw.slope,hg] with t ht h₀ hm hH hW hg'
  have h₁ := extendedRadius_floor hc hb ha hq E t
  have h₂ := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hR : 0 < R t := h₁.1.trans_le h₁.2
  have hL : R t ≤ b/a/40 := h₂.1.trans h₂.2.le
  refine ⟨hR,hL,hv t hm,hz.smooth t hm,hw.smooth t hm,hW,ht.1,?_⟩
  intro S
  have hr : ∀ φ : SpatialTest, boxPair (b/a) φ (rawMomentum (b/a) ν (v t) (W t) (W' t)) = S φ :=
    raw_localres n hR hL hℓ (hv t hm) (hz.smooth t hm) (hw.smooth t hm) hH hW ht.1.smooth
      hg' h₀ ht.2.2.1
  exact ⟨hr,fun _ _ hX hA => hA.add_raw (hv t hm) (hw.smooth t hm) hX hW hr,ht.2.2.2.2⟩

theorem localres_sum {σ : ℝ} {R G₀ : ℝ → ℝ} {ψ : ℝ → Torus → ℝ}
    (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (hX : ∀ w, BoundedPartialsOn (X w) α β) (hab : α ≤ β)
    (m : MovingCut α β σ (relativeRadius D R) (deriv (relativeRadius D R))
      (layerGate n D 13 17 R G₀) ψ) (ν : ℝ) :
    let Z := fun w t => physicalCurl D (U w t)
    let W := fun w => m.projected (Z w)
    let A := fun w => m.linear D ν (Z w)
    let z := totalVelocity D U
    let hℓ := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      ∃ (hZ : ∀ w, SmoothSlice (Z w t)) (hW : ∀ w, SmoothSlice (W w t))
        (hA : ∀ w, SmoothSlice (A w t)),
        ∀ (hR : 0 < R t) (hL : R t ≤ D/40) (hv₀ : SmoothSlice (v t))
          (hz : SmoothSlice (z t)) (hw : SmoothSlice (m.projected z t))
          (hy : SmoothSlice (m.linear D ν z t)),
          let C := gatedLayer n hR hL (G₀ t)
          localResidual n hR hL hℓ (G₀ t) hv₀ hz hw hy (F t) (G t) (h.residual t) =
            -C (lowResidual hℓ (F t)) - C (lowResidual hℓ (G t)) + C (h.residual t) +
            (∑ w, sliceResidual D (hA w)) +
            (∑ w, advectionCommutator n hR hL hv₀ (hZ w) (hW w)) +
            stressResidual D (smooth_outerTensor hw hw) -
            C (stressResidual D (smooth_outerTensor hz hz)) := by
  intro Z W A z hℓ
  filter_upwards [h.linear_sum hX hab m ν,m.slope_outside,
    ae_restrict_mem measurableSet_Icc] with t ha hd ht
  have hZ (w) : SmoothSlice (Z w t) := (h.trace_band hX w).smooth t ht
  have hW (w) : SmoothSlice (W w t) := smooth_leray (m.smooth_input ht (hZ w))
  have hA (w) : SmoothSlice (A w t) :=
    linearInput_smooth D ν (m.pos t) (m.radius t ht) m.small (m.smooth t ht)
      hd.1 (m.support t ht) hd.2 (hZ w) _
  refine ⟨hZ,hW,hA,?_⟩
  intro hr hL hv hz hw hy
  exact localResidual_sum n hr hL hℓ _ hv hz hw hy hZ hW hA rfl
    ((h.moving_sum hX hab m).2.1 t ht).symm ha.symm _ _ _

end Damped.TimeCorrection
end CriticalNS
