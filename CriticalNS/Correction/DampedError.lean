module

public import CriticalNS.Correction.DampedAppliedPrefix

public import CriticalNS.Correction.DampedSolution
public import CriticalNS.Correction.DampedAdvection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# 势方程的误差分解

扩散交换、截断、阻尼和短项输运分别使用真实的物理导数。
在势方程中去掉输运生成元中的阻尼，故误差里该项取负号。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter
open scoped ENNReal Real

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {lo hi : ↥I → ℝ} {Z : ↥I → ℝ → Residual}
  {A U L r₀ d ν ℓ a b t B : ℝ} {v : Velocity} {S : Finset Freq}

def potentialError (hd : 0 < d) (hL : 0 < L) (ν r₀ : ℝ) (v : Velocity)
    (a b : ℝ) (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j)) (t : ℝ) : Slice :=
  cutoffError L r₀ v a b I s ω Y t + commutatorError ν L r₀ v a b I s ω Y t -
    dampingTerm L r₀ v t (prefixSolution L r₀ v a b I s ω Y t t) +
    transportPart L ν (coarseVelocity L r₀ (v t)) (shortSum hd hL a b s h t)

theorem potential_equation (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j)) :
    correctedSlope hd hL ν r₀ v a b s ω Y Z t +
      transportPart L ν (coarseVelocity L r₀ (v t)) (correctedPotential hd hL r₀ v a b s ω Y h t) =
    potentialError hd hL ν r₀ v a b s ω Y h t - bandSourceSum hd hL Z t := by
  rw [correctedSlope, prefixSlope,transportDiffusion_eq,correctedPotential,potentialError,
    transportPart_add (smooth_prefixSolution hL h₀ hv ht hs hY ω) (shortSum_smooth hd hL a b s h t)]
  abel

theorem smooth_dampingTerm {f : Slice} (hL : 0 < L) (r₀ : ℝ) (v : Velocity)
    (t : ℝ) (hf : SmoothSlice f) : SmoothSlice (dampingTerm L r₀ v t f) :=
  (smooth_scalar_product (majorant_smooth hL r₀ v t) hf).smul _

theorem smooth_potentialError (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j)) :
    SmoothSlice (potentialError hd hL ν r₀ v a b s ω Y h t) := by
  have he : SmoothSlice (cutoffError L r₀ v a b I s ω Y t) :=
    smooth_prefixSolution hL h₀ hv ht hs hY _
  have hc := smooth_commutatorError hL h₀ hv ht hs hY ω ν
  have hk := smooth_dampingTerm hL r₀ v t (smooth_prefixSolution hL h₀ hv ht hs hY ω)
  have hr := smooth_transportPart (smooth_coarse hL r₀ (v t)) (shortSum_smooth hd hL a b s h t) L ν
  exact ((he.add hc).sub hk).add hr

theorem sliceNorm_error (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j)) :
    sliceNorm L d 1 1 (potentialError hd hL ν r₀ v a b s ω Y h t) ≤
      sliceNorm L d 1 1 (cutoffError L r₀ v a b I s ω Y t) +
      sliceNorm L d 1 1 (commutatorError ν L r₀ v a b I s ω Y t) +
      sliceNorm L d 1 1 (dampingTerm L r₀ v t (prefixSolution L r₀ v a b I s ω Y t t)) +
      sliceNorm L d 1 1
        (transportPart L ν (coarseVelocity L r₀ (v t)) (shortSum hd hL a b s h t)) := by
  have he : SmoothSlice (cutoffError L r₀ v a b I s ω Y t) :=
    smooth_prefixSolution hL h₀ hv ht hs hY _
  have hc := smooth_commutatorError hL h₀ hv ht hs hY ω ν
  have hk := smooth_dampingTerm hL r₀ v t (smooth_prefixSolution hL h₀ hv ht hs hY ω)
  have hr := smooth_transportPart (smooth_coarse hL r₀ (v t)) (shortSum_smooth hd hL a b s h t) L ν
  exact (sliceNorm_add_le L d 1 le_rfl ((he.add hc).sub hk) hr).trans (add_le_add
    ((sliceNorm_sub_le L d 1 le_rfl (he.add hc) hk).trans
      (add_le_add (sliceNorm_add_le L d 1 le_rfl he hc) le_rfl)) le_rfl)

def shortTransportRate (B U : ℝ) := shortConstant U *
  (8 * (3 / π) ^ 3 * (1 + B ^ (-(1 - Scale.α))) * B ^ (-(2 - Scale.α)) + (B ^ 2)⁻¹)

theorem shortTransportRate_nonneg (hB : 0 < B) (hU : 0 ≤ U) :
    0 ≤ shortTransportRate B U :=
  mul_nonneg (shortConstant_nonneg hU) (by positivity)

theorem shortSum_transport (hd : 0 < d) (hL : 0 < L) (hB : 1 ≤ B)
    (hU : 0 ≤ U)
    (h : ∀ j : ↥I, BandSource S (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hsp : Spaced I s (Scale.τ B))
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) (a b : ℝ) :
    sliceNorm L d 1 1 (transportPart L (√B)⁻¹ (coarseVelocity L (coarseRadius B d) (v t))
      (shortSum hd hL a b s h t)) ≤ ENNReal.ofReal (shortTransportRate B U * d⁻¹) := by
  have hB' := zero_lt_one.trans_le hB
  have hτ := Scale.τ_pos hB'
  have hh := (shortSum_bounds hd hL h hU hsp (ρ := 2*Scale.τ B/3)
    (by positivity) (by linarith) (fun _ => le_rfl) (fun _ => le_rfl) a b t 3).1
  rw [show bandPotentialConstant 3 * (U * (2*Scale.τ B/3) * d) = shortConstant U * Scale.τ B * d by
    unfold shortConstant; ring] at hh
  refine (short_transport_exact hL hd (hd.trans_le (coarseRadius_ge hB hd)) hB' hv hΔ
    (shortSum_smooth hd hL a b s h t) hh).trans_eq ?_
  rw [short_transport_scale hB' hd]
  rfl


section Joint

variable {o q : ℤ} {γ c p z : ℝ} {hc : c < 1/4} {w : Bands L ℓ}
    {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
    {T : Option ℝ}

def errorRate (B d U R C W D : ℝ) : ℝ :=
  R + (C*W + D) * commutatorScale B d (3/2) + shortTransportRate B U * d⁻¹

theorem errorRate_nonneg (hB : 0 < B) (hd : 0 < d) (hU : 0 ≤ U) {R C W D : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hW : 0 ≤ W) (hD : 0 ≤ D) :
    0 ≤ errorRate B d U R C W D := by
  have hh := shortTransportRate_nonneg hB hU
  have hσ := sigma_pos hd
  unfold errorRate commutatorScale
  positivity

theorem JointBound.error (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b) (hU : 0 ≤ U)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B)
    {R : ℝ} (hR : 0 ≤ R)
    (hcut : sliceNorm L (wavelength L w) 1 1 (cutoffError L
      (coarseRadius B (wavelength L w)) v a b (Finset.Ico o q) s (timeWeights T s) Y t)
      ≤ ENNReal.ofReal R) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := potentialError (wavelength_pos hL w) hL (√B)⁻¹ (coarseRadius B d)
      v a b s (timeWeights T s) Y h t
    let P := selectionP I.card B L ℓ
    let C := selectedCommutatorConstant B γ P A p hc T z
    let W := heatWindow d (√B)⁻¹ ((2*p+c)/3) a t
    let D := selectedDampingConstant B γ d P A p hc T z
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal (errorRate B d U R C W D) := by
  let d := wavelength L w
  let P := selectionP (Finset.Ico o q).card B L ℓ
  have hd : 0 < d := wavelength_pos hL w
  have hB' := zero_lt_one.trans_le hB
  have h₀ := hd.trans_le (coarseRadius_ge hB hd)
  have hΔt := hΔ t ⟨ht.1,le_rfl⟩
  have he := sliceNorm_error hd hL h₀ hv.continuous ht hs (fun j hj => (hy.1 j hj).smooth hd hL t)
    (timeWeights T s) (√B)⁻¹ h
  have hco := hy.commutator hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hΔ
  have hda := hy.damping hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hΔt
  have hsh := shortSum_transport hd hL hB hU h hsp (hv.smooth t ht) hΔt a b
  refine he.trans ((add_le_add (add_le_add (add_le_add hcut hco) hda) hsh).trans_eq ?_)
  have hW := heatWindow_nonneg (by positivity : 0 < (2*p+c)/3) hd
    (by positivity : 0 < (√B)⁻¹) ht.1
  have hC := selectedCommutatorConstant_nonneg hB' hA hp hc₀ hc hz γ P T
  have hD := selectedDampingConstant_nonneg hB hd hA hp hc₀ hc hz γ P T
  have hK := shortTransportRate_nonneg hB' hU
  have hS : 0 ≤ commutatorScale B d (3/2) := by
    have hs' := sigma_pos hd
    unfold commutatorScale
    positivity
  rw [← ENNReal.ofReal_add hR (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),errorRate]
  congr 1
  ring

end Joint
end CriticalNS.Damped
