module

public import CriticalNS.Iteration.GridModulation
public import CriticalNS.Iteration.FilteredPrice
public import CriticalNS.Iteration.GridSourceFixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 点力的力范数按切换质量逐项求和。先对完整轨道使用等变性，再对总和使用滤波和局域化。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

open Radial
variable {i : GridIndex J} {n : ℕ} {E : ℝ → ℝ} {a c : ℝ} {H : ℝ≥0}

open scoped ENNReal RealInnerProductSpace
variable {U : ℝ}

theorem gridPointSource_force (hb : 0 < b) (hd : ∀ k, 0 < d k) {p : GridCopy J}
    (hi : p.1 ∈ selectedOrbits z) :
    forceNorm (projectForce (gridPointSource D Q d b m e G z t p)) ≤
      ENNReal.ofReal (switchWeight Q d b m e G z t p.1) := by
  refine (forceNorm_le_iff (switchWeight_nonneg hb hd hi)).mpr ?_
  intro φ hφ
  have hr := gridRadius_pos hb hd Q hi
  have hi' (x : Torus) : |⟪gridCopyDir z p, φ.val x⟫| ≤ 1 := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [gridCopyDir_norm, one_mul]
    exact hφ x
  rw [projectForce_apply, gridPointSource_apply, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*π*gridRadius Q d b z p.1 ^ 3 by positivity)]
  refine (mul_le_mul_of_nonneg_left (hi' _) (by positivity)).trans ?_
  unfold switchWeight impulseMass
  exact le_of_eq (by ring)

theorem grid_source_force (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hU : 0 ≤ U)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (t : ℝ) :
    forceNorm (impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t) ≤
      ENNReal.ofReal (switchBudget U) := by
  rw [impulseSum_copies hD hb hd, ← Finset.sum_attach]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (switchWeight_total hb hd hU hL t))
  exact dualSize_copies (T := forceTest)
    (fun i hi => switchWeight_nonneg hb hd (mem_openOrbits.mp hi).1)
    (fun p => gridPointSource_force hb hd (mem_openOrbits.mp (copies_mem.mp p.property)).1)

theorem grid_source_equivariant :
    EquivariantResidual (impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t) :=
  impulseSum_equivariant (fun _ g => rawCell_equivariant _ _ _ g)


def filteredForce (n : ℕ) (A P M : ℝ) :=
  layerForceCost n 13 17 * ((1+lowMass)*A + lowMass*P) +
    (1+layerForceCost n 13 17) * ((1+lowMass)*M)

def filteredStress (n : ℕ) (A P M : ℝ) :=
  layerStressCost n 13 17 * (lowMoment*A + lowMass*P) +
    (1+layerStressCost n 13 17) * (lowMoment*M)

variable {F F₀ μ : ℝ → Residual} {q ℓ A P M : ℝ}

theorem LocalSource.filter_price (h : LocalSource n E c b a D A F)
    (ha : 0 < a) (hq : 0 < q) (hsmall : 5*q ≤ 2) (hD : 0 < D) (hℓ : 0 < ℓ)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (he : ∀ᵐ t, EquivariantResidual (F₀ t))
    (hf : ∀ᵐ t, forceNorm (F t - F₀ t) ≤ ENNReal.ofReal P)
    (hs : ∀ᵐ t, stressNorm D (F t - F₀ t) ≤ ENNReal.ofReal (P*ℓ))
    (heμ : ∀ t, EquivariantResidual (μ t))
    (hm : ∀ t, forceNorm (μ t) ≤ ENNReal.ofReal M) :
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a q t)
      (hr : extendedRadius E c b a q t ≤ D/40),
      let C := gatedLayer n hR hr (gateTime E b a q t)
      let h' := div_pos hℓ hD
      C (μ t) = μ t →
      DualPrice D (F t - C (lowResidual h' (F₀ t)) +
        (lowResidual h' (μ t) - C (lowResidual h' (μ t))))
        (filteredForce n A P M) (filteredStress n A P M * ℓ) := by
  filter_upwards [h.fixed ha hq hsmall, h.force, h.equiv, he, hf, hs]
    with t hfix hforce heq he₀ hft hst
  intro hR hr C h' hμ
  have hold := DualPrice.prior_gated n hR hr h' hA (gateTime_abs E b a q t)
    heq he₀ (hfix hR hr) hforce ⟨hft,hst,hP,mul_nonneg hP hℓ.le⟩
  have hnew := DualPrice.impulse_gated n hR hr h' hM (gateTime_abs E b a q t)
    (heμ t) hμ (hm t)
  refine (hold.add hnew).mono le_rfl (le_of_eq ?_)
  unfold filteredStress
  field_simp

theorem grid_filtered_price (h : LocalSource n E c b a D A F)
    (ha : 0 < a) (hb : 0 < b) (hsmall : 5*η b γ₁ ≤ 2) (hD : 0 < D) (hℓ : 0 < ℓ)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hU : 0 ≤ U)
    (he : ∀ᵐ t, EquivariantResidual (F₀ t))
    (hf : ∀ᵐ t, forceNorm (F t - F₀ t) ≤ ENNReal.ofReal P)
    (hs : ∀ᵐ t, stressNorm D (F t - F₀ t) ≤ ENNReal.ofReal (P*ℓ))
    (hd : ∀ k, 0 < d k)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) (η b γ₁) e G j (kind (z j).1))) :
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a (η b γ₁) t)
      (hr : extendedRadius E c b a (η b γ₁) t ≤ D/40),
      let C := gatedLayer n hR hr (gateTime E b a (η b γ₁) t)
      let h' := div_pos hℓ hD
      let w := impulseSum (fun j : ↥J => rawCell D b Q (η b γ₁) d e G j) z t
      C w = w →
      DualPrice D (F t - C (lowResidual h' (F₀ t)) +
        (lowResidual h' w - C (lowResidual h' w)))
        (filteredForce n A P (switchBudget U)) (filteredStress n A P (switchBudget U) * ℓ) :=
  h.filter_price ha (η_pos hb _) hsmall hD hℓ hA hP (switchBudget_nonneg hU) he hf hs
    (fun _ => grid_source_equivariant) (grid_source_force hD hb hd hU hL)


end CriticalNS.Scheme
