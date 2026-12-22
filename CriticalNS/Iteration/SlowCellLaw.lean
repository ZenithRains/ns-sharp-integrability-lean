module

public import CriticalNS.Iteration.SlowLayer
public import CriticalNS.Scales.SlowTransition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cell Probability Law under Parametric Logarithmic Scales
-/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Slow

open Scale Filter MeasureTheory Damped Radial ChoiceSpace CriticalNS.Scheme CriticalNS.Fourier
open scoped Real ENNReal Topology

variable {N n k : ℕ} {r A M K d g γ p q D d₀ s R c : ℝ} {G : Residual}

theorem cellBounds_polynomial {ρ : ℝ} (hN : 1 ≤ N) (hρ : 0 ≤ ρ) (hm : 0 ≤ M)
    (hM : M ≤ patchScale A * patchWeight (m N n) * ρ)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hl : lossRate d₀ (zeta n * R) ≤ d) :
    cellForceBound n R d₀ ρ M ≤ cellScale A * patchWeight (m N n) * ρ ∧
    cellStressBound n R d₀ d ρ M ≤ cellScale A * patchWeight (m N n) * ρ * d := by
  have hw : 0 ≤ patchWeight (m N n) := (m_nonneg N n).trans (by
    simpa using patchWeight_le (n := n) hN (by decide : 1 ≤ 14))
  have hf := layerForceScale_pos
  have hs := layerStressScale_pos
  have hc := lowMass_pos
  have h₀ := patchWeight_le (n := n) hN (by decide : 2 ≤ 14)
  have h₁ := patchWeight_le (n := n) hN (by decide : 4 ≤ 14)
  constructor
  · refine (cellForceBound_scale hN hρ hm (hl.trans hd₁)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left (cellForceScale A) (cellStressScale A)) hw) hρ)
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hf.le) hρ)
      (mul_le_mul_of_nonneg_left hM
        (by positivity : 0 ≤ max (Real.sqrt 3 * (1 + lowMass)) (variationRate 2)))).trans_eq ?_
    unfold cellForceScale
    ring
  · refine (cellStressBound_scale hN hρ hm hd hl).trans (mul_le_mul_of_nonneg_right ?_ hd)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right (cellForceScale A) (cellStressScale A)) hw) hρ)
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hs.le) hρ)
      (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ max lowMoment 1))).trans_eq ?_
    unfold cellStressScale
    ring

theorem cellBounds_depth {ρ : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hρ : 0 ≤ ρ) {k : ℕ}
    (hk : (k : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n))
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hl : lossRate d₀ (zeta n * R) ≤ d) :
    let M := layerPatchCost n k R 2 4 * ρ
    let C := cellScale A * patchWeight (m N n) * ρ
    cellForceBound n R d₀ ρ M ≤ C ∧ cellStressBound n R d₀ d ρ M ≤ C * d :=
  cellBounds_polynomial hN hρ (mul_nonneg (layerPatchCost_nonneg n k
    (zero_lt_one.trans_le hR) (by norm_num : (2 : ℝ) < 4)) hρ)
    (mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk) hρ) hd hd₁ hl

theorem cell_misfit_polynomial {ρ : ℝ} {A : ℝ} {l : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hD : R ≤ D / 40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hscale : wavelength d₀ l = wavelength D k)
    (hsmall : wavelength D k ≤ 1) (hloss : lossRate d₀ (zeta n * R) ≤ wavelength D k)
    (hg : 0 < γ) (hk : (k : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n))
    (hocc : positionBudget γ (layerPatchCost n k R 2 4 * ρ) l ≤ 1)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    let C := cellScale A * patchWeight (m N n) * ρ
    CellLaw n l D γ d₀ R G C (C * wavelength D k) := by
  have h := cell_misfit_budget n k hR hD h₀ h₂ hscale hg hs ha he hρ hf ht le_rfl hocc
  obtain ⟨hp, hq⟩ := cellBounds_depth hN hR hρ hk
    (wavelength_pos (by linarith : 0 < D) k).le hsmall hloss
  exact CellLaw.mono h hp hq

theorem eventual_lossRate (hK : 0 < K) (hc : 0 < c) (h₁ : q < 11 * p) (h₂ : q < 12 * p) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ d R : ℝ, 0 ≤ d → d ≤ 2 → c * B K N n ^ p ≤ R →
      lossRate d (zeta n * R) ≤ B K N n ^ (-q) := by
  have he := tailEleven_nonneg
  have ht := tailTwelve_nonneg
  filter_upwards [eventually_ge_atTop 1,
    polynomial_rpow_lt hK (sub_pos.mpr h₁)
      (show 0 ≤ tailEleven * (320 / c) ^ 11 by positivity) 22 (by norm_num : (0 : ℝ) < 1 / 2),
    polynomial_rpow_lt hK (sub_pos.mpr h₂)
      (show 0 ≤ tailTwelve * (320 / c) ^ 12 by positivity) 24 (by norm_num : (0 : ℝ) < 1 / 2)]
    with N hN hA hB
  intro n d R hd hd' hr
  have hb := B_pos hN K n
  have hA' := hA n K le_rfl
  have hB' := hB n K le_rfl
  rw [show (22 : ℝ) = (↑(22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hA'
  rw [show (24 : ℝ) = (↑(24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hB'
  apply (div_le_one (Real.rpow_pos_of_pos hb (-q))).mp
  exact (lossRate_scale hb hc hd hd' hr (le_refl _) hN n).trans
    (by linarith only [hA', hB'])

def cellPrice (r d g q K : ℝ) (N n : ℕ) :=
  cellScale (depthScale d g q K) * patchGain r (m N n)

theorem eventual_cellPrice_small (hr : 16 < r) (d g q K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, cellPrice r d g q K N n < ε := by
  have h : Tendsto (fun x => cellScale (depthScale d g q K) * patchGain r x) atTop (𝓝 0) := by
    simpa using (patchGain_tendsto hr).const_mul (cellScale (depthScale d g q K))
  exact Scale.eventually_m (h.eventually (gt_mem_nhds hε))

theorem eventual_cell_misfit_uniform (hr : 16 < r) (hK : 0 < K) (hd : 0 < d) (hg : 0 ≤ g)
    (hγ : 0 < γ) (hq : 0 < q) (hp : q < 11 * p) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let D := 1 / L d g K N n
      let ρ₀ := ρ r N n
      let C := cellPrice r d g q K N n
      Scale.η (B K N n) q ≤ wavelength D k → wavelength D k ≤ 1 →
      ∀ d₀ : ℝ, 1 ≤ d₀ → d₀ < 2 → ∀ l ≤ k, wavelength d₀ l = wavelength D k →
      ∀ R : ℝ, B K N n ^ p ≤ R → R ≤ D / 40 →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal ρ₀ →
        stressNorm D G ≤ ENNReal.ofReal ρ₀ →
      ∀ s ≤ layer n R 2 / D,
        (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
        CellLaw n l D γ d₀ R G C (C * wavelength D k) := by
  have hp₀ : 0 < p := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventual_layer_budget hr (depthScale d g q K) hγ zero_lt_one zero_lt_one,
    eventual_lossRate hK zero_lt_one hp (by linarith : q < 12 * p)] with N hN he htail
  intro n k
  dsimp only
  intro hscale hsmall d₀ h₀ h₂ l hl heq R hR_lo hD G hG hf ht s hs ha
  have hR := (Real.one_le_rpow (B_ge_one hN hK.le n) hp₀.le).trans hR_lo
  have hk := depth_le hN hd hg hq.le hK.le hscale
  have hloss := (htail n d₀ R (zero_le_one.trans h₀) h₂.le (by simpa only [one_mul] using hR_lo)).trans hscale
  simpa only [cellPrice, patchGain, ρ_eq_inv, mul_assoc] using cell_misfit_polynomial hN hR hD h₀ h₂ heq hsmall hloss hγ hk
    ((he n k hk R hR).2 l hl).le hs ha hG (ρ_pos hN r n).le hf ht

end CriticalNS.Slow
