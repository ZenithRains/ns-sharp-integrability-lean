module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import CriticalNS.Correction.BogovskiiJets
public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Correction.CellCorrections
public import CriticalNS.Correction.CellMisfits
public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Iteration.DampedBudgets
public import CriticalNS.Iteration.EnergySwitches
public import CriticalNS.Scales.Logarithmic
public import CriticalNS.Scales.Regimes
public import CriticalNS.Transport.ResidualRiesz
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid Polynomial Budgets, Strong Time Control, and Segment Time Derivatives

Monograph chapter `CriticalNS.Iteration.DampedTime` consolidating 19 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Set Filter CriticalNS.Fourier CriticalNS.Scheme CriticalNS.Damped CriticalNS.Rotations
open scoped Real FourierTransform Topology NNReal

namespace CriticalNS.Fourier

/-!
## Residual Scaling

Exact scaling when an error acts on the divergence-free test space; infinite dual norms and zero multiples are allowed.
-/

open UnitAddTorus Rotations Chart
open scoped RealInnerProductSpace ContDiff ComplexConjugate ENNReal

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dualSize_scaled (J : V →ₗ[ℝ] E) (G : V →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    dualSize (a • J) (c • G) = ENNReal.ofReal (|c| / a) * dualSize J G := by
  unfold dualSize; simp_rw [ENNReal.mul_iSup]
  have ha0 : a ≠ 0 := ha.ne'; have hca : 0 ≤ |c| / a := by positivity
  refine le_antisymm (iSup_le fun v => iSup_le fun hv => ?_) (iSup_le fun v => iSup_le fun hv => ?_)
  · refine le_iSup_of_le (a • v) (le_iSup_of_le (by simpa [LinearMap.smul_apply, map_smul] using hv) ?_)
    rw [← ENNReal.ofReal_mul hca]; apply le_of_eq; congr 1
    simp [LinearMap.smul_apply, map_smul, smul_eq_mul, abs_mul, abs_of_pos ha]; field_simp
  · refine le_iSup_of_le (a⁻¹ • v) (le_iSup_of_le
      (by simpa [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ ha0] using hv) ?_)
    rw [← ENNReal.ofReal_mul hca]; apply le_of_eq; congr 1
    simp [LinearMap.smul_apply, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ha)]; ring

private theorem stressTest_scale (D : ℝ) : stressTest D = D⁻¹ • stressTest 1 :=
  LinearMap.ext fun _ => ContinuousMap.ext fun _ => by
    simp only [LinearMap.smul_apply, ContinuousMap.smul_apply, stressTest_apply, spatialGradient,
      inv_one, one_smul, smul_neg]

theorem forceNorm_smul (c : ℝ) (G : Residual) : forceNorm (c • G) = ENNReal.ofReal |c| * forceNorm G := by
  simpa [forceNorm] using dualSize_scaled forceTest G zero_lt_one c

theorem stressNorm_rescale {D : ℝ} (hD : 0 < D) (c : ℝ) (G : Residual) :
    stressNorm D (c • G) = ENNReal.ofReal (|c| * D) * stressNorm 1 G := by
  unfold stressNorm; rw [stressTest_scale D, dualSize_scaled _ _ (inv_pos.mpr hD), div_inv_eq_mul]

theorem stressNorm_restore {D : ℝ} (hD : 0 < D) (c : ℝ) (G : Residual) :
    stressNorm 1 (c • G) = ENNReal.ofReal (|c| / D) * stressNorm D G := by
  unfold stressNorm; rw [show stressTest 1 = D • stressTest D by rw [stressTest_scale D, smul_inv_smul₀ hD.ne'],
    dualSize_scaled _ _ hD]

end CriticalNS.Fourier

namespace CriticalNS.Slow

/-!
## Dyadic Patch and Occupation Layer Decay for Arbitrary `r > 16`

For any residual exponent `r > 16`, both the cell patch gain `m_n^{14} (1 + log m_n)^3 m_n^{-r}`
and the 4D position occupation gain `m_n^{16} (1 + log m_n)^4 m_n^{-r}` decay to zero as `m_n → ∞`.
-/

open Scale Radial

variable {r A γ R : ℝ} {N n k l : ℕ}

section
variable [CriticalNS.Scale.Exponents]
@[expose] def patchWeight (x : ℝ) := x ^ patchWeightExp * logFactor x ^ 3
@[expose] def patchGain (r x : ℝ) := patchWeight x * (x ^ r)⁻¹
private def occupationGain (r x : ℝ) := x ^ occupationExp * logFactor x ^ 4 * (x ^ r)⁻¹
end

theorem ρ_pos (hN : 1 ≤ N) (r : ℝ) (n : ℕ) : 0 < ρ r N n := Real.rpow_pos_of_pos (m_pos hN n) (-r)

variable [CriticalNS.Scale.Exponents]

private theorem patchWeight_le (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ 10) : m N n ^ j ≤ patchWeight (m N n) := by
  have hj' : (j : ℝ) ≤ patchWeightExp := by
    have : (j : ℝ) ≤ 10 := by exact_mod_cast hj
    unfold patchWeightExp; linarith [one_lt_shellExp]
  exact ((Real.rpow_natCast (m N n) j).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (Tail.m_ge_one hN n) hj')).trans
    (le_mul_of_one_le_right (Real.rpow_nonneg (m_nonneg N n) _) (one_le_pow₀ (logFactor_ge hN n)))

private theorem occupationGain_tendsto (hr : occupationExp < r) : Tendsto (occupationGain r) atTop (𝓝 0) := by
  let ε : ℝ := (r - occupationExp) / 4; have hε : 0 < ε := by unfold ε; linarith
  have hlog : Tendsto (fun x : ℝ => logFactor x / x ^ ε) atTop (𝓝 0) := by
    simpa only [logFactor, add_div, zero_add] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_rpow_atTop hε)).add
        (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  refine (show Tendsto (fun x : ℝ => (logFactor x / x ^ ε) ^ 4) atTop (𝓝 0) by simpa using hlog.pow 4).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [div_pow, ← Real.rpow_natCast (x ^ ε) 4, ← Real.rpow_mul hx.le,
    show ε * (↑(4 : ℕ) : ℝ) = r - occupationExp by unfold ε; push_cast; ring,
    div_eq_mul_inv, ← Real.rpow_neg hx.le, show -(r - occupationExp) = occupationExp + -r by ring,
    Real.rpow_add hx, Real.rpow_neg hx.le]
  unfold occupationGain; ring

private theorem patchGain_tendsto (hr : occupationExp < r) : Tendsto (patchGain r) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (occupationGain_tendsto hr)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have : 0 ≤ logFactor x := by unfold logFactor; linarith [Real.log_nonneg hx]
    have : 0 ≤ x := zero_le_one.trans hx; unfold patchGain patchWeight; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog : 1 ≤ logFactor x := by unfold logFactor; linarith [Real.log_nonneg hx]
    have hx₀ : 0 ≤ x := zero_le_one.trans hx
    have he : patchWeightExp ≤ occupationExp := by unfold patchWeightExp occupationExp; linarith
    unfold patchGain patchWeight occupationGain
    gcongr; decide

private theorem layerPatchCost_scale (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hk : (k : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n)) :
    layerPatchCost n k R 2 4 ≤ patchScale A * patchWeight (m N n) := by
  have := patchPolynomial_nonneg; have := layerFactor_pos n (by norm_num : (2 : ℝ) < 4)
  have := cellLayerScale_pos; have hm := m_pos hN n; have hf := layerFactor_cell_sharp hN n
  refine (layerPatchCost_polynomial n k hR (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 4) (by norm_num)).trans ?_
  calc _ ≤ patchPolynomial * (cellLayerScale * Scale.m N n ^ shellExp) ^ 4 *
            (A * m N n ^ 2 * logFactor (m N n)) ^ 3 := by gcongr
    _ = patchScale A * ((m N n ^ shellExp) ^ (4 : ℕ) * m N n ^ (6 : ℕ)) * logFactor (m N n) ^ 3 := by
        unfold patchScale; ring
    _ = patchScale A * patchWeight (m N n) := by
        rw [← Real.rpow_mul_natCast hm.le, ← Real.rpow_natCast (m N n) 6, ← Real.rpow_add hm]
        unfold patchWeight patchWeightExp; ring_nf

private theorem eventual_layer_budget (hr : occupationExp < r) (A : ℝ) (hγ : 0 < γ)
    {εH εP : ℝ} (hH : 0 < εH) (hP : 0 < εP) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, (k : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n) →
      ∀ R : ℝ, 1 ≤ R → layerPatchCost n k R 2 4 * ρ r N n < εH ∧
        ∀ l ≤ k, positionBudget γ (layerPatchCost n k R 2 4 * ρ r N n) l < εP := by
  have hh : ∀ᶠ x in atTop, patchScale A * patchGain r x < εH :=
    (show Tendsto (fun x => patchScale A * patchGain r x) atTop (𝓝 0) by
      simpa using (patchGain_tendsto hr).const_mul (patchScale A)).eventually (gt_mem_nhds hH)
  have hp : ∀ᶠ x in atTop, layerOccupationCost A γ * occupationGain r x < εP :=
    (show Tendsto (fun x => layerOccupationCost A γ * occupationGain r x) atTop (𝓝 0) by
      simpa using (occupationGain_tendsto hr).const_mul (layerOccupationCost A γ)).eventually (gt_mem_nhds hP)
  filter_upwards [eventually_ge_atTop (1 : ℕ), Scale.eventually_m hh, Scale.eventually_m hp] with N hN hn hp'
  intro n k hk R hR
  have hρ := ρ_pos hN r n; have ht := layerPatchCost_scale hN hR hk
  refine ⟨(mul_le_mul_of_nonneg_right ht hρ.le).trans_lt (by simpa [ρ_eq_inv, patchGain, mul_assoc] using hn n),
    fun l hl => (?_ : positionBudget γ (layerPatchCost n k R 2 4 * ρ r N n) l ≤
      layerOccupationCost A γ * occupationGain r (m N n)).trans_lt (hp' n)⟩
  have := bandCost_nonneg (by norm_num : (0 : ℝ) < 2) hγ
  have := lowMass_pos.le.trans (le_max_left lowMass bandMoment)
  have := layerPatchCost_nonneg n k (zero_lt_one.trans_le hR) (by norm_num : (2 : ℝ) < 4)
  have hm' := m_pos hN n
  have hlk : (l : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n) :=
    le_trans (add_le_add_left (Nat.cast_le.mpr hl) 1) hk
  have ha : 0 ≤ A * m N n ^ 2 * logFactor (m N n) := (by positivity : 0 ≤ (l : ℝ) + 1).trans hlk
  unfold positionBudget
  calc _ ≤ (A * m N n ^ 2 * logFactor (m N n)) *
            (bandCost 2 γ * (max lowMass bandMoment * (patchScale A * patchWeight (m N n) * ρ r N n))) := by gcongr
    _ = layerOccupationCost A γ * (m N n ^ (2 : ℕ) * m N n ^ patchWeightExp) *
          logFactor (m N n) ^ 4 * (m N n ^ r)⁻¹ := by rw [ρ_eq_inv]; unfold layerOccupationCost patchWeight; ring
    _ = _ := by
        rw [← Real.rpow_natCast (m N n) 2, ← Real.rpow_add hm']
        unfold occupationGain occupationExp patchWeightExp; ring_nf

end CriticalNS.Slow

namespace CriticalNS.Scale

/-!
## Joint Scales for the Realized Grid

Select a grid on the time half-length T in original coordinates, adding two cells at each end. Both the cell count and spatial coverage
are controlled by 1/spacing, without inserting the cell count itself into the error coefficient.
-/

variable {b l ℓ T d g : ℝ} {N n : ℕ}

@[expose] def selectionScale (T d g : ℝ) := |Real.log (20 + 2 * T)| + 2 * |Real.log d| + 2 * g + 4

theorem selectionScale_pos (T d : ℝ) (hg : 0 ≤ g) : 0 < selectionScale T d g := by unfold selectionScale; positivity

variable [CriticalNS.Scale.Exponents] (pace : Pace)

@[expose] def gridSelection (T d g : ℝ) (N n : ℕ) (ℓ : ℝ) :=
  selectionP (timeCells (T / spacing (pace.B N n) (pace.δ d g N n))).card (pace.B N n) (1 / pace.L d g N n) ℓ

theorem eventually_log_selection (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, (pace.B N n) ^ (-γ₂) ≤ ℓ →
      Real.log (gridSelection pace T d g N n ℓ) ≤ selectionScale T d g * m N n ^ 4 := by
  filter_upwards [eventually_m (eventually_ge_atTop (1 : ℝ)), pace.eventually_B (eventually_ge_atTop d)] with N hm hb
  intro n ℓ hℓ
  have hB1 := pace.B_ge_one N n; have hB := pace.B_pos N n; have hL := pace.L_pos hd g N n
  have hL1 : pace.L d g N n ≤ 1 := (div_le_one hB).mpr ((pace.δ_le_start hd hg N n).trans (hb n))
  have ha := spacing_pos hB (pace.δ_pos hd g N n); have hℓ' := (Real.rpow_pos_of_pos hB _).trans_le hℓ
  have hD := (one_le_div hL).mpr hL1
  have hinv : (spacing (pace.B N n) (pace.δ d g N n))⁻¹ = (pace.B N n * (1 / pace.L d g N n)) ^ 2 := by
    rw [← pace.B_mul_L]; unfold spacing; field_simp
  have h1 : pace.B N n * (1 / pace.L d g N n) ≤ (spacing (pace.B N n) (pace.δ d g N n))⁻¹ :=
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hB1 hD) (by decide : (2 : ℕ) ≠ 0)).trans_eq hinv.symm
  have h2 := (le_mul_of_one_le_right hB.le hD).trans h1
  have h3 := (le_mul_of_one_le_left (zero_le_one.trans hD) hB1).trans h1
  have h4 : ℓ⁻¹ ≤ pace.B N n := (inv_le_of_cutoff hB hℓ).trans
    ((Real.rpow_le_rpow_of_exponent_le hB1 (by linarith [γ₂_lt_quarter] : γ₂ ≤ 1)).trans_eq (Real.rpow_one _))
  have hc := timeCells_card (div_nonneg hT ha.le)
  have hi : gridSelection pace T d g N n ℓ ≤ (20 + 2 * T) / spacing (pace.B N n) (pace.δ d g N n) := by
    rw [gridSelection, selectionP, add_div, mul_div_assoc, div_eq_mul_inv 20]; linarith
  have hp : 0 < gridSelection pace T d g N n ℓ := by unfold gridSelection selectionP; positivity
  have he := Real.log_le_log hp hi
  rw [Real.log_div (by positivity) ha.ne'] at he
  replace he := he.trans (sub_le_sub_left (pace.log_spacing_lower hd hg N n) _)
  have h1m := one_le_pow₀ (hm n) (n := 4); have h3m : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ (hm n) (by decide)
  have hP : P (m N n) - P N ≤ m N n ^ 4 := (sub_le_self _ (sq_nonneg _)).trans (P_bound (hm n))
  have hC : 0 ≤ |Real.log (20 + 2 * T)| + 2 * |Real.log d| := by positivity
  unfold selectionScale
  linarith [le_abs_self (Real.log (20 + 2 * T)), neg_le_abs (Real.log d),
    mul_le_mul_of_nonneg_left hP hg, mul_le_mul_of_nonneg_left h1m hC]

end CriticalNS.Scale

namespace CriticalNS.Slow

/-!
## Cell Probability Law under Parametric Logarithmic Scales
-/

variable [CriticalNS.Scale.Exponents]
open Scale Damped Radial ChoiceSpace
open scoped ENNReal

variable {N n k : ℕ} {r A M K d g γ p q D d₀ s R c : ℝ} {G : Residual}

@[expose] def cellPrice (r d g q K : ℝ) (N n : ℕ) := cellScale (depthScale d g q K) * patchGain r (m N n)

private theorem eventual_cellPrice_small (hr : occupationExp < r) (d g q K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, cellPrice r d g q K N n < ε :=
  Scale.eventually_m ((show Tendsto (fun x => cellScale (depthScale d g q K) * patchGain r x) atTop (𝓝 0) by
    simpa using (patchGain_tendsto hr).const_mul _).eventually (gt_mem_nhds hε))

private theorem eventual_cell_misfit_uniform (hr : occupationExp < r) (hK : 0 < K) (hd : 0 < d) (hg : 0 ≤ g)
    (hγ : 0 < γ) (hq : 0 < q) (hp : q < 11 * p) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let D := 1 / L d g K N n; let ρ₀ := ρ r N n; let C := cellPrice r d g q K N n
      Scale.η (B K N n) q ≤ wavelength D k → wavelength D k ≤ 1 →
      ∀ d₀ : ℝ, 1 ≤ d₀ → d₀ < 2 → ∀ l ≤ k, wavelength d₀ l = wavelength D k →
      ∀ R : ℝ, B K N n ^ p ≤ R → R ≤ D / 40 →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal ρ₀ →
        stressNorm D G ≤ ENNReal.ofReal ρ₀ →
      ∀ s ≤ layer n R 2 / D,
        (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
        CellLaw n l D γ d₀ R G C (C * wavelength D k) := by
  have hp₀ : 0 < p := by linarith
  have := tailEleven_nonneg; have := tailTwelve_nonneg; have := zetaInvScale_pos
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventual_layer_budget hr (depthScale d g q K) hγ zero_lt_one zero_lt_one,
    polynomial_rpow_lt hK (sub_pos.mpr hp) (show 0 ≤ tailEleven * (2 * zetaInvScale / 1) ^ 11 by positivity) 22
      (by norm_num : (0 : ℝ) < 1 / 2),
    polynomial_rpow_lt hK (sub_pos.mpr (by linarith : q < 12 * p))
      (show 0 ≤ tailTwelve * (2 * zetaInvScale / 1) ^ 12 by positivity) 24 (by norm_num : (0 : ℝ) < 1 / 2)]
    with N hN he hA hB
  intro n k D ρ₀ C hscale hsmall d₀ h₀ h₂ l hl heq R hR_lo hD G hG hf ht s hs ha
  have hR := (Real.one_le_rpow (B_ge_one hN hK.le n) hp₀.le).trans hR_lo
  have hk := depth_le hN hd hg hq.le hK.le hscale
  have hρ := (ρ_pos hN r n).le
  have hloss : lossRate d₀ (zeta n * R) ≤ wavelength D k := by
    have hb := B_pos hN K n; have hA' := hA n K le_rfl; have hB' := hB n K le_rfl
    rw [show (22 : ℝ) = (↑(22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hA'
    rw [show (24 : ℝ) = (↑(24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hB'
    refine ((div_le_one (Real.rpow_pos_of_pos hb (-q))).mp
      ((lossRate_scale hb zero_lt_one (zero_le_one.trans h₀) h₂.le (by simpa only [one_mul] using hR_lo)
        le_rfl hN n).trans (by linarith only [hA', hB']))).trans hscale
  have hM := mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk) hρ
  have hM0 := mul_nonneg (layerPatchCost_nonneg n k (zero_lt_one.trans_le hR) (by norm_num : (2 : ℝ) < 4)) hρ
  have hw : 0 ≤ patchWeight (m N n) := (m_nonneg N n).trans (by simpa using patchWeight_le (n := n) hN (by decide : 1 ≤ 10))
  have hf' := layerForceScale_pos; have hs' := layerStressScale_pos; have := lowMass_pos
  have hpw2 := patchWeight_le (n := n) hN (by decide : 2 ≤ 10)
  have hpw4 := patchWeight_le (n := n) hN (by decide : 4 ≤ 10)
  have hCeq : cellScale (depthScale d g q K) * patchWeight (m N n) * ρ₀ = C := by
    simp only [C, ρ₀, cellPrice, patchGain, ρ_eq_inv, mul_assoc]
  have hFbd : cellForceBound n R d₀ ρ₀ (layerPatchCost n k R 2 4 * ρ₀) ≤ C := by
    rw [← hCeq]
    refine (cellForceBound_scale hN hρ hM0 (hloss.trans hsmall)).trans ?_
    calc _ ≤ layerForceScale * patchWeight (m N n) * ρ₀ +
              max (√3 * (1 + lowMass)) (variationRate 2) * (patchScale (depthScale d g q K) * patchWeight (m N n) * ρ₀) := by gcongr
      _ = cellForceScale (depthScale d g q K) * patchWeight (m N n) * ρ₀ := by unfold cellForceScale; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hSbd : cellStressBound n R d₀ (wavelength D k) ρ₀ (layerPatchCost n k R 2 4 * ρ₀) ≤ C * wavelength D k := by
    rw [← hCeq]; have hwl := (wavelength_pos (by linarith : 0 < D) k).le
    refine (cellStressBound_scale hN hρ hM0 hwl hloss).trans ?_
    calc _ ≤ (layerStressScale * patchWeight (m N n) * ρ₀ +
              max lowMoment 1 * (patchScale (depthScale d g q K) * patchWeight (m N n) * ρ₀)) * wavelength D k := by gcongr
      _ = cellStressScale (depthScale d g q K) * patchWeight (m N n) * ρ₀ * wavelength D k := by unfold cellStressScale; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  exact CellLaw.mono (cell_misfit_budget n k hR hD h₀ h₂ heq hγ hs ha hG hρ hf ht le_rfl ((he n k hk R hR).2 l hl).le)
    hFbd hSbd

end CriticalNS.Slow

namespace CriticalNS.Pace

/-!
## Rate Cell

Single-cell probability preserves the m⁻⁶(1+log m)³ correction bound for the slow pace; the quartic coarse depth is used only in the output.
-/

variable [CriticalNS.Scale.Exponents]
open Scale Damped Radial ChoiceSpace
open scoped ENNReal

variable (pace : Pace) {N n : ℕ} {d g : ℝ} {q γ p : ℝ}

@[expose] def price (d g q : ℝ) (N n : ℕ) :=
  if pace.slow N then Slow.cellPrice pace.r d g q pace.K N n else cellScale (depthCost d g q) * m N n ^ 20 * Scale.ρ N n

@[expose] def cellPrice (d : ℝ) (N n : ℕ) := pace.price d γ₁ γ₂ N n

theorem cellPrice_nonneg (d : ℝ) (N n : ℕ) : 0 ≤ pace.cellPrice d N n := by
  have hq := (γ₁_pos.trans γ₁_lt_γ₂).le; unfold cellPrice price; split
  · have hN := pace.slow_start ‹_›; have := cellScale_pos (Slow.depthScale_pos d γ₁_pos.le hq pace.K_pos.le).le
    have := zero_lt_one.trans_le (Slow.logFactor_ge hN n); have := Slow.m_pos hN n
    unfold Slow.cellPrice Slow.patchGain Slow.patchWeight; positivity
  · have := cellScale_pos (depthCost_pos d γ₁_pos.le hq).le; have := Scale.ρ_pos N n; positivity

theorem eventually_cellPrice_small (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n, pace.cellPrice d N n < ε := by
  filter_upwards [Slow.eventual_cellPrice_small pace.r_gt d γ₁ γ₂ pace.K hε,
    polynomial_ρ_small (cellScale (depthCost d γ₁ γ₂)) 20 hε] with N hs hc n
  unfold cellPrice price; split; exact hs n; exact hc n

private theorem eventual_cell_misfit (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / pace.L d g N n; let r := pace.ρ N n; let a := Scale.η (pace.B N n) Scale.γ₂
      let A := Scale.depthCost d g Scale.γ₂; let C := pace.price d g Scale.γ₂ N n
      ∃ k j : ℕ, j ≤ k ∧ (k : ℝ) + 1 ≤ A * Scale.m N n ^ 4 ∧
        a ≤ wavelength D k ∧ wavelength D k < 2 * a ∧ 1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k - j) = wavelength D k ∧
        ∀ R : ℝ, pace.B N n ^ Scale.driftVelExp ≤ R → R ≤ D / 40 →
        ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
          stressNorm D G ≤ ENNReal.ofReal r →
        ∀ s ≤ layer n R 2 / D,
          (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
          CellLaw n (k - j) D γ (wavelength D j) R G C (C * wavelength D k) := by
  have hq := Scale.γ₁_pos.trans Scale.γ₁_lt_γ₂
  filter_upwards [Slow.eventual_cell_misfit_uniform pace.r_gt pace.K_pos hd hg hγ hq Scale.γ₂_lt_eleven_mul_driftVelExp,
    Fourier.eventual_cell_misfit_uniform hd hg hγ hq Scale.γ₂_lt_eleven_mul_driftVelExp,
    pace.eventual_depth hd hg hq.le, pace.eventually_η_small hq, pace.eventually_B (eventually_ge_atTop d)]
    with N h₁ h₂ hdepth hη hB n
  let D := 1 / pace.L d g N n
  have hD : 1 ≤ D := (one_le_div (pace.L_pos hd g N n)).mpr ((div_le_one (pace.B_pos N n)).mpr ((pace.δ_le_start hd hg N n).trans (hB n)))
  obtain ⟨k, hl, hu, hk⟩ := hdepth n
  have ht : wavelength D k ≤ 1 := hu.le.trans (by linarith [hη n])
  obtain ⟨j, hj, h₀, h₂', heq, _⟩ := position_depth hD ht
  refine ⟨k, j, hj, hk, hl, hu, h₀, h₂', heq, ?_⟩
  by_cases hs : pace.slow N
  · simp only [D, pace.L_slow hs, Pace.B, Pace.ρ, price, ite_eq_left hs] at hl ht h₀ h₂' heq ⊢
    exact h₁ n k hl ht _ h₀ h₂' (k - j) (Nat.sub_le k j) heq
  · simp only [D, pace.L_cubic hs, Pace.B, Pace.ρ, price, ite_eq_right hs] at hl ht h₀ h₂' heq ⊢
    exact h₂ n k hl ht _ h₀ h₂' (k - j) (Nat.sub_le k j) heq

end CriticalNS.Pace

/-!
## Polynomial Losses for the Time Correction

If the grid input A + U has degree k, the quadratic term loses degree 2k + 44 and the bandwise sum loses degree k + 48.
Under time truncation, the extra log B adds only 3 to the latter degree. The shifts apply uniformly to all steps and final wavelengths.
-/

section

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

variable (pace : Pace)

open Chart
open scoped ENNReal

variable {D B ρ A U W S H J J₀ M N x p c : ℝ} {k r : ℕ}

theorem bandFactor_grow (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1 / 4) (hρ : 0 ≤ ρ)
    (hH : 0 ≤ H) (hx : 1 ≤ x) (hJ : J ≤ J₀ * x) :
    bandFactor p hc ρ H J ≤ bandFactor p hc ρ H J₀ * x := by
  have h₁ := longFactor_nonneg hp hc₀ hc hρ; have h₂ := shortErrorFactor_nonneg
  have h₃ := topFactor_nonneg p hc; have h₄ := curlPrice_nonneg hρ h₃ (oneFactor_nonneg hc)
  have h₅ := fineValue_nonneg; have h₆ := fineSlope_nonneg
  have hm : max H J ≤ max H J₀ * x := by
    rw [max_mul_of_nonneg _ _ (zero_le_one.trans hx)]; exact max_le_max (le_mul_of_one_le_right hH hx) hJ
  have he : errorFactor p hc ρ H J ≤ errorFactor p hc ρ H J₀ * x := by
    rw [errorFactor, errorFactor, add_mul, add_mul]
    exact add_le_add (add_le_add hm (le_mul_of_one_le_right h₁ hx)) (le_mul_of_one_le_right h₂ hx)
  unfold bandFactor publicBandConstant
  rw [add_mul (a := _ + _), add_mul (a := (1 + √2) * _), mul_assoc (1 + √2)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (le_mul_of_one_le_right (by positivity) hx)) (le_mul_of_one_le_right (by positivity) hx)

@[expose] def linearFactor (S W p : ℝ) (hc : c < 1 / 4) (ρ H J : ℝ) :=
  (4 / Real.log 2 * bandFactor p hc ρ H J) * W * S ^ 12

theorem linearFactor_nonneg (S : ℝ) (hW : 0 ≤ W) (hp : 0 < p) (hc₀ : 0 < c)
    (hc : c < 1 / 4) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (J : ℝ) : 0 ≤ linearFactor S W p hc ρ H J := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have := bandFactor_nonneg hp hc₀ hc hρ hH J
  unfold linearFactor; positivity

end CriticalNS.Damped

end

namespace CriticalNS.Scheme

/-!
## Uniform Cell Law

Choose N once for a given energy; at any step, fix the total band depth and the first band of the position first, then select the main probability across all cells.
-/

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open Chart Rotations Damped Scale Pulse Radial ChoiceSpace
open scoped ContDiff ENNReal

variable {E : ℝ → ℝ} {d c : ℝ}

theorem eventual_actual_cells (hE : LipEnergy E) (hd : 0 < d) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / pace.L d γ₁ N n; let b := pace.B N n; let a := pace.δ d γ₁ N n; let q := η b γ₂
      ∃ k j : ℕ, j ≤ k ∧ (k : ℝ) + 1 ≤ depthCost d γ₁ γ₂ * m N n ^ 4 ∧
        q ≤ wavelength D k ∧ wavelength D k < 2 * q ∧ 1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k - j) = wavelength D k ∧
        ∀ {F : ℝ → Residual} (hF : LocalSource n E c b a D (pace.ρ N n) F) (i : ℤ),
          CellLaw n (k - j) D amplitudeFactor (wavelength D j) (shellRadius E c b a (midpoint b i))
            (cellMean (hF.integrable (pace.ρ_pos N n).le i)) (pace.cellPrice d N n)
            (pace.cellPrice d N n * wavelength D k) := by
  obtain ⟨K, hK⟩ := hE.lipschitz
  filter_upwards [pace.eventual_cell_misfit hd γ₁_pos.le amplitudeFactor_pos,
    eventually_window_rate (pace := pace) K hd γ₁_pos.le (by linarith [γ₁_lt_one_seventh]),
    pace.eventually_η_small γ₁_pos, eventually_radius_min (pace := pace) hE.nonneg hc hd] with N hpos hw hη hr n
  obtain ⟨k, j, hj, hk, hl, hu, h₀, h₂, heq, hp⟩ := hpos n
  refine ⟨k, j, hj, hk, hl, hu, h₀, h₂, heq, fun {F} hF i => ?_⟩
  have hb := pace.B_pos N n; have ha := pace.δ_pos hd γ₁ N n; have hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
  exact hF.cell_law (pace.ρ_pos N n).le hE.nonneg hK hc hb ha hD (g := γ₁) (by linarith [hη n]) (hw n)
    (fun t ht G hg hf hs hl' => hp _ (hr n t ht.le)
      (by rw [Pace.L, one_div, inv_div]; exact (shellRadius_upper hE hc hsmall hb ha t).le) G hg hf hs _ le_rfl hl') i

end CriticalNS.Scheme

namespace CriticalNS.Scale

/-!
## Uniform Margin for the Time Correction on the Realized Grid

For any fixed time-truncation parameter, both untruncated and truncated cases yield an arbitrary positive coefficient times B^(−7/100).
Band depth and cell count require only the upper bounds from the realized grid, while the velocity-derivative prefactor retains its polynomial degree separately.
-/

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

variable {d g T ε ρ₀ W H J p c C cE : ℝ}

@[expose] def topScale (T d g W p : ℝ) (hc : c < 1 / 4) := topFactor p hc * W * selectionScale T d g ^ 11
@[expose] def oneScale (W : ℝ) (hc : c < 1 / 4) := oneFactor hc * W
@[expose] def derivativeScale (T d g W : ℝ) (hc : c < 1 / 4) := 4 / Real.log 2 * selectionScale T d g * oneScale W hc

theorem eventual_time_coefficients (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g) (hW : 0 ≤ W) (hp : 0 < p)
    (hc₀ : 0 < c) (hc : c < 1 / 4) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ A U : ℝ, ∀ T₀ : Option ℝ,
      let b := pace.B N n; let D := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop D A p hc T₀ U; let Q₀ := potentialOne b γ₂ A hc U
      b ^ (-γ₂) ≤ ℓ → 0 ≤ A → 0 ≤ U → A + U ≤ W * m N n ^ k →
      P₀ ≤ topScale T d g W p hc * m N n ^ (k + 44) ∧ Q₀ ≤ oneScale W hc * m N n ^ k ∧
      Fintype.card (Bands (1 / pace.L d g N n) ℓ) * Q₀ ≤ derivativeScale T d g W hc * m N n ^ (k + 4) := by
  filter_upwards [eventually_log_selection (pace := pace) hT hd hg] with N h n ℓ A U T₀ b D P₀ Q₀ hℓ hA hU hWU
  have hb := pace.B_pos N n; have hm := m_nonneg N n; have hS := selectionScale_pos T d hg
  have hℓ' := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hD := selectionP_bounds hb.le (one_div_pos.mpr (pace.L_pos hd g N n)) hℓ'
    (timeCells (T / spacing (pace.B N n) (pace.δ d g N n))).card
  have hl := zero_le_one.trans (log_ge_one hD.1)
  have ht := topFactor_nonneg p hc; have ho := oneFactor_nonneg hc
  have hq : Q₀ ≤ oneScale W hc * m N n ^ k :=
    (potentialOne_log (pace.B_ge_one N n) hA hU hc).trans ((mul_le_mul_of_nonneg_left hWU ho).trans_eq (by rw [oneScale, mul_assoc]))
  refine ⟨(potentialTop_log hD.1 hA hU hp hc T₀).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left hWU ht) (pow_le_pow_left₀ hl (h n ℓ hℓ) 11) (by positivity)
        (by positivity)).trans_eq (by unfold topScale; rw [mul_pow, ← pow_mul]; ring),
    hq, ?_⟩
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2); have := potentialOne_nonneg hb γ₂ hA hc₀ hc hU
  have hi := (log_band_count hℓ' hD.2.2 hD.1).trans (mul_le_mul_of_nonneg_left (h n ℓ hℓ) (by positivity))
  exact (mul_le_mul hi hq (by positivity) (by positivity)).trans_eq (by unfold derivativeScale; ring)

end CriticalNS.Scale

namespace CriticalNS.Scheme

open Chart Rotations Damped Pulse Scale Radial ChoiceSpace

/-!
## Cell Choice

Construct the raw probability independently from each cell average. Orbit impulses, correction sources, and energy weights share the same probability, and the empty option retains the compensating sphere.
-/

section

open scoped ContDiff ENNReal

variable {n k : ℕ} {D b a c d₀ r P S m₀ U : ℝ} {E g : ℝ → ℝ} {I : Finset ℤ} {F : ℝ → Residual}

section
variable [CriticalNS.Scale.Exponents]

theorem LocalSource.choose_law (h : LocalSource n E c b a D r F) (hr : 0 ≤ r) (hb : 0 < b) (ha : 0 < a)
    (hl : ∀ j : ℤ, CellLaw n k D amplitudeFactor d₀ (shellRadius E c b a (midpoint b j))
      (cellMean (h.integrable hr j)) P S) (I : Finset ℤ) :
    ∃ μ : ↥I → Measure (Primary (Fin (k + 1))), ∃ _ : ∀ j, IsProbabilityMeasure (μ j),
    ∃ A : ↥I → Residual, ∀ j : ↥I,
      (∀ o ∈ (optionLaw (μ j)).support, D * flatDist (anchor o.1) 0 ≤ layer n (shellRadius E c b a (midpoint b j)) 7) ∧
      (¬activeCell (energyAt E b a) j → μ j = Measure.dirac blank) ∧
      A j = cellMisfit D amplitudeFactor d₀ (τ b) (cellMean (h.integrable hr j)) (μ j) ∧
      EquivariantResidual (A j) ∧ forceNorm (A j) ≤ ENNReal.ofReal P ∧ stressNorm D (A j) ≤ ENNReal.ofReal S := by
  choose μ hμ hx hz hm using fun i : ↥I => (hl i : ∃ μ, _)
  let : ∀ i, IsProbabilityMeasure (μ i) := hμ
  exact ⟨μ, hμ, fun j => cellMisfit D amplitudeFactor d₀ (τ b) (cellMean (h.integrable hr j)) (μ j),
    fun i => ⟨hx i, fun hi => hz i (inactive_mean hb ha _ h.quiet hi), rfl, hm i _ (τ_pos hb)⟩⟩

end

private theorem grid_mean (hb : 0 < b) (D : ℝ) {e : ℝ → ℝ}
    (hl : ∀ (j : ↥I) i, LipschitzWith (U / (τ b) ^ 2).toNNReal (cellAmp 2 (gridBand d₀ k) (τ b) m₀ e g j i))
    (μ : ↥I → Measure (Primary (Fin (k + 1)))) [∀ j, IsProbabilityMeasure (μ j)]
    (hi : ∀ j : ↥I, CellIntegrable (τ b) (midpoint b j) F) {A : ↥I → Residual}
    (he : ∀ j, A j = cellMisfit D amplitudeFactor d₀ (τ b) (cellMean (hi j)) (μ j)) (j : ↥I) (φ : SpatialTest) :
    (∫ o, idealCell D hb (hl j) o φ ∂optionLaw (μ j)) =
      -(∫ s in cell (τ b) (midpoint b j), corrected (τ b) (midpoint b) F A s φ) :=
  corrected_mean (J := fun j => meanResidual (optionLaw (μ j)) (idealCell D hb (hl j)) (idealCell_continuous hb (hl j) D))
    (τ_pos hb) (midpoint_spaced hb I) j (hi j) ((he j).trans (by rw [idealCell_mean]; rfl)) φ

end

/-!
## Cell Difference

Source data (fdata in the manuscript). On the realized grid, the difference between the old force and corrected force equals the cell error pointwise, and vanishes almost everywhere outside the grid.
-/

section

open scoped ContDiff ENNReal

variable {b a c D r T P S : ℝ} {E : ℝ → ℝ} {n : ℕ} {F : ℝ → Residual} {I : Finset ℤ} {A : ↥I → Residual}

private theorem difference_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {J : SpatialTest →ₗ[ℝ] X}
    (hb : 0 < b) (hP : 0 ≤ P) (hA : ∀ j, dualSize J (A j) ≤ ENNReal.ofReal P)
    (hgrid : ∀ᵐ t, (∀ j : ↥I, t ∉ cell (τ b) (midpoint b j)) → F t = 0) :
    ∀ᵐ t, dualSize J (F t - corrected (τ b) (midpoint b) F A t) ≤ ENNReal.ofReal P := by
  filter_upwards [hgrid] with t ht
  by_cases h : ∃ j : ↥I, t ∈ cell (τ b) (midpoint b j)
  · obtain ⟨j, hj⟩ := h; rw [corrected_on (midpoint_spaced hb I) j hj, sub_sub_cancel]; exact hA j
  · push Not at h; rw [ht h, corrected_off h, sub_zero]
    exact (dualSize_le_iff hP).mpr fun _ _ => by simp [hP]

variable [CriticalNS.Scale.Exponents]

theorem LocalSource.fdata (h : LocalSource n E c b a D r F) (hb : 0 < b) (ha : 0 < a)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1) (hr : 0 ≤ r) (hp : 0 ≤ P) (hs : 0 ≤ S)
    {A : ↥(timeCells (T / spacing b a)) → Residual}
    (hf : ∀ j, forceNorm (A j) ≤ ENNReal.ofReal P) (ht : ∀ j, stressNorm D (A j) ≤ ENNReal.ofReal S)
    (he : ∀ j, EquivariantResidual (A j)) :
    let F' := corrected (τ b) (midpoint b) F A
    (∀ φ, AEStronglyMeasurable (fun t => F' t φ) volume) ∧ (∀ᵐ t, EquivariantResidual (F' t)) ∧
    (∀ᵐ t, forceNorm (F' t) ≤ ENNReal.ofReal (r + P)) ∧
    (∀ᵐ t, forceNorm (F t - F' t) ≤ ENNReal.ofReal P) ∧
    (∀ᵐ t, stressNorm D (F t - F' t) ≤ ENNReal.ofReal S) :=
  let ho := h.off_grid hb ha hT
  ⟨fun φ => corrected_measurable (h.measurable φ) _ _ _, h.equiv.mono fun _ hx => corrected_equivariant hx he,
    h.force.mono fun _ hx => corrected_dual (midpoint_spaced hb _) hr hp hx hf,
    difference_dual hb hp hf ho, difference_dual hb hs ht ho⟩

end

/-!
## Cell Evolution

Every active band shares a single selection. The time weight is identically one, and all pre-projection inputs other than correction sources come from realized amplitudes.
-/

section

open scoped ContDiff ENNReal

@[expose] def orbitBudget (U : ℝ) := max (orbitForce amplitudeFactor U) (orbitStress amplitudeFactor 2 orbitHeight)

theorem orbitBudget_nonneg {U : ℝ} (hu : 0 ≤ U) : 0 ≤ orbitBudget U :=
  (orbitForce_nonneg amplitudeFactor_pos.le hu).trans (le_max_left _ _)

variable {I : Finset ℤ}

@[expose] def impulseSum {X : Type} (V : ↥I → X → ℝ → RawForce) (k : ↥I → X) (t : ℝ) : Residual :=
  ∑ i : ↥I, projectForce (V i (k i) t)

end

/-!
## Realized Coefficients for Grid Sources and Compensating Amplitudes

Each placement contains a full orbit of 24 rotations. The normalized Lipschitz constant U of the amplitude
contributes 128πU in the centered atom and 48πU in the pre-projection grid source.
-/

section

open CriticalNS.Scale

variable {U M U₀ M₀ x : ℝ} {i j : ℕ}

theorem rawBudget_nonneg (hU : 0 ≤ U) : 0 ≤ rawBudget U := by
  have := amplitudeFactor_pos; have := primaryPeak_nonneg; unfold rawBudget; positivity

@[expose] def timeInputCost (U M : ℝ) := 2 * orbitBudget 0 + rawBudget 0 + M + 176 * π * U

theorem timeInputCost_nonneg (hU : 0 ≤ U) (hM : 0 ≤ M) : 0 ≤ timeInputCost U M := by
  have := orbitBudget_nonneg (le_refl 0); have := rawBudget_nonneg (le_refl 0); unfold timeInputCost; positivity

theorem timeInput_polynomial (hx : 1 ≤ x) (hU : 0 ≤ U) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (h₁ : U ≤ U₀ * x ^ i) (h₂ : M ≤ M₀ * x ^ j) :
    2 * orbitBudget U + (M + rawBudget U) ≤ timeInputCost U₀ M₀ * x ^ max i j := by
  have := orbitBudget_nonneg (le_refl 0); have := rawBudget_nonneg (le_refl 0)
  have hraw : rawBudget U = rawBudget 0 + 48 * π * U := by unfold rawBudget; ring
  have horb : orbitBudget U ≤ orbitBudget 0 + 64 * π * U := by
    have hh : orbitForce amplitudeFactor U = orbitForce amplitudeFactor 0 + 64 * π * U := by unfold orbitForce; ring
    rw [orbitBudget, hh, orbitBudget]
    exact max_le (add_le_add (le_max_left _ _) le_rfl) ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))
  have hU' := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left i j)) hu)
  have hM' := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right i j)) hm)
  have hlin : 2 * orbitBudget U + (M + rawBudget U) ≤ timeInputCost U M := by rw [hraw, timeInputCost]; linarith
  refine hlin.trans ?_; rw [timeInputCost, timeInputCost, add_mul, add_mul, mul_assoc (176 * π)]
  exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) hM')
    (mul_le_mul_of_nonneg_left hU' (by positivity))

end

/-!
## Grid Selection and Grid Correction

Connect the main probability and spherical compensation generated by cell averages to Lemma 3.3 and strong primitives. Only one selection is made per cell, shared across all retained bands.
Obtain both realized options and full-history time corrections simultaneously from a single family of cell probabilities. Discrete atoms and distributed sources use the same option, shared across all bands.
-/

section

open scoped ENNReal
variable {k : ℕ} {b D d₀ ρ m₀ U M p c T α β : ℝ} {F : ℝ → Residual} {v : Velocity} {e g : ℝ → ℝ}

private theorem impulseSum_finite {I : Finset ℤ} {X : Type} {V : ↥I → X → ℝ → RawForce}
    {z : ↥I → X} {lo hi : ↥I → ℝ} {A : ℝ} {G : ↥I → Residual}
    (hr : ∀ i : ↥I, RawImpulse (lo i) (hi i) A (V i (z i)) (G i)) (t : ℝ) :
    forceNorm (impulseSum V z t) ≠ ∞ :=
  forceNorm_sum_finite fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hr i).force t)

variable [CriticalNS.Scale.Exponents]

theorem grid_correction (n : ℕ) (hv : TransportOn v α β) (hb : 1 ≤ b) (hD : 0 < D) (h₀ : 0 < d₀)
    (hℓ : b ^ (-γ₂) ≤ wavelength D n) (hm : 0 < m₀) (hp : 0 < p) (hc : 2 * p ≤ c) (hc' : c < 1 / 4)
    (hρ : 0 < ρ) (hT : 0 ≤ T) (hz : ∀ t ∈ Icc α β, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc α β, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (ht : Icc (-gridEnd b T) (gridEnd b T) ⊆ Icc α β) (hu : 0 ≤ U) (hg : ∀ s, g s ≤ 10)
    (hl : ∀ (i : ↥(timeCells T)) j, LipschitzWith (U / (τ b) ^ 2).toNNReal
      (cellAmp 2 (gridBand d₀ k) (τ b) m₀ e g i j))
    (μ : ↥(timeCells T) → Measure (Primary (Fin (k + 1)))) [∀ i, IsProbabilityMeasure (μ i)]
    (hi : ∀ i : ↥(timeCells T), CellIntegrable (τ b) (midpoint b i) F) {A : ↥(timeCells T) → Residual}
    (he : ∀ i, A i = cellMisfit D amplitudeFactor d₀ (τ b) (cellMean (hi i)) (μ i)) (hM : 0 ≤ M)
    (hF : ∀ φ, AEStronglyMeasurable (fun t => corrected (τ b) (midpoint b) F A t φ) volume)
    (hf : ∀ᵐ t, forceNorm (corrected (τ b) (midpoint b) F A t) ≤ ENNReal.ofReal M) :
    let ℓ := wavelength D n; let s := midpoint b; let F' := corrected (τ b) s F A
    let G := fun i => idealCell D (zero_lt_one.trans_le hb) (hl i)
    let V := fun i : ↥(timeCells T) => rawCell D b 2 m₀ (gridBand d₀ k) e g i
    let G₀ := fun i x => G i x - meanResidual (optionLaw (μ i)) (G i)
      (idealCell_continuous (zero_lt_one.trans_le hb) (hl i) D)
    ∃ z : ↥(timeCells T) → OptionSpace (Fin (k + 1)),
      (∀ i, z i ∈ (optionLaw (μ i)).support) ∧
      (∀ i : ↥(timeCells T), RawImpulse (lowerEdge b (s i)) (upperEdge b (s i)) (rawBudget U) (V i (z i)) (G i (z i))) ∧
      (∀ i, forceNorm (G₀ i (z i)) ≤ ENNReal.ofReal (2 * orbitBudget U * τ b)) ∧
      (∀ i, stressNorm D (G₀ i (z i)) ≤ ENNReal.ofReal (2 * orbitBudget U * τ b)) ∧
      ∃ h : ∀ i : ↥(timeCells T), BandSource (freqBall (ℓ / D) 2)
        (lowerEdge b (s i)) (upperEdge b (s i)) (M + rawBudget U) (selectedSource b s F' V z i),
      AppliedCorrection hD n (2 * orbitBudget U) p hc' v α β F' (impulseSum V z) s
        (fun w => selectedInput (dyadicInput hD ℓ b s G₀) z w) h (fun _ => none) none 0 0 ρ := by
  intro ℓ s F' G V G₀
  let hopt : OpensMeasurableSpace (OptionSpace (Fin (k + 1))) := inferInstance
  unfold timeCells at *
  have hb' := zero_lt_one.trans_le hb; have hd := gridBand_pos h₀ k; have hτ := (τ_pos hb').le
  have hs i (hi' : i ∈ timeCells T) : s i ∈ Icc α β := ht (timeCells_range hb' hi').1
  have hw (i : ↥(timeCells T)) : Ioc (lowerEdge b (s i)) (upperEdge b (s i)) ⊆ Ioc α β := by
    have hx := timeCells_range hb' i.property; have hne := hx.1.1.trans hx.1.2
    exact hx.2.trans (Ioc_subset_Ioc (ht (left_mem_Icc.mpr hne)).1 (ht (right_mem_Icc.mpr hne)).2)
  have hprice i x := idealCell_bound hD hb' hd hm hg hu (hl i) x
  obtain ⟨z, hz', hr, hd₁, hd₂, h, hj⟩ :=
    select_primitive (o := -⌈T⌉ - 2) (q := ⌈T⌉ + 3) (X := fun _ => OptionSpace (Fin (k + 1)))
      (s := s) (F := F') (G := G) (V := V) (ν := fun i => optionLaw (μ i)) hv hb hD (wavelength_pos hD n)
      (orbitBudget_nonneg hu) hp hc hc' hs ((midpoint_mono hb').monotoneOn _) (midpoint_spaced hb' _) hw hM
      (fun φ _ => hF φ) hf (corrected_off_grid _ _ _ _) (fun i => idealCell_continuous hb' (hl i) D)
      (fun i x _ => (hprice i x).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ)))
      (fun i x _ => (hprice i x).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ)))
      (fun i x _ => rawCell_bound hb' hd hu (hl i) D x) (fun i φ _ => grid_mean hb' D hl μ hi he i φ)
  refine ⟨z, hz', hr, hd₁, hd₂, h, correction_uncut hv hb hD hℓ (mul_nonneg zero_le_two (orbitBudget_nonneg hu))
    hp (by linarith) hρ (by have := Int.ceil_nonneg hT; omega) hs ((midpoint_mono hb').monotoneOn _)
    (midpoint_spaced hb' _) (add_nonneg hM (rawBudget_nonneg hu)) hz hΔ
    (hf.mono fun _ h' => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h')
    (Eventually.of_forall (impulseSum_finite (lo := fun i => lowerEdge b (s i))
      (hi := fun i => upperEdge b (s i)) (G := fun i => G i (z i)) hr)) h fun w => ?_⟩
  obtain ⟨hy, hcurl, hprim⟩ := hj w
  exact ⟨hy, hy.evolution hv hb hD hs h (J := velocitySource hD F' (impulseSum V z) ℓ w) hcurl none (hprim none)⟩

end

/-!
## Equivariance of Unprojected Ideal Pulses

Each option already contains all 24 rotations. After summing over a single cell or all windows, equivariance still holds at every instant,
and the action on constant vector fields vanishes. No averaging over option probabilities is used here.
-/

section

open scoped ENNReal

variable {I : Finset ℤ} {X : Type} {ι : Type} {V : ↥I → X → ℝ → RawForce}
  {z : ↥I → X} {b D Q m₀ : ℝ} {d : ι → ℝ} {e g : ℝ → ℝ}

@[expose] def rawImpulseSum (V : ↥I → X → ℝ → RawForce) (z : ↥I → X) (t : ℝ) : RawForce := ∑ i : ↥I, V i (z i) t

theorem rawImpulse_project (V : ↥I → X → ℝ → RawForce) (z : ↥I → X) (t : ℝ) :
    projectForce (rawImpulseSum V z t) = impulseSum V z t := by
  ext φ; rw [projectForce_apply, rawImpulseSum, LinearMap.sum_apply, impulseSum, LinearMap.sum_apply]; rfl

theorem impulseSum_equivariant {t : ℝ} (hV : ∀ i : ↥I, ∀ h, rawPush h (V i (z i) t) = V i (z i) t) :
    EquivariantResidual (impulseSum V z t) := fun h => by
  rw [← rawImpulse_project, ← projectForce_push]
  congr 1; ext f; change rawImpulseSum V z t (push h⁻¹ f) = rawImpulseSum V z t f
  rw [rawImpulseSum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hV i h) f

theorem rawCell_equivariant (j : ℤ) (o : OptionSpace ι) (t : ℝ) (h : Gamma) :
    rawPush h (rawCell D b Q m₀ d e g j o t) = rawCell D b Q m₀ d e g j o t := rawOrbit_equivariant _ h

end

end CriticalNS.Scheme

/-!
## Untruncated Time Correction from the Local Construction

Directly reuse the selected grid points, raw impulses, centered impulse bounds, and AppliedCorrection.
Averaging is applied to the potential, its time derivative, and the error, without altering the selection or applying another low-pass filter.
-/

section

namespace CriticalNS.Damped

open Chart Rotations
open scoped ENNReal

variable {L B ρ P Q K a b : ℝ} {hL : 0 < L} {n : ℕ} {v : Velocity} {F G : ℝ → Residual}
  {V H E : Bands L (wavelength L n) → Velocity} [CriticalNS.Scale.Exponents]

theorem TimeCorrection.regularity (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hH : ∀ w, BoundedPartialsOn (H w) a b) :
    (∀ w, TimeLipschitzOn (V w) a b ∧ TimeLipschitzOn (fun t => physicalCurl L (V w t)) a b) ∧
    BoundedPartialsOn (totalVelocity L H) a b ∧ TimeLipschitzOn (totalVelocity L V) a b ∧
    TransportOn (totalVelocity L V) a b :=
  let hh w := (h.evolution w).slope; let hp w := (h.evolution w).primitive; let hs w := (h.evolution w).smooth
  let hz := BoundedPartialsOn.total hH hh L; let ht := hz.lipschitz h.primitive
  ⟨fun w => ⟨(hH w).lipschitz (hp w),
      ((hH w).curl (hh w) L).lipschitz fun l x => physicalCurl_primitive_partials L x (hs w) (hh w) (fun j => hp w j x) l⟩,
    hz, ht, ht.transport (fun t hx => (h.total t hx).smooth) (fun t hx => (h.total t hx).solenoidal)⟩

end CriticalNS.Damped

variable [CriticalNS.Scale.Exponents]

namespace CriticalNS.Scheme

open Pulse Scale ChoiceSpace
open scoped ENNReal

variable {ι : Type} {n : ℕ} {D b T m₀ U M α β p c ρ : ℝ} {v : Velocity} {F : ℝ → Residual}
  {d : ι → ℝ} {e g : ℝ → ℝ} {z : ↥(timeCells T) → OptionSpace ι} {G : ↥(timeCells T) → Residual}
  {G₀ : ↥(timeCells T) → OptionSpace ι → Residual} {Z : ↥(timeCells T) → ℝ → Residual}

theorem grid_average (hD : 0 < D) (hv : TransportOn v α β) (hb : 1 ≤ b) (hℓ : b ^ (-γ₂) ≤ wavelength D n)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1 / 4) (hρ : 0 < ρ) (hu : 0 ≤ U) (hM : 0 ≤ M)
    (ht : Icc (-gridEnd b T) (gridEnd b T) ⊆ Icc α β) (hz : ∀ t ∈ Icc α β, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc α β, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b) (he : ∀ t ∈ Icc α β, Equivariant (v t))
    (hF : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal M) (heF : ∀ᵐ t, EquivariantResidual (F t))
    (hr : ∀ i : ↥(timeCells T), RawImpulse (lowerEdge b (midpoint b i)) (upperEdge b (midpoint b i))
      (rawBudget U) (rawCell D b 2 m₀ d e g i (z i)) (G i))
    (hf : ∀ i, forceNorm (G₀ i (z i)) ≤ ENNReal.ofReal (2 * orbitBudget U * τ b))
    (hg : ∀ i, stressNorm D (G₀ i (z i)) ≤ ENNReal.ofReal (2 * orbitBudget U * τ b))
    (hZ : ∀ j : ↥(timeCells T), BandSource (freqBall (wavelength D n / D) 2)
      (lowerEdge b (midpoint b j)) (upperEdge b (midpoint b j)) (M + rawBudget U) (Z j))
    (h :
      let V := fun i : ↥(timeCells T) => rawCell D b 2 m₀ d e g i
      let Y := fun w => selectedInput (dyadicInput hD (wavelength D n) b (midpoint b) G₀) z w
      AppliedCorrection hD n (2 * orbitBudget U) p hc v α β F (impulseSum V z) (midpoint b)
        Y hZ (fun _ => none) none 0 0 ρ) :
    let ℓ := wavelength D n; let s := midpoint b
    let V := fun i : ↥(timeCells T) => rawCell D b 2 m₀ d e g i
    let Y := fun w => selectedInput (dyadicInput hD ℓ b s G₀) z w
    let W := fun _ : Bands D ℓ => (none : Option ℝ)
    let P := fun w => averageVelocity (appliedPotential hD v α β s Y hZ W w)
    let H := fun w => averageVelocity (appliedSlope hD b v α β s Y Z W w)
    let E := fun w => averageVelocity (appliedError hD v α β s Y hZ W w)
    let S := selectionP (timeCells T).card b D ℓ; let A := 2 * orbitBudget U; let R := M + rawBudget U
    let P₀ := potentialTop S A p hc none R; let Q₀ := potentialOne b γ₂ A hc R
    let K := errorConstant R 0 0 (longConstant b S A p hc none ρ)
    ∃ h₀ : TimeCorrection hD n b ρ P₀ Q₀ K α β v F (impulseSum V z) P H E,
      (∀ w, BoundedPartialsOn (H w) α β) ∧
      (∀ t ∈ Icc α β, (∀ w, Equivariant (physicalCurl D (P w t))) ∧ Equivariant (totalVelocity D P t)) ∧
      (∀ t, EquivariantResidual (h₀.residual t)) := by
  intro ℓ s V Y W P H E S A R P₀ Q₀ K
  have hb' := zero_lt_one.trans_le hb; have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hu)
  have hR := add_nonneg hM (rawBudget_nonneg hu)
  have hs (j : ℤ) (hj : j ∈ timeCells T) : s j ∈ Icc α β := ht (timeCells_range hb' hj).1
  have h₃ : TimeCorrection hD n b ρ P₀ Q₀ K α β v F (impulseSum V z)
      (appliedPotential hD v α β s Y hZ W) (appliedSlope hD b v α β s Y Z W)
      (appliedError hD v α β s Y hZ W) := h
  have h₄ := h₃.average hv he hb hℓ hρ (potentialTop_nonneg S hA hp hc none hR)
    (potentialOne_nonneg hb' γ₂ hA hc₀ hc hR)
    (errorConstant_nonneg hR (le_refl 0) (longConstant_nonneg hb hA hp hc₀ hc hρ S none) 0) hz hΔ
    (hF.mono fun _ hi => (hi.trans_lt ENNReal.ofReal_lt_top).ne)
    (Eventually.of_forall (impulseSum_finite (V := V) (z := z)
      (lo := fun i => lowerEdge b (s i)) (hi := fun i => upperEdge b (s i)) (G := G) hr))
    (ae_restrict_of_ae heF) (Eventually.of_forall fun t => impulseSum_equivariant fun i h' => rawCell_equivariant i (z i) t h')
  refine ⟨h₄, fun w => ?_, h₄.average_equivariant hv he⟩
  have hdw := wavelength_pos hD w
  have hY (j : ℤ) (hj : j ∈ timeCells T) : HeatImpulse D (wavelength D w) (√b)⁻¹ (s j) (A * τ b) (Y w j) := by
    rw [show Y w j = _ from selectedInput_apply _ _ _ (⟨j, hj⟩ : ↥(timeCells T))]
    exact heatImpulse_of_residual hdw hD _ _ (mul_nonneg hA (τ_pos hb').le) (hf _) (hg _)
  have hbd : BoundedPartialsOn (appliedSlope hD b v α β s Y Z W w) α β := fun l =>
    correctedSlope_bound hdw hD (hdw.trans_le (coarseRadius_ge hb hdw)) hv.continuous hs
      (R := fun _ => A * τ b) hY (fun j _ => timeWeights_smooth (W w) s j) hZ l
  choose C hC using hbd
  intro l
  refine ⟨(‖(24 : ℝ)⁻¹‖ * ∑ g' : Gamma, (C (l.map g'.perm) : ℝ)).toNNReal, ?_⟩
  filter_upwards [(h₃.evolution w).slope, ae_all_iff.mpr fun g' : Gamma => hC (l.map g'.perm)] with t ht' hc' x
  change ‖partialsSlice l (averageVelocity (appliedSlope hD b v α β s Y Z W w) t) x‖ ≤ _
  rw [averageVelocity, partialsSlice_average ht', norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g' _ => by
    rw [norm_smul, norm_axisSign, one_mul, LinearIsometryEquiv.norm_map]; exact hc' g' _))
    (norm_nonneg _)).trans (Real.le_coe_toNNReal _)

end CriticalNS.Scheme

end

namespace CriticalNS.Damped

/-!
## All Spatial Derivatives on the Same Full-Measure Set of Times

Pointwise primitives are first lifted to primitives valued in continuous function spaces. Applying the differentiation theorem for integrals
in that space avoids intersecting full-measure sets over uncountably many spatial points.
-/

section

variable {a b : ℝ} {V H : Velocity}

@[expose] def sliceMap (V : Velocity) (t : ℝ) : C(Torus, Vec) := ContinuousMap.mkD (V t) 0

theorem sliceMap_apply {t : ℝ} (h : Continuous (V t)) (x : Torus) : sliceMap V t x = V t x :=
  ContinuousMap.mkD_apply_of_continuous h

theorem timePrimitive_sliceMap (hv : ∀ t ∈ Icc a b, Continuous (V t))
    (hc : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (H t))
    (h : ∀ x, TimePrimitive (fun t => V t x) (fun t => H t x) a b)
    {C : ℝ≥0} (hb : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, ‖H t x‖ ≤ C) :
    TimePrimitive (sliceMap V) (sliceMap H) a b := by
  have hm : NullMeasurable (sliceMap H) (volume.restrict (Icc a b)) :=
    ContinuousMap.measurable_iff_eval.mpr fun x =>
      (((h x).integrable.1).aemeasurable.nullMeasurable.congr (hc.mono fun t ht => (sliceMap_apply ht x).symm)).measurable'
  have hi : IntegrableOn (sliceMap H) (Icc a b) :=
    Integrable.of_bound hm.aemeasurable.aestronglyMeasurable C <| by
      filter_upwards [hc, hb] with t ht hu
      exact ((sliceMap H t).norm_le C.coe_nonneg).mpr fun x => by rw [sliceMap_apply ht]; exact hu x
  refine ⟨hi, fun t ht => ContinuousMap.ext fun x => ?_⟩
  have hs : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  rw [sliceMap_apply (hv t ht), ContinuousMap.integral_apply (hi.mono_set hs), (h x).value t ht]
  exact integral_congr_ae <| (hc.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))).mono fun _ hh =>
    (sliceMap_apply hh x).symm

@[expose] def SimultaneousDerivAt (V H : Velocity) (t : ℝ) : Prop :=
  ∀ l x, HasDerivAt (fun r => partialsSlice l (V r) x) (partialsSlice l (H t) x) t

theorem simultaneous_time_derivative (hv : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hc : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (h : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x) (fun t => partialsSlice l (H t) x) a b)
    (hb : BoundedPartialsOn H a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SimultaneousDerivAt V H t := by
  have hstrong : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ l,
      HasDerivAt (sliceMap fun r => partialsSlice l (V r)) (sliceMap (fun r => partialsSlice l (H r)) t) t := by
    by_cases hab : a ≤ b
    · exact ae_all_iff.mpr fun l =>
        let ⟨_, hC⟩ := hb l
        (ae_restrict_iff' measurableSet_Icc).mpr
          ((timePrimitive_sliceMap (fun t ht => (smooth_partialsSlice (hv t ht) l).continuous)
            (hc.mono fun _ ht => (smooth_partialsSlice ht l).continuous) (h l) hC).derivative hab)
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  have hne : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b := Eventually.and (by simp [ae_iff]) (by simp [ae_iff])
  filter_upwards [hstrong, hc, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with t ht hs hmem hn l x
  have hd := (ContinuousMap.evalCLM ℝ (M := Vec) x).hasFDerivAt.comp_hasDerivAt t (ht l)
  rw [show (ContinuousMap.evalCLM ℝ (M := Vec) x) (sliceMap (fun r => partialsSlice l (H r)) t) = partialsSlice l (H t) x
    from sliceMap_apply (smooth_partialsSlice hs l).continuous x] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hmem.1 hn.1.symm) (lt_of_le_of_ne hmem.2 hn.2)] with r hr
  exact (sliceMap_apply (V := fun t => partialsSlice l (V t)) (smooth_partialsSlice (hv r hr) l).continuous x).symm

theorem SimultaneousDerivAt.value {t : ℝ} (h : SimultaneousDerivAt V H t) (x : Torus) :
    HasDerivAt (fun s => V s x) (H t x) t := h [] x

variable [CriticalNS.Scale.Exponents]

theorem TimeCorrection.simultaneous {L B ρ P Q K : ℝ} {hL : 0 < L} {n : ℕ}
    {v : Velocity} {F G : ℝ → Residual} {V H E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) (hH : ∀ w, BoundedPartialsOn (H w) a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ w,
      SimultaneousDerivAt (fun r => physicalCurl L (V w r)) (fun r => physicalCurl L (H w r)) t :=
  ae_all_iff.mpr fun w =>
    simultaneous_time_derivative (fun t ht => smooth_physicalCurl ((h.evolution w).smooth t ht) L)
      ((h.evolution w).slope.mono fun _ hs => smooth_physicalCurl hs L)
      (fun l x => physicalCurl_primitive_partials L x (h.evolution w).smooth (h.evolution w).slope
        (fun j => (h.evolution w).primitive j x) l)
      ((hH w).curl (h.evolution w).slope L)

end

/-!
## Temporal Continuity on a Fixed Step

Both the displacement parameter of the local operator and the spatial point are absorbed into the index X. A single constant controls both value and temporal
Lipschitz modulus. Constants here serve only to establish regularity; quantitative estimates follow from local mass bounds.
-/

section

variable {X Y E : Type*} [NormedAddCommGroup E] {I : Set ℝ} {f g : ℝ → X → E} {a b : ℝ}

@[expose] def TimeControl (I : Set ℝ) (f : ℝ → X → E) : Prop :=
  ∃ C : ℝ≥0, (∀ t ∈ I, ∀ x, ‖f t x‖ ≤ C) ∧ ∀ x, LipschitzOnWith C (fun t => f t x) I

namespace TimeControl

theorem of_bounds {A C : ℝ} (hb : ∀ t ∈ I, ∀ x, ‖f t x‖ ≤ A)
    (hl : ∀ s ∈ I, ∀ t ∈ I, ∀ x, ‖f s x - f t x‖ ≤ C * dist s t) : TimeControl I f :=
  let M := (max A C).toNNReal
  ⟨M, fun t ht x => (hb t ht x).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _)),
    fun x => lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht => by
      rw [dist_eq_norm_sub]
      exact (hl s hs t ht x).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (Real.le_coe_toNNReal _)) dist_nonneg)⟩

theorem congr (h : TimeControl I f) (he : ∀ t ∈ I, ∀ x, f t x = g t x) : TimeControl I g := by
  obtain ⟨C, hb, hl⟩ := h
  exact ⟨C, fun t ht x => he t ht x ▸ hb t ht x, fun x => lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht => by
    rw [← he s hs, ← he t ht]; exact (hl x).dist_le_mul s hs t ht⟩

theorem comp (h : TimeControl I f) (p : Y → X) : TimeControl I (fun t y => f t (p y)) :=
  let ⟨C, hb, hl⟩ := h; ⟨C, fun t ht y => hb t ht (p y), fun y => hl (p y)⟩

theorem add (hf : TimeControl I f) (hg : TimeControl I g) : TimeControl I (fun t x => f t x + g t x) :=
  let ⟨A, hA, hf⟩ := hf; let ⟨B, hB, hg⟩ := hg
  ⟨A + B, fun t ht x => (norm_add_le _ _).trans (add_le_add (hA t ht x) (hB t ht x)), fun x => (hf x).add (hg x)⟩

theorem sub (hf : TimeControl I f) (hg : TimeControl I g) : TimeControl I (fun t x => f t x - g t x) :=
  let ⟨A, hA, hf⟩ := hf; let ⟨B, hB, hg⟩ := hg
  ⟨A + B, fun t ht x => (norm_sub_le _ _).trans (add_le_add (hA t ht x) (hB t ht x)), fun x => (hf x).sub (hg x)⟩

theorem smul [NormedSpace ℝ E] {u : ℝ → X → ℝ} (hu : TimeControl I u) (hf : TimeControl I f) :
    TimeControl I (fun t x => u t x • f t x) := by
  obtain ⟨A, hA, ha⟩ := hu; obtain ⟨B, hB, hb⟩ := hf
  refine of_bounds (A := (A : ℝ) * B) (C := 2 * (A : ℝ) * B)
    (fun t ht x => by rw [norm_smul]; exact mul_le_mul (hA t ht x) (hB t ht x) (norm_nonneg _) A.coe_nonneg)
    fun s hs t ht x => ?_
  rw [show u s x • f s x - u t x • f t x = (u s x - u t x) • f s x + u t x • (f s x - f t x) by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, ← dist_eq_norm_sub, ← dist_eq_norm_sub]
  exact (add_le_add (mul_le_mul ((ha x).dist_le_mul s hs t ht) (hB s hs x) (norm_nonneg _) (by positivity))
    (mul_le_mul (hA t ht x) ((hb x).dist_le_mul s hs t ht) dist_nonneg A.coe_nonneg)).trans_eq (by ring)

theorem mul {u w : ℝ → X → ℝ} (hu : TimeControl I u) (hw : TimeControl I w) :
    TimeControl I (fun t x => u t x * w t x) := hu.smul hw

theorem coord {u : ℝ → X → Vec} (hu : TimeControl I u) (i : Axis) : TimeControl I (fun t x => u t x i) :=
  let ⟨_, hb, hl⟩ := hu
  of_bounds (fun t ht x => (PiLp.norm_apply_le _ _).trans (hb t ht x)) fun s hs t ht x =>
    (PiLp.norm_apply_le (u s x - u t x) i).trans ((dist_eq_norm_sub _ _).symm.trans_le ((hl x).dist_le_mul s hs t ht))

theorem of_coords {u : ℝ → X → Vec} (h : ∀ i, TimeControl I (fun t x => u t x i)) : TimeControl I u := by
  choose C hb hl using h
  exact of_bounds (A := ∑ i, (C i : ℝ)) (C := ∑ i, (C i : ℝ))
    (fun t ht x => (norm_vec_le_sum _).trans (Finset.sum_le_sum fun i _ => hb i t ht x))
    fun s hs t ht x => by
      rw [Finset.sum_mul]
      exact (norm_vec_le_sum _).trans (Finset.sum_le_sum fun i _ =>
        (dist_eq_norm_sub _ _).symm.trans_le ((hl i x).dist_le_mul s hs t ht))

theorem const {g : X → E} {A : ℝ} (hg : ∀ x, ‖g x‖ ≤ A) : TimeControl I (fun _ => g) :=
  of_bounds (C := 0) (fun _ _ => hg) (by simp)

end TimeControl

theorem TimeLipschitzOn.control {V : Velocity} (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) (l : List Axis) :
    TimeControl (Icc a b) (fun t => partialsSlice l (V t)) := by
  obtain ⟨C, hC⟩ := h l.length
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (continuousOn_prod_of_continuousOn_lipschitzOnWith (Function.uncurry fun t => partialsSlice l (V t)) C
      (fun t ht => (smooth_partialsSlice (hs t ht) l).continuous.continuousOn) fun x _ => hC l le_rfl x)
  exact TimeControl.of_bounds (fun t ht x => hA (t, x) ⟨ht, mem_univ _⟩)
    fun s hs' t ht' x => (dist_eq_norm_sub _ _).symm.trans_le ((hC l le_rfl x).dist_le_mul s hs' t ht')

end

end CriticalNS.Damped

namespace CriticalNS.Bogovskii

/-!
## Temporal Product Rule for the Bilinear Line-Segment Operator

When both endpoints lie in the ball of radius 1/2 in unit coordinates, the displacement length is at most 1.
Hence the same integral can be differentiated over a fixed compact set, requiring only temporal Lipschitz regularity and differentiability at the instant in question.
-/

open Metric

variable {I : Set ℝ} {ρ f : Vec → ℝ} {F G : ℝ → Vec → ℝ} {t : ℝ}

@[expose] def unitParameters : Set (ℝ × Vec) := Icc (0 : ℝ) 1 ×ˢ closedBall 0 1

private theorem unitParameters_compact : IsCompact unitParameters := isCompact_Icc.prod (isCompact_closedBall _ _)

@[expose] def timeFiber (ρ f : Vec → ℝ) (x : Vec) (p : ℝ × Vec) := p.1 • fiber ρ f id p.1 x p.2

theorem timeFiber_integrable (hρ : Continuous ρ) (hf : Continuous f) (x : Vec) :
    Integrable (timeFiber ρ f x) (volume.restrict unitParameters) :=
  (show Continuous (timeFiber ρ f x) by unfold timeFiber fiber; fun_prop).continuousOn.integrableOn_compact
    unitParameters_compact

theorem weighted_time_eq (hρ : Continuous ρ) (hf : Continuous f)
    (h₀ : tsupport ρ ⊆ closedBall 0 (1 / 2)) (h₁ : tsupport f ⊆ closedBall 0 (1 / 2)) (x : Vec) :
    weighted id ρ f id x = ∫ p in unitParameters, timeFiber ρ f x p := by
  have hi := timeFiber_integrable hρ hf x
  rw [Measure.volume_eq_prod, unitParameters, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, unitParameters, ← Measure.prod_restrict, integral_prod _ hi,
    weighted, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae <| ae_of_all _ fun u => by
    simp only [id_eq, timeFiber, integral_smul, slab_eq_setIntegral h₀ h₁, add_halves]

private theorem timeFiber_bound (hF : TimeControl I F) (hG : TimeControl I G) :
    ∃ C : ℝ≥0, ∀ x p, p ∈ unitParameters →
      (∀ s ∈ I, ‖timeFiber (F s) (G s) x p‖ ≤ C) ∧ LipschitzOnWith C (fun s => timeFiber (F s) (G s) x p) I := by
  obtain ⟨C, hC, hL⟩ := (hF.comp fun q : Vec × ℝ × Vec => q.1 + q.2.1 • q.2.2).mul
    (hG.comp fun q : Vec × ℝ × Vec => q.1 + (q.2.1 - 1) • q.2.2)
  refine ⟨C, fun x p hp => ?_⟩
  have h₀ : ‖p.1‖ ≤ 1 := (Real.norm_of_nonneg hp.1.1).trans_le hp.1.2
  have h₁ : ‖p.2‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hp.2
  have he (z : ℝ) : ‖p.1 • z • p.2‖ ≤ ‖z‖ := by
    rw [norm_smul, norm_smul]
    exact (mul_le_of_le_one_left (by positivity) h₀).trans (mul_le_of_le_one_right (norm_nonneg _) h₁)
  refine ⟨fun s hs => (he _).trans (hC s hs (x, p)), lipschitzOnWith_iff_dist_le_mul.mpr fun s hs u hu => ?_⟩
  rw [dist_eq_norm_sub]; simp only [timeFiber, fiber, id_eq, ← smul_sub, ← sub_smul]
  exact (he _).trans ((dist_eq_norm_sub _ _).symm.trans_le ((hL (x, p)).dist_le_mul s hs u hu))

theorem weighted_time_control (hF : TimeControl I F) (hG : TimeControl I G)
    (hf : ∀ s ∈ I, Continuous (F s)) (hg : ∀ s ∈ I, Continuous (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1 / 2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1 / 2)) :
    TimeControl I (fun s => weighted id (F s) (G s) id) := by
  let μ := (volume : Measure (ℝ × Vec)).restrict unitParameters
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr unitParameters_compact.measure_lt_top.ne
  obtain ⟨C, hC⟩ := timeFiber_bound hF hG
  have hm := ae_restrict_mem (μ := (volume : Measure (ℝ × Vec))) unitParameters_compact.measurableSet
  have he s hs := weighted_time_eq (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs)
  refine TimeControl.of_bounds (A := (C : ℝ) * μ.real univ) (C := (C : ℝ) * μ.real univ)
    (fun s hs x => by rw [he s hs]; exact norm_integral_le_of_norm_le_const (hm.mono fun p hp => (hC x p hp).1 s hs))
    fun s hs u hu x => ?_
  rw [he s hs, he u hu, ← integral_sub (timeFiber_integrable (hf s hs) (hg s hs) x)
    (timeFiber_integrable (hf u hu) (hg u hu) x), mul_right_comm]
  exact norm_integral_le_of_norm_le_const (hm.mono fun p hp =>
    (dist_eq_norm_sub _ _).symm.trans_le ((hC x p hp).2.dist_le_mul s hs u hu))

theorem weighted_time_deriv (hI : I ∈ 𝓝 t) (hF : TimeControl I F) (hG : TimeControl I G)
    (hf : ∀ s ∈ I, Continuous (F s)) (hg : ∀ s ∈ I, Continuous (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1 / 2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1 / 2))
    (hρ : Continuous ρ) (hu : Continuous f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (1 / 2)) (hsu : tsupport f ⊆ closedBall 0 (1 / 2))
    (hF' : ∀ x, HasDerivAt (fun s => F s x) (ρ x) t) (hG' : ∀ x, HasDerivAt (fun s => G s x) (f x) t) (x : Vec) :
    HasDerivAt (fun s => weighted id (F s) (G s) id x)
      (weighted id ρ (G t) id x + weighted id (F t) f id x) t := by
  let μ := (volume : Measure (ℝ × Vec)).restrict unitParameters
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr unitParameters_compact.measure_lt_top.ne
  obtain ⟨C, hC⟩ := timeFiber_bound hF hG; have ht := mem_of_mem_nhds hI
  have hi := timeFiber_integrable hρ (hg t ht) x; have hj := timeFiber_integrable (hf t ht) hu x
  have he := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := fun s => timeFiber (F s) (G s) x) (bound := fun _ => (C : ℝ))
    (F' := fun p => timeFiber ρ (G t) x p + timeFiber (F t) f x p) hI
    (by filter_upwards [hI] with s hs; exact (timeFiber_integrable (hf s hs) (hg s hs) x).1)
    (timeFiber_integrable (hf t ht) (hg t ht) x) (hi.1.add hj.1)
    ((ae_restrict_mem unitParameters_compact.measurableSet).mono fun p hp => by
      rw [Real.nnabs_coe]; exact (hC x p hp).2)
    (integrable_const _) (ae_of_all _ fun p => by
      simpa only [timeFiber, fiber, id_eq, add_smul, smul_add] using
        (((hF' (x + p.1 • p.2)).fun_mul (hG' (x + (p.1 - 1) • p.2))).smul_const p.2).fun_const_smul p.1)
  rw [weighted_time_eq hρ (hg t ht) hsρ (h₁ t ht), weighted_time_eq (hf t ht) hu (h₀ t ht) hsu, ← integral_add hi hj]
  refine he.2.congr_of_eventuallyEq ?_
  filter_upwards [hI] with s hs
  exact weighted_time_eq (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs) x

end CriticalNS.Bogovskii
