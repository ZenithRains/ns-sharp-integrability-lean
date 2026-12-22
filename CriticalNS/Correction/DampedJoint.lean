module

public import CriticalNS.Correction.DampedIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 引理 3.3 的实际残差输入

独立引理只要求每个真实波段上投影后的有限均值为零。
这一条件已足以使势的任意热龄响应中心化，不要求残差本身均值为零。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set
open scoped ENNReal

variable {L d ℓ B A p c a b : ℝ}

theorem residualPotential_initial_zero (hd : 0 < d) (hL : 0 < L) (ν : ℝ) {G : Residual}
    (he : residualBand hd hL G = 0) : residualPotential hd hL ν G 0 = 0 := by
  rw [residualBand, FiniteSymbol.physicalResidual,
    smul_eq_zero_iff_right (inv_ne_zero (pow_pos hL _).ne')] at he
  have hEq {m m' : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m) (hm' : FiniteSymbol m')
      (h : m = m') : hm.residual G = hm'.residual G := by subst m'; rfl
  have h : (finite_heatBandSymbol hd hL ν 0).residual G = 0 :=
    (hEq _ _ (heatBandSymbol_initial L d ν)).trans he
  rw [residualPotential, h, vectorPotential_zero, smul_zero]

theorem residualPotential_coeff (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) {G : Residual}
    (hf : forceNorm G ≠ ⊤) (k : Axis → ℤ) :
    sliceCoeff (residualPotential hd hL ν G t) k =
      Real.exp (-(frequencySquare k * (ν*t/L^2))) • sliceCoeff (residualPotential hd hL ν G 0) k := by
  obtain ⟨_, _, _, _, hu, _, he⟩ := forceNorm_density hf
  rw [residualPotential_force hd hL ν hu he]
  exact physicalPotential_coeff hd hL ν t hu k

theorem smooth_residualPotential (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) {G : Residual}
    (hf : forceNorm G ≠ ⊤) : SmoothSlice (residualPotential hd hL ν G t) :=
  (smooth_vectorPotential ((finite_heatBandSymbol hd hL ν t).smooth_residual_of_force
    (heatBandSymbol_zero _ _ _ _) hf)).smul _

theorem weighted_heat_of_band {ι : Type} [Fintype ι] {w : ι → ℝ} {G : ι → Residual}
    (hd : 0 < d) (hL : 0 < L) (hf : ∀ i, forceNorm (G i) ≠ ⊤)
    (he : (∑ i, w i • residualBand hd hL (G i)) = 0) (ν s t : ℝ) :
    (∑ i, w i • residualInput hd hL ν s (G i) t) = 0 := by
  rw [← weighted_band] at he
  have h0 := residualPotential_initial_zero hd hL ν he
  rw [weighted_potential hd hL ν 0 w hf] at h0
  let F (t : ℝ) (i : ι) := w i • residualPotential hd hL ν (G i) t
  have hs (t : ℝ) (i : ι) : SmoothSlice (F t i) :=
    (smooth_residualPotential hd hL ν t (hf i)).smul _
  change (∑ i, F 0 i) = 0 at h0
  change (∑ i, F (t-s) i) = 0
  refine smoothSlice_ext_of_coeff (smoothSlice_sum _ fun i _ => hs _ i)
    (fun _ => contDiff_const) ?_
  intro k
  have hz : sliceCoeff 0 k = 0 := by
    simpa only [zero_smul, Complex.ofReal_zero] using sliceCoeff_smul 0 k 0
  have hcoeff := congrArg (fun f => sliceCoeff f k) h0
  change sliceCoeff (∑ i, F 0 i) k = sliceCoeff 0 k at hcoeff
  rw [sliceCoeff_sum (hs 0), hz] at hcoeff
  rw [sliceCoeff_sum (hs (t-s)), hz]
  let e := Real.exp (-(frequencySquare k * (ν*(t-s)/L^2)))
  have hc (i : ι) : sliceCoeff (F (t-s) i) k = e • sliceCoeff (F 0 i) k := by
    dsimp only [F, e]
    rw [sliceCoeff_smul, sliceCoeff_smul, residualPotential_coeff hd hL ν (t-s) (hf i)]
    exact smul_comm _ _ _
  simp_rw [hc, ← Finset.smul_sum, hcoeff, smul_zero]

abbrev Bands (L ℓ : ℝ) := ↥(retained L ℓ)

variable [Scale.Exponents]

def coarseRadius (B d : ℝ) := B ^ (1 - Scale.α) * d

theorem coarseRadius_ge (hB : 1 ≤ B) (hd : 0 < d) : d ≤ coarseRadius B d :=
  le_mul_of_one_le_left hd.le (Real.one_le_rpow hB (by linarith [Scale.α_le_two_thirds]))

variable {o q : ℤ} {X : ↥(Finset.Ico o q) → Type} [∀ j, Fintype (X j)]
  {P : ∀ j, X j → ℝ} {G : ∀ j, X j → Residual} {v : Velocity} {s : ℤ → ℝ}

omit [∀ j, Fintype (X j)] in
def dyadicInput (hL : 0 < L) (ℓ B : ℝ) (s : ℤ → ℝ) (G : ∀ j, X j → Residual)
    (j : ↥(Finset.Ico o q)) (l : X j) (w : Bands L ℓ) : ℝ → Slice :=
  residualInput (wavelength_pos hL w) hL (√B)⁻¹ (s j) (G j l)

/-- 对一个选定波段，先给出原子输入、末格块和所有后续两时间的结论。 -/
def JointBound (o q : ℤ) (L ℓ B A p : ℝ) (hc : c < 1/4)
    (v : Velocity) (a b : ℝ) (s : ℤ → ℝ) (w : Bands L ℓ) (Y : ℤ → ℝ → Slice) : Prop :=
  let D := selectionP (Finset.Ico o q).card B L ℓ
  let d := wavelength L w
  let r₀ := coarseRadius B d
  let rate := p / bandTime d (√B)⁻¹
  (∀ j ∈ Finset.Ico o q, HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j)) ∧
  SelectedBlocks o (selectionDepth D) (Finset.Ico o q) L d r₀ 3 v a b s Y
    (blockCoefficient p hc * A * Real.log D ^ 10 * Scale.τ B * (d^2)⁻¹ * sigma d) rate ∧
  ChosenIntervals o q L d r₀ v s Y
    (intervalCoefficient p hc * A * Real.log D ^ 11 *
      (Scale.τ B * (d^2)⁻¹ * sigma d)) rate

/-- 公开引理 3.3。选项类型可随格变化，波段平均只检验真实的保留带。
给定旧速度后，选取仅依赖包含真实格点的任一窗口。
后续可用 ChosenIntervals.all_times 取任意两时间。 -/
theorem lemma_3_3 (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, forceNorm (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j l, stressNorm L (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (h0 : ∀ j, ∀ w : Bands L ℓ, (∑ l, P j l • residualBand
      (wavelength_pos hL w) hL (G j l)) = 0) :
    ∃ k : ∀ j, X j, ∀ w : Bands L ℓ, JointBound o q L ℓ B A p hc' v a b s w
      (selectedInput (dyadicInput hL ℓ B s G) k w) := by
  let I := Finset.Ico o q
  let d := fun w : Bands L ℓ => wavelength L w
  let Y := dyadicInput hL ℓ B s G
  let N := I.card
  let D := selectionP N B L ℓ
  let H := selectionDepth D
  have hB' := zero_lt_one.trans_le hB
  have hτ := Scale.τ_pos hB'
  have hν : 0 < (√B)⁻¹ := by positivity
  have hd (w : Bands L ℓ) := wavelength_pos hL (w : ℕ)
  have hr (w : Bands L ℓ) := coarseRadius_ge hB (hd w)
  have hY (j : ↥I) (l : X j) (w : Bands L ℓ) :
      HeatImpulse L (d w) (√B)⁻¹ (s j) (A * Scale.τ B) (Y j l w) :=
    heatImpulse_of_residual (hd w) hL _ _ (mul_nonneg hA hτ.le) (hf j l) (hM j l)
  have hz (j : ↥I) (w : Bands L ℓ) (t : ℝ) : (∑ l, P j l • Y j l w t) = 0 :=
    weighted_heat_of_band (hd w) hL
      (fun l => ((hf j l).trans_lt ENNReal.ofReal_lt_top).ne) (h0 j w) _ _ _
  obtain ⟨k,hk⟩ := hv.select_blocks (d := d) (r₀ := fun w => coarseRadius B (d w))
    hL hd hr hν hτ hA hp hc hc' hs hm hP hP' hY hz o H (6*H+1) (4*H)
  obtain ⟨hD,hN,hsize⟩ := selectionP_bounds hB'.le hL hℓ N
  refine ⟨k, fun w => ?_⟩
  have hy := selectedInput_heat hY k w
  have hcst := chosenConstant_log hL hℓ hsize hD hN hA hp hc' w
  have hsig := sigma_pos (hd w)
  have hb := (hk w).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcst hτ.le)
      (inv_pos.mpr (pow_pos (hd w) 2)).le) hsig.le)
  refine ⟨hy, hb, ?_⟩
  rw [mul_assoc _ (Scale.τ B) _, mul_assoc _ (_ * _) (sigma _)] at hb
  exact SelectedBlocks.chosen_log hD hN hL (hd w) (hr w) hA hp hc'
    (mul_nonneg (mul_nonneg hτ.le (inv_pos.mpr (pow_pos (hd w) 2)).le) hsig.le)
    (div_pos hp (bandTime_pos (hd w) hν)).le hv.continuous hs
    (fun j hj => (hy j hj).smooth (hd w) hL) hb

/-- 对接有限化时共同测试空间的零均值，故只需调用一次有限化。 -/
theorem lemma_3_3_tests (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, forceNorm (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j l, stressNorm L (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (h0 : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), (∑ l, P j l • G j l) φ = 0) :
    ∃ k : ∀ j, X j, ∀ w : Bands L ℓ, JointBound o q L ℓ B A p hc' v a b s w
      (selectedInput (dyadicInput hL ℓ B s G) k w) :=
  lemma_3_3 hv hB hL hℓ hA hp hc hc' hs hm hP hP' hf hM (fun j w =>
    weighted_band_center (wavelength_pos hL w) hL hℓ ((mem_retained hℓ).mp w.property) (h0 j))

end CriticalNS.Damped
