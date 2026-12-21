module

public import Hexagon.DampedGridAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
时间修正的支撑。短项只读取开启窗内的数据，长项保留每带实际的热时间上限，
并把原时间坐标中的影响范围精确写成两个长度的最大值。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Filter Set
open scoped Real ENNReal RealInnerProductSpace

variable {o q : ℤ} {L ℓ d B A a b α β t u : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {F : ℝ → Residual} {X : ↥(Finset.Ico o q) → Type}
  {G : ∀ j, X j → Residual} {k : ∀ j, X j} {Z : ↥(Finset.Ico o q) → ℝ → Residual}

/-- 半开时间窗的两端都不会产生短项。 -/
theorem BandSource.short_zero_endpoints (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (hs : u ∈ Ioo α β) (ht : t ∉ Ioo α β) (a b : ℝ) :
    h.short hd hL a b u t = 0 := by
  unfold short
  split
  · next hst =>
    have hbt : β ≤ t := le_of_not_gt fun h' => ht ⟨hs.1.trans_le hst, h'⟩
    exact h.potential_disjoint hd hL hℓ hle (Set.disjoint_left.mpr
      fun r hr hr' => (not_lt_of_ge (hr'.2.trans hbt)) hr.1)
  · next hst =>
    have hta : t ≤ α := le_of_not_gt fun h' => ht ⟨h', (lt_of_not_ge hst).trans hs.2⟩
    rw [h.potential_disjoint hd hL hℓ hle (Set.disjoint_left.mpr
      fun r hr hr' => (not_lt_of_ge (hr.2.trans hta)) hr'.1), neg_zero]

theorem BandSource.short_zero_of_quiet (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (hz : ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), ∀ᵐ r, F r φ = 0) (a b u t : ℝ) :
    h.short hd hL a b u t = 0 := by
  have he (a b : ℝ) : bandPotential hd hL (h.integral a b) = 0 := by
    refine bandPotential_zero hd hL hℓ hle fun φ hφ => ?_
    rw [h.integral_apply a b hφ]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (hz φ hφ))
  unfold short
  split <;> simp only [he, neg_zero]

theorem residualInput_zero_of_quiet (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    {Q : Residual} (hf : forceNorm Q ≠ ∞)
    (he : ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), Q φ = 0) (ν u t : ℝ) :
    residualInput hd hL ν u Q t = 0 := by
  have hh := weighted_heat_of_band (G := fun _ : Unit => Q) (w := fun _ => 1)
    hd hL (fun _ => hf) (by simpa using band_centered hd hL hℓ hle he) ν u t
  simpa using hh

/-- t 在第 j 格的短窗内，或在第 j 格开启后且尚未达到该带截断。 -/
def correctionWindow (B u : ℝ) (T : Option ℝ) : Set ℝ :=
  Ioo (lowerEdge B u) (upperEdge B u) ∪ {t | u ≤ t ∧ ∀ r ∈ T, t-u < r}

theorem timeWeights_zero_off_window {T : Option ℝ} {j : ℤ}
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∉ correctionWindow B (s j) T) (hs : s j ≤ t) :
    timeWeights T s j t = 0 := by
  cases T with
  | none => exact False.elim (ht (Or.inr ⟨hs,by simp⟩))
  | some r =>
    apply timeWeight_zero (hT r (by simp))
    exact le_of_not_gt fun h => ht (Or.inr ⟨hs,by simpa using h⟩)

theorem appliedPotential_zero_of_quiet (hB : 0 < B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (v : Velocity) (a b : ℝ)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (hf : ∀ j, forceNorm (G j (k j)) ≠ ∞)
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ)
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) (hT : ∀ r ∈ T w, 0 < r)
    (hz : ∀ j : ↥(Finset.Ico o q), t ∈ correctionWindow B (s j) (T w) →
      ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), ∀ᵐ r, Z j r φ = 0) :
    appliedPotential hL v a b s
      (fun w => selectedInput (dyadicInput hL ℓ B s G) k w) hZ T w t = 0 := by
  have hd := wavelength_pos hL w
  have hle := (mem_retained hℓ).mp w.property
  have hτ := Scale.τ_pos hB
  rw [appliedPotential, correctedPotential, prefixSolution, shortSum]
  refine add_eq_zero_iff_eq_neg.mpr ?_
  rw [neg_inj]
  refine (Finset.sum_eq_zero (fun j hj => ?_)).trans (Finset.sum_eq_zero (fun j _ => ?_)).symm
  · obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hj
    by_cases hw : t ∈ correctionWindow B (s j) (T w)
    · let i : ↥(Finset.Ico o q) := ⟨j,hi⟩
      have h0 (φ) (hφ : φ ∈ bandTests (freqBall (ℓ/L) 2)) : G i (k i) φ = 0 := by
        rw [← he i φ hφ]
        exact integral_eq_zero_of_ae (ae_restrict_of_ae (hz i hw φ hφ))
      rw [selectedInput_apply _ _ _ i, dyadicInput,
        residualInput_zero_of_quiet hd hL hℓ hle (hf i) h0]
      exact (congrArg (_ • ·) (map_zero (solutionLinear _ _ _ _ _ _ _ _))).trans (smul_zero _)
    · rw [timeWeights_zero_off_window hT hw hs, zero_smul]
  · by_cases hw : t ∈ correctionWindow B (s j) (T w)
    · exact (hZ j).short_zero_of_quiet hd hL hℓ hle (hz j hw) a b (s j) t
    · exact (hZ j).short_zero_endpoints hd hL hℓ hle
        ⟨by unfold lowerEdge; linarith, by unfold upperEdge; linarith⟩ (fun ht => hw (Or.inl ht)) _ _

theorem totalVelocity_zero_of_bands {ι : Type} [Fintype ι] {U : ι → Velocity}
    (L : ℝ) (h : ∀ j, U j t = 0) : totalVelocity L U t = 0 := by
  unfold totalVelocity
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [h,physicalCurl]
  have hz : curlX (0:Slice) = 0 := by
    ext x i
    rw [curlX_apply]
    simp [partialX]
  rw [hz,smul_zero]

theorem totalVelocity_zero_of_quiet (hB : 0 < B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (v : Velocity) (a b : ℝ)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (hf : ∀ j, forceNorm (G j (k j)) ≠ ∞)
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ)
    (T : Bands L ℓ → Option ℝ) (hT : ∀ w r, r ∈ T w → 0 < r)
    (hz : ∀ w, ∀ j : ↥(Finset.Ico o q), t ∈ correctionWindow B (s j) (T w) →
      ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), ∀ᵐ r, Z j r φ = 0) :
    totalVelocity L (appliedPotential hL v a b s
      (fun w => selectedInput (dyadicInput hL ℓ B s G) k w) hZ T) t = 0 :=
  totalVelocity_zero_of_bands L fun w =>
    appliedPotential_zero_of_quiet hB hL hℓ v a b hZ hf he T w (hT w) (hz w)

variable {r C cE δ : ℝ}

/-- 原时间单位下的短窗半径。 -/
def shortRadius (B L : ℝ) : ℝ := 2 * Scale.τ B / 3 * Scale.timeUnit B L⁻¹

theorem shortRadius_pos (hB : 0 < B) (hL : 0 < L) : 0 < shortRadius B L :=
  mul_pos (div_pos (mul_pos zero_lt_two (Scale.τ_pos hB)) (by norm_num))
    (Scale.timeUnit_pos hB (inv_pos.mpr hL))

theorem correctionWindow_width (hB : 0 < B) (hL : 0 < L) {β : ℝ}
    (hw : t ∈ correctionWindow B u (some (timeCap B L d C β)))
    (hr : r ∈ Icc (lowerEdge B u) (upperEdge B u)) :
    |Scale.timeUnit B L⁻¹ * r - Scale.timeUnit B L⁻¹ * t| ≤
      max (2 * shortRadius B L) (β + shortRadius B L) := by
  let θ := Scale.timeUnit B L⁻¹
  have hθ := Scale.timeUnit_pos hB (inv_pos.mpr hL)
  have hshort {z : ℝ} (h : z ∈ Icc (lowerEdge B u) (upperEdge B u)) :
      |θ * z - θ * u| ≤ shortRadius B L := by
    rw [← mul_sub,abs_mul,abs_of_pos hθ,shortRadius,mul_comm _ θ]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) hθ.le
    · unfold lowerEdge at h
      linarith [h.1]
    · unfold upperEdge at h
      linarith [h.2]
  refine (abs_sub_le _ (θ*u) _).trans ?_
  rw [abs_sub_comm (θ*u)]
  rcases hw with hs | ⟨hs,hcap⟩
  · exact ((add_le_add (hshort hr) (hshort (Ioo_subset_Icc_self hs))).trans_eq
      (two_mul _).symm).trans (le_max_left _ _)
  · have he : |θ*t - θ*u| ≤ β := by
      rw [← mul_sub, abs_of_nonneg (mul_nonneg hθ.le (sub_nonneg.mpr hs)), mul_comm]
      exact (mul_le_mul_of_nonneg_right (hcap _ (by simp)).le hθ.le).trans
        (timeCap_physical hB hL d C β)
    exact ((add_le_add (hshort hr) he).trans_eq (add_comm _ _)).trans (le_max_right _ _)

theorem totalVelocity_zero_capped (hB : 1 < B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hC : 0 < C) (hcE : 0 < cE) (hδ : 0 < δ) (v : Velocity) (a b : ℝ)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (hf : ∀ j, forceNorm (G j (k j)) ≠ ∞)
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ)
    (hz : ∀ j : ↥(Finset.Ico o q), ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), ∀ᵐ r,
      |Scale.timeUnit B L⁻¹ * r - Scale.timeUnit B L⁻¹ * t| ≤
        max (2 * shortRadius B L) (timeFraction cE δ + shortRadius B L) → Z j r φ = 0) :
    totalVelocity L (appliedPotential hL v a b s
      (fun w => selectedInput (dyadicInput hL ℓ B s G) k w) hZ
        (correctionCap L ℓ B C cE δ)) t = 0 := by
  have hb := zero_lt_one.trans hB
  refine totalVelocity_zero_of_quiet hb hL hℓ v a b hZ hf he _ ?_ ?_
  · intro w r hr
    rw [← Option.mem_some_iff.mp hr]
    exact timeCap_pos hB hL (wavelength_pos hL w) hC (timeFraction_pos hcE hδ)
  intro w j hw φ hφ
  filter_upwards [(hZ j).supported,hz j φ hφ] with r hr hquiet
  by_cases hs : r ∈ Ioc (lowerEdge B (s j)) (upperEdge B (s j))
  · exact hquiet (correctionWindow_width hb hL hw (Ioc_subset_Icc_self hs))
  rw [hr hs]
  rfl

theorem correctionWindow_capped_subset {β : ℝ} (hB : 0 < B) (hs : u ∈ Icc a b) :
    correctionWindow B u (some (timeCap B L d C β)) ⊆
      Icc (lowerEdge B a) (b + max (2 * Scale.τ B/3) (domainCap B L β)) := by
  intro t ht
  rcases ht with h | ⟨h,h'⟩
  · exact ⟨(sub_le_sub_right hs.1 (2 * Scale.τ B/3)).trans h.1.le,
      h.2.le.trans (add_le_add hs.2 (le_max_left _ _))⟩
  · have hτ := Scale.τ_pos hB
    refine ⟨(sub_le_self _ (by positivity)).trans (hs.1.trans h),?_⟩
    have hu : t-u ≤ max (2 * Scale.τ B/3) (domainCap B L β) :=
      ((h' (timeCap B L d C β) (by simp)).le.trans (min_le_right (heatCap B d C) _)).trans (le_max_right _ _)
    linarith [hs.2]

end Hexagon.Damped
