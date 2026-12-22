module

public import CriticalNS.Scales.SpaceTime
import Mathlib.Tactic.Linarith

/-! 第 4.3 节和第 5.3 节共同的极限步骤。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {w : ℕ → Velocity} {δ B L : ℕ → ℝ} {E : ℝ → ℝ} {C : ℝ}

theorem measurable_approx (h : ∀ n, Measurable (Function.uncurry (w n))) (n : ℕ) :
    Measurable (Function.uncurry (approx w n)) := by
  induction n with
  | zero => rw [approx_zero]; exact measurable_const
  | succ n ih => rw [approx_succ]; exact ih.add (h n)

theorem summable_ratio_zero (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0)) : Summable δ := by
  apply summable_of_ratio_norm_eventually_le (r := (1 : ℝ) / 2) (by norm_num)
  filter_upwards [hδ, (tendsto_add_atTop_nat 1).eventually hδ,
    hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn hn' h
  rw [Real.norm_of_nonneg hn.le, Real.norm_of_nonneg hn'.le]
  exact ((div_lt_iff₀ hn).mp h).le

theorem tendsto_zero_of_small {f : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |f n| ≤ C * δ n) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h
    (by simpa using hd.const_mul C)

theorem energy_of_gap {v : ℕ → Velocity} {u : Velocity}
    (h : ∀ t, StrongLimit dx 2 (fun n => v n t) (u t))
    (hd : Tendsto δ atTop (𝓝 0))
    (hg : ∀ n t, 0 ≤ E t - energy (v n) t ∧ E t - energy (v n) t ≤ C * δ n) :
    ∀ t, energy u t = E t := by
  intro t
  have h0 : Tendsto (fun n => E t - energy (v n) t) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hg n t).1) (fun n => (hg n t).2)
      (by simpa using hd.const_mul C)
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.sub (h t).integral_sq) h0)).symm

theorem SummableIn.strong_two (h : SummableIn 2 w) (t : ℝ) :
    StrongLimit dx 2 (fun n => approx w n t) (limitField w t) := by
  simpa only [ENNReal.ofReal_ofNat] using (h.limit (by norm_num)).2 t

theorem approx_dist (h : SummableIn 2 w) (n : ℕ) (t : ℝ) :
    dist (((h.strong_two t).1 n).toLp (approx w n t))
      (((h.strong_two t).1 (n + 1)).toLp (approx w (n + 1) t)) =
      (eLpNorm (w n t) 2 dx).toReal := by
  have hw : MemLp (w n t) 2 dx := by simpa only [ENNReal.ofReal_ofNat] using (h.1 n).memLp t
  have he := (h.strong_two t).1 n
  have hs := ((h.strong_two t).1 (n + 1)).toLp_congr (he.add hw)
    (Eventually.of_forall fun x => by simp only [approx_succ, Pi.add_apply])
  rw [hs, he.toLp_add hw, dist_eq_norm, sub_add_cancel_left, norm_neg, Lp.norm_toLp]

theorem SummableIn.relative_tail (h : SummableIn 2 w)
    (hC : 0 ≤ C) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (δ n))
    (t : ℝ) :
    Tendsto (fun n => sqError (limitField w t) (approx w (n + 1) t) / δ n) atTop (𝓝 0) := by
  have ht := h.strong_two t
  apply relative_L2_tail ht.2.1 ht.1 hC ht.tendsto hδ hr
  filter_upwards [hi] with n hn
  rw [approx_dist h n t]
  exact hn t

theorem SummableIn.continuousW1p {p : ℝ} {dw : Axis → ℕ → Velocity}
    (hv : SummableIn p w) (hp : 1 ≤ p) (hd : ∀ i, SummableIn p (dw i))
    (hw : ∀ i n t, WeakPartial i (approx w n t) (approx (dw i) n t)) :
    ContinuousW1p p (limitField w) := by
  refine ⟨(hv.limit hp).1, fun i => ⟨limitField (dw i), ((hd i).limit hp).1, fun t => ?_⟩⟩
  exact ((hv.limit hp).2 t).weakPartial (((hd i).limit hp).2 t)
    (by simpa using ENNReal.ofReal_le_ofReal hp) i (fun n => hw i n t)

theorem SummableIn.solves (h : SummableIn 2 w) (hE : Integrable E)
    (hm : ∀ n, Measurable (Function.uncurry (w n)))
    (he : ∀ n t, energy (approx w n) t ≤ E t)
    (hd : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hr : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * δ n) :
    SolvesOn univ (limitField w) := by
  have ht := strongLimit_spaceTime hE (measurable_approx hm) (measurable_limitField hm)
    h.strong_two he
  apply solvesOn_of_strongLimit ht
  · intro ψ hψ
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hd n ψ hψ).symm)
  · intro φ hφ hs
    obtain ⟨_, hD⟩ := hr φ hφ hs
    exact tendsto_zero_of_small hδ hD

theorem SummableIn.localized (h : SummableIn 2 w)
    {x₀ : Torus} {c : ℝ} (hc : 0 < c) (hE : ∀ t, 0 ≤ E t)
    (he : ∀ t, energy (limitField w) t = E t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * Real.sqrt (E t))} (approx w n t)) :
    ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)} := by
  intro t
  rcases (hE t).eq_or_lt with h0 | ht
  · have hr := (energy_eq_zero_iff (u := limitField w) (t := t)
      (h.strong_two t).2.1).mp ((he t).trans h0.symm)
    rw [curlSupport_empty_of_rest hr]
    exact empty_subset _
  · exact (h.strong_two t).localized (by norm_num) (mul_pos hc (Real.sqrt_pos.mpr ht)) (hs t ht)

/-- 固定时刻的几何条件。球心和起始步均无须关于时间可测。 -/
def HasPeaks (B L : ℕ → ℝ) (w : ℕ → Velocity) (t : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop, ∃ A : Set Torus,
    b * (L n / B n) ^ 3 ≤ dx.real A ∧
    ∀ x ∈ A, 3 * (a * B n ^ 2 / L n) ≤ ‖approx w (n + 1) t x‖

theorem SummableIn.rough (h : SummableIn 2 w)
    (hB : Tendsto B atTop atTop) (hL : ∀ᶠ n in atTop, 0 < L n)
    (hr : Tendsto (fun n => B (n + 1) * L (n + 1) / (B n * L n)) atTop (𝓝 0))
    (hC : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (B n * L n))
    {t : ℝ} (hp : HasPeaks B L w t) : ¬ WeakThree (limitField w t) := by
  obtain ⟨a, b, ha, hb, hpeak⟩ := hp
  have hd : ∀ᶠ n in atTop, 0 < B n * L n := by
    filter_upwards [hB.eventually (eventually_gt_atTop 0), hL] with n hn hLn
    exact mul_pos hn hLn
  have ht := h.relative_tail (δ := fun n => B n * L n) hC hd hr hi t
  have hf := h.strong_two t
  exact (cubic_diverges_of_peaks (v := fun n => approx w (n + 1) t) ha hb hB hL
    (Eventually.of_forall fun n => hf.2.1.sub (hf.1 (n + 1))) hpeak ht).2


/-- 局域构造的极限定理。这里仍须给出实际增量、导数和各项估计。 -/
theorem localized_of_increments {dw : Axis → ℕ → Velocity} {x₀ : Torus} {c G : ℝ}
    (hE : LipEnergy E) (hc : 0 < c)
    (hB : Tendsto B atTop atTop) (hL : ∀ᶠ n in atTop, 0 < L n)
    (hr : Tendsto (fun n => B (n + 1) * L (n + 1) / (B n * L n)) atTop (𝓝 0))
    (hm : ∀ n, Measurable (Function.uncurry (w n)))
    (hq : ∀ q : ℝ, 2 ≤ q → q < 3 → SummableIn q w)
    (hdw : ∀ p : ℝ, 1 ≤ p → p < 3 / 2 → ∀ i, SummableIn p (dw i))
    (hw : ∀ i n t, WeakPartial i (approx w n t) (approx (dw i) n t))
    (hC : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (B n * L n))
    (hg : ∀ n t, 0 ≤ E t - energy (approx w n) t ∧
      E t - energy (approx w n) t ≤ G * (B n * L n))
    (hmean : ∀ n, MeanZero (approx w n))
    (hd : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hres : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * (B n * L n))
    (hpeak : ∀ t, 0 < E t → HasPeaks B L w t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * Real.sqrt (E t))} (approx w n t)) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)} := by
  have hδ : ∀ᶠ n in atTop, 0 < B n * L n := by
    filter_upwards [hB.eventually (eventually_gt_atTop 0), hL] with n hb hl
    exact mul_pos hb hl
  have h0 := (summable_ratio_zero (δ := fun n => B n * L n) hδ hr).tendsto_atTop_zero
  have h2 := hq 2 le_rfl (by norm_num)
  have he := energy_of_gap (v := approx w) h2.strong_two h0 hg
  refine ⟨⟨h2.solves hE.integrable hm (fun n t => sub_nonneg.mp (hg n t).1) hd h0 hres,
    fun t => (h2.strong_two t).mean (by norm_num) (fun n => hmean n t), he,
    timeSupport_of_energy (fun t => (h2.strong_two t).2.1) he, ?_, ?_,
    fun t ht => h2.rough hB hL hr hC hi (hpeak t ht)⟩, h2.localized hc hE.nonneg he hs⟩
  · intro q h1 h3
    rcases le_total q 2 with h | h
    · exact ((h2.mono h).limit h1).1
    · exact ((hq q h h3).limit h1).1
  · intro p h1 hp
    exact (h2.mono (show p ≤ 2 by linarith)).continuousW1p h1 (hdw p h1 hp) hw


end CriticalNS
