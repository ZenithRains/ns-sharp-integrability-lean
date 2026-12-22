module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Correction.ProjectedGreen
public import CriticalNS.Iteration.DampedBudgets
public import CriticalNS.Iteration.InnerAdvection
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Regimes
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.PrimaryWindows
public import CriticalNS.Vortex.ResidualRotation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Correction.OrbitImpulses

/-!
# Energy Switches, Extended Radii, Kinetic Gap Rates, and Outer Mixing Bounds

Monograph chapter `CriticalNS.Iteration.EnergySwitches` consolidating 11 topological layer sections.
-/

public section
noncomputable section

section Shard_EnergySwitch

/-! Energy switch from Section 5. Switching thresholds are 2 and 5, with vanishing derivatives at both endpoints,
retaining 5/3 and the derivative bound of the fixed smooth transition function on the positive regime. -/

namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open MeasureTheory
open Radial

private theorem switch_rate {e θ : ℝ → ℝ} {m t v K : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (ht : HasDerivAt e v t) (hθ : Differentiable ℝ θ)
    (hd : ∀ r, |deriv θ r| ≤ K) (hz : ∀ r, r ≤ 0 ∨ 1 ≤ r → deriv θ r = 0) :
    let f := fun s => θ ((e s / m - 2)/3)
    DifferentiableAt ℝ f t ∧
    (e t ≤ 2*m ∨ 5*m ≤ e t → deriv f t = 0) ∧
    (0 < e t → |deriv f t| ≤ (5/3)*K*(|v|/e t)) := by
  intro f
  set r₀ : ℝ := (e t / m - 2) / 3
  have hg : HasDerivAt (fun s => (e s / m - 2) / 3) ((v / m) / 3) t := by
    exact ((ht.div_const m).sub_const 2).div_const 3
  have hf : HasDerivAt f (deriv θ r₀ * ((v / m) / 3)) t :=
    HasDerivAt.comp t (hθ r₀).hasDerivAt hg
  have hend : e t ≤ 2 * m ∨ 5 * m ≤ e t → deriv f t = 0 := by
    intro h
    rw [hf.deriv]
    have hr : r₀ ≤ 0 ∨ 1 ≤ r₀ := by
      rcases h with h1 | h2
      · left
        have : e t / m ≤ 2 := (div_le_iff₀ hm).mpr (by linarith)
        dsimp [r₀]; linarith
      · right
        have : 5 ≤ e t / m := (le_div_iff₀ hm).mpr (by linarith)
        dsimp [r₀]; linarith
    rw [hz r₀ hr, zero_mul]
  refine ⟨hf.differentiableAt, hend, ?_⟩
  intro he
  by_cases h5 : 5 * m ≤ e t
  · rw [hend (Or.inr h5), abs_zero]
    positivity
  · have h5' : e t < 5 * m := lt_of_not_ge h5
    rw [hf.deriv, abs_mul, abs_div, abs_div, abs_of_pos hm, abs_of_pos (by positivity : (0 : ℝ) < 3)]
    have h1 : |deriv θ r₀| * e t ≤ K * (5 * m) := by
      calc |deriv θ r₀| * e t
        _ ≤ K * e t := mul_le_mul_of_nonneg_right (hd r₀) he.le
        _ ≤ K * (5 * m) := mul_le_mul_of_nonneg_left h5'.le hK
    have h2 : |deriv θ r₀| * e t * |v| ≤ K * (5 * m) * |v| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg v)
    field_simp
    linarith only [h2]


@[expose] def switch (e : ℝ → ℝ) (m t : ℝ) := Real.smoothTransition ((e t / m - 2)/3)

theorem switch_mem (e : ℝ → ℝ) (m t : ℝ) : switch e m t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem switch_zero {e : ℝ → ℝ} {m t : ℝ} (hm : 0 < m) (ht : e t ≤ 2*m) :
    switch e m t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_iff₀ hm).mpr ht])

theorem switch_one {e : ℝ → ℝ} {m t : ℝ} (hm : 0 < m) (ht : 5*m ≤ e t) :
    switch e m t = 1 := Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hm).mpr ht])

private theorem transition_flat (r : ℝ) (h : r ≤ 0 ∨ 1 ≤ r) : deriv Real.smoothTransition r = 0 := by
  rcases h with h|h
  · apply IsLocalMin.deriv_eq_zero
    exact Eventually.of_forall fun s => (Real.smoothTransition.zero_of_nonpos h).le.trans
      (Real.smoothTransition.nonneg s)
  · apply IsLocalMax.deriv_eq_zero
    exact Eventually.of_forall fun s => (Real.smoothTransition.le_one s).trans
      (Real.smoothTransition.one_of_one_le h).ge

theorem transition_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ r, |deriv Real.smoothTransition r| ≤ K := by
  obtain ⟨K,hK,h⟩ := Energy.transition_lip
  have hl : LipschitzWith ⟨K,hK⟩ (Real.smoothTransition : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun s t => by rw [Real.dist_eq,Real.dist_eq]; exact h s t
  exact ⟨K,hK,fun r => by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hl⟩


variable {b a c t m : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

private theorem switch_sq (he : ∀ s, 0 ≤ E s) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (m : ℝ) :
    switch (energyTime E b a) m =
      switch (fun t => shellRadius E c b a t ^ 2) (c^2*b^2/a * m) := by
  funext t
  rw [switch,switch,shellRadius_sq_energy he ha,
    mul_div_mul_left _ _ (by positivity : c^2*b^2/a ≠ 0)]

private theorem switch_lip {e : ℝ → ℝ} {L H : ℝ} (hm : 0 < m)
    (hH : 0 ≤ H) (ht : ∀ s t, |Real.smoothTransition s - Real.smoothTransition t| ≤ H * |s-t|)
    (he : ∀ s t, |e s - e t| ≤ L * |s-t|) (s t : ℝ) :
    |switch e m s - switch e m t| ≤ H * L / (3*m) * |s-t| := by
  unfold switch
  refine (ht _ _).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_div,
    abs_of_pos hm,abs_of_pos (by norm_num : (0:ℝ)<3)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (he s t) hm.le) (by norm_num : (0:ℝ) ≤ 3)) hH).trans_eq ?_
  ring

private theorem shell_switch_rate (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hm : 0 < m) :
    ∃ H : ℝ, 0 ≤ H ∧
      let e := energyTime E b a
      let R := shellRadius E c b a
      ∀ᵐ t, DifferentiableAt ℝ (switch e m) t ∧
        (e t ≤ 2*m ∨ 5*m ≤ e t → deriv (switch e m) t = 0) ∧
        (2*m < e t → |deriv (switch e m) t| + |deriv R t| / R t ≤
          (5/3*H + 1/2) * (c^2 * b^(-(1/2:ℝ)) * K / R t^2)) := by
  obtain ⟨H,hH,hh⟩ := transition_bound
  refine ⟨H,hH,?_⟩
  intro e R
  let L : ℝ≥0 := ⟨c^2 * b^(-(1/2:ℝ)) * K, by positivity⟩
  have hl : LipschitzWith L (fun t => R t ^ 2) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact shellRadius_sq_lip he hK hb ha c s t
  have hw : 0 < c^2*b^2/a := by positivity
  unfold e
  rw [switch_sq he hc hb ha m]
  filter_upwards [hl.ae_differentiableAt_real, shellRadius_rate he hK hc hb ha] with t ht hr
  have h := switch_rate (mul_pos hw hm) hH ht.hasDerivAt
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) hh transition_flat
  refine ⟨h.1,?_,?_⟩
  · intro hx
    apply h.2.1
    rw [shellRadius_sq_energy he ha]
    rcases hx with hx|hx
    · exact Or.inl ((mul_le_mul_of_nonneg_left hx hw.le).trans_eq (by ring))
    · exact Or.inr (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx hw.le))
  · intro hx
    have hpos : 0 < R t ^ 2 := by
      rw [shellRadius_sq_energy he ha]
      exact mul_pos hw (by linarith)
    have ht' : 0 < R t := lt_of_le_of_ne (shellRadius_nonneg hc.le hb ha E _) fun h₀ =>
      hpos.ne' (by rw [show R t = 0 from h₀.symm];norm_num)
    have hv := norm_deriv_le_of_lipschitz (x₀ := t) hl
    rw [Real.norm_eq_abs] at hv
    change |deriv (fun y => R y^2) t| ≤ c^2 * b^(-(1/2:ℝ)) * K at hv
    refine (add_le_add ((h.2.2 hpos).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hv hpos.le) (by positivity))) (hr ht').2).trans_eq ?_
    dsimp only [R]
    ring


end CriticalNS.Scale

end Shard_EnergySwitch

section Shard_FinitePulseEnergy

/-!
Energy of finitely many pulses. Exact expansion over ordered cross pairs, allowing distinct pairings and diagonal errors.
The identity also holds on the empty set.
-/

namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace

variable {l : ℝ} {u v z : Slice} {ι : Type*} {I : Finset ι} {w : ι → Slice}

@[expose] def energyPair (l : ℝ) (u v : Slice) := ∫ x, ⟪u x,v x⟫ ∂boxVolume l

theorem energyPair_comm (l : ℝ) (u v : Slice) : energyPair l u v = energyPair l v u := by
  unfold energyPair
  simp_rw [real_inner_comm (v _) (u _)]

private theorem energyPair_self (l : ℝ) (u : Slice) :
    energyPair l u u = ∫ x, ‖u x‖^2 ∂boxVolume l := by
  simp only [energyPair, real_inner_self_eq_norm_sq]

private theorem energyPair_integrable (hu : SmoothSlice u) (hv : SmoothSlice v) (l : ℝ) :
    Integrable (fun x => ⟪u x, v x⟫) (boxVolume l) :=
  (hu.continuous.inner hv.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem energyPair_add (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hz : SmoothSlice z) (l : ℝ) :
    energyPair l (u+v) z = energyPair l u z + energyPair l v z := by
  simp only [energyPair, Pi.add_apply, inner_add_left]
  exact integral_add (energyPair_integrable hu hz l) (energyPair_integrable hv hz l)

private theorem energyPair_sum_left (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hv : SmoothSlice v) (l : ℝ) :
    energyPair l (∑ i ∈ I, w i) v = ∑ i ∈ I, energyPair l (w i) v := by
  simp only [energyPair, Finset.sum_apply, sum_inner]
  exact integral_finsetSum _ (fun i hi => energyPair_integrable (hw i hi) hv l)

theorem energyPair_sum_right (hu : SmoothSlice u)
    (hw : ∀ i ∈ I, SmoothSlice (w i)) (l : ℝ) :
    energyPair l u (∑ i ∈ I, w i) = ∑ i ∈ I, energyPair l u (w i) := by
  rw [energyPair_comm, energyPair_sum_left hw hu]
  exact Finset.sum_congr rfl fun i _ => energyPair_comm _ _ _

private theorem energy_diagonal [DecidableEq ι] (hw : ∀ i ∈ I, SmoothSlice (w i)) (l : ℝ) :
    (∫ x, ‖(∑ i ∈ I, w i) x‖^2 ∂boxVolume l) =
      ∑ i ∈ I, ((∫ x, ‖w i x‖^2 ∂boxVolume l) +
        ∑ j ∈ I.erase i, energyPair l (w i) (w j)) := by
  rw [← energyPair_self, energyPair_sum_left hw (smoothSlice_sum I hw)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [energyPair_sum_right (hw i hi) hw, ← Finset.add_sum_erase I _ hi, energyPair_self]

private theorem energy_cross_bound [DecidableEq ι]
    {U E m : ι → ℝ} {D : ι → ι → ℝ}
    (hu : SmoothSlice u) (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hc : ∀ i ∈ I, |energyPair l u (w i)| ≤ U i)
    (he : ∀ i ∈ I, |(∫ x, ‖w i x‖^2 ∂boxVolume l) - m i| ≤ E i)
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → |energyPair l (w i) (w j)| ≤ D i j) :
    |energyPair l u (∑ i ∈ I, w i)| +
      |(∫ x, ‖(∑ i ∈ I, w i) x‖^2 ∂boxVolume l) - ∑ i ∈ I, m i| ≤
      ∑ i ∈ I, (U i + (E i + ∑ j ∈ I.erase i, D i j)) := by
  rw [energyPair_sum_right hu hw, energy_diagonal hw, ← Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hc))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_))
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add (he i hi)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)))
  exact hp i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)

theorem energy_cross_uniform {U E D : ℝ} {m : ι → ℝ}
    (hu : SmoothSlice u) (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hc : ∀ i ∈ I, |energyPair l u (w i)| ≤ U)
    (he : ∀ i ∈ I, |(∫ x, ‖w i x‖^2 ∂boxVolume l) - m i| ≤ E)
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → |energyPair l (w i) (w j)| ≤ D) :
    |energyPair l u (∑ i ∈ I, w i)| +
      |(∫ x, ‖(∑ i ∈ I, w i) x‖^2 ∂boxVolume l) - ∑ i ∈ I, m i| ≤
      (I.card : ℝ) * (U + (E + ((I.card - 1 : ℕ) : ℝ) * D)) := by
  classical
  refine (energy_cross_bound (U := fun _ => U) (E := fun _ => E) (D := fun _ _ => D)
    hu hw hc he hp).trans_eq ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]

private theorem energy_increment (hu : SmoothSlice u) (hv : SmoothSlice v) (l : ℝ) :
    (∫ x, ‖(u+v) x‖^2 ∂boxVolume l) - (∫ x, ‖u x‖^2 ∂boxVolume l) =
      2 * energyPair l u v + (∫ x, ‖v x‖^2 ∂boxVolume l) := by
  rw [← energyPair_self, ← energyPair_self, ← energyPair_self,
    energyPair_add hu hv (hu.add hv), energyPair_comm l u (u+v),
    energyPair_comm l v (u+v), energyPair_add hu hv hu, energyPair_add hu hv hv,
    energyPair_comm l v u]
  ring

theorem energy_increment_bound {M : ℝ} (hu : SmoothSlice u) (hv : SmoothSlice v) (l : ℝ) :
    |(∫ x, ‖(u+v) x‖^2 ∂boxVolume l) - (∫ x, ‖u x‖^2 ∂boxVolume l) - M| ≤
      2 * |energyPair l u v| + |(∫ x, ‖v x‖^2 ∂boxVolume l) - M| := by
  rw [energy_increment hu hv, add_sub_assoc]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)])

end CriticalNS.Pulse

end Shard_FinitePulseEnergy

section Shard_KineticRate

/-! Qualitative absolute continuity and realized difference-quotient bound for separated energies. Differentiating the spatial integral requires only almost-everywhere pointwise time derivatives at the given instant and a locally uniform difference-quotient bound. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open scoped RealInnerProductSpace NNReal

private theorem energy_slope {X V : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : ℝ → X → V} {w : X → V} {t : ℝ} {L : ℝ≥0} {C : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (hC : 0 ≤ C) (hm : ∀ r ∈ s, AEStronglyMeasurable (u r) μ)
    (hw : AEStronglyMeasurable w μ) (hb : ∀ r ∈ s, ∀ x, ‖u r x‖ ≤ C)
    (hl : ∀ x, LipschitzOnWith L (fun r => u r x) s)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun r => u r x) (w x) t) :
    HasDerivAt (fun r => ∫ x, ‖u r x‖ ^ 2 ∂μ)
      (2 * ∫ x, ⟪u t x, w x⟫ ∂μ) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x => ‖u r x‖ ^ 2) μ := by
    filter_upwards [hs] with r hr
    exact ((hm r hr).norm.pow 2)
  have hF_int : Integrable (fun x => ‖u t x‖ ^ 2) μ := by
    refine Integrable.of_bound ((hm t ht).norm.pow 2) (C ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht x) 2
  have hF'_meas : AEStronglyMeasurable (fun x => 2 * ⟪u t x, w x⟫) μ := by
    exact aestronglyMeasurable_const.mul ((hm t ht).inner hw)
  have h_lip : ∀ᵐ x ∂μ,
      LipschitzOnWith (Real.nnabs (2 * C * (L : ℝ))) (fun r => ‖u r x‖ ^ 2) s := by
    refine Eventually.of_forall fun x => lipschitzOnWith_iff_norm_sub_le.2 fun r₁ hr₁ r₂ hr₂ => ?_
    have h1 : ‖u r₁ x - u r₂ x‖ ≤ (L : ℝ) * ‖r₁ - r₂‖ :=
      lipschitzOnWith_iff_norm_sub_le.1 (hl x) hr₁ hr₂
    have h2 : |‖u r₁ x‖ - ‖u r₂ x‖| ≤ ‖u r₁ x - u r₂ x‖ := abs_norm_sub_norm_le _ _
    have h3 : |‖u r₁ x‖ + ‖u r₂ x‖| ≤ 2 * C := by
      rw [abs_of_nonneg (by positivity)]
      linarith [hb r₁ hr₁ x, hb r₂ hr₂ x]
    rw [Real.norm_eq_abs,sq_sub_sq,abs_mul,Real.coe_nnabs,abs_of_nonneg (by positivity :
      0 ≤ 2*C*(L : ℝ)),mul_assoc (2*C)]
    exact mul_le_mul h3 (h2.trans h1) (abs_nonneg _) (by positivity)
  have h_bound_int : Integrable (fun _ : X => 2 * C * (L : ℝ)) μ := integrable_const _
  have h_diff : ∀ᵐ x ∂μ, HasDerivAt (fun r => ‖u r x‖ ^ 2) (2 * ⟪u t x, w x⟫) t := by
    filter_upwards [hd] with x hx
    exact hx.norm_sq
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_lip hs hF_meas hF_int hF'_meas
    h_lip h_bound_int h_diff).2
  rwa [integral_const_mul] at h_main

private theorem abs_sub_le_of_ae_rate {f : ℝ → ℝ} {C : ℝ}
    (hc : ∀ s t, AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ t, |deriv f t| ≤ C) (s t : ℝ) : |f s - f t| ≤ C * |s-t| := by
  rw [← (hc t s).integral_deriv_eq_sub,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  exact hd.mono fun x h _ => (Real.norm_eq_abs _).trans_le h

variable {u H : Velocity} {D M : ℝ}

private theorem energy_variation {u v : Slice} {μ : Measure Torus} [IsFiniteMeasure μ]
    (hu : Continuous u) (hv : Continuous v)
    {L : ℝ} (hd : ∀ x, ‖u x - v x‖ ≤ L) :
    |(∫ x, ‖u x‖^2 ∂μ) - (∫ x, ‖v x‖^2 ∂μ)| ≤
      L * ((∫ x, ‖u x‖ ∂μ) + (∫ x, ‖v x‖ ∂μ)) := by
  have hL : Integrable (fun x => ‖u x‖) μ :=
    hu.norm.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hR : Integrable (fun x => ‖v x‖) μ :=
    hv.norm.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hi : Integrable (fun x => ‖u x‖^2) μ :=
    (hu.norm.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hj : Integrable (fun x => ‖v x‖^2) μ :=
    (hv.norm.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  rw [← integral_sub hi hj,← Real.norm_eq_abs,← integral_add hL hR,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hL.add hR).const_mul L) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ ‖u x‖ + ‖v x‖),mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le (u x) (v x)).trans (hd x)) (by positivity)


private theorem kinetic_ac {μ : Measure Torus} [IsFiniteMeasure μ] (hM : 0 ≤ M)
    (hu : ∀ t, SmoothSlice (u t)) (hb : ∀ t x, ‖u t x‖ ≤ M)
    (hl : ∀ s t, TimeLipschitzOn u s t) (s t : ℝ) :
    AbsolutelyContinuousOnInterval (fun r => ∫ x, ‖u r x‖^2 ∂μ) s t := by
  obtain ⟨L,hL⟩ := hl (min s t) (max s t) 0
  have h1 (r : ℝ) : (∫ x, ‖u r x‖ ∂μ) ≤ μ.real univ * M := by
    rw [← smul_eq_mul,← integral_const]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const _) (ae_of_all _ (hb r))
  have hp : 0 ≤ (L:ℝ) * (2 * μ.real univ * M) := by positivity
  refine LipschitzOnWith.absolutelyContinuousOnInterval
    (K := ⟨_,hp⟩) (lipschitzOnWith_iff_norm_sub_le.mpr ?_)
  intro r hr q hq
  rw [Real.norm_eq_abs]
  have hd (x : Torus) : ‖u r x - u q x‖ ≤ (L:ℝ) * ‖r-q‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp (hL [] le_rfl x) hr hq
  refine (energy_variation (hu r).continuous (hu q).continuous hd).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (h1 r) (h1 q)) (by positivity)).trans_eq ?_
  change _ = (L:ℝ) * (2 * μ.real univ * M) * ‖r-q‖
  ring

private theorem kinetic_derivative {μ : Measure Torus} [IsFiniteMeasure μ] (hM : 0 ≤ M)
    (hu : ∀ t, SmoothSlice (u t)) (hb : ∀ t x, ‖u t x‖ ≤ M)
    (hl : ∀ s t, TimeLipschitzOn u s t)
    {t : ℝ} {X : Slice} (hX : SmoothSlice X)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun s => u s x) (X x) t) :
    HasDerivAt (fun r => ∫ x, ‖u r x‖^2 ∂μ)
      (2 * ∫ x, ⟪u t x,X x⟫ ∂μ) t := by
  obtain ⟨L,hL⟩ := hl (t-1) (t+1) 0
  exact energy_slope (s := Icc (t-1) (t+1)) (L := L)
    (Icc_mem_nhds (by linarith) (by linarith)) hM
    (fun r _ => (hu r).continuous.aestronglyMeasurable)
    hX.continuous.aestronglyMeasurable (fun r _ => hb r) (hL [] le_rfl) hd


end CriticalNS.Scheme

end Shard_KineticRate

section Shard_MixBounds

/-! Two products for localized interactions. When both fields are divergence-free, the row divergence is estimated via directional derivatives without trace loss. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Damped
open scoped Real RealInnerProductSpace ENNReal

variable {D R : ℝ} {v z w : Slice} {s t : Set Torus}

@[expose] def mixValue (v z : Slice) (x : Torus) := ‖v x‖ * ‖z x‖

@[expose] def mixDerivative (D : ℝ) (v z : Slice) (x : Torus) :=
  ‖v x‖ * ‖spatialGradient D z x‖ + ‖z x‖ * ‖spatialGradient D v x‖

@[expose] def mixMass (D : ℝ) (s : Set Torus) (v z : Slice) :=
  ∫ x in s, mixValue v z x ∂boxVolume D⁻¹

@[expose] def mixSlope (D : ℝ) (s : Set Torus) (v z : Slice) :=
  ∫ x in s, mixDerivative D v z x ∂boxVolume D⁻¹

private theorem mixValue_nonneg (v z : Slice) (x : Torus) : 0 ≤ mixValue v z x :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem mixDerivative_nonneg (D : ℝ) (v z : Slice) (x : Torus) : 0 ≤ mixDerivative D v z x := by
  unfold mixDerivative
  positivity

theorem mixMass_nonneg (D : ℝ) (s : Set Torus) (v z : Slice) : 0 ≤ mixMass D s v z :=
  integral_nonneg (mixValue_nonneg _ _)

private theorem mixSlope_nonneg (D : ℝ) (s : Set Torus) (v z : Slice) : 0 ≤ mixSlope D s v z :=
  integral_nonneg (mixDerivative_nonneg _ _ _)

theorem integrable_mixValue (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) :
    Integrable (mixValue v z) (boxVolume D⁻¹) :=
  (hv.continuous.norm.mul hz.continuous.norm).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integrable_mixDerivative (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) :
    Integrable (mixDerivative D v z) (boxVolume D⁻¹) :=
  ((hv.continuous.norm.mul (continuous_spatialGradient D hz).norm).add
    (hz.continuous.norm.mul (continuous_spatialGradient D hv).norm)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private theorem mixMass_comm (D : ℝ) (s : Set Torus) (v z : Slice) :
    mixMass D s v z = mixMass D s z v := by
  simp only [mixMass,mixValue,mul_comm]

private theorem mixSlope_comm (D : ℝ) (s : Set Torus) (v z : Slice) :
    mixSlope D s v z = mixSlope D s z v := by
  simp only [mixSlope,mixDerivative,add_comm]

private theorem mixMass_mono (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (h : s ⊆ t) :
    mixMass D s v z ≤ mixMass D t v z :=
  setIntegral_mono_set (integrable_mixValue D hv hz).integrableOn
    (ae_of_all _ (mixValue_nonneg _ _)) (Filter.Eventually.of_forall h)

private theorem mixSlope_mono (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (h : s ⊆ t) :
    mixSlope D s v z ≤ mixSlope D t v z :=
  setIntegral_mono_set (integrable_mixDerivative D hv hz).integrableOn
    (ae_of_all _ (mixDerivative_nonneg _ _ _)) (Filter.Eventually.of_forall h)

private theorem spatialGradient_sub (D : ℝ) (hw : SmoothSlice w) (hz : SmoothSlice z) (x : Torus) :
    spatialGradient D (w-z) x = spatialGradient D w x - spatialGradient D z x := by
  ext j i
  rw [PiLp.sub_apply,spatialGradient_apply,spatialGradient_apply,spatialGradient_apply,
    partialSlice_sub hw hz,Pi.sub_apply,smul_sub]

theorem mixMass_sub_le (D : ℝ) (s : Set Torus)
    (hv : SmoothSlice v) (hw : SmoothSlice w) (hz : SmoothSlice z) :
    mixMass D s v (w-z) ≤ mixMass D s v w + mixMass D s v z := by
  have hw' := (integrable_mixValue D hv hw).integrableOn (s := s)
  have hz' := (integrable_mixValue D hv hz).integrableOn (s := s)
  rw [mixMass,mixMass,mixMass,← integral_add hw' hz']
  refine integral_mono (integrable_mixValue D hv (hw.sub hz)).integrableOn (hw'.add hz') fun x => ?_
  simp only [mixValue,Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

private theorem mixSlope_sub_le (D : ℝ) (s : Set Torus)
    (hv : SmoothSlice v) (hw : SmoothSlice w) (hz : SmoothSlice z) :
    mixSlope D s v (w-z) ≤ mixSlope D s v w + mixSlope D s v z := by
  have hw' := (integrable_mixDerivative D hv hw).integrableOn (s := s)
  have hz' := (integrable_mixDerivative D hv hz).integrableOn (s := s)
  rw [mixSlope,mixSlope,mixSlope,← integral_add hw' hz']
  refine integral_mono (integrable_mixDerivative D hv (hw.sub hz)).integrableOn
    (hw'.add hz') fun x => ?_
  simp only [mixDerivative,Pi.sub_apply,spatialGradient_sub D hw hz]
  rw [add_add_add_comm (‖v x‖ * _),← mul_add,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))

private theorem norm_physicalDiv_advectiveStress (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (x : Torus) :
    ‖physicalDiv D (advectiveStress v z) x‖ ≤ mixDerivative D v z x := by
  rw [physicalDiv_advectiveStress hv hz hv₀ hz₀,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_advection _ _ _ _) (norm_advection _ _ _ _))

private theorem stressNorm_advectiveStress (hD : 0 < D) (hv : SmoothSlice v) (hz : SmoothSlice z) :
    stressNorm D (stressResidual D (smooth_advectiveStress hv hz)) ≤
      ENNReal.ofReal (2 * mixMass D univ v z) := by
  refine (stressResidual_stressNorm hD (smooth_advectiveStress hv hz)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mixMass,setIntegral_univ,tensorMass,← integral_const_mul]
  refine integral_mono ((continuous_tensorValue (smooth_advectiveStress hv hz)).norm
    |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_mixValue D hv hz).const_mul 2) fun x => ?_
  exact (norm_advectiveStress v z x).trans_eq (mul_assoc _ _ _)

private theorem forceNorm_advectiveStress (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) :
    forceNorm (stressResidual D (smooth_advectiveStress hv hz)) ≤
      ENNReal.ofReal (mixSlope D univ v z) := by
  refine (stressResidual_forceNorm D (smooth_advectiveStress hv hz)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mixSlope,setIntegral_univ]
  exact integral_mono
    (smooth_integrable_finite ((smooth_advectiveStress hv hz).div.smul D⁻¹)).norm
    (integrable_mixDerivative D hv hz) (norm_physicalDiv_advectiveStress D hv hz hv₀ hz₀)

private theorem mixMass_cover (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixMass D univ v z ≤ mixMass D s v z + mixMass D t v z := by
  refine le_trans ?_ (add_le_add le_rfl (mixMass_mono D hv hz ht))
  simp only [mixMass,setIntegral_univ,integral_add_compl hs (integrable_mixValue D hv hz),le_refl]

private theorem mixSlope_cover (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixSlope D univ v z ≤ mixSlope D s v z + mixSlope D t v z := by
  refine le_trans ?_ (add_le_add le_rfl (mixSlope_mono D hv hz ht))
  simp only [mixSlope,setIntegral_univ,integral_add_compl hs (integrable_mixDerivative D hv hz),le_refl]

theorem mixMass_diff (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixMass D univ v (w-z) ≤ mixMass D s v (w-z) + (mixMass D t v w + mixMass D t v z) :=
  (mixMass_cover D hv (hw.sub hz) hs ht).trans (add_le_add le_rfl (mixMass_sub_le D t hv hw hz))

private theorem mixSlope_diff (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixSlope D univ v (w-z) ≤ mixSlope D s v (w-z) + (mixSlope D t v w + mixSlope D t v z) :=
  (mixSlope_cover D hv (hw.sub hz) hs ht).trans (add_le_add le_rfl (mixSlope_sub_le D t hv hw hz))
end CriticalNS.Fourier

end Shard_MixBounds

section Shard_RadialMotion

/-! Radial rescaling of Euclidean profiles. Commuting the logarithmic-radius derivative with each ordered partial derivative
yields the exact order factor. -/

namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Bogovskii ContinuousLinearMap
variable {f : Vec → ℝ} {r d t : ℝ} {R : ℝ → ℝ}

@[expose] def resize (f : Vec → ℝ) (r : ℝ) (x : Vec) := f (r⁻¹ • x)

@[expose] def motion (f : Vec → ℝ) (x : Vec) := -(fderiv ℝ f x x)

theorem smooth_resize (hf : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (resize f r) :=
  hf.comp (contDiff_id.const_smul r⁻¹)

theorem smooth_motion (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (motion f) :=
  ((hf.fderiv_right (by simp)).clm_apply contDiff_id).neg

theorem tsupport_motion (f : Vec → ℝ) : tsupport (motion f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => by_contra fun h => hx ?_) (isClosed_tsupport _)
  simp [motion,fderiv_of_notMem_tsupport ℝ h]

private theorem dir_motion (hf : ContDiff ℝ ∞ f) (v : Vec) :
    dir v (motion f) = motion (dir v f) - dir v f := by
  funext x
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)).differentiable (by simp) x
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hv : DifferentiableAt ℝ (fun _ : Vec => v) x := differentiableAt_const _
  have hi : DifferentiableAt ℝ (fun y : Vec => y) x := differentiableAt_id
  simp only [Pi.sub_apply]
  unfold motion dir
  rw [fderiv_fun_neg, fderiv_clm_apply hD hi, fderiv_clm_apply hD hv]
  simp only [add_apply, comp_apply, flip_apply, fderiv_const_apply, zero_apply, map_zero,
    zero_add, neg_apply, fderiv_fun_id, id_apply, hsym.eq v x]
  ring

private theorem dirs_motion (hf : ContDiff ℝ ∞ f) (l : List Vec) :
    dirs l (motion f) = motion (dirs l f) - (l.length:ℝ) • dirs l f := by
  induction l with
  | nil => simp [dirs_nil]
  | cons v l ih =>
    have h := contDiff_dirs hf l
    rw [dirs_cons,ih,dirs_cons,List.length_cons, Nat.cast_add,Nat.cast_one]
    have hs : dir v (motion (dirs l f) - (l.length:ℝ) • dirs l f) =
        dir v (motion (dirs l f)) - (l.length:ℝ) • dir v (dirs l f) := by
      funext x
      have h₁ := ((smooth_motion h).differentiable (by simp) x).hasFDerivAt
      have h₂ := (h.differentiable (by simp) x).hasFDerivAt.const_smul (l.length:ℝ)
      unfold dir
      rw [(h₁.sub h₂).fderiv]
      rfl
    rw [hs,dir_motion h,add_smul,one_smul]
    ext
    simp only [Pi.sub_apply,Pi.add_apply]
    ring

theorem dirs_resize (hf : ContDiff ℝ ∞ f) (l : List Vec) (r : ℝ) :
    dirs l (resize f r) = r⁻¹ ^ l.length • resize (dirs l f) r := by
  induction l with
  | nil => simp [dirs_nil]
  | cons v l ih =>
    have h := contDiff_dirs hf l
    rw [dirs_cons,ih,dirs_cons,List.length_cons,pow_succ,mul_smul]
    have h₁ : dir v (resize (dirs l f) r) = r⁻¹ • resize (dir v (dirs l f)) r := by
      funext x
      simpa [resize] using! dir_shift h v 0 x r⁻¹
    rw [← h₁]
    exact dirs_smul (smooth_resize h r) _ [v]


private theorem resize_hasDerivAt (hf : ContDiff ℝ ∞ f) (hR : 0 < R t)
    (ht : HasDerivAt R d t) (x : Vec) :
    HasDerivAt (fun s => resize f (R s) x) (d / R t * resize (motion f) (R t) x) t := by
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((ht.inv hR.ne').smul_const x)
  refine h.congr_deriv ?_
  simp only [resize,motion,map_smul,smul_eq_mul,Pi.inv_apply]
  field_simp

private theorem inverse_pow_rate (hR : 0 < R t) (ht : HasDerivAt R d t) (k : ℕ) :
    HasDerivAt (fun s => (R s)⁻¹^k) (-(k:ℝ)*(d/R t)*(R t)⁻¹^k) t := by
  induction k with
  | zero => simpa using hasDerivAt_const t (1:ℝ)
  | succ k ih =>
    simp only [pow_succ, Nat.cast_succ]
    refine (ih.mul (ht.inv hR.ne')).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    ring

theorem dirs_resize_hasDerivAt (hf : ContDiff ℝ ∞ f) (hR : 0 < R t)
    (ht : HasDerivAt R d t) (l : List Vec) (x : Vec) :
    HasDerivAt (fun s => dirs l (resize f (R s)) x)
      (d / R t * dirs l (resize (motion f) (R t)) x) t := by
  simp only [dirs_resize hf, dirs_resize (smooth_motion hf), Pi.smul_apply,smul_eq_mul]
  refine ((inverse_pow_rate hR ht l.length).mul
    (resize_hasDerivAt (contDiff_dirs hf l) hR ht x)).congr_deriv ?_
  simp only [dirs_motion hf,resize,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring


private theorem motion_eq_resize (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    motion (resize f r) = resize (motion f) r := by
  funext x
  have h := dir_shift hf x 0 x r⁻¹
  simp only [zero_add,dir] at h
  unfold motion resize
  simpa only [map_smul,smul_eq_mul] using congrArg Neg.neg h

private theorem norm_motion_dirs (hf : ContDiff ℝ ∞ f) {l : List Vec}
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (motion f) x‖ ≤
      ‖x‖ * ‖iteratedFDeriv ℝ (l.length+1) f x‖ + l.length * ‖iteratedFDeriv ℝ l.length f x‖ := by
  have hm : (l.map norm).prod ≤ 1 := by
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ih (fun w hw => hl _ (List.mem_cons_of_mem v hw)))).trans (hl _ (by simp))
  rw [dirs_motion hf,Pi.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [motion,norm_neg]
    have h := norm_dirs hf (x::l) x
    simp only [List.map_cons,List.prod_cons,List.length_cons] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hm)
      (norm_nonneg _))
  · rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_dirs_unit hf hl x) (Nat.cast_nonneg _)

theorem motion_shell_bound {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {l : List Vec} (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (motion (shell a b)) x‖ ≤
      (a+b) * (cost (l.length+1) / b^(l.length+1)) + l.length * (cost l.length / b^l.length) := by
  have ha := hb.trans_le hba
  have hc := cost_nonneg (l.length+1)
  have hc' := cost_nonneg l.length
  by_cases hx : ‖x‖ ≤ a+b
  · exact (norm_motion_dirs (shell_smooth ha hb) hl x).trans
      (add_le_add (mul_le_mul hx (shell_bound hb hba x _) (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (shell_bound hb hba x _) (Nat.cast_nonneg _)))
  have hs := (tsupport_dirs (motion (shell a b)) l).trans
    ((tsupport_motion _).trans (shell_support hb))
  have ht : x ∉ tsupport (dirs l (motion (shell a b))) := fun h => hx (by simpa using hs h)
  rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
  positivity


end CriticalNS.Radial

end Shard_RadialMotion

section Shard_RateDepth

/-! Compare box length, time grid spacing, and total band count between the two paces. The quartic upper bound is used only in terms that tolerate that loss. -/

namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

open CriticalNS.Fourier
variable [Scale.Exponents] (pace : Pace) {N n : ℕ} {d g : ℝ} {q : ℝ} {k : ℕ}

theorem log_spacing_lower (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    2 * Real.log d - 2*g*(P (m N n)-P N) - 4 * m N n ^ 3 ≤
      Real.log (spacing (pace.B N n) (pace.δ d g N n)) := by
  rw [← Scale.log_spacing hd]
  apply Real.log_le_log (spacing_pos (Scale.B_pos N n) (Scale.δ_pos hd _ _ _))
  exact div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (Scale.δ_pos hd _ _ _).le (pace.δ_ge hd hg N n) 2)
    (pow_pos (pace.B_pos _ _) 4) (pow_le_pow_left₀ (pace.B_pos _ _).le (pace.B_le N n) 4)

theorem depth_le (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hm : 1 ≤ m N n)
    (hlo : η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k) :
    (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  apply Scale.depth_le hd hg hq hm
  exact (Real.rpow_le_rpow_of_nonpos (pace.B_pos N n) (pace.B_le N n)
    (neg_nonpos.mpr hq)).trans (hlo.trans
      (div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (Scale.L_pos hd g N n) (pace.L_ge hd hg N n)) (by positivity)))

theorem eventual_depth (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∃ k : ℕ, η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k ∧
      (1/pace.L d g N n)/2^k < 2*η (pace.B N n) q ∧
      (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  filter_upwards [eventually_m (eventually_ge_atTop (1:ℝ)), pace.eventually_B (eventually_ge_atTop d)]
    with N hm hb
  intro n
  have hl : pace.L d g N n ≤ 1 := (div_le_one (pace.B_pos N n)).mpr ((pace.δ_le_start hd hg N n).trans (hb n))
  have hh := (η_le_one (pace.B_ge_one N n) hq).trans ((one_le_div (pace.L_pos hd g N n)).mpr hl)
  obtain ⟨r, _, k, hk, hk', he⟩ := exists_dyadic_cutoff (η_pos (pace.B_pos N n) q) hh
  have he' : r = (1/pace.L d g N n)/2^k := (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans he)
  subst r
  exact ⟨k,hk,hk',pace.depth_le hd hg hq (hm n) hk⟩

end CriticalNS.Pace

end Shard_RateDepth

section Shard_ExtendedRadius

/-! Full-time localization from Section 5.4. Truncate the target energy from below by a constant, inheriting the Lipschitz constant of the squared radius.
Because the lower truncation does not affect the time switch, differentiation extends down to zero energy. -/

namespace CriticalNS.Scale

variable [Scale.Exponents] (pace : Pace)

open Set Filter
open scoped Topology NNReal


open MeasureTheory
variable {b a c s t q : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

@[expose] def extendedRadius (E : ℝ → ℝ) (c b a q : ℝ) :=
  shellRadius (fun u => max (E u) (a*q)) c b a

@[expose] def gateTime (E : ℝ → ℝ) (b a q : ℝ) := switch (energyTime E b a) q

private theorem clipEnergy_lip (hK : LipschitzWith K E) (d : ℝ) :
    LipschitzWith K (fun u => max (E u) d) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq]
  exact (abs_max_sub_max_le_abs _ _ d).trans (by rw [← Real.dist_eq]; exact hK.dist_le_mul _ _)

theorem extendedRadius_floor (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (E : ℝ → ℝ) (t : ℝ) :
    0 < c*(b/a)*√(a*q) ∧ c*(b/a)*√(a*q) ≤ extendedRadius E c b a q t :=
  ⟨by positivity, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _))
    (by positivity)⟩

theorem extendedRadius_upper (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : a*q ≤ 1 + supEnergy E) (t : ℝ) :
    extendedRadius E c b a q t ≤ c*(b/a)*√(1+supEnergy E) ∧
      c*(b/a)*√(1+supEnergy E) < (b/a)/40 := by
  refine ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (max_le ?_ hq)) (by positivity),?_⟩
  · exact (le_supEnergy hE _).trans (le_add_of_nonneg_left zero_le_one)
  · linarith [mul_lt_mul_of_pos_right hsmall (div_pos hb ha)]

theorem extendedRadius_eq (ha : 0 < a) (ht : q ≤ energyTime E b a t) (c : ℝ) :
    extendedRadius E c b a q t = shellRadius E c b a t := by
  have h := (le_div_iff₀ ha).mp ht
  rw [mul_comm q] at h
  simp only [extendedRadius, shellRadius, max_eq_left h]

private theorem gateTime_clip (E : ℝ → ℝ) (ha : 0 < a) (hq : 0 < q) (b : ℝ) :
    gateTime E b a q = switch (energyTime (fun u => max (E u) (a*q)) b a) q := by
  funext t
  have h : energyTime (fun u => max (E u) (a*q)) b a t = max (energyTime E b a t) q := by
    simp only [energyTime, div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr ha.le)]
    rw [mul_comm a q, mul_inv_cancel_right₀ ha.ne']
  rcases le_total q (energyTime E b a t) with ht|ht
  · simp only [gateTime, switch, h, max_eq_left ht]
  · exact (switch_zero hq (ht.trans (by linarith))).trans
      (switch_zero hq (by rw [h, max_eq_right ht]; linarith)).symm


private theorem extendedRadius_lip (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (s t : ℝ) :
    let R := extendedRadius E c b a q
    let L := c^2 * b^(-(1/2:ℝ)) * K
    |R s - R t| ≤ L * |s-t| / (R s + R t) ∧
    L * |s-t| / (R s + R t) ≤ L / (2*c*(b/a)*√(a*q)) * |s-t| := by
  intro R L
  have hs := extendedRadius_floor hc hb ha hq E s
  have ht := extendedRadius_floor hc hb ha hq E t
  have hsum : 2*c*(b/a)*√(a*q) ≤ R s + R t := by
    rw [mul_assoc 2, mul_assoc 2, two_mul]
    exact add_le_add hs.2 ht.2
  have hp : 0 < R s + R t := lt_of_lt_of_le (by positivity) hsum
  constructor
  · rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, mul_comm (R s - R t), ← sq_sub_sq]
    exact shellRadius_sq_lip (fun u => (mul_pos ha hq).le.trans (le_max_right (E u) _))
      (clipEnergy_lip hK _) hb ha c s t
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by unfold L; positivity) (by positivity) hsum

theorem extendedRadius_lipschitz (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    LipschitzWith ⟨c^2 * b^(-(1/2:ℝ)) * K / (2*c*(b/a)*√(a*q)), by positivity⟩
      (extendedRadius E c b a q) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq,Real.dist_eq]
  have h := extendedRadius_lip hK hc hb ha hq s t
  exact h.1.trans h.2

theorem gateTime_lipschitz (he : ∀ u, 0 ≤ E u) (hK : LipschitzWith K E)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    ∃ C, LipschitzWith C (gateTime E b a q) := by
  obtain ⟨H,hH,hh⟩ := Energy.transition_lip
  let m := (1:ℝ)^2*b^2/a*q
  have hm : 0 < m := by unfold m; positivity
  refine ⟨⟨H * (1^2*b^(-(1/2:ℝ))*K) / (3*m), by positivity⟩, ?_⟩
  rw [gateTime, switch_sq he zero_lt_one hb ha]
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq,Real.dist_eq]
  exact switch_lip hm hH hh (shellRadius_sq_lip he hK hb ha 1) s t

theorem extendedRadius_step (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) {g : ℝ} (hg : 0 ≤ g) (N n : ℕ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d g N n
    let D := b/a
    let r := c*D*√(pace.δ d g N (n+1))
    0 < r ∧ ∀ t, r ≤ extendedRadius E c b a (η b g) t ∧
      extendedRadius E c b a (η b g) t ≤ c*D*√d ∧ c*D*√d < D/40 := by
  intro d b a D r
  have hd := start_pos hE
  have hb : 0 < b := pace.B_pos N n
  have ha : 0 < a := pace.δ_pos hd g N n
  have hq := η_pos hb g
  have he : pace.δ d g N (n+1) = a*η b g := pace.δ_succ d g N n
  have hh : a*η b g ≤ d := he ▸ pace.δ_le_start hd hg N (n+1)
  unfold r
  rw [he]
  exact ⟨by unfold D; positivity, fun t => ⟨(extendedRadius_floor hc hb ha hq E t).2,
    extendedRadius_upper hE hc hsmall hb ha hh t⟩⟩


theorem gateTime_on (ha : 0 < a) (hq : 0 < q)
    (ht : gateTime E b a q t ≠ 0) (c : ℝ) :
    2*q < energyTime E b a t ∧ extendedRadius E c b a q t = shellRadius E c b a t := by
  have h : 2*q < energyTime E b a t := lt_of_not_ge (fun he => ht (switch_zero hq he))
  exact ⟨h, extendedRadius_eq ha (by linarith) c⟩

theorem gateTime_off (hq : 0 < q) (ht : energyTime E b a t ≤ 2*q) :
    gateTime E b a q t = 0 ∧ deriv (gateTime E b a q) t = 0 := by
  have h : gateTime E b a q t = 0 := switch_zero hq ht
  exact ⟨h, IsLocalMin.deriv_eq_zero (.of_forall fun s =>
    h.trans_le (switch_mem (energyTime E b a) q s).1)⟩

/-! The constant depends only on the fixed switch. The radius remains differentiable in the quiet region, with no threshold denominator in the switch term. -/
theorem extendedRadius_rate (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    let G := gateTime E b a q
    let R := extendedRadius E c b a q
    let L := c^2 * b^(-(1/2:ℝ)) * K
    let H := transition_bound.choose
    ∀ᵐ t, DifferentiableAt ℝ G t ∧ DifferentiableAt ℝ R t ∧
      |deriv G t| ≤ 5/3*H*(L/R t^2) ∧
      |deriv R t|/R t ≤ L/(2*R t^2) ∧
      |deriv G t| + |deriv R t|/R t ≤ (5/3*H + 1/2)*(L/R t^2) := by
  intro G R L H
  let E' := fun u => max (E u) (a*q)
  have he : ∀ u, 0 ≤ E' u := fun u => (mul_pos ha hq).le.trans (le_max_right _ _)
  have hK' : LipschitzWith K E' := clipEnergy_lip hK _
  have hL : 0 ≤ L := by unfold L; positivity
  have hl : LipschitzWith ⟨L,hL⟩ (fun t => R t ^ 2) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact shellRadius_sq_lip he hK' hb ha c s t
  have hH := transition_bound.choose_spec
  have hh : 0 ≤ H := hH.1
  have hG : G = switch (fun s => R s ^ 2) (c^2*b^2/a * q) :=
    (gateTime_clip E ha hq b).trans (switch_sq he hc hb ha q)
  filter_upwards [hl.ae_differentiableAt_real, shellRadius_rate he hK' hc hb ha] with t ht hr
  have hp := extendedRadius_floor hc hb ha hq E t
  have hpos : 0 < R t := hp.1.trans_le hp.2
  have hd := hr hpos
  have hg := switch_rate (show 0 < c^2*b^2/a*q by positivity) hH.1 ht.hasDerivAt
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) hH.2 transition_flat
  have hv : |deriv (fun s => R s ^ 2) t| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hl
  have h₁ : |deriv G t| ≤ 5/3*H*(L/R t^2) := by
    rw [hG]
    exact (hg.2.2 (sq_pos_of_pos hpos)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv (sq_nonneg _)) (by positivity))
  have h₂ : |deriv R t| / R t ≤ L/(2*R t^2) := hd.2
  refine ⟨hG.symm ▸ hg.1, hd.1, h₁, h₂, (add_le_add h₁ h₂).trans_eq ?_⟩
  ring


end CriticalNS.Scale

end Shard_ExtendedRadius

section Shard_GapRate

/-! Energy difference quotient of the prior solution. Testing against the divergence-free field itself cancels transport pointwise via the cross product of velocity and vorticity, using directly the velocity bound and physical Laplacian mass. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale
open scoped RealInnerProductSpace NNReal

variable {D ν r M b a : ℝ} {u X : Slice} {F : Residual}

private theorem StepEquation.self_test (h : StepEquation D ν u X F) (hD : 0 < D)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) (hX : SmoothSlice X)
    (hm : (∫ x, u x ∂dx) = 0) :
    let φ := (⟨u,(mem_projectedTests u).mpr ⟨hu,hm,hd⟩⟩ : SpatialTest)
    F φ = (∫ x, ⟪u x,X x⟫ ∂boxVolume D⁻¹) -
      ν * (∫ x, ⟪u x,physicalLaplace D u x⟫ ∂boxVolume D⁻¹) := by
  intro φ
  have hs : SmoothSlice (physicalDiv D (outerTensor u u)) := (smooth_outerTensor hu hu).div.smul _
  have hz : boxPair D φ (lamb D u u) = 0 := by
    change (∫ x, ⟪u x,lamb D u u x⟫ ∂boxVolume D⁻¹) = 0
    simp only [lamb_orthogonal,integral_zero]
  rw [h φ,momentum,boxPair_add D φ (hX.sub ((smooth_physicalLaplace hu _).smul _)) hs,
    boxPair_square hD φ hu hd,hz,add_zero,boxPair_sub D φ hX ((smooth_physicalLaplace hu _).smul _),
    boxPair_smul]
  rfl

private theorem StepEquation.work (h : StepEquation D ν u X F) (hD : 0 < D)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) (hX : SmoothSlice X)
    (hm : (∫ x, u x ∂dx) = 0) (hb : ∀ x, ‖u x‖ ≤ M)
    (hr : 0 ≤ r) (hf : forceNorm F ≤ ENNReal.ofReal r) :
    |∫ x, ⟪u x,X x⟫ ∂boxVolume D⁻¹| ≤
      (r + |ν| * physicalL1 D (physicalLaplace D u)) * M := by
  let φ : SpatialTest := ⟨u,(mem_projectedTests u).mpr ⟨hu,hm,hd⟩⟩
  have hh := forceNorm_bound hr hf φ hb
  have hΔ := inner_le_top hD (smooth_physicalLaplace hu D) hb
  have he (x y : Vec) : ⟪x,y⟫ = ⟪y,x⟫ := real_inner_comm _ _
  simp_rw [he (physicalLaplace D u _)] at hΔ
  have heq := h.self_test hD hu hd hX hm
  dsimp only at heq
  rw [eq_add_of_sub_eq heq.symm,add_mul,mul_assoc]
  refine (abs_add_le _ _).trans (add_le_add hh ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)

theorem physicalEnergy_rate {v H : Velocity} {F : ℝ → Residual} (hD : 0 < D) (hb : 0 < b)
    (hv : ∀ t, SmoothSlice (v t)) (hd : ∀ t, divergenceX (v t) = 0)
    (hm : ∀ t, (∫ x, v t x ∂dx) = 0)
    (hM : 0 ≤ M) (hu : ∀ t x, ‖v t x‖ ≤ M)
    (hl : ∀ s t, TimeLipschitzOn v s t)
    (hΔ : ∀ t, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hr : 0 ≤ r) (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r)
    (hh : ∀ᵐ t, SmoothSlice (H t) ∧
      (∀ᵐ x ∂boxVolume D⁻¹, HasDerivAt (fun s => v s x) (H t x) t) ∧
      StepEquation D (√b)⁻¹ (v t) (H t) (F t)) (s t : ℝ) :
    |physicalEnergy D (v s) - physicalEnergy D (v t)| ≤ 2*(r+1)*M * |s-t| := by
  refine abs_sub_le_of_ae_rate (kinetic_ac (μ := boxVolume D⁻¹) hM hv hu hl) ?_ s t
  filter_upwards [hf,hh] with t hf ht
  obtain ⟨hH,hder,he⟩ := ht
  have hw := he.work hD (hv _) (hd _) hH (hm _) (hu t) hr hf
  rw [physicalL1_laplace hD,abs_of_pos (by positivity : 0 < (√b)⁻¹)] at hw
  have h₁ := (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
    (show D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b * 1 by simpa using hΔ t)
  rw [(kinetic_derivative hM hv hu hl hH hder).deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right h₁ _) hM)) zero_le_two


end CriticalNS.Scheme

end Shard_GapRate

section Shard_MixOuter

/-! Row divergence of the outer-region cutoff. The additional mass of the cutoff gradient is counted only across layers 3 through 7. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped
open scoped Real RealInnerProductSpace ENNReal

variable {D R A : ℝ} {v z w : Slice} {s t : Set Torus} {χ : Torus → ℝ}

private theorem tensorApply_advectiveStress (v z u : Slice) (x : Torus) :
    tensorApply (advectiveStress v z) u x =
      ⟪z x,u x⟫ • v x + ⟪v x,u x⟫ • z x := by
  ext i
  change (∑ j, (v x i * z x j + z x i * v x j) * u x j) =
    ⟪z x,u x⟫ * v x i + ⟪v x,u x⟫ * z x i
  simp only [Hill.inner_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem norm_tensorApply_advectiveStress (D : ℝ) (v z u : Slice) (x : Torus) :
    ‖D⁻¹ • tensorApply (advectiveStress v z) u x‖ ≤
      2 * ‖D⁻¹ • u x‖ * mixValue v z x := by
  rw [tensorApply_advectiveStress,norm_smul,norm_smul,mixValue]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)))
    (norm_nonneg _)).trans_eq ?_
  ring

private theorem norm_physicalDiv_cutoff_advectiveStress (D : ℝ) (hχ : SmoothScalar χ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0)
    (x : Torus) :
    ‖physicalDiv D (cutoffTensor χ (advectiveStress v z)) x‖ ≤
      |χ x| * mixDerivative D v z x + 2 * ‖D⁻¹ • gradientX χ x‖ * mixValue v z x := by
  rw [physicalDiv,tensorDiv_cutoff hχ (smooth_advectiveStress hv hz),Pi.smul_apply]
  rw [smul_add,smul_comm D⁻¹ (χ x)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tensorApply_advectiveStress D v z _ x))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_physicalDiv_advectiveStress D hv hz hv₀ hz₀ x) (abs_nonneg _)

private theorem outerCut_abs (n : ℕ) (D R : ℝ) (x : Torus) : |outerCut n D R x| ≤ 1 := by
  have h : layerCut n D R 3 7 x ∈ Icc (0:ℝ) 1 := cutoff_mem _ _ _ x
  rw [outerCut,Pi.sub_apply,Pi.one_apply,abs_of_nonneg (sub_nonneg.mpr h.2)]
  exact sub_le_self _ h.1

private theorem gradientX_outerCut (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) :
    gradientX (outerCut n D R) = -gradientX (layerCut n D R 3 7) := by
  have he : gradientX (fun _ => (1:ℝ)) = 0 := by
    ext x i
    simp [gradientX,partialX]
  exact (gradientX_sub (f:=fun _ => (1:ℝ)) contDiff_const
    (layerCut_smooth n hR hD (i:=3) (j:=7) (by norm_num) (by norm_num) (by norm_num))).trans
    (by rw [he,zero_sub])

private theorem outerCut_gradient (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (x : Torus) :
    ‖D⁻¹ • gradientX (outerCut n D R) x‖ ≤ layerCutCost n 3 7 1 / R := by
  rw [gradientX_outerCut n hR hD,Pi.neg_apply,smul_neg,norm_neg]
  exact layerCut_gradient n hR hD (by norm_num) (by norm_num) (by norm_num) x

private theorem outerCut_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (x : Torus)
    (hx : D * flatDist x 0 ≤ layer n R 3) :
    outerCut n D R x = 0 ∧ gradientX (outerCut n D R) x = 0 := by
  have hd : 0 < D := by linarith
  have ha := (half_pos hR).trans_le
    (layer_range n hR (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).1
  have h := cutoff_closed_inside (div_pos ha hd)
    (layerCut_smooth n hR hD (i:=3) (j:=7) (by norm_num) (by norm_num) (by norm_num))
    (fun y hy => layerCut_inside n hR hd (by norm_num) y hy.le)
    x ((le_div_iff₀' hd).mpr hx)
  rw [gradientX_outerCut n hR hD,Pi.neg_apply,h.2,neg_zero,outerCut,Pi.sub_apply,
    Pi.one_apply,h.1,sub_self]
  exact ⟨rfl,rfl⟩

@[expose] def mixInterior (n : ℕ) (D R : ℝ) : Set Torus := {x | D * flatDist x 0 ≤ layer n R 8}
@[expose] def mixExterior (n : ℕ) (D R : ℝ) : Set Torus := {x | layer n R 2 ≤ D * flatDist x 0}
@[expose] def mixAnnulus (n : ℕ) (D R : ℝ) : Set Torus :=
  {x | layer n R 3 < D * flatDist x 0 ∧ D * flatDist x 0 ≤ layer n R 7}

theorem measurable_mixInterior (n : ℕ) (D R : ℝ) : MeasurableSet (mixInterior n D R) :=
  (isClosed_le (continuous_const.mul (continuous_flatDist _)) continuous_const).measurableSet

private theorem measurable_mixExterior (n : ℕ) (D R : ℝ) : MeasurableSet (mixExterior n D R) :=
  (isClosed_le continuous_const (continuous_const.mul (continuous_flatDist _))).measurableSet

private theorem measurable_mixAnnulus (n : ℕ) (D R : ℝ) : MeasurableSet (mixAnnulus n D R) :=
  ((isOpen_lt continuous_const (continuous_const.mul (continuous_flatDist _))).measurableSet).inter
    (isClosed_le (continuous_const.mul (continuous_flatDist _)) continuous_const).measurableSet

theorem mix_cover (n : ℕ) (D : ℝ) (hR : 0 < R) :
    (mixInterior n D R)ᶜ ⊆ mixExterior n D R :=
  fun _ hx => ((layer_strict n hR) (by norm_num : (2:ℝ) < 8)).le.trans (le_of_not_ge hx)

private theorem mixAnnulus_subset (n : ℕ) (D : ℝ) (hR : 0 < R) :
    mixAnnulus n D R ⊆ mixExterior n D R :=
  fun _ hx => ((layer_strict n hR) (by norm_num : (2:ℝ) < 3)).le.trans hx.1.le

private theorem outerCut_off_exterior (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (x : Torus)
    (hx : x ∉ mixExterior n D R) : outerCut n D R x = 0 :=
  (outerCut_inside n hR hD x ((le_of_not_ge hx).trans
    ((layer_strict n hR) (by norm_num : (2:ℝ) < 3)).le)).1

private theorem outerCut_gradient_off_annulus (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (x : Torus)
    (hx : x ∉ mixAnnulus n D R) : gradientX (outerCut n D R) x = 0 := by
  have hd : 0 < D := by linarith
  rcases le_or_gt (D * flatDist x 0) (layer n R 3) with h | h
  · exact (outerCut_inside n hR hD x h).2
  have ho : layer n R 7 < D * flatDist x 0 := lt_of_not_ge (fun hy => hx ⟨h,hy⟩)
  rw [gradientX_outerCut n hR hD,Pi.neg_apply,
    gradientX_outside (layerCut_outside n hR hd (by norm_num : (3:ℝ)<7)) ((div_lt_iff₀' hd).mpr ho),
    neg_zero]

private theorem outerCut_weight_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (f : Torus → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Torus) :
    |outerCut n D R x| * f x ≤ (mixExterior n D R).indicator f x := by
  by_cases hx : x ∈ mixExterior n D R
  · rw [indicator_of_mem hx]
    exact mul_le_of_le_one_left (hf x) (outerCut_abs _ _ _ _)
  rw [indicator_of_notMem hx,outerCut_off_exterior n hR hD x hx,abs_zero,zero_mul]

private theorem outerCut_gradient_weight_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (f : Torus → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Torus) :
    2 * ‖D⁻¹ • gradientX (outerCut n D R) x‖ * f x ≤
      (2 * (layerCutCost n 3 7 1/R)) * (mixAnnulus n D R).indicator f x := by
  by_cases hx : x ∈ mixAnnulus n D R
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (outerCut_gradient n hR hD x) (by norm_num)) (hf x)
  rw [indicator_of_notMem hx,outerCut_gradient_off_annulus n hR hD x hx,
    smul_zero,norm_zero,mul_zero,mul_zero,zero_mul]

private theorem stressNorm_outer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) :
    stressNorm D (stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))) ≤ ENNReal.ofReal (2 * mixMass D (mixExterior n D R) v z) := by
  have hF := smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz)
  refine (stressResidual_stressNorm (by linarith : 0 < D) hF).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mixMass,← integral_indicator (measurable_mixExterior n D R),← integral_const_mul,tensorMass]
  refine integral_mono ((continuous_tensorValue hF).norm.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((integrable_mixValue D hv hz).indicator
      (measurable_mixExterior n D R)).const_mul 2) fun x => ?_
  dsimp only
  rw [tensorValue_cutoff,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_advectiveStress v z x) (abs_nonneg _)).trans ?_
  rw [mul_assoc (2:ℝ),mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (outerCut_weight_le n hR hD _ (mixValue_nonneg _ _) x) (by norm_num)

private theorem forceNorm_outer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) :
    forceNorm (stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))) ≤ ENNReal.ofReal
        (mixSlope D (mixExterior n D R) v z +
          2 * (layerCutCost n 3 7 1/R) * mixMass D (mixAnnulus n D R) v z) := by
  have hF := smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz)
  have hA := (integrable_mixDerivative D hv hz).indicator (measurable_mixExterior n D R)
  have hB := ((integrable_mixValue D hv hz).indicator
    (measurable_mixAnnulus n D R)).const_mul (2 * (layerCutCost n 3 7 1/R))
  refine (stressResidual_forceNorm D hF).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mixSlope,mixMass,← integral_indicator (measurable_mixExterior n D R),
    ← integral_indicator (measurable_mixAnnulus n D R),← integral_const_mul,← integral_add hA hB]
  refine integral_mono (smooth_integrable_finite (hF.div.smul D⁻¹)).norm (hA.add hB) fun x => ?_
  exact (norm_physicalDiv_cutoff_advectiveStress D (smooth_outerCut n hR hD) hv hz hv₀ hz₀ x).trans
    (add_le_add (outerCut_weight_le n hR hD _ (mixDerivative_nonneg _ _ _) x)
      (outerCut_gradient_weight_le n hR hD _ (mixValue_nonneg _ _) x))

private theorem forceNorm_outer_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) :
    forceNorm (stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))) ≤ ENNReal.ofReal
        (mixSlope D (mixExterior n D R) v z +
          2 * (layerCutCost n 3 7 1/R) * mixMass D (mixExterior n D R) v z) := by
  have hk := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  exact (forceNorm_outer n hR hD hv hz hv₀ hz₀).trans (ENNReal.ofReal_le_ofReal
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mixMass_mono D hv hz (mixAnnulus_subset n D hR)) (by positivity))))
end CriticalNS.Fourier

end Shard_MixOuter

section Shard_AdvectionBounds

/-! Two independent routes for the interaction commutator: small bands cancel on the inner ball, while large bands are estimated directly on the whole space.
The frequency threshold between the two routes is left free here for later parameter optimization. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Rotations CriticalNS.Scheme
open scoped Real ENNReal

variable {D R a b : ℝ} {G : Residual} {v z w : Slice}

theorem activeForce_pos (n : ℕ) : 0 < layerForceCost n 13 17 :=
  layerForceCost_pos n (by norm_num) (by norm_num) (by norm_num)

theorem activeStress_pos (n : ℕ) : 0 < layerStressCost n 13 17 :=
  layerStressCost_pos n (by norm_num) (by norm_num) (by norm_num)

theorem forceNorm_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hG : forceNorm G ≤ ENNReal.ofReal a) :
    forceNorm (activeLayer n hR hD G) ≤ ENNReal.ofReal (layerForceCost n 13 17 * a) := by
  rw [ENNReal.ofReal_mul (activeForce_pos n).le]
  exact (forceNorm_layerLocalize n hR hD (i:=13) (j:=17)
    (by norm_num) (by norm_num) (by norm_num) G).trans
      (mul_le_mul_of_nonneg_left hG (by positivity))

theorem stressNorm_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (he : EquivariantResidual G) (hG : stressNorm D G ≤ ENNReal.ofReal a) :
    stressNorm D (activeLayer n hR hD G) ≤ ENNReal.ofReal (layerStressCost n 13 17 * a) := by
  rw [ENNReal.ofReal_mul (activeStress_pos n).le]
  exact (stressNorm_layerLocalize n hR hD (i:=13) (j:=17)
    (by norm_num) (by norm_num) (by norm_num) he).trans
      (mul_le_mul_of_nonneg_left hG (by positivity))

private theorem forceNorm_sub_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (ha : 0 ≤ a) (hG : forceNorm G ≤ ENNReal.ofReal a) :
    forceNorm (G - activeLayer n hR hD G) ≤
      ENNReal.ofReal ((1 + layerForceCost n 13 17) * a) := by
  rw [add_mul,one_mul]
  exact dual_sub ha (mul_nonneg (activeForce_pos n).le ha) hG (forceNorm_activeLayer n hR hD hG)

private theorem stressNorm_sub_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (he : EquivariantResidual G) (ha : 0 ≤ a) (hG : stressNorm D G ≤ ENNReal.ofReal a) :
    stressNorm D (G - activeLayer n hR hD G) ≤
      ENNReal.ofReal ((1 + layerStressCost n 13 17) * a) := by
  rw [add_mul,one_mul]
  exact dual_sub ha (mul_nonneg (activeStress_pos n).le ha) hG
    (stressNorm_activeLayer n hR hD he hG)

theorem advection_large_stress (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) :
    stressNorm D (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (2 * (mixMass D univ v w + layerStressCost n 13 17 * mixMass D univ v z)) := by
  have hd : 0 < D := by linarith
  have he := (equivariant_advectiveStress hev hez).residual hd (smooth_advectiveStress hv hz)
  have h := stressNorm_activeLayer n hR hD he (stressNorm_advectiveStress hd hv hz)
  refine (dual_sub (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _))
    (mul_nonneg (activeStress_pos n).le (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _)))
    (stressNorm_advectiveStress hd hv hw) h).trans_eq ?_
  congr 1
  ring

theorem advection_large_force (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D univ v w + layerForceCost n 13 17 * mixSlope D univ v z) :=
  dual_sub (mixSlope_nonneg _ _ _ _) (mul_nonneg (activeForce_pos n).le (mixSlope_nonneg _ _ _ _))
    (forceNorm_advectiveStress D hv hw hv₀ hw₀)
    (forceNorm_activeLayer n hR hD (forceNorm_advectiveStress D hv hz hv₀ hz₀))

private theorem advection_small_stress_input (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) :
    stressNorm D (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (2 * mixMass D univ v (w-z) +
        (1 + layerStressCost n 13 17) * (2 * mixMass D (mixExterior n D R) v z)) := by
  have hd : 0 < D := by linarith
  have he := ((equivariant_advectiveStress hev hez).cutoff (outerCut_act n D R)).residual hd
    (smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz))
  rw [advectionCommutator_split]
  have hp := activeStress_pos n
  exact dual_add (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _))
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _)))
    (stressNorm_advectiveStress hd hv (hw.sub hz)) (stressNorm_sub_activeLayer n hR hD he
      (mul_nonneg (by norm_num) (mixMass_nonneg _ _ _ _)) (stressNorm_outer n hR hD hv hz))

private theorem advection_small_force_input (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D univ v (w-z) + (1 + layerForceCost n 13 17) *
        (mixSlope D (mixExterior n D R) v z +
          2 * (layerCutCost n 3 7 1/R) * mixMass D (mixAnnulus n D R) v z)) := by
  have h₀ : divergenceX (w-z) = 0 := by
    rw [divergenceX_sub hw hz,hw₀,hz₀]
    ext x
    exact sub_zero (0:ℝ)
  have hp := activeForce_pos n
  have hk := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  have hm := mixMass_nonneg D (mixAnnulus n D R) v z
  have hs := mixSlope_nonneg D (mixExterior n D R) v z
  rw [advectionCommutator_split]
  exact dual_add (mixSlope_nonneg _ _ _ _) (by positivity)
    (forceNorm_advectiveStress D hv (hw.sub hz) hv₀ h₀)
    (forceNorm_sub_activeLayer n hR hD (by positivity) (forceNorm_outer n hR hD hv hz hv₀ hz₀))

theorem advection_small_stress (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) :
    let I := mixInterior n D R
    let J := mixExterior n D R
    stressNorm D (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (2 * mixMass D I v (w-z) +
        2 * (mixMass D J v w + (2 + layerStressCost n 13 17) * mixMass D J v z)) := by
  have h := mixMass_diff D hv hz hw (measurable_mixInterior n D R) (mix_cover n D hR)
  exact (advection_small_stress_input n hR hD hv hz hw hev hez).trans
    (ENNReal.ofReal_le_ofReal ((add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
      le_rfl).trans_eq (by ring)))

private theorem advection_small_force_annulus (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    let I := mixInterior n D R
    let J := mixExterior n D R
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D I v (w-z) + mixSlope D J v w + (2 + layerForceCost n 13 17) * mixSlope D J v z +
        2 * (1 + layerForceCost n 13 17) * (layerCutCost n 3 7 1/R) *
          mixMass D (mixAnnulus n D R) v z) := by
  have h := mixSlope_diff D hv hz hw (measurable_mixInterior n D R) (mix_cover n D hR)
  exact (advection_small_force_input n hR hD hv hz hw hv₀ hz₀ hw₀).trans
    (ENNReal.ofReal_le_ofReal ((add_le_add h le_rfl).trans_eq (by ring)))

theorem advection_small_force (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    let I := mixInterior n D R
    let J := mixExterior n D R
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D I v (w-z) + mixSlope D J v w + (2 + layerForceCost n 13 17) * mixSlope D J v z +
        2 * (1 + layerForceCost n 13 17) * (layerCutCost n 3 7 1/R) * mixMass D J v z) := by
  have hp := activeForce_pos n
  have hk := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  exact (advection_small_force_annulus n hR hD hv hz hw hv₀ hz₀ hw₀).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mixMass_mono D hv hz (mixAnnulus_subset n D hR)) (by positivity))))
end CriticalNS.Fourier

end Shard_AdvectionBounds

section Shard_MixLocal

/-! Substitute local L¹ and pointwise bounds into the mixed product, keeping separately the costs when the gradient falls on each factor. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped
open scoped Real

variable {D R M H U G : ℝ} {v z : Slice} {s : Set Torus}

private theorem mix_of_bounds (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hs : MeasurableSet s)
    (hM : (∫ x in s, ‖v x‖ ∂boxVolume D⁻¹) ≤ M)
    (hH : (∫ x in s, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x ∈ s, ‖z x‖ ≤ U) (hg : ∀ x ∈ s, ‖spatialGradient D z x‖ ≤ G) :
    mixMass D s v z ≤ M * U ∧ mixSlope D s v z ≤ M * G + H * U := by
  have h₀ : IntegrableOn (fun x => ‖v x‖) s (boxVolume D⁻¹) :=
    (smooth_integrable_finite hv).norm.integrableOn
  have h₁ : IntegrableOn (fun x => ‖spatialGradient D v x‖) s (boxVolume D⁻¹) :=
    ((continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)).integrableOn
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hU)
    rw [← integral_mul_const]
    refine setIntegral_mono_on (integrable_mixValue D hv hz).integrableOn
      (h₀.mul_const U) hs fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (hu x hx) (norm_nonneg _)
  · refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hM hG)
      (mul_le_mul_of_nonneg_right hH hU))
    rw [← integral_mul_const,← integral_mul_const,← integral_add (h₀.mul_const G) (h₁.mul_const U)]
    refine setIntegral_mono_on (integrable_mixDerivative D hv hz).integrableOn
      ((h₀.mul_const G).add (h₁.mul_const U)) hs fun x hx => ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (hg x hx) (norm_nonneg _)) ?_
    exact (mul_le_mul_of_nonneg_right (hu x hx) (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem mix_of_peak (hD : 0 < D) (hv : SmoothSlice v) (hz : SmoothSlice z) (hs : MeasurableSet s)
    (hM : physicalL1 D v ≤ M) (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x ∈ s, ‖z x‖ ≤ U) (hg : ∀ x ∈ s, ‖spatialGradient D z x‖ ≤ G) :
    mixMass D s v z ≤ M * U ∧ mixSlope D s v z ≤ M * G + H * U := by
  rw [physicalL1_boxVolume hD] at hM
  exact mix_of_bounds D hv hz hs
    ((setIntegral_le_integral (smooth_integrable_finite hv).norm
      (ae_of_all _ fun _ => norm_nonneg _)).trans hM)
    ((setIntegral_le_integral ((continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ae_of_all _ fun _ => norm_nonneg _)).trans hH)
    hU hG hu hg

private theorem mixInterior_subset (n : ℕ) (hD : 0 < D) (hR : 0 < R) :
    mixInterior n D R ⊆ {x | flatDist x 0 ≤ R/D} := by
  intro x hx
  apply (le_div_iff₀' hD).mpr
  exact (show D * flatDist x 0 ≤ layer n R 8 from hx).trans (by
    linarith [(layer_range n hR (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).2])

theorem mix_inner (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : (∫ x in {x | flatDist x 0 ≤ R/D}, ‖v x‖ ∂boxVolume D⁻¹) ≤ M)
    (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x, D * flatDist x 0 ≤ layer n R 8 → ‖z x‖ ≤ U)
    (hg : ∀ x, D * flatDist x 0 ≤ layer n R 8 → ‖spatialGradient D z x‖ ≤ G) :
    mixMass D (mixInterior n D R) v z ≤ M * U ∧
      mixSlope D (mixInterior n D R) v z ≤ M * G + H * U :=
  mix_of_bounds D hv hz (measurable_mixInterior n D R)
    ((setIntegral_mono_set (smooth_integrable_finite hv).norm.integrableOn
      (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall
        (mixInterior_subset n hD hR))).trans hM)
    ((setIntegral_le_integral ((continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ae_of_all _ fun _ => norm_nonneg _)).trans hH)
    hU hG hu hg

theorem mix_outer (n : ℕ) (hD : 0 < D) (R : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : physicalL1 D z ≤ M) (hH : (∫ x, ‖spatialGradient D z x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x, layer n R 2 ≤ D * flatDist x 0 → ‖v x‖ ≤ U)
    (hg : ∀ x, layer n R 2 ≤ D * flatDist x 0 → ‖spatialGradient D v x‖ ≤ G) :
    mixMass D (mixExterior n D R) v z ≤ M * U ∧
      mixSlope D (mixExterior n D R) v z ≤ M * G + H * U := by
  rw [mixMass_comm,mixSlope_comm]
  exact mix_of_peak hD hz hv (measurable_mixExterior n D R) hM hH hU hG hu hg

theorem mix_large (hD : 0 < D) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : physicalL1 D v ≤ M) (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hu : ∀ x, ‖z x‖ ≤ U) (hg : ∀ x, ‖spatialGradient D z x‖ ≤ G) :
    mixMass D univ v z ≤ M * U ∧ mixSlope D univ v z ≤ M * G + H * U :=
  mix_of_peak hD hv hz MeasurableSet.univ hM hH ((norm_nonneg _).trans (hu 0))
    ((norm_nonneg _).trans (hg 0)) (fun x _ => hu x) (fun x _ => hg x)
end CriticalNS.Fourier

end Shard_MixLocal
