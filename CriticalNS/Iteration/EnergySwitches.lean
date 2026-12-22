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
import Mathlib.Tactic.GCongr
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

open Set Filter MeasureTheory CriticalNS.Fourier
open scoped Topology NNReal Real RealInnerProductSpace FourierTransform

namespace CriticalNS.Scale

/-!
## Energy Switch

Energy switch from Section 5. Switching thresholds are 2 and 5, with vanishing derivatives at both endpoints,
retaining 5/3 and the derivative bound of the fixed smooth transition function on the positive regime.
-/

open Radial

@[expose] def switch (e : ℝ → ℝ) (m t : ℝ) := Real.smoothTransition ((e t / m - 2)/3)

theorem switch_mem (e : ℝ → ℝ) (m t : ℝ) : switch e m t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem switch_zero {e : ℝ → ℝ} {m t : ℝ} (hm : 0 < m) (ht : e t ≤ 2 * m) :
    switch e m t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_iff₀ hm).mpr ht])

theorem switch_one {e : ℝ → ℝ} {m t : ℝ} (hm : 0 < m) (ht : 5*m ≤ e t) :
    switch e m t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hm).mpr ht])

theorem transition_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ r, |deriv Real.smoothTransition r| ≤ K := by
  obtain ⟨K, hK, h⟩ := Energy.transition_lip
  have hl : LipschitzWith ⟨K, hK⟩ (Real.smoothTransition : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun s t => by rw [Real.dist_eq, Real.dist_eq]; exact h s t
  exact ⟨K, hK, fun r => by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hl⟩

private theorem switch_rate {e : ℝ → ℝ} {m t v K : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (ht : HasDerivAt e v t)
    (hd : ∀ r, |deriv Real.smoothTransition r| ≤ K) :
    DifferentiableAt ℝ (switch e m) t ∧
    (0 < e t → |deriv (switch e m) t| ≤ (5 / 3) * K * (|v| / e t)) := by
  set r₀ : ℝ := (e t / m - 2) / 3
  have hf : HasDerivAt (switch e m) (deriv Real.smoothTransition r₀ * ((v / m) / 3)) t :=
    HasDerivAt.comp t
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero r₀).hasDerivAt
      (((ht.div_const m).sub_const 2).div_const 3)
  refine ⟨hf.differentiableAt, fun he => ?_⟩
  rw [hf.deriv]
  by_cases h5 : 5 * m ≤ e t
  · have hr : 1 ≤ r₀ := by dsimp [r₀]; linarith [(le_div_iff₀ hm).mpr h5]
    have h0 : deriv Real.smoothTransition r₀ = 0 := IsLocalMax.deriv_eq_zero <|
      .of_forall fun s => (Real.smoothTransition.le_one s).trans (Real.smoothTransition.one_of_one_le hr).ge
    rw [h0, zero_mul, abs_zero]; positivity
  · rw [abs_mul, abs_div, abs_div, abs_of_pos hm, abs_of_pos (by positivity : (0 : ℝ) < 3)]
    calc _ ≤ K * (|v| / (e t / 5) / 3) := by gcongr; exact hd r₀; linarith
      _ = _ := by field_simp

private theorem switch_sq {b a c : ℝ} {E : ℝ → ℝ} (he : ∀ s, 0 ≤ E s)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (m : ℝ) :
    switch (energyTime E b a) m =
      switch (fun t => shellRadius E c b a t ^ 2) (c ^ 2 * b ^ 2 / a * m) := by
  funext t
  rw [switch, switch, shellRadius_sq_energy he ha,
    mul_div_mul_left _ _ (by positivity : c ^ 2 * b ^ 2 / a ≠ 0)]

end CriticalNS.Scale

namespace CriticalNS.Pulse

/-!
## Finite Pulse Energy

Energy of finitely many pulses. Exact expansion over ordered cross pairs, allowing distinct pairings and diagonal errors.
The identity also holds on the empty set.
-/

open Chart

variable {l : ℝ} {u v z : Slice} {ι : Type*} {I : Finset ι} {w : ι → Slice}

@[expose] def energyPair (l : ℝ) (u v : Slice) := ∫ x, ⟪u x,v x⟫ ∂boxVolume l

theorem energyPair_comm (l : ℝ) (u v : Slice) : energyPair l u v = energyPair l v u := by
  unfold energyPair; simp_rw [real_inner_comm (v _) (u _)]

private theorem energyPair_integrable (hu : SmoothSlice u) (hv : SmoothSlice v) (l : ℝ) :
    Integrable (fun x => ⟪u x, v x⟫) (boxVolume l) :=
  (hu.continuous.inner hv.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem energyPair_sum_left (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hv : SmoothSlice v) (l : ℝ) :
    energyPair l (∑ i ∈ I, w i) v = ∑ i ∈ I, energyPair l (w i) v := by
  simp only [energyPair, Finset.sum_apply, sum_inner]
  exact integral_finsetSum _ fun i hi => energyPair_integrable (hw i hi) hv l

theorem energyPair_sum_right (hu : SmoothSlice u)
    (hw : ∀ i ∈ I, SmoothSlice (w i)) (l : ℝ) :
    energyPair l u (∑ i ∈ I, w i) = ∑ i ∈ I, energyPair l u (w i) := by
  rw [energyPair_comm, energyPair_sum_left hw hu]
  exact Finset.sum_congr rfl fun i _ => energyPair_comm _ _ _

theorem energy_cross_uniform {U E D : ℝ} {m : ι → ℝ}
    (hu : SmoothSlice u) (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hc : ∀ i ∈ I, |energyPair l u (w i)| ≤ U)
    (he : ∀ i ∈ I, |(∫ x, ‖w i x‖^2 ∂boxVolume l) - m i| ≤ E)
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → |energyPair l (w i) (w j)| ≤ D) :
    |energyPair l u (∑ i ∈ I, w i)| +
      |(∫ x, ‖(∑ i ∈ I, w i) x‖^2 ∂boxVolume l) - ∑ i ∈ I, m i| ≤
      (I.card : ℝ) * (U + (E + ((I.card - 1 : ℕ) : ℝ) * D)) := by
  classical
  have hdiag : (∫ x, ‖(∑ i ∈ I, w i) x‖ ^ 2 ∂boxVolume l) =
      ∑ i ∈ I, ((∫ x, ‖w i x‖ ^ 2 ∂boxVolume l) + ∑ j ∈ I.erase i, energyPair l (w i) (w j)) := by
    have hself (v : Slice) : energyPair l v v = ∫ x, ‖v x‖ ^ 2 ∂boxVolume l := by
      simp only [energyPair, real_inner_self_eq_norm_sq]
    rw [← hself, energyPair_sum_left hw (smoothSlice_sum I hw)]
    exact Finset.sum_congr rfl fun i hi => by
      rw [energyPair_sum_right (hw i hi) hw, ← Finset.add_sum_erase I _ hi, hself]
  rw [energyPair_sum_right hu hw, hdiag, ← Finset.sum_sub_distrib]
  have h1 : |∑ i ∈ I, energyPair l u (w i)| ≤ (I.card : ℝ) * U :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hc).trans_eq (by simp))
  have h2 : |∑ i ∈ I, ((∫ x, ‖w i x‖ ^ 2 ∂boxVolume l) +
      ∑ j ∈ I.erase i, energyPair l (w i) (w j) - m i)| ≤
      (I.card : ℝ) * (E + ((I.card - 1 : ℕ) : ℝ) * D) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (g := fun _ => E + ((I.card - 1 : ℕ) : ℝ) * D) fun i hi => by
      rw [add_sub_right_comm]
      have hE := he i hi
      have hD : |∑ j ∈ I.erase i, energyPair l (w i) (w j)| ≤ ((I.card - 1 : ℕ) : ℝ) * D :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj =>
          hp i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)).trans_eq
          (by simp [Finset.card_erase_of_mem hi]))
      exact (abs_add_le _ _).trans (by gcongr))).trans_eq (by simp; ring)
  linarith

theorem energy_increment_bound {M : ℝ} (hu : SmoothSlice u) (hv : SmoothSlice v) (l : ℝ) :
    |(∫ x, ‖(u+v) x‖^2 ∂boxVolume l) - (∫ x, ‖u x‖^2 ∂boxVolume l) - M| ≤
      2 * |energyPair l u v| + |(∫ x, ‖v x‖^2 ∂boxVolume l) - M| := by
  have hsq {z : Slice} (hz : SmoothSlice z) : Integrable (fun x => ‖z x‖ ^ 2) (boxVolume l) := by
    simpa only [real_inner_self_eq_norm_sq] using energyPair_integrable hz hz l
  have hinc : (∫ x, ‖(u + v) x‖ ^ 2 ∂boxVolume l) - (∫ x, ‖u x‖ ^ 2 ∂boxVolume l) =
      2 * energyPair l u v + ∫ x, ‖v x‖ ^ 2 ∂boxVolume l := by
    rw [← integral_sub (hsq (hu.add hv)) (hsq hu), energyPair, ← integral_const_mul,
      ← integral_add ((energyPair_integrable hu hv l).const_mul 2) (hsq hv)]
    exact integral_congr_ae (.of_forall fun x => by simp only [Pi.add_apply, norm_add_sq_real]; ring)
  rw [hinc, add_sub_assoc]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])

end CriticalNS.Pulse

namespace CriticalNS.Scheme

/-!
## Kinetic Rate

Qualitative absolute continuity and realized difference-quotient bound for separated energies. Differentiating the spatial integral requires only almost-everywhere pointwise time derivatives at the given instant and a locally uniform difference-quotient bound.
-/

open Chart Rotations Damped
open scoped ContDiff

private theorem norm_sq_lip {a b : Vec} {M d : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hd : ‖a - b‖ ≤ d) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * M * d := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  have h1 : ‖a‖ + ‖b‖ ≤ 2 * M := by linarith
  have h2 : |‖a‖ - ‖b‖| ≤ d := (abs_norm_sub_norm_le a b).trans hd
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  gcongr

variable {u H : Velocity} {D M : ℝ}

private theorem kinetic_rate {μ : Measure Torus} [IsFiniteMeasure μ] {C : ℝ} (hM : 0 ≤ M)
    (hu : ∀ t, SmoothSlice (u t)) (hb : ∀ t x, ‖u t x‖ ≤ M)
    (hl : ∀ s t, TimeLipschitzOn u s t)
    (hd : ∀ᵐ t, ∃ X : Slice, SmoothSlice X ∧
      (∀ᵐ x ∂μ, HasDerivAt (fun s => u s x) (X x) t) ∧
      |2 * ∫ x, ⟪u t x, X x⟫ ∂μ| ≤ C) (s t : ℝ) :
    |(∫ x, ‖u s x‖ ^ 2 ∂μ) - (∫ x, ‖u t x‖ ^ 2 ∂μ)| ≤ C * |s - t| := by
  have hint (p : ℝ) : Integrable (fun x => ‖u p x‖ ^ 2) μ :=
    ((hu p).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hac : AbsolutelyContinuousOnInterval (fun r => ∫ x, ‖u r x‖ ^ 2 ∂μ) t s := by
    obtain ⟨L, hL⟩ := hl (min t s) (max t s) 0
    refine LipschitzOnWith.absolutelyContinuousOnInterval
      (K := ⟨(L : ℝ) * (2 * μ.real univ * M), by positivity⟩)
      (lipschitzOnWith_iff_norm_sub_le.mpr fun r hr q hq => ?_)
    rw [← integral_sub (hint r) (hint q)]
    refine (norm_integral_le_of_norm_le_const (C := 2 * M * ((L : ℝ) * ‖r - q‖)) (.of_forall fun x =>
      norm_sq_lip (hb r x) (hb q x) (lipschitzOnWith_iff_norm_sub_le.mp (hL [] le_rfl x) hr hq))).trans_eq ?_
    change _ = (L : ℝ) * (2 * μ.real univ * M) * ‖r - q‖; ring
  rw [← hac.integral_deriv_eq_sub, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae (hd.mono fun r ⟨X, hX, hder, hC⟩ _ => ?_)
  obtain ⟨L, hL⟩ := hl (r - 1) (r + 1) 0
  have h_lip : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs (2 * M * (L : ℝ)))
      (fun p => ‖u p x‖ ^ 2) (Icc (r - 1) (r + 1)) :=
    .of_forall fun x => lipschitzOnWith_iff_norm_sub_le.2 fun r₁ hr₁ r₂ hr₂ => by
      rw [Real.norm_eq_abs, Real.coe_nnabs, abs_of_nonneg (by positivity : 0 ≤ 2 * M * (L : ℝ)),
        mul_assoc (2 * M)]
      exact norm_sq_lip (hb r₁ x) (hb r₂ x) (lipschitzOnWith_iff_norm_sub_le.1 (hL [] le_rfl x) hr₁ hr₂)
  have hderiv : HasDerivAt (fun p => ∫ x, ‖u p x‖ ^ 2 ∂μ) (2 * ∫ x, ⟪u r x, X x⟫ ∂μ) r := by
    simpa only [Pi.mul_apply, Pi.pow_apply, integral_const_mul] using
      (hasDerivAt_integral_of_dominated_loc_of_lip (Icc_mem_nhds (by linarith) (by linarith))
        (.of_forall fun p => (hu p).continuous.aestronglyMeasurable.norm.pow 2) (hint r)
        (aestronglyMeasurable_const.mul ((hu r).continuous.aestronglyMeasurable.inner
          hX.continuous.aestronglyMeasurable))
        h_lip (integrable_const _) (hder.mono fun _ hx => hx.norm_sq)).2
  simpa only [Real.norm_eq_abs, hderiv.deriv] using hC

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Mix Bounds

Two products for localized interactions. When both fields are divergence-free, the row divergence is estimated via directional derivatives without trace loss.
-/

open Chart Damped
open scoped ENNReal

variable {D R : ℝ} {v z w : Slice} {s t : Set Torus}

@[expose] def mixValue (v z : Slice) (x : Torus) := ‖v x‖ * ‖z x‖

@[expose] def mixDerivative (D : ℝ) (v z : Slice) (x : Torus) :=
  ‖v x‖ * ‖spatialGradient D z x‖ + ‖z x‖ * ‖spatialGradient D v x‖

@[expose] def mixMass (D : ℝ) (s : Set Torus) (v z : Slice) :=
  ∫ x in s, mixValue v z x ∂boxVolume D⁻¹

@[expose] def mixSlope (D : ℝ) (s : Set Torus) (v z : Slice) :=
  ∫ x in s, mixDerivative D v z x ∂boxVolume D⁻¹

private theorem mixValue_nonneg (v z : Slice) (x : Torus) : 0 ≤ mixValue v z x := by
  dsimp [mixValue]; positivity

private theorem mixDerivative_nonneg (D : ℝ) (v z : Slice) (x : Torus) :
    0 ≤ mixDerivative D v z x := by dsimp [mixDerivative]; positivity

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

theorem mixMass_sub_le (D : ℝ) (s : Set Torus)
    (hv : SmoothSlice v) (hw : SmoothSlice w) (hz : SmoothSlice z) :
    mixMass D s v (w-z) ≤ mixMass D s v w + mixMass D s v z := by
  have hw' := (integrable_mixValue D hv hw).integrableOn (s := s)
  have hz' := (integrable_mixValue D hv hz).integrableOn (s := s)
  rw [mixMass, mixMass, mixMass, ← integral_add hw' hz']
  refine integral_mono (integrable_mixValue D hv (hw.sub hz)).integrableOn (hw'.add hz') fun x => ?_
  simp only [mixValue, Pi.sub_apply, ← mul_add]; gcongr; exact norm_sub_le _ _

private theorem norm_physicalDiv_advectiveStress (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (x : Torus) :
    ‖physicalDiv D (advectiveStress v z) x‖ ≤ mixDerivative D v z x := by
  rw [physicalDiv_advectiveStress hv hz hv₀ hz₀, Pi.add_apply]
  exact (norm_add_le _ _).trans (by dsimp [mixDerivative]; gcongr <;> exact norm_advection _ _ _ _)

private theorem stressNorm_advectiveStress (hD : 0 < D) (hv : SmoothSlice v) (hz : SmoothSlice z) :
    stressNorm D (stressResidual D (smooth_advectiveStress hv hz)) ≤
      ENNReal.ofReal (2 * mixMass D univ v z) := by
  refine (stressResidual_stressNorm hD (smooth_advectiveStress hv hz)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mixMass, setIntegral_univ, tensorMass, ← integral_const_mul]
  exact integral_mono ((continuous_tensorValue (smooth_advectiveStress hv hz)).norm.integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((integrable_mixValue D hv hz).const_mul 2)
    fun x => (norm_advectiveStress v z x).trans_eq (mul_assoc _ _ _)

private theorem forceNorm_advectiveStress (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) :
    forceNorm (stressResidual D (smooth_advectiveStress hv hz)) ≤
      ENNReal.ofReal (mixSlope D univ v z) := by
  refine (stressResidual_forceNorm D (smooth_advectiveStress hv hz)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mixSlope, setIntegral_univ]
  exact integral_mono (smooth_integrable_finite ((smooth_advectiveStress hv hz).div.smul D⁻¹)).norm
    (integrable_mixDerivative D hv hz) (norm_physicalDiv_advectiveStress D hv hz hv₀ hz₀)

private theorem setIntegral_split {μ : Measure Torus} {f g h : Torus → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (h0 : ∀ x, 0 ≤ f x) (hs : MeasurableSet s) (ht : sᶜ ⊆ t)
    (hsub : ∀ x, f x ≤ g x + h x) :
    ∫ x in univ, f x ∂μ ≤ (∫ x in s, f x ∂μ) + ((∫ x in t, g x ∂μ) + ∫ x in t, h x ∂μ) := by
  rw [setIntegral_univ, ← integral_add_compl hs hf]
  have h1 := setIntegral_mono_set hf.integrableOn (.of_forall h0) (.of_forall ht)
  have h2 : ∫ x in t, f x ∂μ ≤ (∫ x in t, g x ∂μ) + ∫ x in t, h x ∂μ := by
    rw [← integral_add hg.integrableOn hh.integrableOn]
    exact integral_mono hf.integrableOn (hg.integrableOn.add hh.integrableOn) hsub
  linarith

theorem mixMass_diff (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixMass D univ v (w-z) ≤ mixMass D s v (w-z) + (mixMass D t v w + mixMass D t v z) :=
  setIntegral_split (integrable_mixValue D hv (hw.sub hz)) (integrable_mixValue D hv hw)
    (integrable_mixValue D hv hz) (mixValue_nonneg _ _) hs ht fun x => by
      simp only [mixValue, Pi.sub_apply, ← mul_add]; gcongr; exact norm_sub_le _ _

private theorem mixSlope_diff (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hs : MeasurableSet s) (ht : sᶜ ⊆ t) :
    mixSlope D univ v (w - z) ≤ mixSlope D s v (w - z) + (mixSlope D t v w + mixSlope D t v z) :=
  setIntegral_split (integrable_mixDerivative D hv (hw.sub hz)) (integrable_mixDerivative D hv hw)
    (integrable_mixDerivative D hv hz) (mixDerivative_nonneg _ _ _) hs ht fun x => by
      have hsub : spatialGradient D (w - z) x = spatialGradient D w x - spatialGradient D z x := by
        ext j i; simp [spatialGradient_apply, partialSlice_sub hw hz, smul_sub]
      simp only [mixDerivative, Pi.sub_apply, hsub]
      calc _ ≤ ‖v x‖ * (‖spatialGradient D w x‖ + ‖spatialGradient D z x‖) +
              (‖w x‖ + ‖z x‖) * ‖spatialGradient D v x‖ := by gcongr <;> exact norm_sub_le _ _
        _ = _ := by ring

end CriticalNS.Fourier

namespace CriticalNS.Radial

/-!
## Radial Motion

Radial rescaling of Euclidean profiles. Commuting the logarithmic-radius derivative with each ordered partial derivative
yields the exact order factor.
-/

open Metric
open scoped ContDiff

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
  simp [motion, fderiv_of_notMem_tsupport ℝ h]

private theorem dirs_motion (hf : ContDiff ℝ ∞ f) (l : List Vec) :
    dirs l (motion f) = motion (dirs l f) - (l.length : ℝ) • dirs l f := by
  induction l with
  | nil => simp [dirs_nil]
  | cons v l ih =>
    have h := contDiff_dirs hf l
    rw [dirs_cons, ih, dirs_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    funext x
    have hD : DifferentiableAt ℝ (fderiv ℝ (dirs l f)) x :=
      (show ContDiff ℝ ∞ (fderiv ℝ (dirs l f)) from h.fderiv_right (by simp)).differentiable (by simp) x
    have hi : DifferentiableAt ℝ (fun y : Vec => y) x := differentiableAt_id
    have hsub : dir v (motion (dirs l f) - (l.length : ℝ) • dirs l f) x =
        dir v (motion (dirs l f)) x - (l.length : ℝ) * dir v (dirs l f) x := by
      unfold dir
      rw [(((smooth_motion h).differentiable (by simp) x).hasFDerivAt.sub
        ((h.differentiable (by simp) x).hasFDerivAt.const_smul (l.length : ℝ))).fderiv]; rfl
    rw [hsub]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    unfold motion dir
    rw [fderiv_fun_neg, fderiv_clm_apply hD hi, fderiv_clm_apply hD (differentiableAt_const v)]
    simp only [add_apply, comp_apply, flip_apply, fderiv_const_apply, zero_apply, map_zero,
      zero_add, neg_apply, fderiv_fun_id, id_apply,
      ((h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq v x]; ring

theorem dirs_resize (hf : ContDiff ℝ ∞ f) (l : List Vec) (r : ℝ) :
    dirs l (resize f r) = r⁻¹ ^ l.length • resize (dirs l f) r := by
  induction l with
  | nil => simp [dirs_nil]
  | cons v l ih =>
    have h := contDiff_dirs hf l
    rw [dirs_cons, ih, dirs_cons, List.length_cons, pow_succ, mul_smul]
    have h₁ : dir v (resize (dirs l f) r) = r⁻¹ • resize (dir v (dirs l f)) r := by
      funext x; simpa [resize] using! dir_shift h v 0 x r⁻¹
    rw [← h₁]
    exact dirs_smul (smooth_resize h r) _ [v]

theorem dirs_resize_hasDerivAt (hf : ContDiff ℝ ∞ f) (hR : 0 < R t)
    (ht : HasDerivAt R d t) (l : List Vec) (x : Vec) :
    HasDerivAt (fun s => dirs l (resize f (R s)) x)
      (d / R t * dirs l (resize (motion f) (R t)) x) t := by
  simp only [dirs_resize hf, dirs_resize (smooth_motion hf), Pi.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun s => (R s)⁻¹ ^ l.length)
      (-(l.length : ℝ) * (d / R t) * (R t)⁻¹ ^ l.length) t := by
    refine ((ht.inv hR.ne').pow l.length).congr_deriv ?_
    cases l.length with
    | zero => simp
    | succ k => simp only [pow_succ, Nat.add_sub_cancel, Pi.inv_apply]; field_simp
  have h2 : HasDerivAt (fun s => resize (dirs l f) (R s) x)
      (d / R t * resize (motion (dirs l f)) (R t) x) t := by
    refine (((contDiff_dirs hf l).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((ht.inv hR.ne').smul_const x)).congr_deriv ?_
    simp only [resize, motion, map_smul, smul_eq_mul, Pi.inv_apply]; field_simp
  refine (h1.mul h2).congr_deriv ?_
  simp only [dirs_motion hf, resize, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem motion_shell_bound {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {l : List Vec} (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (motion (shell a b)) x‖ ≤
      (a+b) * (cost (l.length+1) / b^(l.length+1)) + l.length * (cost l.length / b^l.length) := by
  have ha := hb.trans_le hba
  by_cases hx : ‖x‖ ≤ a + b
  · have hf := shell_smooth ha hb
    have hab : 0 < a + b := by linarith
    let u : Vec := (a + b)⁻¹ • x
    have hu : ∀ v ∈ u :: l, ‖v‖ ≤ 1 := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (inv_mul_le_iff₀ hab).mpr (by linarith)
      · exact hl v hv
    have h1 : ‖motion (dirs l (shell a b)) x‖ ≤ (a + b) * (cost (l.length + 1) / b ^ (l.length + 1)) := by
      have hx_eq : x = (a + b) • u := by simp [u, smul_smul, hab.ne']
      have hdir : motion (dirs l (shell a b)) x = -((a + b) * dirs (u :: l) (shell a b) x) := by
        rw [motion, dirs_cons, dir, hx_eq, map_smul, smul_eq_mul]
      rw [hdir, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos hab]
      have hbound : |dirs (u :: l) (shell a b) x| ≤ cost (l.length + 1) / b ^ (l.length + 1) := by
        simpa only [List.length_cons, Real.norm_eq_abs] using
          (norm_dirs_unit hf hu x).trans (shell_bound hb hba x _)
      gcongr
    have h2 : ‖((l.length : ℝ) • dirs l (shell a b)) x‖ ≤ l.length * (cost l.length / b ^ l.length) := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have := (norm_dirs_unit hf hl x).trans (shell_bound hb hba x _); gcongr
    rw [dirs_motion hf, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (by gcongr)
  · have hs := (tsupport_dirs (motion (shell a b)) l).trans ((tsupport_motion _).trans (shell_support hb))
    have ht : x ∉ tsupport (dirs l (motion (shell a b))) := fun h => hx (by simpa using hs h)
    rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]; positivity

end CriticalNS.Radial

namespace CriticalNS.Pace

/-!
## Rate Depth

Compare box length, time grid spacing, and total band count between the two paces. The quartic upper bound is used only in terms that tolerate that loss.
-/

open Scale

variable {N n : ℕ} {d g : ℝ} {q : ℝ} {k : ℕ}
variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

theorem log_spacing_lower (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    2 * Real.log d - 2*g*(P (m N n)-P N) - 4 * m N n ^ 3 ≤
      Real.log (spacing (pace.B N n) (pace.δ d g N n)) := by
  rw [← Scale.log_spacing hd, spacing, spacing]; gcongr
  · exact pace.δ_ge hd hg N n
  · exact pace.B_le N n

theorem depth_le (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hm : 1 ≤ m N n)
    (hlo : η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k) :
    (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  apply Scale.depth_le hd hg hq hm
  calc η (Scale.B N n) q
    _ ≤ η (pace.B N n) q :=
        Real.rpow_le_rpow_of_nonpos (pace.B_pos N n) (pace.B_le N n) (neg_nonpos.mpr hq)
    _ ≤ (1 / pace.L d g N n) / 2 ^ k := hlo
    _ ≤ (1 / Scale.L d g N n) / 2 ^ k := by gcongr; exact pace.L_ge hd hg N n

theorem eventual_depth (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∃ k : ℕ, η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k ∧
      (1/pace.L d g N n)/2^k < 2*η (pace.B N n) q ∧
      (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  filter_upwards [eventually_m (eventually_ge_atTop (1 : ℝ)), pace.eventually_B (eventually_ge_atTop d)]
    with N hm hb n
  have hl : pace.L d g N n ≤ 1 :=
    (div_le_one (pace.B_pos N n)).mpr ((pace.δ_le_start hd hg N n).trans (hb n))
  have hh := (η_le_one (pace.B_ge_one N n) hq).trans ((one_le_div (pace.L_pos hd g N n)).mpr hl)
  obtain ⟨r, _, k, hk, hk', he⟩ := exists_dyadic_cutoff (η_pos (pace.B_pos N n) q) hh
  obtain rfl : r = (1 / pace.L d g N n) / 2 ^ k :=
    (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans he)
  exact ⟨k, hk, hk', pace.depth_le hd hg hq (hm n) hk⟩

end CriticalNS.Pace

namespace CriticalNS.Scale

/-!
## Extended Radius

Full-time localization from Section 5.4. Truncate the target energy from below by a constant, inheriting the Lipschitz constant of the squared radius.
Because the lower truncation does not affect the time switch, differentiation extends down to zero energy.
-/

variable {b a c s t q : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

@[expose] def extendedRadius (E : ℝ → ℝ) (c b a q : ℝ) :=
  shellRadius (fun u => max (E u) (a*q)) c b a

@[expose] def gateTime (E : ℝ → ℝ) (b a q : ℝ) := switch (energyTime E b a) q

private theorem clipEnergy_lip (hK : LipschitzWith K E) (d : ℝ) :
    LipschitzWith K (fun u => max (E u) d) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq]
    exact (abs_max_sub_max_le_abs _ _ d).trans (by rw [← Real.dist_eq]; exact hK.dist_le_mul _ _)

theorem extendedRadius_floor (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (E : ℝ → ℝ) (t : ℝ) :
    0 < c*(b/a)*√(a*q) ∧ c*(b/a)*√(a*q) ≤ extendedRadius E c b a q t :=
  ⟨by positivity, by unfold extendedRadius shellRadius; gcongr; exact le_max_right _ _⟩

theorem extendedRadius_upper (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : a*q ≤ 1 + supEnergy E) (t : ℝ) :
    extendedRadius E c b a q t ≤ c*(b/a)*√(1+supEnergy E) ∧
      c*(b/a)*√(1+supEnergy E) < (b/a)/40 := by
  refine ⟨by unfold extendedRadius shellRadius; gcongr; exact max_le ((le_supEnergy hE _).trans (by linarith)) hq, ?_⟩
  linarith [mul_lt_mul_of_pos_right hsmall (div_pos hb ha)]

theorem extendedRadius_eq (ha : 0 < a) (ht : q ≤ energyTime E b a t) (c : ℝ) :
    extendedRadius E c b a q t = shellRadius E c b a t := by
  have h := (le_div_iff₀ ha).mp ht; rw [mul_comm q] at h
  simp only [extendedRadius, shellRadius, max_eq_left h]

theorem extendedRadius_lipschitz (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    LipschitzWith ⟨c^2 * b^(-(1/2:ℝ)) * K / (2*c*(b/a)*√(a*q)), by positivity⟩
      (extendedRadius E c b a q) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  set R := extendedRadius E c b a q
  have hsum : 2 * c * (b / a) * √(a * q) ≤ R s + R t := by
    linarith [(extendedRadius_floor hc hb ha hq E s).2, (extendedRadius_floor hc hb ha hq E t).2]
  have hp : 0 < R s + R t := lt_of_lt_of_le (by positivity) hsum
  rw [Real.dist_eq, Real.dist_eq]
  calc |R s - R t| = |R s ^ 2 - R t ^ 2| / (R s + R t) := by
        rw [eq_div_iff hp.ne', ← abs_of_pos hp, ← abs_mul, mul_comm (R s - R t), ← sq_sub_sq]
    _ ≤ (c ^ 2 * b ^ (-(1 / 2 : ℝ)) * K * |s - t|) / (2 * c * (b / a) * √(a * q)) := by
        gcongr; exact shellRadius_sq_lip (fun u => (mul_pos ha hq).le.trans (le_max_right _ _))
          (clipEnergy_lip hK _) hb ha c s t
    _ = _ := by show _ = (c ^ 2 * b ^ (-(1 / 2 : ℝ)) * K / (2 * c * (b / a) * √(a * q))) * |s - t|; ring

theorem gateTime_lipschitz (he : ∀ u, 0 ≤ E u) (hK : LipschitzWith K E)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) :
    ∃ C, LipschitzWith C (gateTime E b a q) := by
  obtain ⟨H, hH, hh⟩ := Energy.transition_lip
  set m := (1 : ℝ) ^ 2 * b ^ 2 / a * q
  have hm : 0 < m := by positivity
  refine ⟨⟨H * (1 ^ 2 * b ^ (-(1 / 2 : ℝ)) * K) / (3 * m), by positivity⟩,
    LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  rw [gateTime, switch_sq he zero_lt_one hb ha, Real.dist_eq, Real.dist_eq, switch, switch]
  calc _ ≤ H * (|shellRadius E 1 b a s ^ 2 - shellRadius E 1 b a t ^ 2| / m / 3) :=
        (hh _ _).trans_eq (by rw [← sub_div, sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_div,
          abs_of_pos hm, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
    _ ≤ H * ((1 ^ 2 * b ^ (-(1 / 2 : ℝ)) * K * |s - t|) / m / 3) := by
        gcongr; exact shellRadius_sq_lip he hK hb ha 1 s t
    _ = _ := by show _ = (H * (1 ^ 2 * b ^ (-(1 / 2 : ℝ)) * K) / (3 * m)) * |s - t|; ring

theorem extendedRadius_step [CriticalNS.Scale.Exponents] (pace : Pace)
    (hE : LipEnergy E) (hc : 0 < c)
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
  have he : pace.δ d g N (n + 1) = a * η b g := pace.δ_succ d g N n
  have hh : a * η b g ≤ d := he ▸ pace.δ_le_start hd hg N (n + 1)
  dsimp only [r]; rw [he]
  exact ⟨by dsimp only [D]; positivity, fun t =>
    ⟨(extendedRadius_floor hc (pace.B_pos N n) (pace.δ_pos hd g N n) (η_pos (pace.B_pos N n) g) E t).2,
      extendedRadius_upper hE hc hsmall (pace.B_pos N n) (pace.δ_pos hd g N n) hh t⟩⟩

theorem gateTime_on (ha : 0 < a) (hq : 0 < q)
    (ht : gateTime E b a q t ≠ 0) (c : ℝ) :
    2*q < energyTime E b a t ∧ extendedRadius E c b a q t = shellRadius E c b a t := by
  have h : 2 * q < energyTime E b a t := lt_of_not_ge fun he => ht (switch_zero hq he)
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
  let E' := fun u => max (E u) (a * q)
  have he : ∀ u, 0 ≤ E' u := fun u => (mul_pos ha hq).le.trans (le_max_right _ _)
  have hK' : LipschitzWith K E' := clipEnergy_lip hK _
  have hl : LipschitzWith ⟨L, by positivity⟩ (fun t => R t ^ 2) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.dist_eq, Real.dist_eq]; exact shellRadius_sq_lip he hK' hb ha c s t
  obtain ⟨hH0, hHd⟩ := transition_bound.choose_spec
  have hG : G = switch (fun s => R s ^ 2) (c ^ 2 * b ^ 2 / a * q) := by
    refine Eq.trans (funext fun t => ?_) (switch_sq he hc hb ha q)
    have h : energyTime E' b a t = max (energyTime E b a t) q := by
      simp only [energyTime, E', div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr ha.le)]
      rw [mul_comm a q, mul_inv_cancel_right₀ ha.ne']
    rcases le_total q (energyTime E b a t) with ht | ht
    · simp only [G, gateTime, switch, h, max_eq_left ht]
    · exact (switch_zero hq (by linarith)).trans (switch_zero hq (by rw [h, max_eq_right ht]; linarith)).symm
  filter_upwards [hl.ae_differentiableAt_real, shellRadius_rate he hK' hc hb ha] with t ht hr
  have hpos : 0 < R t := (extendedRadius_floor hc hb ha hq E t).1.trans_le (extendedRadius_floor hc hb ha hq E t).2
  obtain ⟨hRdiff, hRrate⟩ := hr hpos
  have hg := switch_rate (by positivity : 0 < c ^ 2 * b ^ 2 / a * q) hH0 ht.hasDerivAt hHd
  have hv : |deriv (fun s => R s ^ 2) t| ≤ L := by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hl
  have h₁ : |deriv G t| ≤ 5 / 3 * H * (L / R t ^ 2) := by
    rw [hG]; exact (hg.2 (sq_pos_of_pos hpos)).trans (by gcongr)
  have h₂ : |deriv R t| / R t ≤ L / (2 * R t ^ 2) := hRrate
  exact ⟨hG.symm ▸ hg.1, hRdiff, h₁, h₂, (add_le_add h₁ h₂).trans_eq (by ring)⟩

end CriticalNS.Scale

namespace CriticalNS.Scheme

/-!
## Gap Rate

Energy difference quotient of the prior solution. Testing against the divergence-free field itself cancels transport pointwise via the cross product of velocity and vorticity, using directly the velocity bound and physical Laplacian mass.
-/

open Chart Rotations Damped
open scoped ContDiff

open Scale

variable {D ν r M b a : ℝ} {u X : Slice} {F : Residual}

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
  refine kinetic_rate (μ := boxVolume D⁻¹) hM hv hu hl ?_ s t
  filter_upwards [hf, hh] with t hf ⟨hH, hder, he⟩
  refine ⟨H t, hH, hder, ?_⟩
  let φ : SpatialTest := ⟨v t, (mem_projectedTests _).mpr ⟨hv t, hm t, hd t⟩⟩
  have heq : F t φ = (∫ x, ⟪v t x, H t x⟫ ∂boxVolume D⁻¹) -
      (√b)⁻¹ * (∫ x, ⟪v t x, physicalLaplace D (v t) x⟫ ∂boxVolume D⁻¹) := by
    have hs : SmoothSlice (physicalDiv D (outerTensor (v t) (v t))) :=
      (smooth_outerTensor (hv t) (hv t)).div.smul _
    have hz : boxPair D φ (lamb D (v t) (v t)) = 0 := by simp [boxPair, φ, lamb_orthogonal]
    rw [he φ, momentum, boxPair_add D φ (hH.sub ((smooth_physicalLaplace (hv t) _).smul _)) hs,
      boxPair_square hD φ (hv t) (hd t), hz, add_zero,
      boxPair_sub D φ hH ((smooth_physicalLaplace (hv t) _).smul _), boxPair_smul]; rfl
  have hF := forceNorm_bound hr hf φ (hu t)
  have hΔ' : |∫ x, ⟪v t x, physicalLaplace D (v t) x⟫ ∂boxVolume D⁻¹| ≤
      physicalL1 D (physicalLaplace D (v t)) * M := by
    simpa only [real_inner_comm (v t _)] using inner_le_top hD (smooth_physicalLaplace (hv t) D) (hu t)
  have h₁ : (√b)⁻¹ * physicalL1 D (physicalLaplace D (v t)) ≤ 1 := by
    rw [physicalL1_laplace hD, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hb), mul_one]; exact hΔ t
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), eq_add_of_sub_eq heq.symm]
  have hsum : |F t φ + (√b)⁻¹ * ∫ x, ⟪v t x, physicalLaplace D (v t) x⟫ ∂boxVolume D⁻¹| ≤
      r * M + (√b)⁻¹ * (physicalL1 D (physicalLaplace D (v t)) * M) := by
    calc _ ≤ |F t φ| + |(√b)⁻¹ * ∫ x, ⟪v t x, physicalLaplace D (v t) x⟫ ∂boxVolume D⁻¹| := abs_add_le _ _
      _ = |F t φ| + (√b)⁻¹ * |∫ x, ⟪v t x, physicalLaplace D (v t) x⟫ ∂boxVolume D⁻¹| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < (√b)⁻¹)]
      _ ≤ _ := by gcongr
  nlinarith

end CriticalNS.Scheme

namespace CriticalNS.Fourier

open Chart Radial Damped

/-!
## Mix Outer

Row divergence of the outer-region cutoff. The additional mass of the cutoff gradient is counted only across layers 3 through 7.
-/

section

open scoped ENNReal

variable {D R A : ℝ} {v z w : Slice} {s t : Set Torus} {χ : Torus → ℝ}

private theorem norm_physicalDiv_cutoff_advectiveStress (D : ℝ) (hχ : SmoothScalar χ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0)
    (x : Torus) :
    ‖physicalDiv D (cutoffTensor χ (advectiveStress v z)) x‖ ≤
      |χ x| * mixDerivative D v z x + 2 * ‖D⁻¹ • gradientX χ x‖ * mixValue v z x := by
  have hta : tensorApply (advectiveStress v z) (gradientX χ) x =
      ⟪z x, gradientX χ x⟫ • v x + ⟪v x, gradientX χ x⟫ • z x := by
    ext i
    change (∑ j, (v x i * z x j + z x i * v x j) * gradientX χ x j) =
      ⟪z x, gradientX χ x⟫ * v x i + ⟪v x, gradientX χ x⟫ * z x i
    simp only [Hill.inner_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [physicalDiv, tensorDiv_cutoff hχ (smooth_advectiveStress hv hz), Pi.smul_apply,
    smul_add, smul_comm D⁻¹ (χ x)]
  calc _ ≤ ‖χ x • physicalDiv D (advectiveStress v z) x‖ +
          ‖D⁻¹ • tensorApply (advectiveStress v z) (gradientX χ) x‖ := norm_add_le _ _
    _ ≤ _ := by
        gcongr
        · rw [norm_smul, Real.norm_eq_abs]; gcongr
          exact norm_physicalDiv_advectiveStress D hv hz hv₀ hz₀ x
        · rw [hta, norm_smul, norm_smul, mixValue]
          calc _ ≤ ‖D⁻¹‖ * (‖⟪z x, gradientX χ x⟫‖ * ‖v x‖ + ‖⟪v x, gradientX χ x⟫‖ * ‖z x‖) := by
                gcongr; exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
            _ ≤ ‖D⁻¹‖ * (‖z x‖ * ‖gradientX χ x‖ * ‖v x‖ + ‖v x‖ * ‖gradientX χ x‖ * ‖z x‖) := by
                gcongr <;> exact norm_inner_le_norm _ _
            _ = _ := by ring

variable [CriticalNS.Scale.Exponents]

private theorem gradientX_outerCut (n : ℕ) (hR : 0 < R) (hD : R ≤ D / 40) :
    gradientX (outerCut n D R) = -gradientX (layerCut n D R 3 7) := by
  have he : gradientX (fun _ => (1 : ℝ)) = 0 := by ext x i; simp [gradientX, partialX]
  exact (gradientX_sub (f := fun _ => (1 : ℝ)) contDiff_const
    (layerCut_smooth n hR hD (i := 3) (j := 7) (by norm_num) (by norm_num) (by norm_num))).trans
    (by rw [he, zero_sub])

private theorem outerCut_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D / 40) (x : Torus)
    (hx : D * flatDist x 0 ≤ layer n R 3) :
    outerCut n D R x = 0 ∧ gradientX (outerCut n D R) x = 0 := by
  have hd : 0 < D := by linarith
  have ha := (half_pos hR).trans_le (layer_range n hR (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)).1
  have h := cutoff_closed_inside (div_pos ha hd)
    (layerCut_smooth n hR hD (i := 3) (j := 7) (by norm_num) (by norm_num) (by norm_num))
    (fun y hy => layerCut_inside n hR hd (by norm_num) y hy.le) x ((le_div_iff₀' hd).mpr hx)
  rw [gradientX_outerCut n hR hD]; simp [outerCut, h.1, h.2]

@[expose] def mixInterior (n : ℕ) (D R : ℝ) : Set Torus := {x | D * flatDist x 0 ≤ layer n R 8}
@[expose] def mixExterior (n : ℕ) (D R : ℝ) : Set Torus := {x | layer n R 2 ≤ D * flatDist x 0}
private def mixAnnulus (n : ℕ) (D R : ℝ) : Set Torus :=
  {x | layer n R 3 < D * flatDist x 0 ∧ D * flatDist x 0 ≤ layer n R 7}

theorem measurable_mixInterior (n : ℕ) (D R : ℝ) : MeasurableSet (mixInterior n D R) :=
  (isClosed_le (continuous_const.mul (continuous_flatDist _)) continuous_const).measurableSet

private theorem measurable_mixExterior (n : ℕ) (D R : ℝ) : MeasurableSet (mixExterior n D R) :=
  (isClosed_le continuous_const (continuous_const.mul (continuous_flatDist _))).measurableSet

theorem mix_cover (n : ℕ) (D : ℝ) (hR : 0 < R) :
    (mixInterior n D R)ᶜ ⊆ mixExterior n D R :=
  fun _ hx => ((layer_strict n hR) (by norm_num : (2 : ℝ) < 8)).le.trans (le_of_not_ge hx)

private theorem outerCut_weight_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D / 40)
    (f : Torus → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Torus) :
    |outerCut n D R x| * f x ≤ (mixExterior n D R).indicator f x := by
  by_cases hx : x ∈ mixExterior n D R
  · rw [indicator_of_mem hx]
    have h : layerCut n D R 3 7 x ∈ Icc (0 : ℝ) 1 := cutoff_mem _ _ _ x
    exact mul_le_of_le_one_left (hf x) (by
      rw [outerCut, Pi.sub_apply, Pi.one_apply, abs_of_nonneg (sub_nonneg.mpr h.2)]; linarith [h.1])
  · rw [indicator_of_notMem hx, (outerCut_inside n hR hD x ((le_of_not_ge hx).trans
      ((layer_strict n hR) (by norm_num : (2 : ℝ) < 3)).le)).1, abs_zero, zero_mul]

private theorem stressNorm_outer (n : ℕ) (hR : 0 < R) (hD : R ≤ D / 40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) :
    stressNorm D (stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))) ≤ ENNReal.ofReal (2 * mixMass D (mixExterior n D R) v z) := by
  have hF := smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz)
  refine (stressResidual_stressNorm (by linarith : 0 < D) hF).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mixMass, ← integral_indicator (measurable_mixExterior n D R), ← integral_const_mul, tensorMass]
  refine integral_mono ((continuous_tensorValue hF).norm.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((integrable_mixValue D hv hz).indicator
      (measurable_mixExterior n D R)).const_mul 2) fun x => ?_
  dsimp only; rw [tensorValue_cutoff, norm_smul, Real.norm_eq_abs]
  have h2 := outerCut_weight_le n hR hD (mixValue v z) (mixValue_nonneg v z) x
  calc _ ≤ |outerCut n D R x| * (2 * mixValue v z x) := by
        gcongr; exact (norm_advectiveStress v z x).trans_eq (mul_assoc _ _ _)
    _ = 2 * (|outerCut n D R x| * mixValue v z x) := by ring
    _ ≤ _ := by gcongr

private theorem forceNorm_outer (n : ℕ) (hR : 0 < R) (hD : R ≤ D / 40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) :
    forceNorm (stressResidual D (smooth_cutoffTensor (smooth_outerCut n hR hD)
      (smooth_advectiveStress hv hz))) ≤ ENNReal.ofReal
        (mixSlope D (mixExterior n D R) v z +
          2 * (layerCutCost n 3 7 1 / R) * mixMass D (mixAnnulus n D R) v z) := by
  have hd : 0 < D := by linarith
  have hma : MeasurableSet (mixAnnulus n D R) :=
    ((isOpen_lt continuous_const (continuous_const.mul (continuous_flatDist _))).measurableSet).inter
      (isClosed_le (continuous_const.mul (continuous_flatDist _)) continuous_const).measurableSet
  have hF := smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz)
  have hA := (integrable_mixDerivative D hv hz).indicator (measurable_mixExterior n D R)
  have hB := ((integrable_mixValue D hv hz).indicator hma).const_mul (2 * (layerCutCost n 3 7 1 / R))
  refine (stressResidual_forceNorm D hF).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mixSlope, mixMass, ← integral_indicator (measurable_mixExterior n D R),
    ← integral_indicator hma, ← integral_const_mul, ← integral_add hA hB]
  refine integral_mono (smooth_integrable_finite (hF.div.smul D⁻¹)).norm (hA.add hB) fun x => ?_
  have h1 := outerCut_weight_le n hR hD (mixDerivative D v z) (mixDerivative_nonneg D v z) x
  have h2 : 2 * ‖D⁻¹ • gradientX (outerCut n D R) x‖ * mixValue v z x ≤
      2 * (layerCutCost n 3 7 1 / R) * (mixAnnulus n D R).indicator (mixValue v z) x := by
    by_cases hx : x ∈ mixAnnulus n D R
    · rw [indicator_of_mem hx, gradientX_outerCut n hR hD, Pi.neg_apply, smul_neg, norm_neg]
      have := layerCut_gradient n hR hD (i := 3) (j := 7) (by norm_num) (by norm_num) (by norm_num) x
      have := mixValue_nonneg v z x; gcongr
    · rw [indicator_of_notMem hx]
      have h0 : gradientX (outerCut n D R) x = 0 := by
        rcases le_or_gt (D * flatDist x 0) (layer n R 3) with h | h
        · exact (outerCut_inside n hR hD x h).2
        · rw [gradientX_outerCut n hR hD, Pi.neg_apply,
            gradientX_outside (layerCut_outside n hR hd (by norm_num : (3 : ℝ) < 7))
              ((div_lt_iff₀' hd).mpr (lt_of_not_ge fun hy => hx ⟨h, hy⟩)), neg_zero]
      simp [h0]
  exact (norm_physicalDiv_cutoff_advectiveStress D (smooth_outerCut n hR hD) hv hz hv₀ hz₀ x).trans (by gcongr)

end

/-!
## Advection Bounds

Two independent routes for the interaction commutator: small bands cancel on the inner ball, while large bands are estimated directly on the whole space.
The frequency threshold between the two routes is left free here for later parameter optimization.
-/

section

variable [CriticalNS.Scale.Exponents]
open Rotations CriticalNS.Scheme
open scoped ENNReal

variable {D R a b : ℝ} {G : Residual} {v z w : Slice}

theorem activeForce_pos (n : ℕ) : 0 < layerForceCost n 13 17 :=
  layerForceCost_pos n (by norm_num) (by norm_num) (by norm_num)

theorem activeStress_pos (n : ℕ) : 0 < layerStressCost n 13 17 :=
  layerStressCost_pos n (by norm_num) (by norm_num) (by norm_num)

theorem forceNorm_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hG : forceNorm G ≤ ENNReal.ofReal a) :
    forceNorm (activeLayer n hR hD G) ≤ ENNReal.ofReal (layerForceCost n 13 17 * a) := by
  rw [ENNReal.ofReal_mul (activeForce_pos n).le]
  exact (forceNorm_layerLocalize n hR hD (i := 13) (j := 17)
    (by norm_num) (by norm_num) (by norm_num) G).trans (by gcongr)

theorem stressNorm_activeLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (he : EquivariantResidual G) (hG : stressNorm D G ≤ ENNReal.ofReal a) :
    stressNorm D (activeLayer n hR hD G) ≤ ENNReal.ofReal (layerStressCost n 13 17 * a) := by
  rw [ENNReal.ofReal_mul (activeStress_pos n).le]
  exact (stressNorm_layerLocalize n hR hD (i := 13) (j := 17)
    (by norm_num) (by norm_num) (by norm_num) he).trans (by gcongr)

theorem advection_large_stress (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) :
    stressNorm D (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (2 * (mixMass D univ v w + layerStressCost n 13 17 * mixMass D univ v z)) := by
  have hd : 0 < D := by linarith
  have := activeStress_pos n; have := mixMass_nonneg D univ v w; have := mixMass_nonneg D univ v z
  have he := (equivariant_advectiveStress hev hez).residual hd (smooth_advectiveStress hv hz)
  refine (dual_sub (by positivity) (by positivity) (stressNorm_advectiveStress hd hv hw)
    (stressNorm_activeLayer n hR hD he (stressNorm_advectiveStress hd hv hz))).trans_eq ?_
  congr 1; ring

theorem advection_large_force (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D univ v w + layerForceCost n 13 17 * mixSlope D univ v z) := by
  have := activeForce_pos n; have := mixSlope_nonneg D univ v w; have := mixSlope_nonneg D univ v z
  exact dual_sub (by positivity) (by positivity) (forceNorm_advectiveStress D hv hw hv₀ hw₀)
    (forceNorm_activeLayer n hR hD (forceNorm_advectiveStress D hv hz hv₀ hz₀))

theorem advection_small_stress (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hev : Equivariant v) (hez : Equivariant z) :
    let I := mixInterior n D R
    let J := mixExterior n D R
    stressNorm D (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (2 * mixMass D I v (w-z) +
        2 * (mixMass D J v w + (2 + layerStressCost n 13 17) * mixMass D J v z)) := by
  intro I J
  have hd : 0 < D := by linarith
  have := activeStress_pos n; have := mixMass_nonneg D univ v (w - z); have := mixMass_nonneg D J v z
  have he := ((equivariant_advectiveStress hev hez).cutoff (outerCut_act n D R)).residual hd
    (smooth_cutoffTensor (smooth_outerCut n hR hD) (smooth_advectiveStress hv hz))
  have houter := stressNorm_outer n hR hD hv hz
  rw [advectionCommutator_split]
  refine (dual_add (by positivity) (by positivity) (stressNorm_advectiveStress hd hv (hw.sub hz))
    (dual_sub (by positivity) (by positivity) houter (stressNorm_activeLayer n hR hD he houter))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  linarith [mixMass_diff D hv hz hw (measurable_mixInterior n D R) (mix_cover n D hR)]

theorem advection_small_force (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hv₀ : divergenceX v = 0) (hz₀ : divergenceX z = 0) (hw₀ : divergenceX w = 0) :
    let I := mixInterior n D R
    let J := mixExterior n D R
    forceNorm (advectionCommutator n hR hD hv hz hw) ≤ ENNReal.ofReal
      (mixSlope D I v (w-z) + mixSlope D J v w + (2 + layerForceCost n 13 17) * mixSlope D J v z +
        2 * (1 + layerForceCost n 13 17) * (layerCutCost n 3 7 1/R) * mixMass D J v z) := by
  intro I J
  have h₀ : divergenceX (w - z) = 0 := by rw [divergenceX_sub hw hz, hw₀, hz₀]; ext; exact sub_zero 0
  have := activeForce_pos n; have := layerCutCost_nonneg n (by norm_num : (3 : ℝ) < 7) 1
  have := mixMass_nonneg D (mixAnnulus n D R) v z
  have := mixSlope_nonneg D J v z; have := mixSlope_nonneg D univ v (w - z)
  have houter := forceNorm_outer n hR hD hv hz hv₀ hz₀
  rw [advectionCommutator_split]
  refine (dual_add (by positivity) (by positivity) (forceNorm_advectiveStress D hv (hw.sub hz) hv₀ h₀)
    (dual_sub (by positivity) (by positivity) houter (forceNorm_activeLayer n hR hD houter))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hdiff := mixSlope_diff D hv hz hw (measurable_mixInterior n D R) (mix_cover n D hR)
  have hmono : mixMass D (mixAnnulus n D R) v z ≤ mixMass D J v z :=
    setIntegral_mono_set (integrable_mixValue D hv hz).integrableOn (.of_forall (mixValue_nonneg _ _))
      (.of_forall fun _ hx => ((layer_strict n hR) (by norm_num : (2 : ℝ) < 3)).le.trans hx.1.le)
  have hscale : (1 + layerForceCost n 13 17) * (2 * (layerCutCost n 3 7 1 / R) * mixMass D (mixAnnulus n D R) v z) ≤
      (1 + layerForceCost n 13 17) * (2 * (layerCutCost n 3 7 1 / R) * mixMass D J v z) := by gcongr
  linarith

end

/-!
## Mix Local

Substitute local L¹ and pointwise bounds into the mixed product, keeping separately the costs when the gradient falls on each factor.
-/

section

variable {D R M H U G : ℝ} {v z : Slice} {s : Set Torus}

private theorem mix_of_bounds (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    {t : Set Torus} (hs : MeasurableSet s) (hst : s ⊆ t)
    (hM : (∫ x in t, ‖v x‖ ∂boxVolume D⁻¹) ≤ M)
    (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x ∈ s, ‖z x‖ ≤ U) (hg : ∀ x ∈ s, ‖spatialGradient D z x‖ ≤ G) :
    mixMass D s v z ≤ M * U ∧ mixSlope D s v z ≤ M * G + H * U := by
  have h₀ : Integrable (fun x => ‖v x‖) (boxVolume D⁻¹) := (smooth_integrable_finite hv).norm
  have h₁ : Integrable (fun x => ‖spatialGradient D v x‖) (boxVolume D⁻¹) :=
    (continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hM' : (∫ x in s, ‖v x‖ ∂boxVolume D⁻¹) ≤ M :=
    (setIntegral_mono_set h₀.integrableOn (.of_forall fun _ => norm_nonneg _) (.of_forall hst)).trans hM
  have hH' : (∫ x in s, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H :=
    (setIntegral_le_integral h₁ (.of_forall fun _ => norm_nonneg _)).trans hH
  refine ⟨?_, ?_⟩
  · calc mixMass D s v z ≤ ∫ x in s, ‖v x‖ * U ∂boxVolume D⁻¹ :=
          setIntegral_mono_on (integrable_mixValue D hv hz).integrableOn (h₀.integrableOn.mul_const U) hs
            fun x hx => by dsimp [mixValue]; have := hu x hx; gcongr
      _ = (∫ x in s, ‖v x‖ ∂boxVolume D⁻¹) * U := integral_mul_const _ _
      _ ≤ M * U := by gcongr
  · calc mixSlope D s v z ≤ ∫ x in s, (‖v x‖ * G + ‖spatialGradient D v x‖ * U) ∂boxVolume D⁻¹ :=
          setIntegral_mono_on (integrable_mixDerivative D hv hz).integrableOn
            ((h₀.integrableOn.mul_const G).add (h₁.integrableOn.mul_const U)) hs fun x hx => by
              dsimp [mixDerivative]; have := hg x hx; have := hu x hx; rw [mul_comm ‖z x‖]; gcongr
      _ = (∫ x in s, ‖v x‖ ∂boxVolume D⁻¹) * G +
            (∫ x in s, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) * U := by
          rw [integral_add (h₀.integrableOn.mul_const G) (h₁.integrableOn.mul_const U),
            integral_mul_const, integral_mul_const]
      _ ≤ M * G + H * U := by gcongr

section
variable [CriticalNS.Scale.Exponents]

theorem mix_inner (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : (∫ x in {x | flatDist x 0 ≤ R/D}, ‖v x‖ ∂boxVolume D⁻¹) ≤ M)
    (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x, D * flatDist x 0 ≤ layer n R 8 → ‖z x‖ ≤ U)
    (hg : ∀ x, D * flatDist x 0 ≤ layer n R 8 → ‖spatialGradient D z x‖ ≤ G) :
    mixMass D (mixInterior n D R) v z ≤ M * U ∧
      mixSlope D (mixInterior n D R) v z ≤ M * G + H * U :=
  mix_of_bounds D hv hz (measurable_mixInterior n D R)
    (fun _ (hx : D * flatDist _ 0 ≤ layer n R 8) => (le_div_iff₀' hD).mpr (hx.trans
      (by linarith [(layer_range n hR (by norm_num : (0 : ℝ) ≤ 8) (by norm_num)).2])))
    hM hH hU hG hu hg

theorem mix_outer (n : ℕ) (hD : 0 < D) (R : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : physicalL1 D z ≤ M) (hH : (∫ x, ‖spatialGradient D z x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x, layer n R 2 ≤ D * flatDist x 0 → ‖v x‖ ≤ U)
    (hg : ∀ x, layer n R 2 ≤ D * flatDist x 0 → ‖spatialGradient D v x‖ ≤ G) :
    mixMass D (mixExterior n D R) v z ≤ M * U ∧
      mixSlope D (mixExterior n D R) v z ≤ M * G + H * U := by
  rw [show mixMass D (mixExterior n D R) v z = mixMass D (mixExterior n D R) z v by simp only [mixMass, mixValue, mul_comm],
    show mixSlope D (mixExterior n D R) v z = mixSlope D (mixExterior n D R) z v by simp only [mixSlope, mixDerivative, add_comm]]
  rw [physicalL1_boxVolume hD, ← setIntegral_univ] at hM
  exact mix_of_bounds D hz hv (measurable_mixExterior n D R) (subset_univ _) hM hH hU hG hu hg

end

theorem mix_large (hD : 0 < D) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : physicalL1 D v ≤ M) (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hu : ∀ x, ‖z x‖ ≤ U) (hg : ∀ x, ‖spatialGradient D z x‖ ≤ G) :
    mixMass D univ v z ≤ M * U ∧ mixSlope D univ v z ≤ M * G + H * U := by
  rw [physicalL1_boxVolume hD, ← setIntegral_univ] at hM
  exact mix_of_bounds D hv hz .univ subset_rfl hM hH ((norm_nonneg _).trans (hu 0))
    ((norm_nonneg _).trans (hg 0)) (fun x _ => hu x) (fun x _ => hg x)

end

end CriticalNS.Fourier
