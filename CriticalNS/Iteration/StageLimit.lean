module

public import CriticalNS.Iteration.DampedBudgets
public import CriticalNS.Iteration.EnergySwitches
public import CriticalNS.Iteration.GlobalTraces
public import CriticalNS.Iteration.GridAdvance
public import CriticalNS.Iteration.PriorAnchors
public import CriticalNS.Iteration.WaveEquations
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Regimes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prior Orbit Histories, Inductive Stage Iteration, and Weak Space-Time Closure

Monograph chapter `CriticalNS.Iteration.StageLimit` consolidating 9 topological layer sections.
-/

public section
noncomputable section

section Shard_PriorHistory

/-! Prior-generation history stores only realized velocity increments and their decompositions. At each step, fields in current units are recovered from this finite sum. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}

@[expose] def increment (d g Q : ℝ) (N j : ℕ) (w : SavedWave) (Z : Velocity) :=
  restoreVelocity (pace.B N j) (pace.L d g N j) (Z + w.wave Q (pace.B N j) (pace.L d g N j))

structure History (w : Fin n → SavedWave) (Z : Fin n → Velocity) (Q d g : ℝ)
    (N : ℕ) (V : Velocity) : Prop where
  valid : Valid pace w Q d g N
  good : ∀ j : Fin n, GoodCorrection (1/pace.L d g N j) (Z j)
  sum : V = ∑ j : Fin n, increment pace d g Q N j (w j) (Z j)

theorem empty (Q d g : ℝ) (N : ℕ) :
    History pace (n := 0) Fin.elim0 Fin.elim0 Q d g N 0 := by
  exact ⟨fun j => j.elim0,fun j => j.elim0,by simp⟩

private theorem History.next {pace : Pace} (h : History pace w Z Q d g N V) {W : SavedWave} {Y V' : Velocity}
    (hw : W.Valid Q (pace.B N n) (pace.L d g N n)) (hy : GoodCorrection (1/pace.L d g N n) Y)
    (hv : V' = V + increment pace d g Q N n W Y) :
    History pace (Fin.snoc w W) (Fin.snoc Z Y) Q d g N V' := by
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hw
    · simpa using h.valid i
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hy
    · simpa using h.good i
  · rw [hv,h.sum,Fin.sum_univ_castSucc]
    simp

private theorem History.split {pace : Pace} (h : History pace w Z Q d g N V) (hd : 0 < d) (t : ℝ) :
    rescaledVelocity (pace.B N n) (pace.L d g N n) V t =
      drift pace w Z Q d g N t + smallField pace w Q d g N t := by
  have hu (j : Fin n) :
      rescaledVelocity (pace.B N n) (pace.L d g N n) (increment pace d g Q N j (w j) (Z j)) t =
        pullOld pace d g N n j (Z j) t + factor pace d g N n j •
          (w j).wave Q (pace.B N j) (pace.L d g N j) (ratio pace d g N n j*t) := by
    rw [increment,rescale_restore (pace := pace)]
    exact smul_add _ _ _
  rw [h.sum,drift,add_assoc,← wave_split (pace := pace) w Q hd g N t,corrections,← Finset.sum_add_distrib]
  simp only [rescaledVelocity,Finset.sum_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => hu j)

end Prior
namespace Prior
variable {w : Fin n → SavedWave} {Z : Fin n → Velocity} {V : Velocity}

@[expose] def velocityCost (Q : ℝ) := 1 + SavedWave.peakCost Q

private theorem velocityCost_pos (Q : ℝ) : 0 < velocityCost Q :=
  add_pos one_pos (SavedWave.peakCost_pos Q)

private theorem correction_peak {Y : Velocity} (h : GoodCorrection (1/l) Y)
    (hb : 1 ≤ b) (hl : 0 < l) (t : ℝ) (x : Torus) :
    ‖restoreVelocity b l Y t x‖ ≤ U b l ∧ U b l ≤ b^2/l := by
  have hb₀ := zero_lt_one.trans_le hb
  have hu := U_pos hb₀ hl
  constructor
  · rw [restoreVelocity,pullVelocity,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hu]
    exact mul_le_of_le_one_right hu.le (h.top _ _)
  · rw [← U_peak hb₀ l,τ_rpow hb₀,Real.rpow_neg hb₀.le,inv_inv]
    exact le_mul_of_one_le_right hu.le (Real.one_le_rpow hb (by norm_num))

private theorem increment_top {W : SavedWave} {Y : Velocity} (hd : 0 < d)
    (hw : W.Valid Q (pace.B N n) (pace.L d g N n)) (hy : GoodCorrection (1/pace.L d g N n) Y)
    (t : ℝ) (x : Torus) :
    ‖increment pace d g Q N n W Y t x‖ ≤ velocityCost Q * pace.peakLevel d g N n := by
  have hl := pace.L_pos hd g N n
  have hc := correction_peak hy (pace.B_ge_one N n) hl t x
  rw [increment,restore_add,Pi.add_apply,Pi.add_apply,velocityCost,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add (hc.1.trans hc.2)
    (hw.restored_top (pace.B_pos _ _) hl t x))

private theorem History.top_precise {pace : Pace} (h : History pace w Z Q d g N V) (hd : 0 < d) (hg : 0 ≤ g)
    (t : ℝ) (x : Torus) :
    ‖V t x‖ ≤ velocityCost Q * (pace.peakLevel d g N n - pace.peakLevel d g N 0) := by
  rw [h.sum,Finset.sum_apply,Finset.sum_apply,
    ← Finset.sum_range_sub (pace.peakLevel d g N) n,
    ← Fin.sum_univ_eq_sum_range (fun i => pace.peakLevel d g N (i+1) - pace.peakLevel d g N i),
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum (fun i _ =>
    (increment_top (pace := pace) hd (h.valid i) (h.good i) t x).trans
      (mul_le_mul_of_nonneg_left ?_ (velocityCost_pos Q).le))
  linarith [pace.peakLevel_growth hd hg N i]

theorem History.top {pace : Pace} (h : History pace w Z Q d g N V) (hd : 0 < d) (hg : 0 ≤ g)
    (t : ℝ) (x : Torus) :
    ‖V t x‖ ≤ velocityCost Q * pace.peakLevel d g N n :=
  (h.top_precise hd hg t x).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (pace.peakLevel_pos hd _ _ _).le) (velocityCost_pos _).le)

end Prior

end CriticalNS.Scheme

end Shard_PriorHistory

section Shard_PriorMotion

/-! Select new centers simultaneously within the drift determined by the realized history. Drift constants are independent of band, option, generation, and time. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
variable {ι : Type} {z : ↥J → OptionSpace ι} {e G E : ℝ → ℝ}
    {D a c ℓ M : ℝ} {u : ι → ℝ} {V : Velocity} {w : Fin n → SavedWave}


namespace Prior

private theorem eventual_motion {K : ℝ≥0} (hE : LipEnergy E) (hK : LipschitzWith K E)
    (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40) (hd : 0 < d) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
      {u : ι → ℝ} {ℓ : ℝ} {W Y : Velocity} {A : ℝ → Residual}
      {w : Fin n → SavedWave} {Z : Fin n → Velocity},
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      LocatedInput n E c a W Y →
      PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) A →
      History pace w Z Q d γ₁ N (projectVelocity W) →
      (∀ k, 0 < u k) →
      (∀ i : ↥J, (1/l) * flatDist (anchor (z i).1) 0 ≤
        layer n (shellRadius E c b a (midpoint b i)) 7) →
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ →
      ∃ X, Motion pace w d γ₁ N Q u (η b γ₁) (energyAt E b a)
        (gapAt E (projectVelocity W) b a) z (drift pace w Z Q d γ₁ N) ℓ X := by
  have hF := (add_pos one_pos (wideValue_pos Q)).le
  filter_upwards [eventual_ideal_grid (pace := pace) hd γ₁_pos.le Q,eventual_grid_drift (pace := pace) hF,
    pace.eventually_η_small γ₁_pos, pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_fifteenth])]
    with N hplace hmove hη he
  intro n ι J z u ℓ W Y A w Z b l a h hp history hu hbase hℓ hℓ'
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hl := pace.L_pos hd γ₁ N n
  have hg (s) := (gapAt_mem (b := b) ha hp.energy_gap s).2.1
  have hg₀ := h.gap_rate hp hb hl (pace.B_mul_L d γ₁ N n) (velocityCost_pos Q).le
    (hη n) (pace.ρ_pos N n).le (pace.ρ_le_one N n) hK.continuous (he n)
    (history.top hd γ₁_pos.le)
  have hA := gridAmplitude_uniform hb ha hu (hη n) hp.energy_gap (he n) hg₀ Q z
  have hB := anchor_bound hE hc hsmall hb ha (pace.B_mul_L d γ₁ N n) hl hbase
  have h₀ := hplace n w history.valid z hu (η_pos hb γ₁) hg
    (fun i => (hA i).continuous.continuousOn) hB hℓ hℓ'
  obtain ⟨ht,hs,_,hf,hh⟩ := drift_good (pace := pace) history.valid history.good hd γ₁_pos.le
  exact h₀.flow hd (fun i => (hA i).continuous.continuousOn) ht (fun t => (hs t).1)
    hf hh (hmove n)

end Prior

end CriticalNS.Scheme

end Shard_PriorMotion

section Shard_IterateData

/-! Inductive state records only the preimage, remainder, and generation history actually read at the next step. Integral bounds and peak lower bounds of increments are verified between states. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace Prior
open scoped NNReal ENNReal
variable {n N : ℕ} {E : ℝ → ℝ} {c T p κ ρ₀ d Q : ℝ} {K : ℝ≥0}

structure Stage (E : ℝ → ℝ) (c : ℝ) (N n : ℕ) where
  W : Velocity
  Y : Velocity
  A : ℝ → Residual
  waves : Fin n → SavedWave
  corr : Fin n → Velocity
  located : LocatedInput n E c (pace.δ (1+supEnergy E) γ₁ N n) W Y
  physical : PhysicalBounds E (pace.B N n) (pace.δ (1+supEnergy E) γ₁ N n) (pace.ρ N n)
    (projectVelocity W) (projectVelocity Y) A
  history : History pace waves corr 2 (1+supEnergy E) γ₁ N (projectVelocity W)

@[expose] def Stage.velocity {pace : Pace} (s : Stage pace E c N n) := projectVelocity s.W

@[expose] def Stage.initial (hE : LipEnergy E) (c : ℝ) (N : ℕ) : Stage pace E c N 0 where
  W := 0
  Y := 0
  A := 0
  waves := Fin.elim0
  corr := Fin.elim0
  located := LocatedInput.zero _ _ _ _
  physical := by rw [pace.δ_zero]; exact PhysicalBounds.initial hE (pace.B_pos _ _) _
  history := by
    rw [show projectVelocity 0 = 0 from funext fun _ => leray_null]
    exact Prior.empty pace _ _ _ _

theorem Stage.initial_velocity (hE : LipEnergy E) (c : ℝ) (N : ℕ) :
    (initial pace hE c N).velocity = 0 :=
  funext fun _ => leray_null

theorem Stage.top {pace : Pace} (hE : LipEnergy E) (s : Stage pace E c N n) (t : ℝ) (x : Torus) :
    ‖s.velocity t x‖ ≤ velocityCost 2 * pace.peakLevel (1+supEnergy E) γ₁ N n :=
  s.history.top (start_pos hE) γ₁_pos.le t x

private theorem window_order {b a : ℝ} (hT : 0 ≤ T) (hb : 0 < b) (ha : 0 < a) :
    -gridEnd b (T / spacing b a) ≤ gridEnd b (T / spacing b a) := by
  have := div_nonneg hT (spacing_pos hb ha).le
  have := τ_pos hb
  unfold gridEnd
  exact neg_le_self (by positivity)

private theorem grid_kernel {b : ℝ} (hb : 0 < b) :
    ∃ W : Hill.Kernel, W.rOut ≤ 1/b^4 ∧
      ∀ g y, W.normed volume (rotate g y) = W.normed volume y := by
  have hk : 0 < 1/b^4 := by positivity
  exact ⟨Hill.bump hk,le_rfl,fun g => bump_normed_isometry hk (rotate g)⟩

end CriticalNS.Scheme

end Shard_IterateData

section Shard_IterateSeries

/-! Iterate single-step existence into a single sequence of increments. Finite partial sums satisfy the energy, zero-mean, and curl-support conditions simultaneously. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace Prior
open scoped NNReal ENNReal
variable {n N : ℕ} {E : ℝ → ℝ} {c T p κ ρ₀ d Q : ℝ} {K : ℝ≥0}

theorem series_of_stage_step (hE : LipEnergy E) {P : ℕ → Velocity → Prop}
    (hstep : ∀ n : ℕ, ∀ s : Stage pace E c N n,
      ∃ (s' : Stage pace E c N (n+1)) (u : Velocity), s'.velocity = s.velocity + u ∧ P n u) :
    ∃ w : ℕ → Velocity, (∀ n, P n (w n)) ∧
      ∀ n, ∃ s : Stage pace E c N n, approx w n = s.velocity := by
  choose nextStage inc he hp using hstep
  let s : ∀ n, Stage pace E c N n := Nat.rec (motive := Stage pace E c N) (Stage.initial pace hE c N) nextStage
  let w := fun n => inc n (s n)
  refine ⟨w,fun n => hp n (s n),fun n => ⟨s n,?_⟩⟩
  induction n with
  | zero => exact (approx_zero w).trans (Stage.initial_velocity pace hE c N).symm
  | succ n ih =>
    rw [approx_succ,ih]
    exact (he n (s n)).symm

theorem Stage.gap_bound {pace : Pace} (s : Stage pace E c N n) (hE : LipEnergy E) (t : ℝ) :
    0 ≤ E t - energy s.velocity t ∧
      E t - energy s.velocity t ≤ 10 * pace.δ (1+supEnergy E) γ₁ N n := by
  obtain ⟨_,hi,hl⟩ := s.physical.energy_gap t
  exact ⟨(le_min (hE.nonneg t) (pace.δ_pos (start_pos hE) γ₁ N n).le).trans hi,hl⟩

theorem Stage.mean_zero {pace : Pace} (s : Stage pace E c N n) : MeanZero s.velocity :=
  fun t => integral_leray (s.located.trace.smooth t)

theorem Stage.localized {pace : Pace} (s : Stage pace E c N n) (hc : 0 < c) (t : ℝ) :
    CurlOff {x | flatDist x 0 ≤ 3 / 4 * (c * √(E t))} (s.velocity t) := by
  apply (curlOff_leray_iff (s.located.trace.smooth t) _).mpr
  apply curlOff_of_compact
  intro x hx
  apply s.located.outside t x
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (beta_mem n).2.le (by positivity)).trans_lt
    (lt_of_not_ge hx)

end CriticalNS.Scheme

end Shard_IterateSeries

section Shard_IterateStep

/-! Uniform base-frequency selection across all stages: each inductive step constructs
the velocity perturbation, transported orbits, energy profile, and next-stage state
from a single synchronized grid choice. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace Prior
open scoped NNReal ENNReal
variable {n N : ℕ} {E : ℝ → ℝ} {c T p κ ρ₀ d Q : ℝ} {K : ℝ≥0}

theorem eventual_stage_step (hE : LipEnergy E) (hK : LipschitzWith K E)
    (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hp : 0 < p) (hκ : 2*p ≤ κ) (hκ' : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ s : Stage pace E c N n,
      ∃ (s' : Stage pace E c N (n+1)) (u : Velocity), s'.velocity = s.velocity + u ∧
        StepPeak pace (1+supEnergy E) N n E u ∧
        IncrementBounds (gridIncrementCost 2 (1+supEnergy E)
          (amplitudePrice (velocityCost 2)) hκ') (pace.B N n) (pace.L (1+supEnergy E) γ₁ N n) (m N n) u := by
  let d := 1+supEnergy E
  have hd := start_pos hE
  have hC := (velocityCost_pos 2).le
  have hF := (add_pos one_pos (wideValue_pos 2)).le
  have hH := (add_pos one_pos (wideGradient_pos 2)).le
  have hκ₀ : 0 < κ := (by positivity : 0 < 2*p).trans_le hκ
  filter_upwards [eventual_input_grid (pace := pace) hE hd hc hsmall hT hbound hC hp hκ hκ' hρ,
    eventual_grid_increment (pace := pace) hE hc hsmall hT hbound (amplitudePrice_nonneg hC) hp hκ₀ hκ',
    eventual_grid_peak (pace := pace) hd 2 hbound,eventual_motion (pace := pace) hE hK hc hsmall hd 2,
    eventual_grid_corrected (pace := pace) hE hK hc hsmall hT hbound hC hF hH hp hκ₀ hκ' hρ]
    with N hgrid hinc hpeak hflow hstep
  intro n s
  let ctx : Pace.StepContext pace d γ₁ γ₂ N n := ⟨hd⟩
  let r := gridEnd ctx.b (T / spacing ctx.b ctx.a)
  have hab : -r ≤ r := window_order hT ctx.b_pos ctx.a_pos
  have hwin : Icc (-r) r ⊆ Icc (-r) r := Subset.rfl
  obtain ⟨k,j,hj,hk,hℓ,hℓ',h₁,h₂,h₃,hoptions⟩ := hgrid n
  let d₀ := wavelength ctx.D j
  have hd₀ : 0 < d₀ := zero_lt_one.trans_le h₁
  have hw : η ctx.b γ₂ ≤ wavelength d₀ (k-j) := hℓ.trans_eq h₃.symm
  obtain ⟨z,hz,hbase,F',_,heF,_,hf,hs,R,S,B₀,Z,hS,heR,heZ⟩ :=
    hoptions s.located s.physical (s.top hE) (-r) r hwin
  obtain ⟨X,hX⟩ := hflow n s.located s.physical s.history (gridBand_pos hd₀ (k-j))
    hbase hℓ hℓ'.le
  obtain ⟨K₀,hk₀,hrot⟩ := grid_kernel ctx.b_pos
  obtain ⟨_,hV,h₀,h₁',h₂'⟩ := drift_good (pace := pace) s.history.valid s.history.good hd γ₁_pos.le
  obtain ⟨h',g',hu,hvalid,hproj,hM,hZ,hgood⟩ :=
    hstep n k (k-j) d₀ (-r) r hℓ hℓ' hd₀ hw hab hwin s.located s.physical
      (s.top hE) hz hbase heF hf hs hk₀ hrot hV h₀ h₁' h₂' s.history.valid
      (s.history.split hd) hX Z hS (fun t ht => (heR t ht).1) heZ
  have hi := hinc n k (-r) r hℓ hℓ'.le hwin Z hvalid hproj hM.trace hZ.trace
  have hx := hpeak n (k-j) s.physical.energy_gap hk₀ hvalid hX.separated hgood
  rw [hproj] at hu hi
  have hnext := s.history.next hvalid hgood hu
  exact ⟨⟨_,_,_,_,_,h',g',hnext⟩,_,hu,hx,hi⟩

end CriticalNS.Scheme

end Shard_IterateStep

section Shard_DampedStageTest

/-!
# Solenoidal Testing and Compact-Support Time Integration for Inductive Stages

Residual errors are charged strictly to the measure of the compact time support `K`.
An enclosing interval is chosen solely to apply the fundamental theorem of calculus
to absolutely continuous time pairings, allowing `K` to be empty.
-/

namespace CriticalNS.Scheme

variable (pace : Pace)

open CriticalNS.Fourier Damped MeasureTheory Set Filter
open scoped Topology ContDiff

variable {E : ℝ → ℝ} {c : ℝ} {N n : ℕ} {K : Set ℝ} {f g : ℝ → ℝ} {D : ℝ}

section StageTests
variable [CriticalNS.Scale.Exponents]

private theorem Stage.localL2 {pace : Pace} (s : Stage pace E c N n) : LocalL2 univ s.velocity := by
  have hc : Continuous (Function.uncurry s.velocity) := s.located.trace.leray.continuous
  refine ⟨hc.aestronglyMeasurable,fun K hK _ => ?_⟩
  rw [timeSpace,Measure.restrict_prod_eq_prod_univ]
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (ContinuousOn.integrableOn_compact (hK.prod isCompact_univ) (hc.norm.pow 2).continuousOn)

theorem Stage.div {pace : Pace} (s : Stage pace E c N n) {ψ : ℝ → Torus → ℝ} (hψ : Test univ ψ) :
    (∫ z, divPair s.velocity ψ z ∂timeSpace univ) = 0 := by
  rw [timeSpace,integral_prod _ (s.localL2.integrable_divPair hψ)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  have hs : SmoothScalar (ψ t) :=
    hψ.smooth.comp (g := fun z : ℝ × (Axis → ℝ) => ψ z.1 (project z.2))
      (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)
  exact solenoidal_spatial_test (s.located.trace.leray.smooth t)
    (divergenceX_leray (s.located.trace.smooth t)) hs

end StageTests

private theorem compact_derivative_zero (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hK : IsCompact K) (hf₀ : ∀ t ∉ K, f t = 0) :
    (∀ t ∉ K, deriv f t = 0) ∧ Integrable (deriv f) ∧ (∫ t, deriv f t) = 0 := by
  have hd (t : ℝ) (ht : t ∉ K) : deriv f t = 0 := by
    have he : f =ᶠ[𝓝 t] (fun _ => 0) :=
      (hK.isClosed.isOpen_compl.eventually_mem ht).mono fun y hy => hf₀ y hy
    rw [he.deriv_eq,deriv_const]
  obtain ⟨a,ha⟩ := hK.bddBelow
  obtain ⟨b,hb⟩ := hK.bddAbove
  let l := a-1
  let r := max a b+1
  have hl : l < a := sub_lt_self _ zero_lt_one
  have hr : b < r := (le_max_right a b).trans_lt (lt_add_one _)
  have hlr : l ≤ r := hl.le.trans ((le_max_left a b).trans (lt_add_one _).le)
  have h₀ : l ∉ K := fun h => hl.not_ge (ha h)
  have h₁ : r ∉ K := fun h => hr.not_ge (hb h)
  have h₂ : K ⊆ Ioc l r := fun _ h => ⟨hl.trans_le (ha h),(hb h).trans hr.le⟩
  have h₃ (t : ℝ) (ht : t ∉ Ioc l r) := hd t (fun h => ht (h₂ h))
  have hs : Function.support (deriv f) ⊆ Ioc l r :=
    fun t ht => by_contra fun h => ht (h₃ t h)
  refine ⟨hd,(integrableOn_iff_integrable_of_support_subset hs).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp
      (hf l r).intervalIntegrable_deriv),?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h₃,
    ← intervalIntegral.integral_of_le hlr,(hf l r).integral_deriv_eq_sub,
    hf₀ r h₁,hf₀ l h₀,sub_zero]

private theorem compact_derivative_error (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hg : Integrable g) (hK : IsCompact K) (hf₀ : ∀ t ∉ K, f t = 0) (hg₀ : ∀ t ∉ K, g t = 0)
    (hD : ∀ᵐ t, |deriv f t - g t| ≤ D) :
    |∫ t, g t| ≤ volume.real K * D := by
  obtain ⟨hd,hi,hz⟩ := compact_derivative_zero hf hK hf₀
  have ht : ∀ᵐ t ∂volume.restrict K, ‖deriv f t - g t‖ ≤ D := by
    simpa only [Real.norm_eq_abs] using (ae_restrict_of_ae (s := K) hD)
  have he (t : ℝ) (ht : t ∉ K) : deriv f t - g t = 0 := by rw [hd t ht,hg₀ t ht,sub_zero]
  have h := norm_setIntegral_le_of_norm_le_const_ae hK.measure_lt_top ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,integral_sub hi hg,hz,zero_sub,
    norm_neg,Real.norm_eq_abs,mul_comm] at h
  exact h

end CriticalNS.Scheme

end Shard_DampedStageTest

section Shard_WeakTimeTest

/-! Time pairing for space-time weak formulations: difference quotients rely solely on
time Lipschitz continuity and the first time derivative of test fields. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal RealInnerProductSpace
variable {V H φ : Velocity} {a b t M : ℝ} {ψ : ℝ → Torus → ℝ}
    {E : ℝ → ℝ} {c : ℝ} {N n : ℕ}

omit [Exponents] in
private theorem time_section_diff (h : Test univ ψ) (x : Torus) :
    Differentiable ℝ (fun t => ψ t x) := by
  obtain ⟨y,rfl⟩ := project_surjective x
  exact (h.smooth.comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable (by simp)

omit [Exponents] in
private theorem time_section_bound (h : Test univ ψ) :
    ∃ M : ℝ≥0, ∀ t x, ‖ψ t x‖ ≤ M := by
  obtain ⟨L,hL⟩ := h.compact.exists_bound_of_continuous h.continuous
  exact ⟨L.toNNReal,fun t x => (hL (t,x)).trans (Real.le_coe_toNNReal _)⟩

private theorem time_section_lip (h : Test univ ψ) :
    ∃ L : ℝ≥0, ∀ x, LipschitzWith L (fun t => ψ t x) := by
  obtain ⟨L,hL⟩ := time_section_bound h.timeDeriv
  exact ⟨L,fun x => lipschitzWith_of_nnNorm_deriv_le (time_section_diff h x)
    (fun t => hL t x)⟩

@[expose] def pairValue (V φ : Velocity) (t : ℝ) (x : Torus) :=
  ∑ i, V t x i * φ t x i

@[expose] def pairRate (V H φ : Velocity) (t : ℝ) (x : Torus) :=
  ∑ i, (H t x i * φ t x i + V t x i * deriv (fun s => φ s x i) t)

private theorem pairValue_deriv (hφ : Test univ φ) (hd : ∀ x, HasDerivAt (fun s => V s x) (H t x) t)
    (x : Torus) : HasDerivAt (fun s => pairValue V φ s x) (pairRate V H φ t x) t := by
  refine HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ?_)
  have hv : HasDerivAt (fun s => V s x i) (H t x i) t :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd x)
  exact hv.mul (time_section_diff (hφ.component i) x t).hasDerivAt
private theorem pairValue_lip (h : GlobalTrace V H) (hφ : Test univ φ)
    (hb : ∀ t x, ‖V t x‖ ≤ M) (a b : ℝ) :
    ∃ C : ℝ≥0, ∀ x, LipschitzOnWith C (fun t => pairValue V φ t x) (Icc a b) := by
  obtain ⟨K,hK⟩ := h.lip a b 0
  choose L hL using fun i => time_section_lip (hφ.component i)
  choose A hA using fun i => time_section_bound (hφ.component i)
  let R (i : Axis) := M.toNNReal * L i + K * A i
  refine ⟨∑ i, R i,fun x => lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro s hs t ht
  rw [pairValue,pairValue,← Finset.sum_sub_distrib,NNReal.coe_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  have hv : ‖V s x i - V t x i‖ ≤ K * ‖s-t‖ :=
    (PiLp.norm_apply_le (V s x - V t x) i).trans
      (lipschitzOnWith_iff_norm_sub_le.mp (hK [] le_rfl x) hs ht)
  have hu : ‖V s x i‖ ≤ (M.toNNReal:ℝ) :=
    (PiLp.norm_apply_le (V s x) i).trans ((hb _ _).trans (Real.le_coe_toNNReal _))
  have hf := lipschitzWith_iff_norm_sub_le.mp (hL i x) s t
  rw [show V s x i * φ s x i - V t x i * φ t x i =
    V s x i * (φ s x i - φ t x i) + (V s x i - V t x i) * φ t x i by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul hu hf (norm_nonneg _) (by positivity))
    (mul_le_mul hv (hA i t x) (norm_nonneg _) (by positivity))).trans_eq ?_
  simp only [R,NNReal.coe_add,NNReal.coe_mul]
  ring
omit [Exponents] in
private theorem pairValue_cont (hv : SmoothSlice (V t)) (hφ : Test univ φ) :
    Continuous (pairValue V φ t) := by
  refine continuous_finsetSum _ (fun i _ => (hv i).continuous.mul ?_)
  exact (hφ.component i).continuous.comp ((continuous_const (y := t)).prodMk continuous_id)

omit [Exponents] in
private theorem pairRate_cont (hv : SmoothSlice (V t)) (hh : SmoothSlice (H t)) (hφ : Test univ φ) :
    Continuous (pairRate V H φ t) := by
  refine continuous_finsetSum _ (fun i _ => Continuous.add ((hh i).continuous.mul ?_)
    ((hv i).continuous.mul ?_))
  · exact (hφ.component i).continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
  · exact (hφ.component i).timeDeriv.continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)

@[expose] def timePair (V φ : Velocity) (t : ℝ) := ∫ x, pairValue V φ t x ∂dx

private theorem timePair_ac (h : GlobalTrace V H) (hφ : Test univ φ)
    (hb : ∀ t x, ‖V t x‖ ≤ M) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (timePair V φ) a b := by
  obtain ⟨C,hC⟩ := pairValue_lip h hφ hb (min a b) (max a b)
  have hi (t) := (pairValue_cont (h.smooth t) hφ).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  refine LipschitzOnWith.absolutelyContinuousOnInterval
    (K := C) (lipschitzOnWith_iff_norm_sub_le.mpr ?_)
  intro s hs t ht
  rw [timePair,timePair,← integral_sub (hi s) (hi t)]
  have hsub (x) : ‖pairValue V φ s x - pairValue V φ t x‖ ≤ C * ‖s-t‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp (hC x) hs ht
  refine (norm_integral_le_of_norm_le (integrable_const ((C:ℝ)*‖s-t‖))
    (ae_of_all dx hsub)).trans_eq ?_
  rw [integral_const,volume_one,one_smul]

private theorem timePair_deriv (h : GlobalTrace V H) (hφ : Test univ φ)
    (hb : ∀ t x, ‖V t x‖ ≤ M) :
    ∀ᵐ t, deriv (timePair V φ) t = ∫ x, pairRate V H φ t x ∂dx := by
  filter_upwards [h.derivative,h.slope] with t hd hh
  obtain ⟨C,hC⟩ := pairValue_lip h hφ hb (t-1) (t+1)
  have hs : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hl : ∀ᵐ x ∂dx, LipschitzOnWith (Real.nnabs (C:ℝ))
      (fun s => pairValue V φ s x) (Icc (t-1) (t+1)) := by
    rw [show Real.nnabs (C:ℝ) = C by ext; simp]
    exact ae_of_all _ hC
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (F := pairValue V φ) hs
    (Eventually.of_forall fun s => (pairValue_cont (h.smooth s) hφ).aestronglyMeasurable)
    ((pairValue_cont (h.smooth t) hφ).integrable_of_hasCompactSupport (.of_compactSpace _))
    (pairRate_cont (h.smooth t) hh hφ).aestronglyMeasurable hl
    (integrable_const (C:ℝ)) (ae_of_all dx (pairValue_deriv hφ hd))).2.deriv

end CriticalNS.Scheme

end Shard_WeakTimeTest

section Shard_IterateConstruction

/-!
# Inductive Stage-Increment Sequence Construction

Constructs the infinite sequence of smooth stage velocity increments `{w_n}_{n ≥ 0}` from any
admissible compactly supported Lipschitz energy profile `E`, together with core peak lower bounds
and scale-sharp increment norm bounds.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace Prior
open scoped NNReal ENNReal
variable {n N : ℕ} {E : ℝ → ℝ} {c T p κ ρ₀ d Q : ℝ} {K : ℝ≥0}

/-! Complete inductive stage-increment realization at base threshold `N`:
partial sums match stage velocities `s_n.velocity`, each step realizes a concentrated core peak,
and all increments obey uniform physical norm budgets. -/
structure Iterates (E : ℝ → ℝ) (c : ℝ) (N : ℕ) (w : ℕ → Velocity) : Prop where
  stages : ∀ n, ∃ s : Stage pace E c N n, approx w n = s.velocity
  step_peaks : ∀ n, StepPeak pace (1 + supEnergy E) N n E (w n)
  increment_bounds : ∃ C : ℝ, 0 < C ∧
    ∀ n, IncrementBounds C (pace.B N n) (pace.L (1 + supEnergy E) γ₁ N n) (m N n) (w n)

theorem construct (hE : LipEnergy E)
    (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40) :
    ∀ᶠ N in atTop, ∃ w, Iterates pace E c N w := by
  obtain ⟨K, hK⟩ := hE.lipschitz
  obtain ⟨T, hT, hbound⟩ := support_bound hE
  filter_upwards [eventual_stage_step (pace := pace) hE hK hc hsmall (zero_le_one.trans hT) hbound
    (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num : (2 : ℝ) * (1 / 32) ≤ 1 / 8)
    (by norm_num) zero_lt_one] with N hs
  obtain ⟨w, hw, hstate⟩ := series_of_stage_step (pace := pace) hE hs
  exact ⟨w, ⟨hstate, fun n => (hw n).1, ⟨_, gridIncrementCost_pos _ _ _ _, fun n => (hw n).2⟩⟩⟩

variable {w : ℕ → Velocity}

theorem Iterates.peaks {pace : Pace} (h : Iterates pace E c N w) (hE : LipEnergy E)
    {t : ℝ} (ht : 0 < E t) :
    HasPeaks (pace.B N) (pace.L (1 + supEnergy E) γ₁ N) w t := by
  obtain ⟨C, hC, hb⟩ := h.increment_bounds
  exact hasPeaks_of_steps (pace := pace) (start_pos hE) hC.le (fun n => (hb n).top)
    (Eventually.of_forall h.step_peaks) ht

private theorem Iterates.rough {pace : Pace} (h : Iterates pace E c N w) (hE : LipEnergy E)
    {t : ℝ} (ht : 0 < E t) :
    ¬ WeakThree (limitField w t) := by
  obtain ⟨C, hC, hb⟩ := h.increment_bounds
  exact rough_of_steps (pace := pace) (start_pos hE) hC (fun n => (hb n).continuous)
    (fun n t => by rw [← pace.B_mul_L]; exact (hb n).two t)
    (fun n => (hb n).top) (Eventually.of_forall h.step_peaks) ht

end CriticalNS.Scheme

end Shard_IterateConstruction

section Shard_WeakTimeEquation

/-! Evaluates the physical residual on zero-mean Leray projections of test slices to recover
the space-time weak momentum pairing against arbitrary solenoidal test fields. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal RealInnerProductSpace
variable {V H φ : Velocity} {a b t M : ℝ} {ψ : ℝ → Torus → ℝ}
    {E : ℝ → ℝ} {c : ℝ} {N n : ℕ}

@[expose] def weakTime (V φ : Velocity) (t : ℝ) := ∫ x, momentumPair V φ (t,x) ∂dx

private theorem equation_at {F : Residual} (h : StepEquation 1 1 (V t) (H t) F)
    (hv : SmoothSlice (V t)) (hh : SmoothSlice (H t)) (hm : (∫ x, H t x ∂dx) = 0)
    (hφ : Test univ φ) (hd : SolenoidalTest φ)
    (hi : Integrable (fun x => momentumPair V φ (t,x)) dx) :
    (∫ x, pairRate V H φ t x ∂dx) - weakTime V φ t =
      F (projectTest (φ t) (hφ.smoothSlice t)) := by
  have hs := hφ.smoothSlice t
  have hr := (pairRate_cont hv hh hφ).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  have hi₀ := (pairValue_cont hh hφ).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  unfold pairValue at hi₀
  rw [h.solenoidal_test hv hh hm hs (hd.divergence t),weakTime,← integral_sub hr hi,
    ← integral_sub hi₀ (spatial_test_integrable hv hs)]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  dsimp only [pairRate,momentumPair]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

omit [Exponents] in
private theorem weakTime_int (h : LocalL2 univ V) (hφ : Test univ φ) :
    Integrable (weakTime V φ) ∧
    (∫ z, momentumPair V φ z ∂timeSpace univ) = ∫ t, weakTime V φ t := by
  have hi := h.integrable_momentumPair hφ
  rw [timeSpace,Measure.restrict_univ] at hi ⊢
  exact ⟨hi.integral_prod_left,integral_prod _ hi⟩

private theorem Stage.deriv_eq {pace : Pace} (s : Stage pace E c N n) (hE : LipEnergy E)
    (hφ : Test univ φ) (hd : SolenoidalTest φ) :
    ∀ᵐ t, deriv (timePair s.velocity φ) t - weakTime s.velocity φ t =
      s.A t (projectTest (φ t) (hφ.smoothSlice t)) := by
  have hi := s.localL2.integrable_momentumPair hφ
  rw [timeSpace,Measure.restrict_univ] at hi
  filter_upwards [timePair_deriv (V := s.velocity) (H := projectVelocity s.Y)
    s.located.trace.leray hφ (s.top hE),s.physical.equation,
    s.located.trace.slope,hi.prod_right_ae] with t hr he hy hi
  rw [hr]
  exact equation_at he (s.located.trace.leray.smooth t) (smooth_leray hy)
    (integral_leray hy) hφ hd hi
omit [Exponents] in
private theorem timePair_zero {J : Set ℝ} (hz : ∀ r ∉ J, ∀ x, φ r x = 0)
    (V : Velocity) (t : ℝ) (ht : t ∉ J) : timePair V φ t = 0 := by
  simp [timePair,pairValue,hz t ht]

omit [Exponents] in
private theorem weakTime_zero {J : Set ℝ} (hJ : IsCompact J)
    (hz : ∀ r ∉ J, ∀ x, φ r x = 0) (V : Velocity) (t : ℝ) (ht : t ∉ J) :
    weakTime V φ t = 0 := by
  have hder (x : Torus) (i : Axis) : deriv (fun s => φ s x i) t = 0 := by
    have he : (fun s => φ s x i) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) :=
      (hJ.isClosed.isOpen_compl.eventually_mem ht).mono
        (fun r hr => by simp [hz r hr x])
    rw [he.deriv_eq,deriv_const]
  simp [weakTime,momentumPair,hder,hz t ht,laplacianX,partialX]

theorem stage_residual (hE : LipEnergy E) (hφ : Test univ φ) (hd : SolenoidalTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N n : ℕ) (s : Stage pace E c N n),
      let a := pace.δ (1+supEnergy E) γ₁ N n
      |∫ z, momentumPair s.velocity φ z ∂timeSpace univ| ≤ C * a * pace.ρ N n := by
  obtain ⟨J,hJ,_,hz⟩ := hφ.compact_time
  obtain ⟨C,hC,hr⟩ := hφ.residual_budget hd
  refine ⟨volume.real J*C,by positivity,?_⟩
  intro N n s a
  obtain ⟨hi,hf⟩ := weakTime_int s.localL2 hφ
  rw [hf,mul_assoc,mul_assoc]
  have hbd : ∀ᵐ t, |deriv (timePair s.velocity φ) t - weakTime s.velocity φ t| ≤
      C * (a * pace.ρ N n) := by
    filter_upwards [s.deriv_eq hE hφ hd,hr s.physical
      (pace.δ_pos (start_pos hE) γ₁ N n) (pace.ρ_pos N n).le] with t ht hrt
    rw [ht,← mul_assoc]
    exact hrt
  exact compact_derivative_error (timePair_ac s.located.trace.leray hφ (s.top hE))
    hi hJ (timePair_zero hz _) (weakTime_zero hJ hz _) hbd

end CriticalNS.Scheme

end Shard_WeakTimeEquation
