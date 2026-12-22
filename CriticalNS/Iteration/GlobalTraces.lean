module

public import CriticalNS.Iteration.AdvectionPrices
public import CriticalNS.Iteration.DampedBudgets
public import CriticalNS.Iteration.DampedLinear
public import CriticalNS.Iteration.DampedTime
public import CriticalNS.Iteration.MovingLayers
public import CriticalNS.Iteration.PulseFamilies
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Logarithmic
public import CriticalNS.Scales.Regimes
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulse Regularity, Measurable Global Traces, and Subcritical Series Regimes

Monograph chapter `CriticalNS.Iteration.GlobalTraces` consolidating 15 topological layer sections.
-/

public section
noncomputable section

section Shard_PulseRegularity

/-! Spatial regularity of moving inputs and their temporal difference quotients. Centers and velocities are constrained only on the closed window,
while amplitudes vanish at the window endpoints and outside. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Chart CriticalNS.Fourier Rotations Hill Damped MeasureTheory
open scoped NNReal
variable {l r a b s t : ℝ} {u : Slice} {X : ℝ → Vec} {A : ℝ → ℝ}
    {K : Hill.Kernel} {V : Velocity} {ξ : Vec} {C L N M G : ℝ≥0}

private theorem shifted_diff (hu : SmoothSlice u) (hl : 0 < l)
    (hg : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G)
    (hX : LipschitzOnWith L X (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Torus) :
    ‖shifted u (scaledWrap l (X s)) x - shifted u (scaledWrap l (X t)) x‖ ≤
      G * (L * dist s t) := by
  have hf := flatDist_scaledWrap_le hl (X t) (X s)
  rw [dist_comm (X t)] at hf
  have hx := hf.trans (mul_le_mul_of_nonneg_left (hX.dist_le_mul s hs t ht) hl.le)
  refine (gradient_lipschitz (inv_pos.mpr hl) hu hg _ _).trans ?_
  rw [show flatDist (x - scaledWrap l (X t)) (x - scaledWrap l (X s)) =
    flatDist (scaledWrap l (X t)) (scaledWrap l (X s)) by
      simp only [flatDist, Pi.sub_apply, dist_sub_left]]
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ l⁻¹*G)).trans_eq (by field_simp)

private theorem moving_lip (hu : SmoothSlice u) (hl : 0 < l)
    (hm : ∀ x, ‖u x‖ ≤ M) (hg : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G)
    (hX : LipschitzOnWith L X (Icc a b)) (hA : LipschitzWith C A)
    (hn : ∀ t ∈ Icc a b, |A t| ≤ N) (x : Torus) :
    LipschitzOnWith (C*M + N*G*L) (fun t => A t • shifted u (scaledWrap l (X t)) x) (Icc a b) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht => ?_
  let f (v : ℝ) := shifted u (scaledWrap l (X v)) x
  have he : A s • f s - A t • f t = (A s - A t) • f s + A t • (f s-f t) := by
    rw [sub_smul,smul_sub,sub_add_sub_cancel]
  change dist (A s • f s) (A t • f t) ≤ _
  rw [dist_eq_norm_sub, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,← dist_eq_norm_sub, Real.norm_eq_abs]
  have hm' : ‖f s‖ ≤ M := hm _
  exact (add_le_add (mul_le_mul (hA.dist_le_mul _ _) hm' (norm_nonneg _) (by positivity))
    (mul_le_mul (hn _ ht) (shifted_diff hu hl hg hX hs ht x) (norm_nonneg _)
      N.coe_nonneg)).trans_eq (by push_cast; ring)

private theorem smooth_movingInput (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (A : ℝ → ℝ) (X : ℝ → Vec) (t : ℝ) : SmoothSlice (movingInput l r K ξ A X t) :=
  (inputProfile_smooth hl hr hk ξ _).smul _

private theorem movingInput_partials (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (A : ℝ → ℝ) (X : ℝ → Vec) (t : ℝ) (j : List Axis) :
    partialsSlice j (movingInput l r K ξ A X t) =
      A t • shifted (partialsSlice j (periodInput (l*r) K ξ)) (scaledWrap l (X t)) := by
  rw [movingInput,partialsSlice_smul (inputProfile_smooth hl hr hk ξ _),← shifted_partials]
  rfl

private theorem smooth_top {F : Type*} [NormedAddCommGroup F] {g : Torus → F} (hg : Continuous g) :
    ∃ M : ℝ≥0, ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨T,hT⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨T.toNNReal,fun x => (hT x (mem_univ _)).trans (Real.le_coe_toNNReal _)⟩

private theorem movingInput_global (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2) (ξ : Vec)
    (hab : a ≤ b) (hX : LipschitzOnWith L X (Icc a b)) (hA : LipschitzWith C A)
    (hz : ∀ t, t ≤ a ∨ b ≤ t → A t = 0) (j : List Axis) :
    ∃ H, ∀ x, LipschitzWith H (fun t => partialsSlice j (movingInput l r K ξ A X t) x) := by
  have hu := smooth_partialsSlice (smooth_periodInput (mul_pos hl hr) hk ξ) j
  obtain ⟨M,hM⟩ := smooth_top hu.continuous
  obtain ⟨G,hG⟩ := smooth_top (continuous_spatialGradient l⁻¹ hu)
  obtain ⟨N,hN⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  refine ⟨C*M+N.toNNReal*G*L,fun x => ?_⟩
  simp only [movingInput_partials hl hr hk,Pi.smul_apply]
  refine pulse_extension hab (moving_lip hu hl hM hG hX hA ?_ x) ?_
  · exact fun t ht => (Real.norm_eq_abs _).symm.le.trans
      ((hN t ht).trans (Real.le_coe_toNNReal _))
  · intro t ht
    rw [hz t ht,zero_smul]


@[expose] def movingRate (l r : ℝ) (K : Hill.Kernel) (ξ : Vec)
    (A : ℝ → ℝ) (X : ℝ → Vec) (V : Velocity) (s : ℝ) :=
  inputSlope l r K ξ (scaledWrap l (X s)) (A s) (deriv A s) (V s)

private theorem movingInput_zero (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (X : ℝ → Vec)
    (h : A t = 0) : movingInput l r K ξ A X t = 0 := by
  rw [movingInput,h,zero_smul]

private theorem movingRate_zero (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (X : ℝ → Vec) (V : Velocity) (h : A t = 0) (hd : deriv A t = 0) :
    movingRate l r K ξ A X V t = 0 := by
  rw [movingRate,inputSlope,hd,zero_smul,h,along_smul_input (inputProfile_smooth hl hr hk ξ _),
    zero_smul,smul_zero,sub_zero]

private theorem movingInput_ae (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hX : CenterMotion l (Icc a b) V A ξ X) (hA : LipschitzWith C A)
    (hz : ∀ t, t ≤ a ∨ b ≤ t → A t = 0) :
    ∀ᵐ t, ∀ x, HasDerivAt (fun s => movingInput l r K ξ A X s x)
      (movingRate l r K ξ A X V t x) t := by
  filter_upwards [hA.ae_differentiableAt_real,Measure.ae_ne volume a,Measure.ae_ne volume b]
    with t ht h₁ h₂
  by_cases hi : t ∈ Ioo a b
  · exact movingInput_derivative hl hr hk hX hi ht.hasDerivAt
  have ha : A =ᶠ[𝓝 t] fun _ => 0 := by
    rcases lt_or_gt_of_ne h₁ with h|h
    · filter_upwards [gt_mem_nhds h] with s hs
      exact hz s (.inl (le_of_lt hs))
    have hb : b < t := lt_of_le_of_ne (le_of_not_gt fun h' => hi ⟨h,h'⟩) h₂.symm
    filter_upwards [lt_mem_nhds hb] with s hs
    exact hz s (.inr (le_of_lt hs))
  have hd : deriv A t = 0 := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ha |>.deriv
  rw [movingRate_zero hl hr hk ξ X V ha.self_of_nhds hd]
  intro x
  refine (hasDerivAt_const t (0:Vec)).congr_of_eventuallyEq ?_
  exact ha.mono fun s hs => congrFun (movingInput_zero l r K ξ X hs) x

private theorem movingInput_trace (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hab : a ≤ b) (hX : CenterMotion l (Icc a b) V A ξ X)
    (hL : LipschitzOnWith L X (Icc a b)) (hA : LipschitzWith C A)
    (hz : ∀ t, t ≤ a ∨ b ≤ t → A t = 0) (s t : ℝ) :
    TimeTrace (movingInput l r K ξ A X) (movingRate l r K ξ A X V) s t := by
  choose H hH using movingInput_global hl hr hk ξ hab hL hA hz
  refine ⟨fun y _ => smooth_movingInput hl hr hk ξ A X y,
    ae_of_all _ fun _ => smooth_inputSlope hl hr hk ξ _ _ _ _, ?_,
    ae_restrict_of_ae (movingInput_ae hl hr hk hX hA hz)⟩
  intro k
  exact ⟨(words k).sup H,fun j hj x =>
    ((hH j x).weaken (Finset.le_sup (f := H) (mem_words.mpr hj))).lipschitzOnWith⟩


end CriticalNS.Pulse

end Shard_PulseRegularity

section Shard_TimePull

/-! Positive time rescaling transports derivatives at all spatial points together with the full-measure set. The temporal Lipschitz constant scales by |A|s,
where A is the amplitude multiplier and s is the time-variable multiplier. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped CriticalNS.Fourier MeasureTheory
theorem ae_pull_time {P : ℝ → Prop} {s : ℝ} (hs : 0 < s)
    (hp : ∀ᵐ t : ℝ, P t) : ∀ᵐ t : ℝ, P (s*t) := by
  rw [ae_iff] at hp ⊢
  change volume ((fun t => s * t) ⁻¹' {t | ¬P t}) = 0
  rw [Real.volume_preimage_mul_left hs.ne', hp, mul_zero]

private theorem ae_slope_pull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {u v : ℝ → ι → F} {s : ℝ} (hs : 0 < s) (A : ℝ)
    (hp : ∀ᵐ t : ℝ, ∀ x : ι, HasDerivAt (fun r => u r x) (v t x) t) :
    ∀ᵐ t : ℝ, ∀ x : ι, HasDerivAt (fun r => A • u (s*r) x) ((A*s) • v (s*t) x) t := by
  refine (ae_pull_time hs hp).mono fun t ht x => ?_
  have h1 : HasDerivAt (fun r => s * r) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have h2 : HasDerivAt (fun r => u (s * r) x) (s • v (s * t) x) t :=
    (ht x).scomp t h1
  rw [mul_smul]
  exact h2.const_smul A


variable {s a b : ℝ} {V H : Velocity}

private theorem time_maps (hs : 0 < s) : MapsTo (s * ·) (Icc a b) (Icc (s*a) (s*b)) :=
  fun _ ht => ⟨mul_le_mul_of_nonneg_left ht.1 hs.le, mul_le_mul_of_nonneg_left ht.2 hs.le⟩

private theorem ae_pull_window {P : ℝ → Prop} (hs : 0 < s)
    (hp : ∀ᵐ t ∂volume.restrict (Icc (s*a) (s*b)), P t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (s*t) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hp ⊢
  exact (ae_pull_time hs hp).mono fun _ h ht => h (time_maps hs ht)

@[expose] def pullVelocity (s A : ℝ) (V : Velocity) (t : ℝ) : Slice := A • V (s*t)

private theorem pull_lip (hs : 0 < s) (A : ℝ) (hv : ∀ t ∈ Icc (s*a) (s*b), SmoothSlice (V t))
    (hl : TimeLipschitzOn V (s*a) (s*b)) : TimeLipschitzOn (pullVelocity s A V) a b := by
  intro k
  obtain ⟨C,hC⟩ := hl k
  refine ⟨⟨|A| * s * C,by positivity⟩,fun l h x => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro t ht u hu
  have ht' := time_maps hs ht
  have hu' := time_maps hs hu
  have he := (hC l h x).dist_le_mul _ ht' _ hu'
  rw [Real.dist_eq, ← mul_sub,abs_mul,abs_of_pos hs] at he
  rw [pullVelocity,pullVelocity,partialsSlice_smul (hv _ ht'),partialsSlice_smul (hv _ hu'),
    Pi.smul_apply,Pi.smul_apply,dist_eq_norm_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    ← dist_eq_norm_sub,Real.dist_eq]
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg A)).trans_eq ?_
  change |A| * ((C:ℝ) * (s * |t-u|)) = |A| * s * C * |t-u|
  ring

private theorem pull_trace (hs : 0 < s) (A : ℝ) (hv : TimeTrace V H (s*a) (s*b)) :
    TimeTrace (pullVelocity s A V) (pullVelocity s (A*s) H) a b where
  smooth _ ht := (hv.smooth _ (time_maps hs ht)).smul _
  slope := (ae_pull_window hs hv.slope).mono fun _ h => h.smul _
  lip := pull_lip hs A hv.smooth hv.lip
  derivative := by
    filter_upwards [ae_pull_window hs hv.derivative] with t ht
    intro x
    have h₁ : HasDerivAt (fun r => s * r) s t := by simpa using (hasDerivAt_id t).const_mul s
    simp only [pullVelocity,Pi.smul_apply,mul_smul]
    exact ((ht x).scomp t h₁).const_smul A

@[expose] def rescaledSlope (B l : ℝ) := pullVelocity (timeUnit B l) ((U B l)⁻¹ * timeUnit B l)

theorem rescaled_trace {B l : ℝ} (hB : 0 < B) (hl : 0 < l)
    (h : TimeTrace V H (timeUnit B l*a) (timeUnit B l*b)) :
    TimeTrace (rescaledVelocity B l V) (rescaledSlope B l H) a b :=
  pull_trace (timeUnit_pos hB hl) (U B l)⁻¹ h


end CriticalNS.Scale

end Shard_TimePull

section Shard_GlobalTrace

/-! Full-order Lipschitz regularity is required only on compact time intervals. The time slope shares a single exceptional null set across all spatial points,
a property preserved under finite sums, projections, and time rescalings. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open MeasureTheory Set Filter CriticalNS.Fourier Chart
open scoped Topology NNReal ContDiff ENNReal


variable {a b s : ℝ} {V H U Y : Velocity}

theorem TimeTrace.add (h : TimeTrace V H a b) (g : TimeTrace U Y a b) :
    TimeTrace (V+U) (H+Y) a b where
  smooth t ht := (h.smooth t ht).add (g.smooth t ht)
  slope := (h.slope.and g.slope).mono fun _ hh => hh.1.add hh.2
  derivative := (h.derivative.and g.derivative).mono fun _ hh x => (hh.1 x).add (hh.2 x)
  lip := by
    intro k
    obtain ⟨C,hC⟩ := h.lip k
    obtain ⟨L,hL⟩ := g.lip k
    refine ⟨C+L,fun l hl x => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
    intro t ht u hu
    rw [Pi.add_apply,Pi.add_apply,partialsSlice_add (h.smooth _ ht) (g.smooth _ ht),
      partialsSlice_add (h.smooth _ hu) (g.smooth _ hu),Pi.add_apply,Pi.add_apply]
    exact ((hC l hl x).add (hL l hl x)).dist_le_mul t ht u hu

theorem TimeTrace.zero (a b : ℝ) : TimeTrace 0 0 a b where
  smooth _ _ _ := contDiff_const
  slope := ae_of_all _ fun _ _ => contDiff_const
  derivative := ae_of_all _ fun t _ => hasDerivAt_const t 0
  lip := fun _ => ⟨0,fun j _ x => (LipschitzWith.const (partialsSlice j (0:Slice) x)).lipschitzOnWith⟩

theorem TimeTrace.sum {ι : Type*} (I : Finset ι) {V H : ι → Velocity}
    (h : ∀ i ∈ I, TimeTrace (V i) (H i) a b) :
    TimeTrace (∑ i ∈ I, V i) (∑ i ∈ I, H i) a b := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using TimeTrace.zero a b
  | insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[expose] def GlobalTrace (V H : Velocity) := ∀ a b, a ≤ b → TimeTrace V H a b

private theorem ae_from_intervals {P : ℝ → Prop}
    (h : ∀ a b, a ≤ b → ∀ᵐ t ∂volume.restrict (Icc a b), P t) : ∀ᵐ t, P t := by
  have hh (n : ℕ) : ∀ᵐ t, t ∈ Icc (-(n:ℝ)) n → P t :=
    (ae_restrict_iff' measurableSet_Icc).mp (h _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  filter_upwards [ae_all_iff.mpr hh] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  exact ht n (abs_le.mp hn.le)

namespace GlobalTrace

theorem smooth (h : GlobalTrace V H) (t : ℝ) : SmoothSlice (V t) :=
  (h t t le_rfl).smooth t (left_mem_Icc.mpr le_rfl)

theorem slope (h : GlobalTrace V H) : ∀ᵐ t, SmoothSlice (H t) :=
  ae_from_intervals fun a b hab => (h a b hab).slope

theorem derivative (h : GlobalTrace V H) :
    ∀ᵐ t, ∀ x, HasDerivAt (fun s => V s x) (H t x) t :=
  ae_from_intervals fun a b hab => (h a b hab).derivative

private theorem strong_derivative (h : GlobalTrace V H) :
    ∀ᵐ t, HasDerivAt (sliceMap V) (sliceMap H t) t :=
  ae_from_intervals fun a b hab => (h a b hab).strong_derivative hab

theorem lip (h : GlobalTrace V H) (a b : ℝ) : TimeLipschitzOn V a b := by
  rcases le_or_gt a b with hab|hab
  · exact (h a b hab).lip
  rw [TimeLipschitzOn,Icc_eq_empty_of_lt hab]
  exact fun _ => ⟨0,fun _ _ _ _ ht => ht.elim⟩

theorem add (h : GlobalTrace V H) (g : GlobalTrace U Y) : GlobalTrace (V+U) (H+Y) :=
  fun a b hab => (h a b hab).add (g a b hab)

theorem zero : GlobalTrace 0 0 := fun a b _ => TimeTrace.zero a b

theorem sum {ι : Type*} (I : Finset ι) {V H : ι → Velocity}
    (h : ∀ i ∈ I, GlobalTrace (V i) (H i)) :
    GlobalTrace (∑ i ∈ I, V i) (∑ i ∈ I, H i) :=
  fun a b hab => TimeTrace.sum I fun i hi => h i hi a b hab

theorem leray (h : GlobalTrace V H) :
    GlobalTrace (fun t => Fourier.leray (V t)) (fun t => Fourier.leray (H t)) :=
  fun a b hab => (h a b hab).leray hab

theorem pull (h : GlobalTrace V H) (hs : 0 < s) (A : ℝ) :
    GlobalTrace (Scale.pullVelocity s A V) (Scale.pullVelocity s (A*s) H) :=
  fun a b hab => Scale.pull_trace hs A (h (s*a) (s*b) (mul_le_mul_of_nonneg_left hab hs.le))

theorem rescale (h : GlobalTrace V H) {B l : ℝ} (hB : 0 < B) (hl : 0 < l) :
    GlobalTrace (Scale.rescaledVelocity B l V) (Scale.rescaledSlope B l H) :=
  h.pull (Scale.timeUnit_pos hB hl) (Scale.U B l)⁻¹

end GlobalTrace


end CriticalNS.Damped

end Shard_GlobalTrace

section Shard_TraceExtend

/-! Zero extension of time traces that vanish at the endpoints. Interval projection preserves temporal Lipschitz constants of all spatial orders, and both endpoints share the same exceptional set in the derivative statement. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open MeasureTheory Set Filter CriticalNS.Fourier Chart
open scoped Topology NNReal ContDiff ENNReal


variable {a b t : ℝ} {V H : Velocity}

@[expose] def extendZero (a b : ℝ) (V : Velocity) (t : ℝ) : Slice :=
  if t ∈ Icc a b then V t else 0

theorem extendZero_on (ht : t ∈ Icc a b) (V : Velocity) : extendZero a b V t = V t :=
  ite_eq_left ht

theorem extendZero_off (ht : t ∉ Icc a b) (V : Velocity) : extendZero a b V t = 0 :=
  ite_eq_right ht

private theorem extendZero_proj (hab : a ≤ b) (ha : V a = 0) (hb : V b = 0) (t : ℝ) :
    extendZero a b V t = V (projIcc a b hab t) := by
  by_cases ht : t ∈ Icc a b
  · rw [extendZero_on ht,projIcc_of_mem hab ht]
  rw [extendZero_off ht]
  rcases not_and_or.mp ht with hl|hr
  · rw [projIcc_of_le_left hab (not_le.mp hl).le]
    exact ha.symm
  rw [projIcc_of_right_le hab (not_le.mp hr).le]
  exact hb.symm

private theorem TimeTrace.extend_deriv (h : TimeTrace V H a b) :
    ∀ᵐ t, ∀ x, HasDerivAt (fun s => extendZero a b V s x) (extendZero a b H t x) t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.derivative,
    Measure.ae_ne volume a,Measure.ae_ne volume b] with t hd ha hb
  intro x
  by_cases ht : t ∈ Icc a b
  · have hi : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm ha),lt_of_le_of_ne ht.2 hb⟩
    rw [extendZero_on ht]
    refine (hd ht x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hi] with s hs
    rw [extendZero_on (Ioo_subset_Icc_self hs)]
  rw [extendZero_off ht]
  refine (hasDerivAt_const t (0:Vec)).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show t ∈ (Icc a b)ᶜ from ht)] with s hs
  rw [extendZero_off hs]
  rfl

theorem TimeTrace.extend (h : TimeTrace V H a b) (hab : a ≤ b) (ha : V a = 0) (hb : V b = 0) :
    GlobalTrace (extendZero a b V) (extendZero a b H) := by
  intro u v _
  refine ⟨?_,ae_restrict_of_ae ?_,?_,ae_restrict_of_ae h.extend_deriv⟩
  · intro t _
    rw [extendZero_proj hab ha hb]
    exact h.smooth _ (projIcc a b hab t).property
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.slope] with t ht
    by_cases hm : t ∈ Icc a b
    · rw [extendZero_on hm]
      exact ht hm
    rw [extendZero_off hm]
    exact GlobalTrace.zero.smooth t
  intro k
  obtain ⟨C,hC⟩ := h.lip k
  refine ⟨C,fun l hl x => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro t _ s _
  rw [extendZero_proj hab ha hb,extendZero_proj hab ha hb]
  refine ((hC l hl x).dist_le_mul _ (projIcc a b hab t).property _
    (projIcc a b hab s).property).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  simpa using! (LipschitzWith.projIcc hab).dist_le_mul t s


end CriticalNS.Damped

end Shard_TraceExtend

section Shard_TraceMeasurable

/-! Deduce measurability of the prior residual against every fixed test field from full-order temporal regularity and the shared derivative.
Uses the parametric measurable-derivative theorem without requiring regularity of the time slope at exceptional times. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open MeasureTheory Set Filter CriticalNS.Fourier Chart
open scoped Topology NNReal ContDiff ENNReal


open CriticalNS.Scheme
open scoped RealInnerProductSpace
variable {V H : Velocity} {D ν : ℝ} {F : ℝ → Residual}

private theorem GlobalTrace.continuous_partials (h : GlobalTrace V H) (l : List Axis) :
    Continuous (fun p : ℝ × Torus => partialsSlice l (V p.1) p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let a := p.1 - 1
  let b := p.1 + 1
  have hp : Icc a b ∈ 𝓝 p.1 := Icc_mem_nhds (by unfold a;linarith) (by unfold b;linarith)
  exact ((h.lip a b).continuous (fun t _ => h.smooth t) l).continuousAt
    (prod_mem_nhds hp univ_mem)

theorem GlobalTrace.continuous (h : GlobalTrace V H) :
    Continuous (fun p : ℝ × Torus => V p.1 p.2) := h.continuous_partials []

private theorem GlobalTrace.continuous_laplace (h : GlobalTrace V H) (D : ℝ) :
    Continuous (fun p : ℝ × Torus => physicalLaplace D (V p.1) p.2) := by
  simp only [physicalLaplace,Pi.smul_apply,laplacianSlice,Finset.sum_apply]
  exact (continuous_finsetSum _ fun j _ => h.continuous_partials [j,j]).const_smul ((D^2)⁻¹)

private theorem GlobalTrace.continuous_advect (h : GlobalTrace V H) (D : ℝ) :
    Continuous (fun p : ℝ × Torus => physicalAdvection D (V p.1) (V p.1) p.2) := by
  simp only [physicalAdvection,Finset.sum_apply,physicalDiff]
  exact continuous_finsetSum _ fun j _ =>
    ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous.comp h.continuous).smul
      ((h.continuous_partials [j]).const_smul D⁻¹)

private theorem GlobalTrace.deriv_measurable (h : GlobalTrace V H) :
    Measurable (fun p : ℝ × Torus => deriv (fun s => V s p.2) p.1) := by
  have hc : Continuous (Function.uncurry (fun x s => V s x)) :=
    h.continuous.comp continuous_swap
  exact (measurable_deriv_with_param hc).comp measurable_swap

private theorem GlobalTrace.momentum_measurable (h : GlobalTrace V H)
    (hd : ∀ t, divergenceX (V t) = 0) (D ν : ℝ) (φ : SpatialTest) :
    AEStronglyMeasurable (fun t => boxPair D φ (momentum D ν (V t) (H t))) volume := by
  let X (p : ℝ × Torus) := deriv (fun s => V s p.2) p.1
  let W (p : ℝ × Torus) := X p - ν • physicalLaplace D (V p.1) p.2 +
    physicalAdvection D (V p.1) (V p.1) p.2
  have hw : Measurable W := (h.deriv_measurable.sub
    ((h.continuous_laplace D).const_smul ν).measurable).add (h.continuous_advect D).measurable
  have hm : Measurable (fun p : ℝ × Torus => ⟪φ.val p.2, W p⟫) :=
    continuous_inner.measurable.comp (((test_smooth φ).continuous.measurable.comp measurable_snd).prodMk hw)
  have hi : AEStronglyMeasurable (fun t => ∫ x, ⟪φ.val x, W (t,x)⟫ ∂boxVolume D⁻¹) volume :=
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine hi.congr (h.derivative.mono fun t ht => ?_)
  change (∫ x, ⟪φ.val x, W (t,x)⟫ ∂boxVolume D⁻¹) = boxPair D φ (momentum D ν (V t) (H t))
  rw [boxPair,momentum,physicalDiv_outer (h.smooth t) (h.smooth t) (hd t)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [W,X,(ht x).deriv,Pi.add_apply,Pi.sub_apply,Pi.smul_apply])

private theorem GlobalTrace.residual_measurable (h : GlobalTrace V H)
    (hd : ∀ t, divergenceX (V t) = 0) (hf : ∀ᵐ t, StepEquation D ν (V t) (H t) (F t))
    (φ : SpatialTest) : AEStronglyMeasurable (fun t => F t φ) volume :=
  (h.momentum_measurable hd D ν φ).congr (hf.mono fun _ ht => (ht φ).symm)


theorem GlobalTrace.grid_data (h : GlobalTrace V H)
    (hf : ∀ᵐ t, StepEquation D ν (V t) (H t) (F t)) :
    ∀ᵐ t, SmoothSlice (H t) ∧
      (∀ᵐ x ∂boxVolume D⁻¹, HasDerivAt (fun s => V s x) (H t x) t) ∧
      StepEquation D ν (V t) (H t) (F t) := by
  filter_upwards [h.slope,h.derivative,hf] with t ht hd he
  exact ⟨ht,ae_of_all _ hd,he⟩

end CriticalNS.Damped

namespace CriticalNS.Scheme
open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped Scale Radial

private theorem LocalSource.of_trace {n : ℕ} {E : ℝ → ℝ} {c b a D ν r : ℝ}
    {F : ℝ → Residual} {W Y : Velocity}
    (hE : Continuous E) (hD : 0 < D) (h : GlobalTrace W Y)
    (he : ∀ t, Equivariant (W t))
    (hs : ∀ t x, beta n * shellRadius E c b a t / D < flatDist x 0 → W t x = 0)
    (hq : ∀ t, energyTime E b a t ≤ 2 → W t = 0)
    (hf : ∀ᵐ t, StepEquation D ν (leray (W t)) (leray (Y t)) (F t))
    (hb : ∀ᵐ t, forceNorm (F t) + stressNorm D (F t) ≤ ENNReal.ofReal r) :
    LocalSource n E c b a D r F :=
  LocalSource.of_input hE hD h.smooth he hs hq (h.slope.and h.derivative) hf
    (h.leray.residual_measurable (fun t => divergenceX_leray (h.smooth t)) hf) hb

end CriticalNS.Scheme

end Shard_TraceMeasurable

section Shard_DampedIncrementBounds

/-!
# Limit Interface for Restored Velocity Increments

Exponents on the step size are preserved after interpolation. Gradients are first estimated in the full Frobenius norm
and then passed columnwise to weak partial derivatives. The initial parameter choice is independent of all summability exponents.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open CriticalNS.Fourier Damped MeasureTheory Scale Filter Set
open scoped Real ENNReal

structure IncrementBounds (C b l M : ℝ) (u : Velocity) : Prop where
  trace : ∃ H, GlobalTrace u H
  two : ∀ t, (eLpNorm (u t) 2 dx).toReal ≤ C * √(b*l)
  top : ∀ t x, ‖u t x‖ ≤ C * (b^2/l)
  gradient : ∀ p : ℝ, 1 ≤ p → p ≤ 3/2 → ∀ t,
    (eLpNorm (spatialGradient 1 (u t)) (ENNReal.ofReal p) dx).toReal ≤
      C * M^14 * (b * l^(3/p-2))

namespace IncrementBounds

variable {C b l M d g : ℝ} {u : Velocity} {w : ℕ → Velocity} {N : ℕ}

theorem continuous (h : IncrementBounds C b l M u) : Continuous (Function.uncurry u) :=
  h.trace.choose_spec.continuous

private theorem continuous_partial (h : IncrementBounds C b l M u) (i : Axis) :
    Continuous (Function.uncurry (fun t => partialSlice i (u t))) :=
  h.trace.choose_spec.continuous_partials [i]

theorem smooth (h : IncrementBounds C b l M u) (t : ℝ) : SmoothSlice (u t) :=
  h.trace.choose_spec.smooth t

theorem velocity (h : IncrementBounds C b l M u) (hC : 0 < C) (hb : 0 < b) (hl : 0 < l)
    (q : ℝ) (hq : 2 ≤ q) (t : ℝ) :
    (eLpNorm (u t) (ENNReal.ofReal q) dx).toReal ≤ C * (b^(2-3/q)*l^(3/q-1)) :=
  velocity_gain (h.smooth t).continuous hC hb hl hq (h.two t) (h.top t)

private theorem partial_bound (h : IncrementBounds C b l M u) (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 3/2)
    (i : Axis) (t : ℝ) :
    (eLpNorm (partialSlice i (u t)) (ENNReal.ofReal p) dx).toReal ≤
      C * M^14 * (b * l^(3/p-2)) := by
  have hs := h.smooth t
  have hm : MemLp (spatialGradient 1 (u t)) (ENNReal.ofReal p) dx :=
    (continuous_spatialGradient 1 hs).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine (ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono (smooth_partialSlice hs i).continuous.aestronglyMeasurable ?_)).trans
      (h.gradient p hp hp' t)
  exact fun x => (norm_partialSlice_le_gradient zero_lt_one (u t) x i).trans_eq (one_mul _)

private theorem summable_velocity (h : ∀ n, IncrementBounds C (B N n) (L d g N n) (m N n) (w n))
    (hd : 0 < d) (hg : 0 < g) (hC : 0 < C) :
    ∀ q : ℝ, 2 ≤ q → q < 3 → SummableIn q w :=
  CriticalNS.summable_velocity (N := N) hd hg hC (fun n => (h n).continuous)
    (fun n t => by rw [← B_mul_L]; exact (h n).two t) (fun n => (h n).top)

private theorem summable_partial (h : ∀ n, IncrementBounds C (B N n) (L d g N n) (m N n) (w n))
    (hd : 0 < d) (hg : 0 < g) (p : ℝ) (hp : 1 ≤ p) (hp' : p < 3/2) (i : Axis) :
    SummableIn p (fun n t => partialSlice i (w n t)) := by
  refine ⟨fun n => continuousLp_of_joint ((h n).continuous_partial i) hp, _,
    (gradient_summable hd hg N (show (0:ℝ) ≤ 14 by norm_num) hp hp').mul_left C, ?_⟩
  intro n t
  simpa only [mul_assoc,Real.rpow_ofNat] using (h n).partial_bound p hp hp'.le i t

private theorem weak_partial (h : ∀ n t, SmoothSlice (w n t)) (i : Axis) (n : ℕ) (t : ℝ) :
    WeakPartial i (approx w n t) (approx (fun j s => partialSlice i (w j s)) n t) := by
  suffices hh : SmoothSlice (approx w n t) ∧
      partialSlice i (approx w n t) = approx (fun j s => partialSlice i (w j s)) n t by
    rw [← hh.2]
    exact weakPartial_partialSlice hh.1 i
  induction n with
  | zero =>
    rw [approx_zero,approx_zero,Pi.zero_apply]
    have h₀ : SmoothSlice 0 := fun _ => contDiff_const
    exact ⟨h₀,by simpa only [zero_smul] using partialSlice_smul h₀ 0 i⟩
  | succ n ih =>
    rw [approx_succ,approx_succ,Pi.add_apply,Pi.add_apply]
    exact ⟨ih.1.add (h n t),by rw [partialSlice_add ih.1 (h n t),ih.2]⟩


theorem localized (h : ∀ n, IncrementBounds C (B N n) (L d g N n) (m N n) (w n))
    {E : ℝ → ℝ} {x₀ : Torus} {c G : ℝ}
    (hd : 0 < d) (hg : 0 < g) (hC : 0 < C) (hE : LipEnergy E) (hc : 0 < c)
    (hgap : ∀ n t, 0 ≤ E t - energy (approx w n) t ∧
      E t - energy (approx w n) t ≤ G * δ d g N n)
    (hmean : ∀ n, MeanZero (approx w n))
    (hdiv : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hres : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * δ d g N n)
    (hpeak : ∀ t, 0 < E t → HasPeaks (B N) (L d g N) w t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * √(E t))} (approx w n t)) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  exact localized_of_increments (dw := fun i n t => partialSlice i (w n t))
    hE hc (B_tendsto N) (Eventually.of_forall (L_pos hd g N)) (δ_ratio_zero hd hg N)
    (fun n => (h n).continuous.measurable) (summable_velocity h hd hg hC)
    (summable_partial h hd hg) (weak_partial fun n => (h n).smooth) hC.le
    (Eventually.of_forall fun n => (h n).two) (G := G) (by simpa only [B_mul_L] using hgap)
    hmean hdiv (by simpa only [B_mul_L] using hres) hpeak hs

end IncrementBounds
end CriticalNS.Scheme

end Shard_DampedIncrementBounds

section Shard_StepRescale

/-! Bidirectional unit conversion for the local one-step equation. The physical volume factor is retained in the test pairing, while velocity and time slope are rescaled individually. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale
open scoped ENNReal RealInnerProductSpace
variable {b l D : ℝ} {u X : Slice} {F : Residual}

private theorem boxPair_scale (hl : 0 < l) (φ : SpatialTest) (u : Slice) :
    boxPair (1/l) φ u = (l^3)⁻¹ * boxPair 1 φ u := by
  unfold boxPair
  rw [one_div,inv_inv,integral_boxVolume hl,inv_one,integral_boxVolume zero_lt_one]
  simp

private theorem selfAdvection_scale (hu : SmoothSlice u) (D c : ℝ) :
    physicalAdvection D (c • u) (c • u) =
      (c^2 * D⁻¹) • physicalAdvection 1 u u := by
  rw [physicalAdvection_smul hu]
  funext x
  simp only [Pi.smul_apply,physicalAdvection_apply,PiLp.smul_apply,
    physicalDiff,inv_one,one_smul,smul_eq_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_smul]
  ring_nf

private theorem momentum_rescale (hb : 0 < b) (hl : 0 < l)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) (X : Slice) :
    momentum (1/l) (√b)⁻¹ ((U b l)⁻¹ • u) (((U b l)⁻¹ * timeUnit b l) • X) =
      ((U b l)⁻¹ * timeUnit b l) • momentum 1 1 u X := by
  have hd' : divergenceX ((U b l)⁻¹ • u) = 0 := by
    rw [divergenceX_smul hu,hd]
    funext x
    simp
  have hν : (√b)⁻¹ * ((1/l)^2)⁻¹ * (U b l)⁻¹ = (U b l)⁻¹ * timeUnit b l := by
    unfold timeUnit U
    field_simp
  have hq : (U b l)⁻¹ ^ 2 * (1/l)⁻¹ = (U b l)⁻¹ * timeUnit b l := by
    rw [one_div,inv_inv,timeUnit]
    ring
  rw [momentum, momentum, physicalDiv_outer (hu.smul _) (hu.smul _) hd',
    physicalDiv_outer hu hu hd, selfAdvection_scale hu, hq, physicalLaplace,
    laplacianSlice_smul hu, smul_smul, smul_smul, hν, physicalLaplace]
  simp only [one_pow,inv_one,one_smul,smul_add,smul_sub]

private theorem scaled_pair (hb : 0 < b) (hl : 0 < l)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) (X : Slice) (φ : SpatialTest) :
    boxPair (1/l) φ
      (momentum (1/l) (√b)⁻¹ ((U b l)⁻¹ • u) (((U b l)⁻¹ * timeUnit b l) • X)) =
      b⁻¹ * boxPair 1 φ (momentum 1 1 u X) := by
  rw [momentum_rescale hb hl hu hd,boxPair_smul,boxPair_scale hl,← mul_assoc]
  congr 1
  unfold timeUnit U
  have hs := Real.sq_sqrt hb.le
  field_simp
  nlinarith

theorem StepEquation.rescale_iff (hb : 0 < b) (hl : 0 < l)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) :
    StepEquation (1/l) (√b)⁻¹ ((U b l)⁻¹ • u)
      (((U b l)⁻¹ * timeUnit b l) • X) (b⁻¹ • F) ↔ StepEquation 1 1 u X F := by
  unfold StepEquation
  simp only [LinearMap.smul_apply,smul_eq_mul,scaled_pair hb hl hu hd,
    mul_right_inj' (inv_pos.mpr hb).ne']

end CriticalNS.Scheme

end Shard_StepRescale

section Shard_SlowSeries

/-! Recover the series for velocity and weak partial derivatives at the realized slow parameters of Proposition 4.2.
The hypotheses serve only to fix step constants; summability exponents can be specified separately after the construction. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Slow

open Scale Filter MeasureTheory Set Damped CriticalNS.Fourier CriticalNS.Scheme
open scoped Real Topology ENNReal

variable {N : ℕ} {d g K C θ p q : ℝ} {w : ℕ → Velocity}

theorem gain_summable (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (k a : ℝ) (hθ : 0 < θ) :
    Summable (fun n => m N n^k * (B K N n^a * L d g K N n^θ)) := by
  refine Tail.growth_summable hN (B_pos hN K) (L_pos hd hN g K)
    ((square_log N).eventually (eventually_gt_atTop 0)) ?_ ?_
    (log_domain_m hN hd g K) (by positivity) k a hθ
  · refine (linear_log N).inv_tendsto_atTop.congr' ?_
    filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
    have hm := m_pos hN n
    have hl := Real.log_pos hn
    rw [Pi.inv_apply]
    field_simp
  · refine ((log_B_m hN K).div_atTop (m_tendsto N)).congr' ?_
    filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
    have hm := m_pos hN n
    have hl := Real.log_pos hn
    field_simp

private theorem summable_velocity (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (hC : 0 < C)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    (q : ℝ) (hq : 2 ≤ q) (h₃ : q < 3) : SummableIn q w := by
  refine ⟨fun n => continuousLp_of_joint (h n).continuous (by linarith),_,
    (gain_summable hN hd hg hK 0 (2-3/q) (θ_velocity hq h₃)).mul_left C,?_⟩
  intro n t
  simpa only [Real.rpow_zero,one_mul] using
    (h n).velocity hC (B_pos hN _ _) (L_pos hd hN _ _ _) q hq t

private theorem summable_partial (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    (p : ℝ) (hp : 1 ≤ p) (h₃ : p < 3/2) (i : Axis) :
    SummableIn p (fun n t => partialSlice i (w n t)) := by
  refine ⟨fun n => continuousLp_of_joint ((h n).continuous_partial i) hp,_,
    (gain_summable hN hd hg hK 14 1 (θ_gradient hp h₃)).mul_left C,?_⟩
  intro n t
  simpa only [Real.rpow_one,Real.rpow_ofNat,mul_assoc] using
    (h n).partial_bound p hp h₃.le i t

theorem localized (hN : 1 ≤ N) (hK : 0 < K)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    {E : ℝ → ℝ} {x₀ : Torus} {c G : ℝ}
    (hd : 0 < d) (hg : 0 < g) (hC : 0 < C) (hE : LipEnergy E) (hc : 0 < c)
    (hgap : ∀ n t, 0 ≤ E t - energy (approx w n) t ∧
      E t - energy (approx w n) t ≤ G * δ d g K N n)
    (hmean : ∀ n, MeanZero (approx w n))
    (hdiv : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hres : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * δ d g K N n)
    (hpeak : ∀ t, 0 < E t → HasPeaks (B K N) (L d g K N) w t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * √(E t))} (approx w n t)) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  exact localized_of_increments (dw := fun i n t => partialSlice i (w n t))
    hE hc (B_tendsto hN hK) (Eventually.of_forall (L_pos hd hN g K))
    (by simpa only [B_mul_L hN] using δ_ratio_zero hN hd hg hK)
    (fun n => (h n).continuous.measurable) (summable_velocity hN hd hg hK hC h)
    (summable_partial hN hd hg hK h) (IncrementBounds.weak_partial fun n => (h n).smooth) hC.le
    (Eventually.of_forall fun n => (h n).two) (G := G) (by simpa only [B_mul_L hN] using hgap)
    hmean hdiv (by simpa only [B_mul_L hN] using hres) hpeak hs


end CriticalNS.Slow

end Shard_SlowSeries

section Shard_StepBudget

/-! Physical budget for the two dual norms in a single step, retaining the ratio of consecutive large parameters and the small stress scale upon restoration. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale
open scoped ENNReal
variable {b l a β : ℝ} {F : Residual}

@[expose] def residualBudget (b a : ℝ) (F : Residual) :=
  ENNReal.ofReal b⁻¹ * forceNorm F + ENNReal.ofReal a⁻¹ * stressNorm 1 F

/-! Real-valued dual force-norm bound `‖F‖_{force} ≤ C` hiding `ENNReal.ofReal` coercion noise. -/
abbrev ForceBound (F : Residual) (C : ℝ) : Prop :=
  forceNorm F ≤ ENNReal.ofReal C

/-- Real-valued dual stress-norm bound `‖F‖_{stress, D} ≤ S` hiding `ENNReal.ofReal` coercion noise. -/
abbrev StressBound (D : ℝ) (F : Residual) (S : ℝ) : Prop :=
  stressNorm D F ≤ ENNReal.ofReal S

/-- Real-valued weighted slice-norm bound `‖f‖_{L, d, k, p} ≤ C` hiding `ENNReal.ofReal` coercion noise. -/
abbrev SliceBound (L d : ℝ) (k : ℕ) (p : ℝ≥0∞) (f : Slice) (C : ℝ) : Prop :=
  sliceNorm L d k p f ≤ ENNReal.ofReal C

@[gcongr]
theorem ForceBound.mono {C₁ C₂ : ℝ} (h : ForceBound F C₁) (hle : C₁ ≤ C₂) :
    ForceBound F C₂ :=
  h.trans (ENNReal.ofReal_le_ofReal hle)

@[gcongr]
theorem StressBound.mono {D S₁ S₂ : ℝ} (h : StressBound D F S₁) (hle : S₁ ≤ S₂) :
    StressBound D F S₂ :=
  h.trans (ENNReal.ofReal_le_ofReal hle)

@[gcongr]
theorem SliceBound.mono {L d C₁ C₂ : ℝ} {k : ℕ} {p : ℝ≥0∞} {f : Slice}
    (h : SliceBound L d k p f C₁) (hle : C₁ ≤ C₂) :
    SliceBound L d k p f C₂ :=
  h.trans (ENNReal.ofReal_le_ofReal hle)

private theorem budget_scaled (hb : 0 < b) (hl : 0 < l) (F : Residual) :
    forceNorm (b⁻¹ • F) + stressNorm (1/l) (b⁻¹ • F) =
      residualBudget b (b*l) F := by
  rw [forceNorm_smul,stressNorm_rescale (one_div_pos.mpr hl),abs_of_pos (inv_pos.mpr hb),
    one_div,← mul_inv,residualBudget]

private theorem budget_restored (hb : 0 < b) (hl : 0 < l) (hβ : 0 < β) (ha : 0 < a) (F : Residual) :
    residualBudget β a (b • F) =
      ENNReal.ofReal (b/β) * forceNorm F +
      ENNReal.ofReal (b*l/a) * stressNorm (1/l) F := by
  rw [residualBudget,forceNorm_smul,stressNorm_restore (one_div_pos.mpr hl),abs_of_pos hb,
    ← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ β⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ a⁻¹),inv_mul_eq_div,inv_mul_eq_div,one_div,div_inv_eq_mul]

theorem budget_restored_le {C S : ℝ} (hb : 0 < b) (hl : 0 < l) (hβ : 0 < β) (ha : 0 < a)
    (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hf : forceNorm F ≤ ENNReal.ofReal C) (hs : stressNorm (1/l) F ≤ ENNReal.ofReal S) :
    residualBudget β a (b • F) ≤ ENNReal.ofReal (C*b/β + S*(b*l)/a) := by
  rw [budget_restored hb hl hβ ha]
  refine (add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hs _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b/β),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ b*l/a),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

theorem budget_next {d C g h : ℝ} {N n : ℕ} (hd : 0 < d) (hC : 0 ≤ C)
    (hf : forceNorm F ≤ ENNReal.ofReal C)
    (hs : stressNorm (1/L d g N n) F ≤ ENNReal.ofReal (C * η (B N n) h))
    (hab : C * (B N n / B N (n+1) + B N n ^ (-h+g)) ≤ ρ N (n+1)) :
    residualBudget (B N (n+1)) (δ d g N (n+1)) (B N n • F) ≤ ENNReal.ofReal (ρ N (n+1)) := by
  refine (budget_restored_le (B_pos N n) (L_pos hd g N n) (B_pos N (n+1)) (δ_pos hd g N (n+1))
    hC (mul_nonneg hC (η_pos (B_pos N n) h).le) hf hs).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [B_mul_L]
  exact next_residual hd le_rfl (by unfold η; exact le_of_eq (by ring)) hab


end CriticalNS.Scheme

end Shard_StepBudget

section Shard_RateSeries

/-! Unified subcritical `L^q` velocity (`2 ≤ q < 3`) and `W^{1,p}` gradient (`1 ≤ p < 3/2`)
series convergence across scale regimes, driven by strict positivity of `3/q - 1` and `3/p - 2`. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

open CriticalNS.Fourier CriticalNS.Scheme Damped MeasureTheory Set
open scoped ENNReal
variable (pace : Pace) {N n : ℕ} {d g : ℝ} {w : ℕ → Velocity} {C : ℝ}

/-! Stage-scale regime equipped with subcritical `L^q` velocity (`2 ≤ q < 3`) and `W^{1,p}`
gradient (`1 ≤ p < 3/2`) series summability. -/
structure SummableRegime (N : ℕ) extends ScaleRegime N where
  velocity_summable : ∀ {d g : ℝ}, 0 < d → 0 < g → ∀ {q : ℝ}, 2 ≤ q → q < 3 →
    Summable (fun n => B n ^ (2 - 3 / q) * (δ d g n / B n) ^ (3 / q - 1))
  gradient_summable : ∀ {d g : ℝ}, 0 < d → 0 < g → ∀ {k p : ℝ}, 0 ≤ k → 1 ≤ p → p < 3 / 2 →
    Summable (fun n => Scale.m N n ^ k * (B n * (δ d g n / B n) ^ (3 / p - 2)))

@[expose] def summableRegime (N : ℕ) : SummableRegime N where
  toScaleRegime := pace.regime N
  velocity_summable hd hg _ h2 h3 := by
    by_cases hs : pace.slow N
    · simpa only [regime, dif_pos hs, ScaleRegime.logarithmic, Slow.L, Real.rpow_zero, one_mul]
        using Slow.gain_summable (pace.slow_start hs) hd hg pace.K_pos 0 _ (θ_velocity h2 h3)
    · simpa only [regime, dif_neg hs, ScaleRegime.cubic, Scale.L]
        using Scale.velocity_summable hd hg N h2 h3
  gradient_summable hd hg _ _ hk h1 h3 := by
    by_cases hs : pace.slow N
    · simpa only [regime, dif_pos hs, ScaleRegime.logarithmic, Slow.L, Real.rpow_one]
        using Slow.gain_summable (pace.slow_start hs) hd hg pace.K_pos _ 1 (θ_gradient h1 h3)
    · simpa only [regime, dif_neg hs, ScaleRegime.cubic, Scale.L]
        using Scale.gradient_summable hd hg N hk h1 h3

theorem velocity_summable (hd : 0 < d) (hg : 0 < g) (N : ℕ) {q : ℝ}
    (h2 : 2 ≤ q) (h3 : q < 3) :
    Summable (fun n => pace.B N n ^ (2 - 3 / q) * pace.L d g N n ^ (3 / q - 1)) := by
  have h := (pace.summableRegime N).velocity_summable hd hg h2 h3
  dsimp only [summableRegime] at h
  simpa only [← pace.regime_B, ← pace.regime_L, ScaleRegime.L] using h

theorem gradient_summable (hd : 0 < d) (hg : 0 < g) (N : ℕ) {k p : ℝ}
    (hk : 0 ≤ k) (h1 : 1 ≤ p) (h3 : p < 3 / 2) :
    Summable (fun n => m N n ^ k * (pace.B N n * pace.L d g N n ^ (3 / p - 2))) := by
  have h := (pace.summableRegime N).gradient_summable hd hg hk h1 h3
  dsimp only [summableRegime] at h
  simpa only [← pace.regime_B, ← pace.regime_L, ScaleRegime.L] using h

private theorem summable_velocity (hd : 0 < d) (hg : 0 < g) (hc : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (pace.δ d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * (pace.B N n ^ 2 / pace.L d g N n)) :
    ∀ q : ℝ, 2 ≤ q → q < 3 → SummableIn q w := by
  intro q hq hq'
  refine ⟨fun n => continuousLp_of_joint (hw n) (by linarith), _,
    (pace.velocity_summable hd hg N hq hq').mul_left C, ?_⟩
  intro n t
  have hf : Continuous (w n t) := (hw n).comp (continuous_const.prodMk continuous_id)
  exact velocity_gain hf hc (pace.B_pos _ _) (pace.L_pos hd _ _ _) hq
    (by rw [pace.B_mul_L]; exact ha n t) (hs n t)

private theorem summable_partial (h : ∀ n, IncrementBounds C (pace.B N n) (pace.L d g N n) (m N n) (w n))
    (hd : 0 < d) (hg : 0 < g) (p : ℝ) (hp : 1 ≤ p) (hp' : p < 3/2) (i : Axis) :
    SummableIn p (fun n t => partialSlice i (w n t)) := by
  refine ⟨fun n => continuousLp_of_joint ((h n).continuous_partial i) hp, _,
    (pace.gradient_summable hd hg N (show (0:ℝ) ≤ 14 by norm_num) hp hp').mul_left C, ?_⟩
  intro n t
  simpa only [mul_assoc,Real.rpow_ofNat] using (h n).partial_bound p hp hp'.le i t

theorem rough_of_core (hd : 0 < d) (hg : 0 < g) (hC : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (pace.δ d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * pace.peakLevel d g N n)
    {t a : ℝ} (ha' : 0 < a)
    (hp : ∀ᶠ n in atTop, ∃ y : Torus, ∀ x, flatDist x y ≤ pace.coreRadius d g N n →
      a * pace.peakLevel d g N n ≤ ‖w n t x‖) : ¬ WeakThree (limitField w t) := by
  have h₂ := pace.summable_velocity hd hg hC hw ha hs 2 le_rfl (by norm_num)
  exact h₂.rough (pace.B_tendsto N) (Eventually.of_forall (pace.L_pos hd g N)) (pace.δ_ratio_zero hd hg N)
    hC.le (Eventually.of_forall fun n t => by rw [pace.B_mul_L]; exact ha n t)
    (pace.hasPeaks_of_core hd hg hC.le hs ha' hp)

theorem localized (h : ∀ n, IncrementBounds C (pace.B N n) (pace.L d g N n) (m N n) (w n))
    {E : ℝ → ℝ} {x₀ : Torus} {c G : ℝ}
    (hd : 0 < d) (hg : 0 < g) (hC : 0 < C) (hE : LipEnergy E) (hc : 0 < c)
    (hgap : ∀ n t, 0 ≤ E t - energy (approx w n) t ∧
      E t - energy (approx w n) t ≤ G * pace.δ d g N n)
    (hmean : ∀ n, MeanZero (approx w n))
    (hdiv : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hres : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * pace.δ d g N n)
    (hpeak : ∀ t, 0 < E t → HasPeaks (pace.B N) (pace.L d g N) w t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * √(E t))} (approx w n t)) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  exact localized_of_increments (dw := fun i n t => partialSlice i (w n t))
    hE hc (pace.B_tendsto N) (Eventually.of_forall (pace.L_pos hd g N)) (pace.δ_ratio_zero hd hg N)
    (fun n => (h n).continuous.measurable) (pace.summable_velocity (N := N) hd hg hC
      (fun n => (h n).continuous)
      (fun n t => by rw [← pace.B_mul_L]; exact (h n).two t) (fun n => (h n).top))
    (pace.summable_partial h hd hg) (IncrementBounds.weak_partial fun n => (h n).smooth) hC.le
    (Eventually.of_forall fun n => (h n).two) (G := G) (by simpa only [pace.B_mul_L] using hgap)
    hmean hdiv (by simpa only [pace.B_mul_L] using hres) hpeak hs

end CriticalNS.Pace

end Shard_RateSeries

section Shard_SlowDistribution

/-! Distributional conclusion of Proposition 4.2; input and limit fields share a single family of real-scale increments.
Constants c and H may be taken to be any positive numbers on either side of 3K/√(gK). -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Slow

open Scale Filter CriticalNS.Scheme
open scoped Real Topology

variable {N : ℕ} {d g K C c H : ℝ} {w : ℕ → Velocity} {E : ℝ → ℝ}

@[expose] def tailCoefficient (g K : ℝ) := 3*K/√(g*K)

theorem tailCoefficient_pos (hg : 0 < g) (hK : 0 < K) : 0 < tailCoefficient g K := by
  unfold tailCoefficient
  positivity

theorem tails (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) (hC : 0 < C)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    (hs : ∀ t, 0 < E t → HasPeaks (B K N) (L d g K N) w t)
    (hc : c < tailCoefficient g K) (hH : tailCoefficient g K < H) :
    (∀ᶠ R : ℝ in atTop, ∀ t,
      R^3 * superlevel (limitField w t) R ≤ Real.exp (H * Tail.logWeight R)) ∧
    ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
      Real.exp (c * Tail.logWeight (r j)) ≤ (r j)^3 * superlevel (limitField w t) (r j) := by
  have hh := summable_velocity hN hd hg hK hC h 2 le_rfl (by norm_num)
  have hi := Eventually.of_forall (f:=atTop) (fun n => (h n).two)
  have hp := Real.sqrt_pos.mpr (mul_pos hg hK)
  exact ⟨upper_tail hN hd hg hK hh hC hi (fun n => (h n).top) ((div_lt_iff₀ hp).mp hH),
    fun t ht => lower_tail hN hd hg hK hh hC.le hi (hs t ht) ((lt_div_iff₀ hp).mp hc)⟩

/-! Original formulation from the manuscript. Both constants are fixed prior to selecting the time, whereas the subsequence may depend on time. -/
theorem distribution (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) (hC : 0 < C)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    (hs : ∀ t, 0 < E t → HasPeaks (B K N) (L d g K N) w t) :
    ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop,
        (⨆ t : ℝ, R^3 * superlevel (limitField w t) R) ≤
          Real.exp (H * √(Real.log R * Real.log (Real.log R)))) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * √(Real.log (r j) * Real.log (Real.log (r j)))) ≤
          (r j)^3 * superlevel (limitField w t) (r j) := by
  have hp := tailCoefficient_pos hg hK
  obtain ⟨hu,hl⟩ := tails hN hd hg hK hC h hs (half_lt_self hp)
    (show tailCoefficient g K < 2*tailCoefficient g K by linarith)
  refine ⟨tailCoefficient g K/2, 2*tailCoefficient g K, half_pos hp, by linarith,?_,hl⟩
  filter_upwards [hu] with R hR
  exact ciSup_le hR

end CriticalNS.Slow

end Shard_SlowDistribution

section Shard_StepInput

/-! Compactly supported preimage for Section 5. Only properties in physical coordinates are recorded; normalization conditions for the projected velocity follow from them. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Radial
open scoped ENNReal

@[expose] def projectVelocity (W : Velocity) (t : ℝ) := leray (W t)

@[expose] def rescaledResidual (b l : ℝ) (F : ℝ → Residual) (t : ℝ) :=
  b⁻¹ • F (timeUnit b l * t)

/-! Temporal, symmetry, and support properties of the preimage. Radii are measured in unit-torus distance without dividing by L. -/
structure LocatedInput (n : ℕ) (E : ℝ → ℝ) (c a : ℝ) (W Y : Velocity) : Prop where
  trace : GlobalTrace W Y
  equiv : ∀ t, Equivariant (W t)
  outside : ∀ t x, beta n * c * √(E t) < flatDist x 0 → W t x = 0
  quiet : ∀ t, E t ≤ 2*a → W t = 0

/-- Inductive equation, error budget, and energy, kept separate from the preimage construction. -/
structure PhysicalBounds (E : ℝ → ℝ) (b a r : ℝ)
    (V H : Velocity) (F : ℝ → Residual) : Prop where
  equation : ∀ᵐ t, StepEquation 1 1 (V t) (H t) (F t)
  residual : ∀ᵐ t, residualBudget b a (F t) ≤ ENNReal.ofReal r
  laplace : ∀ t, (∫ x, ‖laplacianSlice (V t) x‖ ∂dx) ≤ b
  energy_gap : ∀ t, gap (E t) a (energy V t)

variable {n : ℕ} {E : ℝ → ℝ} {b a c l r : ℝ} {W Y V H : Velocity} {F : ℝ → Residual}

theorem equivariant_scale {u : Slice} (h : Equivariant u) (c : ℝ) : Equivariant (c • u) := by
  apply (equivariant_iff_push _).mpr
  intro g
  rw [push_smul,(equivariant_iff_push _).mp h g]

theorem radius_physical (hb : 0 < b) (hl : 0 < l) (α : ℝ) (t : ℝ) (E : ℝ → ℝ) (c : ℝ) :
    α * shellRadius E c b (b*l) t / (1/l) = α*c*√(E (timeUnit b l * t)) := by
  rw [shellRadius,mul_div_cancel_left₀ _ hb.ne']
  field_simp

theorem quiet_physical (hb : 0 < b) (hl : 0 < l) (t : ℝ) (E : ℝ → ℝ) (q : ℝ) :
    energyTime E b (b*l) t ≤ q ↔ E (timeUnit b l * t) ≤ q*(b*l) := by
  rw [energyTime,mul_div_cancel_left₀ _ hb.ne',div_le_iff₀ (mul_pos hb hl)]

private theorem LocatedInput.rescaled_eqn (h : LocatedInput n E c (b*l) W Y)
    (hb : 0 < b) (hl : 0 < l)
    (hf : ∀ᵐ t, StepEquation 1 1 (leray (W t)) (leray (Y t)) (F t)) :
    ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (leray (rescaledVelocity b l W t))
      (leray (rescaledSlope b l Y t)) (rescaledResidual b l F t) := by
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) (hf.and h.trace.slope)] with t ht
  rw [rescaledVelocity,rescaledSlope,pullVelocity,rescaledResidual,
    leray_smul (h.trace.smooth _),leray_smul ht.2,
    StepEquation.rescale_iff hb hl (smooth_leray (h.trace.smooth _)) (divergenceX_leray (h.trace.smooth _))]
  exact ht.1

theorem LocatedInput.source (h : LocatedInput n E c (b*l) W Y)
    (hb : 0 < b) (hl : 0 < l) (hE : Continuous E)
    (g : PhysicalBounds E b (b*l) r (projectVelocity W) (projectVelocity Y) F) :
    LocalSource n E c b (b*l) (1/l) r (rescaledResidual b l F) := by
  refine LocalSource.of_trace hE (one_div_pos.mpr hl) (h.trace.rescale hb hl)
    (fun t => equivariant_scale (h.equiv _) _) ?_ ?_ (h.rescaled_eqn hb hl g.equation) ?_
  · intro t x hx
    rw [radius_physical hb hl] at hx
    rw [rescaledVelocity,Pi.smul_apply,h.outside _ _ hx,smul_zero]
  · intro t ht
    rw [rescaledVelocity,h.quiet _ ((quiet_physical hb hl _ _ _).mp ht),smul_zero]
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) g.residual] with t ht
  rwa [rescaledResidual,budget_scaled hb hl]


theorem rescale_project (hw : ∀ t, SmoothSlice (W t)) (b l : ℝ) :
    rescaledVelocity b l (projectVelocity W) = projectVelocity (rescaledVelocity b l W) := by
  funext t
  exact (leray_smul (hw _) _).symm

theorem LocatedInput.project_eqn (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity Y) F) :
    ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (rescaledVelocity b l (projectVelocity W) t)
      (rescaledSlope b l (projectVelocity Y) t) (rescaledResidual b l F t) := by
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) g.equation] with t ht
  exact (StepEquation.rescale_iff hb hl (smooth_leray (h.trace.smooth _))
    (divergenceX_leray (h.trace.smooth _))).mpr ht

theorem LocatedInput.source_eq (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (ha : b*l = a) (hE : Continuous E)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity Y) F) :
    LocalSource n E c b a (1/l) r (rescaledResidual b l F) := by
  subst a
  exact h.source hb hl hE g

theorem LocatedInput.zero (n : ℕ) (E : ℝ → ℝ) (c a : ℝ) : LocatedInput n E c a 0 0 where
  trace := GlobalTrace.zero
  equiv := by intro t g x; simp
  outside _ _ _ := rfl
  quiet _ _ := rfl

theorem leray_null : leray 0 = 0 := by
  have h : SmoothSlice 0 := fun _ => contDiff_const
  simpa using leray_smul h 0

theorem laplacian_null : laplacianSlice 0 = 0 := by
  have h : SmoothSlice 0 := fun _ => contDiff_const
  simpa using laplacianSlice_smul h 0

theorem StepEquation.null (D ν : ℝ) : StepEquation D ν 0 0 0 := by
  have h : SmoothSlice 0 := fun _ => contDiff_const
  have hd : divergenceX 0 = 0 := by simpa [leray_null] using divergenceX_leray h
  intro φ
  rw [momentum,physicalDiv_outer h h hd,physicalLaplace,laplacian_null]
  simp [physicalAdvection,boxPair]

theorem PhysicalBounds.initial (hE : LipEnergy E) (hb : 0 < b) (r : ℝ) :
    PhysicalBounds E b (1 + supEnergy E) r (projectVelocity 0) (projectVelocity 0) 0 := by
  have h : projectVelocity 0 = 0 := funext fun _ => leray_null
  rw [h]
  refine ⟨ae_of_all _ fun _ => StepEquation.null 1 1,ae_of_all _ fun _ => ?_,
    fun t => ?_,fun t => ?_⟩
  · simp [residualBudget,forceNorm,stressNorm,dualSize]
  · simpa [laplacian_null] using hb.le
  · simpa [energy] using initial_gap hE t


end CriticalNS.Scheme

end Shard_StepInput

section Shard_GridWaveInput

/-! Compactly supported preimage and time derivative for the full orbit family. The preimage is defined on the whole real line, while the differentiated expression retains only rotated copies in the current window. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

@[expose] def gridWaveInput (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (t : ℝ) : Slice :=
  ∑ i ∈ selectedOrbits z, pulseOrbit (periodInput (l*gridRadius Q d b z i) K)
    (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t)

@[expose] def gridWaveRate (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (V : Velocity) (t : ℝ) : Slice :=
  ∑ p ∈ copies (openOrbits b z t), inputSlope l (gridRadius Q d b z p.1) K
    (rotate p.2 (gridDir z p.1)) (act p.2 (scaledWrap l (X p.1 t)))
    (gridAmplitude Q d b m e G z p.1 t) (deriv (gridAmplitude Q d b m e G z p.1) t) (V t)

private theorem gridWaveInput_copies :
    gridWaveInput l Q d b m e G z K X t =
      ∑ p ∈ copies (selectedOrbits z), gridAmplitude Q d b m e G z p.1 t •
        inputProfile l (gridRadius Q d b z p.1) K (rotate p.2 (gridDir z p.1))
          (act p.2 (scaledWrap l (X p.1 t))) := by
  funext x
  simp only [gridWaveInput,copies,Finset.sum_product,Finset.sum_apply,pulseOrbit,
    Pi.smul_apply,inputProfile]

theorem gridWaveInput_project (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*gridRadius Q d b z i*K.rOut < 1/2) :
    leray (gridWaveInput l Q d b m e G z K X t) = gridWave l Q d b m e G z K X t := by
  rw [gridWaveInput_copies,gridWave]
  have hs (p) (hp : p ∈ copies (selectedOrbits z)) :=
    inputProfile_smooth hl (gridRadius_pos hb hd Q (copies_mem.mp hp)) (hk _ (copies_mem.mp hp))
      (rotate p.2 (gridDir z p.1)) (act p.2 (scaledWrap l (X p.1 t)))
  rw [leray_sum _ (fun p hp => (hs p hp).smul _),
    orbit_sum_profiles _ _ _ (fun i => gridAmplitude Q d b m e G z i t) _ _
      (fun i => scaledWrap l (X i t))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hi := copies_mem.mp hp
  rw [leray_smul (hs p hp),inputProfile_leray hl (gridRadius_pos hb hd Q hi) (hk _ hi)]

theorem gridWaveInput_equivariant (hK : ∀ g y, K.normed volume (rotate g y) = K.normed volume y) :
    Equivariant (gridWaveInput l Q d b m e G z K X t) := by
  apply (equivariant_iff_push _).mpr
  intro g
  rw [gridWaveInput,push_sum]
  refine Finset.sum_congr rfl fun i _ => (equivariant_iff_push _).mp ?_ g
  exact pulseOrbit_equivariant (fun a => periodInput_push a _ K (hK a) _) _ _

theorem gridWaveInput_outside {R : ℝ} (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : ∀ g y, K.normed volume (rotate g y) = K.normed volume y)
    (hc : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t ≠ 0 →
      flatDist (scaledWrap l (X i t)) 0 + l*gridRadius Q d b z i*(1+K.rOut) ≤ R)
    (x : Torus) (hx : R < flatDist x 0) : gridWaveInput l Q d b m e G z K X t x = 0 := by
  rw [gridWaveInput,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hz : gridAmplitude Q d b m e G z i t = 0
  · simp [pulseOrbit,hz]
  have ht : i ∈ openOrbits b z t := by_contra fun h => hz (gridAmplitude_off hb h)
  exact pulseOrbit_zero (fun g => periodInput_push g _ K (hK g) _)
    (fun _ h => periodInput_zero (mul_pos hl (gridRadius_pos hb hd Q hi)) K _ h) _ _
    ((hc i ht hz).trans hx.le)


end CriticalNS.Scheme

end Shard_GridWaveInput

section Shard_InputGrid

/-! Obtain a single time grid, cutoff band, main/compensating selection, and equivariant correction directly from the physical induction hypotheses, preserving any finite interval containing all active windows. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse
open scoped NNReal ENNReal
variable {E : ℝ → ℝ} {d c T p κ ρ₀ C : ℝ}

theorem eventual_input_grid (hE : LipEnergy E) (hd : 0 < d) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hC : 0 ≤ C) (hp : 0 < p) (hκ : 2*p ≤ κ) (hκ' : κ < 1/4) (hρ₀ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let R := gridEnd b (T/spacing b a)
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ depthCost d γ₁ γ₂ * m N n ^ 4 ∧
        η b γ₂ ≤ wavelength D k ∧ wavelength D k < 2*η b γ₂ ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ {W Y : Velocity} {F : ℝ → Residual},
        let v := rescaledVelocity b l (projectVelocity W)
        LocatedInput n E c a W Y →
        PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) F →
        (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
        ∀ α β, Icc (-R) R ⊆ Icc α β →
        HasLocalGrid n (k-j) E (gapAt E (projectVelocity W) b a) c b a D (wavelength D j) (pace.ρ N n)
          (pace.cellPrice d N n) (pace.cellPrice d N n * wavelength D k) hD k T
          (amplitudePrice C) p hκ' ρ₀ α β v (rescaledResidual b l F) := by
  obtain ⟨_,hK⟩ := hE.lipschitz
  filter_upwards [eventual_local_grid (pace := pace) hE hd hc hsmall hT hbound hC hp hκ hκ' hρ₀] with N hN
  intro n l D hD b a R
  obtain ⟨k,j,hj,hk,hℓ,hℓ',h₁,h₂,h₃,hgrid⟩ := hN n
  refine ⟨k,j,hj,hk,hℓ,hℓ',h₁,h₂,h₃,?_⟩
  intro W Y F v h g htop
  have hb : 0 < b := pace.B_pos N n
  have hl : 0 < l := pace.L_pos hd γ₁ N n
  have hv : GlobalTrace v (rescaledSlope b l (projectVelocity Y)) := h.trace.leray.rescale hb hl
  have hw := h.trace.rescale hb hl
  refine hgrid g.energy_gap htop hv.smooth ?_ ?_ ?_ hv.lip ?_
    (h.source_eq hb hl (pace.B_mul_L d γ₁ N n) hK.continuous g)
    (hv.grid_data (h.project_eqn hb hl g))
  · rw [rescale_project h.trace.smooth]
    exact fun t => divergenceX_leray (hw.smooth t)
  · rw [rescale_project h.trace.smooth]
    exact fun t => integral_leray (hw.smooth t)
  · rw [rescale_project h.trace.smooth]
    exact fun t => equivariant_leray (hw.smooth t) (equivariant_scale (h.equiv _) _)
  · exact fun t => rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _)


end CriticalNS.Scheme

end Shard_InputGrid

section Shard_GridWaveTrace

/-! Orbit differentiation on the realized grid. Outside the time windows, the slope vanishes directly from neighborhood vanishing; window boundaries remain in the open-window family. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

private theorem gridAmplitude_deriv_outside (hb : 0 < b) {i : GridIndex J} (ht : t ∉ gridWindow b i) :
    deriv (gridAmplitude Q d b m e G z i) t = 0 := by
  have hc : IsClosed (gridWindow b i) := isClosed_Icc
  refine ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hc.isOpen_compl.mem_nhds ht] with s hs
  exact gridAmplitude_off hb (fun h => hs (mem_openOrbits.mp h).2)

private theorem gridWaveInput_moving :
    gridWaveInput l Q d b m e G z K X =
      ∑ p ∈ copies (selectedOrbits z), movingInput l (gridRadius Q d b z p.1) K
        (rotate p.2 (gridDir z p.1)) (gridAmplitude Q d b m e G z p.1)
        (fun t => rotate p.2 (X p.1 t)) := by
  funext t
  simp only [gridWaveInput_copies,Finset.sum_apply,movingInput,scaledWrap_rotate]

private theorem gridWaveRate_moving (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*gridRadius Q d b z i*K.rOut < 1/2) :
    gridWaveRate l Q d b m e G z K X V =
      ∑ p ∈ copies (selectedOrbits z), movingRate l (gridRadius Q d b z p.1) K
        (rotate p.2 (gridDir z p.1)) (gridAmplitude Q d b m e G z p.1)
        (fun t => rotate p.2 (X p.1 t)) V := by
  funext t
  rw [Finset.sum_apply]
  let f (p : GridIndex J × Gamma) := movingRate l (gridRadius Q d b z p.1) K
    (rotate p.2 (gridDir z p.1)) (gridAmplitude Q d b m e G z p.1)
    (fun t => rotate p.2 (X p.1 t)) V t
  have he : gridWaveRate l Q d b m e G z K X V t = ∑ p ∈ copies (openOrbits b z t), f p := by
    simp only [gridWaveRate,f,movingRate,scaledWrap_rotate]
  rw [he]
  refine Finset.sum_subset (fun p hp => copies_mem.mpr (mem_openOrbits.mp (copies_mem.mp hp)).1) ?_
  intro p hp h
  have hi := copies_mem.mp hp
  have hh := mt copies_mem.mpr h
  have ht : t ∉ gridWindow b p.1 := fun ht => hh (mem_openOrbits.mpr ⟨hi,ht⟩)
  exact movingRate_zero hl (gridRadius_pos hb hd Q hi) (hk _ hi) _ _ _ (gridAmplitude_off hb hh)
    (gridAmplitude_deriv_outside hb ht)

theorem gridWaveInput_trace (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*gridRadius Q d b z i*K.rOut < 1/2)
    (hV : ∀ t, Equivariant (V t))
    (hX : ∀ i ∈ selectedOrbits z, CenterMotion l (gridWindow b i) V
      (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hL : ∀ i ∈ selectedOrbits z, ∃ L, LipschitzOnWith L (X i) (gridWindow b i))
    (hA : ∀ i ∈ selectedOrbits z, ∃ C, LipschitzWith C (gridAmplitude Q d b m e G z i)) :
    GlobalTrace (gridWaveInput l Q d b m e G z K X) (gridWaveRate l Q d b m e G z K X V) := by
  rw [gridWaveInput_moving,gridWaveRate_moving hb hl hd hk]
  refine GlobalTrace.sum _ fun p hp => ?_
  have hi := copies_mem.mp hp
  obtain ⟨L,hL⟩ := hL _ hi
  obtain ⟨C,hA⟩ := hA _ hi
  have hr : LipschitzOnWith L (fun t => rotate p.2 (X p.1 t)) (gridWindow b p.1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [(rotate p.2).isometry.dist_eq]
    exact hL.dist_le_mul s hs t ht
  exact fun s t _ => movingInput_trace hl (gridRadius_pos hb hd Q hi) (hk _ hi)
    (gridEdge_order hb _) ((hX _ hi).rotated (fun t _ => hV t) p.2) hr hA
    (fun _ ht => gridAmplitude_outside hb ht) s t


end CriticalNS.Scheme

end Shard_GridWaveTrace
