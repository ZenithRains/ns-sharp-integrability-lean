module

public import CriticalNS.Iteration.DampedMovingBand
public import CriticalNS.Iteration.DampedRescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 正时间伸缩同时传递所有空间点的导数与满测集。时间 Lipschitz 常数按 |A|s 变化，
A 是振幅倍率，s 是时间自变量的倍率。 -/

@[expose] public section
noncomputable section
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

theorem ae_slope_pull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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

theorem time_maps (hs : 0 < s) : MapsTo (s * ·) (Icc a b) (Icc (s*a) (s*b)) :=
  fun _ ht => ⟨mul_le_mul_of_nonneg_left ht.1 hs.le, mul_le_mul_of_nonneg_left ht.2 hs.le⟩

theorem ae_pull_window {P : ℝ → Prop} (hs : 0 < s)
    (hp : ∀ᵐ t ∂volume.restrict (Icc (s*a) (s*b)), P t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (s*t) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hp ⊢
  exact (ae_pull_time hs hp).mono fun _ h ht => h (time_maps hs ht)

def pullVelocity (s A : ℝ) (V : Velocity) (t : ℝ) : Slice := A • V (s*t)

theorem pull_lip (hs : 0 < s) (A : ℝ) (hv : ∀ t ∈ Icc (s*a) (s*b), SmoothSlice (V t))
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

theorem pull_trace (hs : 0 < s) (A : ℝ) (hv : TimeTrace V H (s*a) (s*b)) :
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

def rescaledSlope (B l : ℝ) := pullVelocity (timeUnit B l) ((U B l)⁻¹ * timeUnit B l)

theorem rescaled_trace {B l : ℝ} (hB : 0 < B) (hl : 0 < l)
    (h : TimeTrace V H (timeUnit B l*a) (timeUnit B l*b)) :
    TimeTrace (rescaledVelocity B l V) (rescaledSlope B l H) a b :=
  pull_trace (timeUnit_pos hB hl) (U B l)⁻¹ h


end CriticalNS.Scale
