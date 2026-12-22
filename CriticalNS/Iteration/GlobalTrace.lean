module

public import CriticalNS.Iteration.TimePull
public import CriticalNS.Iteration.PulseRegularity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 只在紧时间区间要求全阶 Lipschitz 正则性。时间斜率在所有空间点
共用一个例外零测集，有限和、投影、时间伸缩保留此性质。 -/

@[expose] public section
noncomputable section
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

def GlobalTrace (V H : Velocity) := ∀ a b, a ≤ b → TimeTrace V H a b

theorem ae_from_intervals {P : ℝ → Prop}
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

theorem strong_derivative (h : GlobalTrace V H) :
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
