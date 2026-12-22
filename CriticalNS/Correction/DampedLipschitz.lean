module

public import CriticalNS.Correction.DampedSlope
public import CriticalNS.Correction.DampedAppliedCorrection
import Mathlib.Tactic.Positivity

/-!
# 时间原函数在每阶空间范数中 Lipschitz 连续

同一空间阶以下所有有序偏导及所有空间点共用一个常数。
斜率只在几乎每个时刻有界，原函数估计覆盖全部闭区间和所有开关时刻。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {a b L : ℝ} {V H : Velocity}

def BoundedPartialsOn (H : Velocity) (a b : ℝ) : Prop :=
  ∀ l, ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, ‖partialsSlice l (H t) x‖ ≤ C

def TimeLipschitzOn (V : Velocity) (a b : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ≥0, ∀ l : List Axis, l.length ≤ k → ∀ x,
    LipschitzOnWith C (fun t => partialsSlice l (V t) x) (Icc a b)

theorem BoundedPartialsOn.lipschitz (h : BoundedPartialsOn H a b)
    (hp : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b) :
    TimeLipschitzOn V a b := by
  choose C hC using h
  intro k
  refine ⟨(words k).sup C,fun l hl x => ?_⟩
  exact ((hp l x).lipschitz ((hC l).mono fun _ ht => ht x)).weaken
    (Finset.le_sup (f := C) (mem_words.mpr hl))

theorem TimeLipschitzOn.continuous (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) (l : List Axis) :
    ContinuousOn (Function.uncurry fun t => partialsSlice l (V t)) (Icc a b ×ˢ univ) := by
  obtain ⟨C,hC⟩ := h l.length
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith _ C
    (fun t ht => (smooth_partialsSlice (hs t ht) l).continuous.continuousOn)
    (fun x _ => hC l le_rfl x)

theorem TimeLipschitzOn.transport (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hd : ∀ t ∈ Icc a b, divergenceX (V t) = 0) :
    TransportOn V a b := ⟨h.continuous hs [],hs,hd⟩

theorem BoundedPartialsOn.curl (h : BoundedPartialsOn H a b)
    (hs : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)) (L : ℝ) :
    BoundedPartialsOn (fun t => physicalCurl L (H t)) a b := by
  intro l
  choose C hC using h
  refine ⟨(‖L⁻¹‖ * ∑ j, (C (j::l) : ℝ)).toNNReal,?_⟩
  filter_upwards [hs,ae_all_iff.mpr (fun j => hC (j::l))] with t ht hc
  intro x
  rw [physicalCurl,partialsSlice_smul (smooth_curlX ht),partialsSlice_curlX ht,
    Pi.smul_apply,norm_smul]
  exact (mul_le_mul_of_nonneg_left ((norm_curlX_le _ _).trans
    (Finset.sum_le_sum fun j _ => hc j x)) (norm_nonneg _)).trans (Real.le_coe_toNNReal _)

theorem BoundedPartialsOn.sum {ι : Type} [Fintype ι] {Y : ι → Velocity}
    (h : ∀ i, BoundedPartialsOn (Y i) a b)
    (hs : ∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (Y i t)) :
    BoundedPartialsOn (fun t => ∑ i, Y i t) a b := by
  intro l
  choose C hC using fun i => h i l
  refine ⟨∑ i, C i,?_⟩
  filter_upwards [ae_all_iff.mpr hs,ae_all_iff.mpr hC] with t ht hc
  intro x
  rw [partialsSlice_sum (fun i => ht i),Finset.sum_apply,NNReal.coe_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hc i x)

theorem BoundedPartialsOn.total {ι : Type} [Fintype ι] {Y : ι → Velocity}
    (h : ∀ i, BoundedPartialsOn (Y i) a b)
    (hs : ∀ i, ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (Y i t)) (L : ℝ) :
    BoundedPartialsOn (totalVelocity L Y) a b :=
  BoundedPartialsOn.sum (Y := fun i t => physicalCurl L (Y i t))
    (fun i => (h i).curl (hs i) L)
    (fun i => (hs i).mono fun _ ht => smooth_physicalCurl ht L)

variable {o q : ℤ} {B ℓ A U p c ν ρ P Q K : ℝ} {v : Velocity}
  {s : ℤ → ℝ} {F G : ℝ → Residual} {n : ℕ}
  {Z : ↥(Finset.Ico o q) → ℝ → Residual} {hc : c < 1/4}
  {Y : Bands L ℓ → ℤ → ℝ → Slice} {T : Bands L ℓ → Option ℝ}

theorem appliedSlope_bounded (hv : TransportOn v a b) (hL : 0 < L) (hB : 1 ≤ B)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, JointBound o q L ℓ B A p hc v a b s w (Y w))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) :
    BoundedPartialsOn (appliedSlope hL B v a b s Y Z T w) a b := by
  have hd := wavelength_pos hL w
  exact fun l => correctedSlope_bound hd hL (hd.trans_le (coarseRadius_ge hB hd))
    hv.continuous hs (R := fun _ => A * Scale.τ B) (hY w).1
    (fun j _ => timeWeights_smooth (T w) s j) hZ l


theorem applied_time_lipschitz (hv : TransportOn v a b) (hL : 0 < L) (hB : 1 ≤ B)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, AppliedBand hL A p hc v a b F G s Y hZ T w) :
    let V := appliedPotential hL v a b s Y hZ T
    let X := appliedSlope hL B v a b s Y Z T
    (∀ w, TimeLipschitzOn (V w) a b ∧
      TimeLipschitzOn (fun t => physicalCurl L (V w t)) a b) ∧
    BoundedPartialsOn (totalVelocity L X) a b ∧
    TimeLipschitzOn (totalVelocity L V) a b ∧
    TransportOn (totalVelocity L V) a b := by
  intro V X
  have h (w) := (hY w).2
  have hx (w) : BoundedPartialsOn (X w) a b :=
    appliedSlope_bounded hv hL hB hs hZ (fun j => (hY j).1) T w
  have hf (w) := (h w).smooth
  have hg (w) := (h w).slope
  have hp (w) := (h w).primitive
  have hz := BoundedPartialsOn.total hx hg L
  have ht : TimeLipschitzOn (totalVelocity L V) a b :=
    hz.lipschitz (totalVelocity_primitive hf hg hp L)
  refine ⟨fun w => ⟨(hx w).lipschitz (hp w),?_⟩,hz,ht,
    ht.transport (fun t ht => smooth_totalVelocity L (fun w => hf w t ht))
      (fun t ht => totalVelocity_solenoidal L (fun w => hf w t ht))⟩
  exact ((hx w).curl (hg w) L).lipschitz fun l x =>
    physicalCurl_primitive_partials L x (hf w) (hg w) (fun j => hp w j x) l

theorem TimeCorrection.start {hL : 0 < L}
    {V H E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) (hab : a ≤ b) :
    (∀ w, V w a = 0) ∧ totalVelocity L V a = 0 := by
  refine ⟨fun w => funext fun x => ?_,funext fun x => ?_⟩
  · exact ((h.evolution w).primitive [] x).start hab
  exact (h.primitive [] x).start hab

end CriticalNS.Damped
