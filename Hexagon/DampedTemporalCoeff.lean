module

public import Hexagon.GlobalTrace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# 全阶空间 Lipschitz 控制下的时间差商

空间频率权重直接由纯偏导控制。每个时间差商都有相同的快速衰减上界，
在共同的满测时间集上，逐个 Fourier 系数求导仍有任意阶可和矩。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier MeasureTheory UnitAddTorus Set Filter
open scoped Topology NNReal Real ContDiff

variable {a b t C : ℝ} {u : Slice} {v : Velocity}

def temporalCoeff (v : Velocity) (i : Axis) (k : Axis → ℤ) (t : ℝ) :=
  mFourierCoeff (fun x => (v t x i : ℂ)) k

theorem coeff_of_bound {f : Torus → ℝ} (hf : ∀ x, |f x| ≤ C) (k : Axis → ℤ) :
    ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ≤ C := by
  rw [mFourierCoeff_eq_integral_dx]
  refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun x => ?_)).trans_eq
    (by rw [volume_one,mul_one])
  rw [norm_mul,norm_mFourier_apply,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact hf x

theorem partials_replicate (j : Axis) (n : ℕ) (f : Torus → ℝ) :
    partials (List.replicate n j) f = (partialX j)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,partials_cons,ih,Function.iterate_succ_apply']

theorem coeff_moment_of_bound (hu : SmoothSlice u) (p : ℕ)
    (h : ∀ l : List Axis, l.length ≤ p → ∀ x, ‖partialsSlice l u x‖ ≤ C)
    (i : Axis) (k : Axis → ℤ) :
    (1+‖k‖)^p * ‖mFourierCoeff (fun x => (u x i : ℂ)) k‖ ≤ C := by
  have hb (l) (hl : l.length ≤ p) (x) : |partials l (fun y => u y i) x| ≤ C := by
    rw [← partialsSlice_apply,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (h l hl x)
  by_cases hk : k = 0
  · rw [hk,norm_zero,add_zero,one_pow,one_mul]
    exact coeff_of_bound (hb [] (Nat.zero_le _)) 0
  obtain ⟨j,hj⟩ := exists_axis_norm_ge hk
  have hc := coeff_of_bound (hb (List.replicate p j) (by simp)) k
  rw [partials_replicate,mFourierCoeff_iterate_partialX (hu i),norm_mul,norm_pow] at hc
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj p)
    (norm_nonneg _)) hc

namespace TimeLipschitzOn

theorem coeff_increment (hl : TimeLipschitzOn v a b) (hs : ∀ t, SmoothSlice (v t))
    (p : ℕ) :
    ∃ C : ℝ≥0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ i k,
      (1+‖k‖)^p * ‖temporalCoeff v i k s - temporalCoeff v i k t‖ ≤ C * dist s t := by
  obtain ⟨C,hC⟩ := hl p
  refine ⟨C,fun s hs' t ht i k => ?_⟩
  have h (l : List Axis) (hh : l.length ≤ p) (x) :
      ‖partialsSlice l (v s - v t) x‖ ≤ C*dist s t := by
    rw [partialsSlice_sub (hs s) (hs t),Pi.sub_apply,← dist_eq_norm_sub]
    exact (hC l hh x).dist_le_mul s hs' t ht
  rw [temporalCoeff,temporalCoeff,← mFourierCoeff_real_sub (hs s i) (hs t i)]
  exact coeff_moment_of_bound ((hs s).sub (hs t)) p h i k

theorem coeff_deriv_ae (hl : TimeLipschitzOn v a b) (hs : ∀ t, SmoothSlice (v t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i k, DifferentiableAt ℝ (temporalCoeff v i k) t := by
  obtain ⟨C,hC⟩ := hl.coeff_increment hs 0
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
  have h : LipschitzOnWith C (temporalCoeff v i k) (Icc a b) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun s h₁ t h₂ => ?_
    simpa only [pow_zero,one_mul,dist_eq_norm_sub] using hC s h₁ t h₂ i k
  filter_upwards [h.ae_differentiableWithinAt_real measurableSet_Icc,MovingCut.interior_ae a b]
    with t hd ht
  exact hd.differentiableAt (Icc_mem_nhds ht.1 ht.2)

theorem coeff_slope_bound (hl : TimeLipschitzOn v a b) (hs : ∀ t, SmoothSlice (v t))
    (ht : t ∈ Ioo a b) (p : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ s in 𝓝[≠] t, ∀ i k,
      (1+‖k‖)^p * ‖slope (temporalCoeff v i k) t s‖ ≤ C := by
  obtain ⟨C,hC⟩ := hl.coeff_increment hs p
  refine ⟨C,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
    self_mem_nhdsWithin] with s hs' hne
  intro i k
  have hst : 0 < ‖s-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [slope_def_module,norm_smul,norm_inv,mul_left_comm,inv_mul_le_iff₀ hst,mul_comm ‖s-t‖,
    ← dist_eq_norm_sub s t]
  exact hC s hs' t (Ioo_subset_Icc_self ht) i k

theorem deriv_moments (hl : TimeLipschitzOn v a b) (hs : ∀ t, SmoothSlice (v t))
    (ht : t ∈ Ioo a b) (hd : ∀ i k, DifferentiableAt ℝ (temporalCoeff v i k) t)
    (i : Axis) :
    SummableMoments (fun k => deriv (temporalCoeff v i k) t) := by
  intro p
  obtain ⟨C,hC⟩ := hl.coeff_slope_bound hs ht (p+4)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (summable_inv_pow_four.mul_left (C:ℝ))
  intro k
  have h := le_of_tendsto (((hd i k).hasDerivAt.tendsto_slope.norm).const_mul ((1+‖k‖)^(p+4)))
    (hC.mono (fun _ h => h i k))
  dsimp only
  rw [pow_add,mul_right_comm] at h
  rwa [mul_one_div,le_div_iff₀ (by positivity : 0 < (1+‖k‖)^4)]

end TimeLipschitzOn

def temporalSlope (v : Velocity) (t : ℝ) (x : Torus) : Vec :=
  WithLp.toLp 2 fun i => realSynthesis (fun k => deriv (temporalCoeff v i k) t) x

theorem temporalCoeff_slope (hs : ∀ t, SmoothSlice (v t))
    (t s : ℝ) (i : Axis) (k : Axis → ℤ) :
    slope (temporalCoeff v i k) t s =
      mFourierCoeff (fun x => (slope v t s x i : ℂ)) k := by
  simp only [slope_def_module,temporalCoeff,Pi.smul_apply,PiLp.smul_apply,Pi.sub_apply,
    PiLp.sub_apply,smul_eq_mul,mFourierCoeff_real_const_mul,
    mFourierCoeff_real_sub (hs s i) (hs t i),Complex.real_smul]

theorem TimeLipschitzOn.slope_limit_coord
    (hl : TimeLipschitzOn v a b) (hs : ∀ t, SmoothSlice (v t))
    (ht : t ∈ Ioo a b) (hd : ∀ i k, DifferentiableAt ℝ (temporalCoeff v i k) t)
    (i : Axis) (x : Torus) :
    Tendsto (fun s => slope v t s x i) (𝓝[≠] t) (𝓝 (temporalSlope v t x i)) := by
  let f := fun s k => slope (temporalCoeff v i k) t s * mFourier k x
  let g := fun k => deriv (temporalCoeff v i k) t * mFourier k x
  obtain ⟨C,hC⟩ := hl.coeff_slope_bound hs ht 4
  have hc : ∀ᶠ s in 𝓝[≠] t, ∀ k, ‖f s k‖ ≤ (C:ℝ) * (1/(1+‖k‖)^4) := by
    filter_upwards [hC] with s h k
    dsimp only [f]
    rw [norm_mul,norm_mFourier_apply,mul_one,mul_one_div,
      le_div_iff₀ (by positivity),mul_comm]
    exact h i k
  have hx := tendsto_tsum_of_dominated_convergence (f := f) (g := g)
    (summable_inv_pow_four.mul_left (C:ℝ)) (fun k =>
      (hd i k).hasDerivAt.tendsto_slope.mul_const (mFourier k x)) hc
  refine (Complex.continuous_re.continuousAt.tendsto.comp hx).congr' ?_
  filter_upwards with s
  have he : (∑' k, f s k) = (slope v t s x i : ℂ) := by
    simp only [f,temporalCoeff_slope hs]
    exact (hasSum_mFourier_apply ((smooth_slope (hs s) (hs t)) i) x).tsum_eq
  exact (congrArg Complex.re he).trans (Complex.ofReal_re _)

theorem TimeLipschitzOn.slope_limit
    (hl : TimeLipschitzOn v a b) (hs : ∀ t, SmoothSlice (v t))
    (ht : t ∈ Ioo a b) (hd : ∀ i k, DifferentiableAt ℝ (temporalCoeff v i k) t)
    (x : Torus) : HasDerivAt (fun s => v s x) (temporalSlope v t x) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hh : Tendsto (fun s i => slope v t s x i) (𝓝[≠] t)
      (𝓝 fun i => temporalSlope v t x i) :=
    tendsto_pi_nhds.mpr (fun i => hl.slope_limit_coord hs ht hd i x)
  have h := (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).continuousAt.tendsto.comp hh
  exact h

theorem TimeLipschitzOn.trace (hl : TimeLipschitzOn v a b) (hs : ∀ t, SmoothSlice (v t)) :
    TimeTrace v (temporalSlope v) a b := by
  have he := (hl.coeff_deriv_ae hs).and (MovingCut.interior_ae a b)
  exact ⟨fun t _ => hs t,he.mono fun t ht i =>
    smooth_realSynthesis (hl.deriv_moments hs ht.2 ht.1 i),hl,
    he.mono fun t ht x => hl.slope_limit hs ht.2 ht.1 x⟩

theorem globalTrace_of_lipschitz (hs : ∀ t, SmoothSlice (v t))
    (hl : ∀ a b, TimeLipschitzOn v a b) : GlobalTrace v (temporalSlope v) :=
  fun a b _ => (hl a b).trace hs

open scoped ComplexConjugate

theorem temporal_deriv_conj
    (hd : ∀ i k, DifferentiableAt ℝ (temporalCoeff v i k) t)
    (i : Axis) (k : Axis → ℤ) :
    deriv (temporalCoeff v i (-k)) t = conj (deriv (temporalCoeff v i k) t) := by
  have e : temporalCoeff v i (-k) = Complex.conjCLE.toContinuousLinearMap ∘ temporalCoeff v i k :=
    funext fun s => mFourierCoeff_real_neg (fun y => v s y i) k
  rw [e]
  exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hd i k).hasDerivAt).deriv

theorem temporalSlope_partial (hl : TimeLipschitzOn v a b)
    (hs : ∀ t, SmoothSlice (v t)) (ht : t ∈ Ioo a b)
    (hd : ∀ i k, DifferentiableAt ℝ (temporalCoeff v i k) t) (j : Axis) :
    temporalSlope (fun s => partialSlice j (v s)) t = partialSlice j (temporalSlope v t) := by
  ext x i
  rw [partialSlice_apply]
  change realSynthesis (fun k => deriv (temporalCoeff (fun s => partialSlice j (v s)) i k) t) x =
    partialX j (realSynthesis (fun k => deriv (temporalCoeff v i k) t)) x
  rw [partialX_realSynthesis (hl.deriv_moments hs ht hd i) (temporal_deriv_conj hd i)]
  congr 2
  funext k
  have he : temporalCoeff (fun s => partialSlice j (v s)) i k =
      fun s => 2*(π:ℂ)*Complex.I*(k j)* temporalCoeff v i k s := by
    funext s
    simp only [temporalCoeff,partialSlice_apply,mFourierCoeff_partialX (hs s i)]
  rw [he]
  exact ((hd i k).hasDerivAt.const_mul _).deriv

variable {H : Velocity}

theorem GlobalTrace.partial (h : GlobalTrace v H) (j : Axis) :
    GlobalTrace (fun t => partialSlice j (v t)) (fun t => partialSlice j (H t)) := by
  intro a b hab
  have h₀ := h a b hab
  have hl := h₀.lip.partials [j]
  have hs (t) := smooth_partialSlice (h.smooth t) j
  have h₁ := hl.trace hs
  have h₂ := h₀.lip.trace h.smooth
  refine ⟨fun t _ => hs t,h₀.slope.mono (fun _ ht => smooth_partialSlice ht _),hl,?_⟩
  filter_upwards [h₀.lip.coeff_deriv_ae h.smooth,MovingCut.interior_ae a b,h₀.derivative,
    h₁.derivative,h₂.derivative] with t hd ht he hp hu
  have hv : H t = temporalSlope v t := funext fun x => (he x).unique (hu x)
  rw [hv,← temporalSlope_partial h₀.lip h.smooth ht hd]
  exact hp

theorem GlobalTrace.partials (h : GlobalTrace v H) (l : List Axis) :
    GlobalTrace (fun t => partialsSlice l (v t)) (fun t => partialsSlice l (H t)) := by
  induction l with
  | nil => exact h
  | cons j l ih => exact ih.partial j

theorem GlobalTrace.strong_partials (h : GlobalTrace v H) :
    ∀ᵐ t, ∀ l, HasDerivAt (sliceMap fun s => partialsSlice l (v s))
      (sliceMap (fun s => partialsSlice l (H s)) t) t :=
  ae_all_iff.mpr fun l => (h.partials l).strong_derivative

theorem GlobalTrace.simultaneous (h : GlobalTrace v H) :
    ∀ᵐ t, SimultaneousDerivAt v H t :=
  ae_all_iff.mpr fun l => (h.partials l).derivative

end Hexagon.Damped
