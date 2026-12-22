module

public import CriticalNS.Iteration.DampedMoving
public import CriticalNS.Vortex.CompactDerivatives
public import CriticalNS.Vortex.BogovskiiLeibniz

/-!
# 移动局域化保持所有阶的时间 Lipschitz 连续性

空间微分在密度与输入之间逐项分配，再使用零阶的时间差分估计。
此处只处理固定一步的正则性，常数允许依赖这一步。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Bogovskii Chart MeasureTheory Set Filter Metric
open scoped Topology NNReal ContDiff

variable {I : Set ℝ} {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}
  {V : Velocity}

namespace Bogovskii

theorem weighted_dirs_time_control {F G : ℝ → Vec → ℝ}
    (hF : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (F s)))
    (hG : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (G s)))
    (hf : ∀ s ∈ I, ContDiff ℝ ∞ (F s)) (hg : ∀ s ∈ I, ContDiff ℝ ∞ (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2)) (l : List Axis) :
    TimeControl I (fun s => dirs (l.map Hill.axis) (weighted id (F s) (G s) id)) := by
  induction l using List.reverseRec generalizing F G with
  | nil =>
    exact weighted_time_control (hF []) (hG []) (fun s hs => (hf s hs).continuous)
      (fun s hs => (hg s hs).continuous) h₀ h₁
  | append_singleton l j ih =>
    have hc {U : ℝ → Vec → ℝ}
        (hU : ∀ k : List Axis, TimeControl I (fun s => dirs (k.map Hill.axis) (U s)))
        (k : List Axis) :
        TimeControl I (fun s => dirs (k.map Hill.axis) (dir (Hill.axis j) (U s))) := by
      simpa only [List.map_append,List.map_singleton,dirs_append,dirs_cons,dirs_nil]
        using hU (k++[j])
    have hA := ih (G := fun s => dir (Hill.axis j) (G s)) hF (hc hG) hf
      (fun s hs => contDiff_dir _ (hg s hs)) h₀
      (fun s hs => (tsupport_dir _ _).trans (h₁ s hs))
    have hB := ih (F := fun s => dir (Hill.axis j) (F s)) (hc hF) hG
      (fun s hs => contDiff_dir _ (hf s hs)) hg
      (fun s hs => (tsupport_dir _ _).trans (h₀ s hs)) h₁
    refine (hA.add hB).congr fun s hs x => ?_
    rw [List.map_append,List.map_singleton,dirs_append,dirs_cons,dirs_nil,
      dirs_dir_weighted (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs) contDiff_id contDiff_id,
      Pi.add_apply]

theorem curlAdj_dirs_time_control {F : ℝ → Vec → ℝ} {G : ℝ → Vec → Vec}
    (hF : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (F s)))
    (hG : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (G s)))
    (hf : ∀ s ∈ I, ContDiff ℝ ∞ (F s)) (hg : ∀ s ∈ I, ContDiff ℝ ∞ (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2)) (l : List Axis) :
    TimeControl I (fun s => dirs (l.map Hill.axis) (curlAdj (F s) (G s))) := by
  have he (i : Axis) := weighted_dirs_time_control (G := fun s x => G s x i) hF
    (fun k => ((hG k).coord i).congr fun s hs x => by rw [dirs_coord (hg s hs)])
    hf (fun s hs => (contDiff_piLp 2).mp (hg s hs) i) h₀
    (fun s hs => (tsupport_coord _ i).trans (h₁ s hs)) l
  refine TimeControl.of_coords fun i => ?_
  refine (((he (i+1)).coord (i+2)).sub ((he (i+2)).coord (i+1))).congr fun s hs x => ?_
  rw [dirs_curlAdj_apply (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs)]

end Bogovskii

namespace Fourier

theorem compactVectorLift_derivatives (hσ : σ < 1/2)
    (hv : ∀ l, TimeControl I (fun t => partialsSlice l (V t)))
    (hs : ∀ s ∈ I, SmoothSlice (V s))
    (hm : ∀ s ∈ I, ∀ x, σ < flatDist x 0 → V s x = 0) (l : List Axis) :
    TimeControl I (fun s => dirs (l.map Hill.axis) (compactVectorLift (V s))) := by
  refine (compactVectorLift_control (hv l)).congr fun s h x => ?_
  ext i
  rw [← congrFun (dirs_coord (compactVectorLift_smooth hσ (hs s h) (hm s h)) _ i) x]
  change compactLift (fun y => partialsSlice l (V s) y i) x =
    dirs _ (compactLift (fun y => V s y i)) x
  rw [← coordDerivs_eq_dirs,coordDerivs_compactLift hσ (hs s h i) (component_outside (hm s h) i)]
  simp only [partialsSlice_apply]

theorem unitCurlAdj_derivatives_control (hR : ∀ s, 0 < R s)
    {K : ℝ≥0} (hr : LipschitzOnWith K R (Icc a b))
    (h₀ : ∀ s ∈ Icc a b, R s/16 ≤ σ) (hσ : σ < 1/2)
    (hv : ∀ l, TimeControl (Icc a b) (fun t => partialsSlice l (V t)))
    (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hm : ∀ s ∈ Icc a b, ∀ x, σ < flatDist x 0 → V s x = 0) (l : List Axis) :
    TimeControl (Icc a b) (fun s => partialsSlice l (unitCurlAdj (hR s) (V s))) := by
  have hc s h := compactVectorLift_smooth hσ (hs s h) (hm s h)
  have he := curlAdj_dirs_time_control
    (fun k => density_derivatives_control hR hr h₀ (k.map Hill.axis))
    (compactVectorLift_derivatives hσ hv hs hm) (fun s _ => density_smooth (hR s)) hc
    (fun s h => (density_tsupport (hR s)).subset.trans
      (closedBall_subset_closedBall ((h₀ s h).trans hσ.le)))
    (fun s h => (compactVectorLift_support (hm s h)).trans (closedBall_subset_closedBall hσ.le)) l
  refine (he.comp rep).congr fun s h x => ?_
  have hu := curlAdj_lift_support (hR s) (h₀ s h) (hm s h)
  have hg := contDiff_curlAdj (density_smooth (hR s)) (hc s h)
    (density_tsupport (hR s)).subset (compactVectorLift_support (hm s h))
  rw [unitCurlAdj_eq_period (hR s) (h₀ s h) hσ (hm s h),partialsSlice_period hσ hu hg,
    period_eq_rep hσ ((support_coordDerivs _ _).trans hu),coordDerivs_eq_dirs]

theorem partials_time_control (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (j : Axis) (k : List Axis) :
    TimeControl I (fun s => partials k (partialX j (χ s))) := by
  simpa only [partials_append,partials_cons,partials_nil] using hχ (k++[j])

private theorem smooth_mul_pair {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) :
    SmoothScalar (fun x => f x * g x) := ContDiff.mul hf hg

theorem mul_partials_control (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (hψ : ∀ l, TimeControl I (fun s => partials l (ψ s)))
    (hf : ∀ s ∈ I, SmoothScalar (χ s)) (hg : ∀ s ∈ I, SmoothScalar (ψ s))
    (l : List Axis) : TimeControl I (fun s => partials l (fun x => χ s x * ψ s x)) := by
  induction l using List.reverseRec generalizing χ ψ with
  | nil => exact (hχ []).mul (hψ [])
  | append_singleton l j ih =>
    have hA := ih (χ := fun s => partialX j (χ s)) (partials_time_control hχ j) hψ
      (fun s hs => (hf s hs).partialX j) hg
    have hB := ih (ψ := fun s => partialX j (ψ s)) hχ (partials_time_control hψ j)
      hf (fun s hs => (hg s hs).partialX j)
    refine (hA.add hB).congr fun s hs x => ?_
    have he : partialX j (fun y => χ s y * ψ s y) =
        (fun y => partialX j (χ s) y * ψ s y) + (fun y => χ s y * partialX j (ψ s) y) :=
      funext (partialX_mul (hf s hs) (hg s hs) j)
    rw [partials_append,partials_cons,partials_nil,he,
      partials_add (smooth_mul_pair ((hf s hs).partialX j) (hg s hs))
        (smooth_mul_pair (hf s hs) ((hg s hs).partialX j)),Pi.add_apply]

theorem component_partials_control
    (hv : ∀ l, TimeControl I (fun t => partialsSlice l (V t))) (i : Axis) (l : List Axis) :
    TimeControl I (fun t => partials l (fun x => V t x i)) :=
  ((hv l).coord i).congr fun _ _ x => partialsSlice_apply _ _ x i

theorem smul_partials_control (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (hv : ∀ l, TimeControl I (fun t => partialsSlice l (V t)))
    (hf : ∀ s ∈ I, SmoothScalar (χ s)) (hg : ∀ s ∈ I, SmoothSlice (V s))
    (l : List Axis) : TimeControl I (fun s => partialsSlice l (fun x => χ s x • V s x)) := by
  refine TimeControl.of_coords fun i => ?_
  refine (mul_partials_control hχ (component_partials_control hv i) hf
    (fun s h => hg s h i) l).congr fun s _ x => ?_
  simp only [partialsSlice_apply,PiLp.smul_apply,smul_eq_mul]

theorem cutoffCross_derivatives_control
    (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (hv : ∀ l, TimeControl I (fun t => partialsSlice l (V t)))
    (hf : ∀ s ∈ I, SmoothScalar (χ s)) (hg : ∀ s ∈ I, SmoothSlice (V s))
    (l : List Axis) : TimeControl I (fun s => partialsSlice l (cutoffCross (χ s) (V s))) := by
  have he (i j : Axis) := mul_partials_control (component_partials_control hv i)
    (partials_time_control hχ j) (fun s h => hg s h i) (fun s h => (hf s h).partialX j) l
  refine TimeControl.of_coords fun i => ?_
  refine ((he (i+1) (i+2)).sub (he (i+2) (i+1))).congr fun s hs x => ?_
  simp only [partialsSlice_apply,cutoffCross_apply]
  exact (congrFun (partials_sub (smooth_mul_pair (hg s hs (i+1)) ((hf s hs).partialX (i+2)))
    (smooth_mul_pair (hg s hs (i+2)) ((hf s hs).partialX (i+1))) l) x).symm

namespace MovingCut

theorem derivatives_control (h : MovingCut a b σ R R' χ ψ)
    (hl : TimeLipschitzOn V a b) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) (l : List Axis) :
    TimeControl (Icc a b) (fun s => partialsSlice l (h.localInput V s)) := by
  obtain ⟨_,hr⟩ := h.lip
  have hV := hl.control hs
  have hA := smul_partials_control h.control hV h.smooth hs l
  have hf s h' := cutoffCross_smooth (h.smooth s h') (hs s h')
  have hm s h' := cutoffCross_outside (h.support s h') (V s)
  have hB := unitCurlAdj_derivatives_control h.pos hr h.radius h.small
    (cutoffCross_derivatives_control h.control hV h.smooth hs) hf hm l
  refine (hA.add hB).congr fun s h' x => ?_
  have hg : SmoothSlice (fun y => χ s y • V s y) :=
    fun i => ContDiff.mul (h.smooth s h') (hs s h' i)
  exact (congrFun (partialsSlice_add hg
    (unitCurlAdj_smooth (h.pos s) (h.radius s h') h.small (hf s h') (hm s h')) l) x).symm

theorem lipschitz (h : MovingCut a b σ R R' χ ψ)
    (hl : TimeLipschitzOn V a b) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) :
    TimeLipschitzOn (h.localInput V) a b := by
  choose C _ hC using h.derivatives_control hl hs
  intro k
  refine ⟨(words k).sup C,fun l hh x => ?_⟩
  exact (hC l x).weaken (Finset.le_sup (f := C) (mem_words.mpr hh))

end MovingCut
end Fourier
end CriticalNS
