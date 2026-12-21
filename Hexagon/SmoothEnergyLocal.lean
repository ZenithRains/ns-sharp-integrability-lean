module

public import Hexagon.SpaceTimeTest
public import Hexagon.DampedSpatialTest
public import Hexagon.DampedSliceDiv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-!
# 光滑速度的逐时无散性

正时间光滑只在时间开集内部要求。局部时间截断给出真正的周期测试场，
故弱方程可直接作用于任意内点附近的速度。无需指定零时刻或端点的值。
-/

@[expose] public section
noncomputable section
namespace Hexagon.SmoothEnergy

open MeasureTheory Set Filter Hexagon.Fourier
open scoped Topology ContDiff RealInnerProductSpace

variable {I J : Set ℝ} {u v : Velocity} {t : ℝ} {ψ : Torus → ℝ}

def SmoothOn (I : Set ℝ) (u : Velocity) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × (Axis → ℝ) => u z.1 (project z.2)) (I ×ˢ univ)

theorem SmoothOn.test_at (h : SmoothOn I u) (ho : IsOpen I) (ht : t ∈ I) :
    ∃ J : Set ℝ, IsOpen J ∧ t ∈ J ∧ J ⊆ I ∧ ∃ v : Velocity, Test I v ∧ EqOn v u J := by
  obtain ⟨r,hr,hrI⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ht)
  let f : ContDiffBump t := ⟨r/4,r/2,by linarith,by linarith⟩
  have hfI : tsupport (⇑f) ⊆ I := by
    rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r/2 < r; linarith)).trans hrI
  let v : Velocity := fun s x => f s • u s x
  refine ⟨Metric.ball t f.rIn,Metric.isOpen_ball,Metric.mem_ball_self f.rIn_pos,
    (Metric.ball_subset_ball (by change r/4 ≤ r; linarith)).trans hrI,v,⟨?_,tsupport (⇑f),
      f.hasCompactSupport,hfI,?_⟩,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1 ∈ I
    · exact (f.contDiff.comp contDiff_fst).contDiffAt.smul
        (h.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hz,trivial⟩))
    have he : (⇑f) =ᶠ[𝓝 z.1] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h' => hz (hfI h'))
    refine (contDiffAt_const (c := (0:Vec))).congr_of_eventuallyEq ?_
    filter_upwards [he.comp_tendsto (continuous_fst.continuousAt (x := z))] with p hp
    change f p.1 = 0 at hp
    simp [v,hp]
  · intro s hs x
    simp [v,image_eq_zero_of_notMem_tsupport hs]
  intro s hs
  funext x
  simp [v,f.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]

theorem SmoothOn.slice (h : SmoothOn I u) (ho : IsOpen I) (ht : t ∈ I) :
    SmoothSlice (u t) := by
  obtain ⟨_,_,ht',_,_,hv,he⟩ := h.test_at ho ht
  rw [← he ht']
  exact hv.smoothSlice _

theorem continuous_spatialIntegral {F : ℝ → Torus → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (fun t => ∫ x, F t x ∂dx) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := dx) hf isCompact_univ)

theorem detect {g : ℝ → ℝ} (ho : IsOpen J) (hg : Continuous g)
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ J →
      (∫ r, f r * g r) = 0) (ht : t ∈ J) : g t = 0 := by
  have he : g =ᵐ[volume.restrict J] 0 :=
    (ae_restrict_iff' ho.measurableSet).mpr (ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.continuousOn.locallyIntegrableOn ho.measurableSet) h)
  exact Measure.eqOn_of_ae_eq he hg.continuousOn continuousOn_const
    (by rw [ho.interior_eq]; exact subset_closure) ht

theorem gradient_pair (h : SolvesOn I u) (hj : IsOpen J) (hji : J ⊆ I)
    (hv : Test I v) (he : EqOn v u J) (ht : t ∈ J) (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, v t x i * partialX i ψ x ∂dx) = 0 := by
  let P := fun r => ∫ x, ∑ i, v r x i * partialX i ψ x ∂dx
  have hc : Continuous P := continuous_spatialIntegral <| continuous_finsetSum _
    (fun i _ => (hv.component i).continuous.mul ((hψ.partialX i).continuous.comp continuous_snd))
  apply detect hj hc _ ht
  intro f hf hs hsub
  have hx : Test I (fun r x => f r * ψ x) :=
    ⟨(smooth_time_scalar_test hf hs hψ).1,tsupport f,hs,hsub.trans hji,
      fun r hr x => by simp [image_eq_zero_of_notMem_tsupport hr]⟩
  obtain ⟨hi,hz⟩ := h.2.1 _ hx
  rw [timeSpace,integral_prod _ hi] at hz
  have h₀ : ∀ r ∉ I, f r * P r = 0 :=
    fun r hr => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      (fun hr' => hr (hji (hsub hr')))) _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h₀]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun r => ?_)) hz
  by_cases hm : r ∈ J
  · simp only [P,he hm,← integral_const_mul,divPair,partialX_const_mul hψ,Finset.mul_sum,
      mul_left_comm (f r)]
  have hf₀ : f r = 0 := image_eq_zero_of_notMem_tsupport (fun hr => hm (hsub hr))
  simp [divPair,hf₀,partialX]

theorem solenoidal (h : SolvesOn I u) (hj : IsOpen J) (hji : J ⊆ I)
    (hv : Test I v) (he : EqOn v u J) (ht : t ∈ J) : divergenceX (v t) = 0 := by
  have hs := hv.smoothSlice t
  have hd := smooth_divergenceX hs
  have hi := integral_inner_gradientX hd hs
  simp_rw [real_inner_comm _ (gradientX _ _),Hill.inner_sum] at hi
  have hi₀ := neg_eq_zero.mp (hi.symm.trans (gradient_pair h hj hji hv he ht hd))
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (divergenceX (v t) x))
    ((hd.continuous.mul hd.continuous).integrable_of_hasCompactSupport
      (μ := dx) (.of_compactSpace _))).mp hi₀
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  exact Measure.eq_of_ae_eq (ha.mono fun x hx => mul_self_eq_zero.mp hx)
    hd.continuous continuous_const

theorem SmoothOn.solenoidal (hs : SmoothOn I u) (ho : IsOpen I) (h : SolvesOn I u) (ht : t ∈ I) :
    divergenceX (u t) = 0 := by
  obtain ⟨_,hj,ht',hji,_,hv,he⟩ := hs.test_at ho ht
  rw [← he ht']
  exact SmoothEnergy.solenoidal h hj hji hv he ht'

end Hexagon.SmoothEnergy
