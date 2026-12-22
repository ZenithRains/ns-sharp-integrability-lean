module

public import CriticalNS.Iteration.TestStress
public import CriticalNS.Foundation.Chart
public import CriticalNS.Results.PoissonTestKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! 周期时空测试函数的卷积及混合导数。核只需连续，全部导数由被卷积的测试函数承担。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter Chart CriticalNS.Fourier ContinuousLinearMap
open scoped Topology ENNReal ContDiff

variable {I : Set ℝ} {φ : Velocity} {ψ : ℝ → Torus → ℝ}

/-- 通过有界代表元与核值的联合分布实现光滑参数积分。 -/
theorem Test.spaceConvolution {K : Torus → ℝ} (h : Test I ψ) (hK : Continuous K) :
    Test I (fun t x => ∫ y, K y * ψ t (x-y) ∂dx) := by
  obtain ⟨hf,A,hA,hI,hz⟩ := h
  refine ⟨?_,A,hA,hI,fun t ht x => by simp [hz t ht]⟩
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)
  let G : Torus → Vec × ℝ := fun y => (rep y, K y)
  let S := Metric.closedBall (0:Vec) 1 ×ˢ range K
  have hm : Measurable G := rep_emb.measurable.prodMk hK.measurable
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_range hK)
  have hs' : G ⁻¹' S = univ := eq_univ_of_forall fun y =>
    ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using cube_norm_le (rep_mem y),
      mem_range_self y⟩
  let F : (ℝ × (Axis → ℝ)) → (Vec × ℝ) → ℝ :=
    fun z p => p.2 * ψ z.1 (project (z.2 - L p.1))
  have hc : ContDiff ℝ ∞ (Function.uncurry F) := by
    have hp : ContDiff ℝ ∞
        (fun q : (ℝ × (Axis → ℝ)) × (Vec × ℝ) => (q.1.1,q.1.2 - L q.2.1)) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).sub
        (L.contDiff.comp (contDiff_fst.comp contDiff_snd)))
    exact (contDiff_snd.comp contDiff_snd).mul (hf.comp hp)
  have he (z : ℝ × (Axis → ℝ)) :
      (∫ y, K y * ψ z.1 (project z.2-y) ∂dx) = ∫ p in S, F z p ∂dx.map G := by
    have hF : Continuous (F z) := hc.continuous.comp (continuous_const.prodMk continuous_id)
    rw [Measure.restrict_map hm hs.measurableSet,hs',Measure.restrict_univ,
      integral_map hm.aemeasurable hF.aestronglyMeasurable]
    have hp (y : Torus) : project (z.2 - L (rep y)) = project z.2 - y := by
      change wrap (WithLp.toLp 2 z.2 - rep y) = project z.2 - y
      rw [wrap_sub,wrap_rep]
      rfl
    simp only [F,G,hp]
  rw [funext he]
  exact ContDiff.parametric_integral (μ := dx.map G) (f := F) hs Subset.rfl
    (measure_ne_top _ _) hc

theorem Test.gradientX (h : Test I ψ) : Test I (fun t => Fourier.gradientX (ψ t)) := by
  refine ⟨(contDiff_piLp 2).mpr (fun i => (h.partialX i).smooth),?_⟩
  obtain ⟨A,hA,hI,hz⟩ := h.compact_time
  refine ⟨A,hA,hI,fun t ht x => ?_⟩
  ext i
  simp [Fourier.gradientX,CriticalNS.partialX,hz t ht]

theorem Test.divergenceX (h : Test I φ) : Test I (fun t => Fourier.divergenceX (φ t)) := by
  change Test I (fun t x => ∑ i : Fin 3, CriticalNS.partialX i (fun y => φ t y i) x)
  simp only [Fin.sum_univ_three]
  exact (((h.component 0).partialX 0).add ((h.component 1).partialX 1)).add
    ((h.component 2).partialX 2)

theorem Test.sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → Torus → F} (hf : Test I f) (hg : Test I g) :
    Test I (fun t x => f t x - g t x) := by
  obtain ⟨hf,A,ha,hi,hf₀⟩ := hf
  obtain ⟨hg,B,hb,hj,hg₀⟩ := hg
  refine ⟨hf.sub hg,A ∪ B,ha.union hb,union_subset hi hj,fun t ht x => ?_⟩
  rw [hf₀ t (fun h => ht (Or.inl h)),hg₀ t (fun h => ht (Or.inr h)),sub_self]

theorem smooth_line_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (h : ContDiff ℝ ∞ f) (x v w : X) :
    deriv (fun s : ℝ => deriv (fun r : ℝ => f (x + s • v + r • w)) 0) 0 =
      deriv (fun r : ℝ => deriv (fun s : ℝ => f (x + r • w + s • v)) 0) 0 := by
  have hd := h.differentiable (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (show ContDiff ℝ ∞ (fderiv ℝ f) from h.fderiv_right (by simp)).differentiable (by simp) x
  have he (u z : X) : deriv (fun s : ℝ => deriv (fun r : ℝ => f (x + s • u + r • z)) 0) 0 =
      fderiv ℝ (fderiv ℝ f) x u z := by
    change lineDeriv ℝ (fun y => lineDeriv ℝ f y z) x u = _
    simp_rw [hd.differentiableAt.lineDeriv_eq_fderiv]
    have hz : DifferentiableAt ℝ (fun _ : X => z) x := differentiableAt_const _
    rw [(hD.clm_apply hz).lineDeriv_eq_fderiv,fderiv_clm_apply hD hz]
    simp only [add_apply,comp_apply,flip_apply,fderiv_const_apply,zero_apply,map_zero,zero_add]
  rw [he,he]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem Test.mixed (h : Test I ψ) (t : ℝ) (x : Torus) (i : Axis) :
    deriv (fun s => CriticalNS.partialX i (ψ s) x) t =
      CriticalNS.partialX i (fun y => deriv (fun s => ψ s y) t) x := by
  obtain ⟨y,rfl⟩ := project_surjective x
  have he := smooth_line_comm h.smooth (t,y) (1,0) (0,Pi.single i 1)
  have hd (f : ℝ → ℝ) : deriv (fun s => f (t + s)) 0 = deriv f t := by
    simpa using deriv_comp_const_add f t 0
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,
    smul_eq_mul,mul_one,mul_zero,single_direction,project_add] at he
  have hc (z : Torus) : deriv (fun s => ψ (t+s) z) 0 = deriv (fun s => ψ s z) t :=
    hd (fun s => ψ s z)
  simp only [hc] at he
  rw [← hd (fun s => CriticalNS.partialX i (ψ s) (project y))]
  exact he

theorem Test.timeDifferentiable (h : Test I ψ) (x : Torus) :
    Differentiable ℝ (fun t => ψ t x) := by
  obtain ⟨y,rfl⟩ := project_surjective x
  exact (h.smooth.comp (f := fun t => (t,y)) (contDiff_id.prodMk contDiff_const)).differentiable
    (by simp)

theorem Test.poisson (h : Test I ψ) : Test I (fun t => solvePoisson (ψ t)) := by
  have he (t : ℝ) : solvePoisson (ψ t) =
      fun x => ∫ y, biharmonicKernel y * CriticalNS.laplacianX (ψ t) (x-y) ∂dx :=
    funext (solvePoisson_kernel (h.smoothScalar t))
  simp_rw [he]
  exact h.laplacianX.spaceConvolution continuous_biharmonicKernel

/-- 保留测试场的空间常数分量。 -/
theorem Test.solenoidalPart (h : Test I φ) :
    let v := fun t => φ t - Fourier.gradientX (solvePoisson (Fourier.divergenceX (φ t)))
    Test I v ∧ SolenoidalTest v := by
  intro v
  refine ⟨h.sub h.divergenceX.poisson.gradientX,fun t x => ?_⟩
  have hs := h.smoothSlice t
  have hd := smooth_divergenceX hs
  change Fourier.divergenceX (φ t - Fourier.gradientX (solvePoisson _)) x = 0
  rw [divergenceX_sub hs (smooth_gradientX (smooth_solvePoisson hd)),
    divergenceX_gradientX,laplacianX_solvePoisson hd,integral_divergenceX hs]
  simp only [sub_zero,sub_self]

end CriticalNS
