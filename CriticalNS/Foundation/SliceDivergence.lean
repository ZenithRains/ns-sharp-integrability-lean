module

public import CriticalNS.Foundation.WeakLimit
public import CriticalNS.Foundation.Projection
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# 从时空无散条件得到任意时间切片无散

对每个固定的空间测试，L¹ 强连续性给出连续时间配对。先用乘积测试
推出配对几乎处处消失，再由连续性去掉例外集，时间与测试都可任取。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter Fourier
open scoped Topology ContDiff ENNReal

variable {u : Velocity} {E : ℝ → ℝ} {ψ : Torus → ℝ} {p : ℝ}

theorem ContinuousLp.scalar_pair (h : ContinuousLp p u) (hp : 1 ≤ p)
    (hψ : SmoothScalar ψ) (i : Axis) :
    Continuous (fun t => ∫ x, u t x i * ψ x ∂dx) := by
  have hv := h.mono hp
  have hm (t : ℝ) : MemLp (u t) 1 dx := by simpa only [ENNReal.ofReal_one] using hv.memLp t
  have ht (t : ℝ) : Tendsto (fun s => eLpNorm (u s - u t) 1 dx) (𝓝 t) (𝓝 0) := by
    simpa only [ENNReal.ofReal_one] using hv.tendsto t
  apply continuous_iff_seqContinuous.mpr
  intro f t hft
  have hs : StrongLimit dx 1 (fun n => u (f n)) (u t) :=
    ⟨fun n => hm _, hm t, (ht t).comp hft⟩
  exact hs.pair i (hψ.memLp ∞)

theorem ContinuousLp.gradient_pair (h : ContinuousLp p u) (hp : 1 ≤ p)
    (hψ : SmoothScalar ψ) :
    Continuous (fun t => ∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) := by
  have hv (t : ℝ) : MemLp (u t) 1 dx := by simpa only [ENNReal.ofReal_one] using (h.mono hp).memLp t
  have hi (t) (i) : Integrable (fun x => u t x i * partialX i ψ x) dx :=
    (memLp_component (hv t) i).integrable_mul ((hψ.partialX i).memLp ∞)
  simp_rw [integral_finsetSum _ fun i _ => hi _ i]
  exact continuous_finsetSum _ fun i _ => h.scalar_pair hp (hψ.partialX i) i

theorem smooth_time_scalar_test {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hψ : SmoothScalar ψ) : Test univ (fun t x => f t * ψ x) := by
  refine ⟨(hf.comp contDiff_fst).mul (ContDiff.comp (g := fun y => ψ (project y)) hψ contDiff_snd),
    tsupport f,hc,subset_univ _,?_⟩
  intro t ht x
  simp only [image_eq_zero_of_notMem_tsupport ht,zero_mul]

theorem SolvesOn.solenoidal_slice (h : SolvesOn univ u)
    (hu : ContinuousLp p u) (hp : 1 ≤ p) (t : ℝ) (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 := by
  let P := fun t => ∫ x, ∑ i, u t x i * partialX i ψ x ∂dx
  have hc : Continuous P := hu.gradient_pair hp hψ
  have ha : ∀ᵐ t, P t = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable ?_
    intro f hf hs
    obtain ⟨hi,hz⟩ := h.div_free _ (smooth_time_scalar_test hf hs hψ)
    rw [timeSpace,Measure.restrict_univ] at hi hz
    rw [integral_prod _ hi] at hz
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun r => ?_)) hz
    simp only [P,smul_eq_mul,← integral_const_mul,divPair,partialX_const_mul hψ,Finset.mul_sum,
      mul_left_comm (f r)]
  have he : P = fun _ => 0 := Measure.eq_of_ae_eq ha hc continuous_const
  exact congrFun he t

theorem Profile.solenoidal_slice (h : Profile E u) (t : ℝ) (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 :=
  h.solves.solenoidal_slice (h.continuous_lp 1 le_rfl (by norm_num)) le_rfl t hψ

end CriticalNS
