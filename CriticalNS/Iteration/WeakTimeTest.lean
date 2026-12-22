module

public import CriticalNS.Iteration.IterateSeries
public import CriticalNS.Iteration.KineticRate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Time pairing for space-time weak formulations: difference quotients rely solely on
time Lipschitz continuity and the first time derivative of test fields. -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal RealInnerProductSpace
variable {V H φ : Velocity} {a b t M : ℝ} {ψ : ℝ → Torus → ℝ}
    {E : ℝ → ℝ} {c : ℝ} {N n : ℕ}

omit [Exponents] in
theorem time_section_diff (h : Test univ ψ) (x : Torus) :
    Differentiable ℝ (fun t => ψ t x) := by
  obtain ⟨y,rfl⟩ := project_surjective x
  exact (h.smooth.comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable (by simp)

omit [Exponents] in
theorem time_section_bound (h : Test univ ψ) :
    ∃ M : ℝ≥0, ∀ t x, ‖ψ t x‖ ≤ M := by
  obtain ⟨L,hL⟩ := h.compact.exists_bound_of_continuous h.continuous
  exact ⟨L.toNNReal,fun t x => (hL (t,x)).trans (Real.le_coe_toNNReal _)⟩

theorem time_section_lip (h : Test univ ψ) :
    ∃ L : ℝ≥0, ∀ x, LipschitzWith L (fun t => ψ t x) := by
  obtain ⟨L,hL⟩ := time_section_bound h.timeDeriv
  exact ⟨L,fun x => lipschitzWith_of_nnNorm_deriv_le (time_section_diff h x)
    (fun t => hL t x)⟩

def pairValue (V φ : Velocity) (t : ℝ) (x : Torus) :=
  ∑ i, V t x i * φ t x i

def pairRate (V H φ : Velocity) (t : ℝ) (x : Torus) :=
  ∑ i, (H t x i * φ t x i + V t x i * deriv (fun s => φ s x i) t)

theorem pairValue_deriv (hφ : Test univ φ) (hd : ∀ x, HasDerivAt (fun s => V s x) (H t x) t)
    (x : Torus) : HasDerivAt (fun s => pairValue V φ s x) (pairRate V H φ t x) t := by
  refine HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ?_)
  have hv : HasDerivAt (fun s => V s x i) (H t x i) t :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd x)
  exact hv.mul (time_section_diff (hφ.component i) x t).hasDerivAt
theorem pairValue_lip (h : GlobalTrace V H) (hφ : Test univ φ)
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
theorem pairValue_cont (hv : SmoothSlice (V t)) (hφ : Test univ φ) :
    Continuous (pairValue V φ t) := by
  refine continuous_finsetSum _ (fun i _ => (hv i).continuous.mul ?_)
  exact (hφ.component i).continuous.comp ((continuous_const (y := t)).prodMk continuous_id)

omit [Exponents] in
theorem pairRate_cont (hv : SmoothSlice (V t)) (hh : SmoothSlice (H t)) (hφ : Test univ φ) :
    Continuous (pairRate V H φ t) := by
  refine continuous_finsetSum _ (fun i _ => Continuous.add ((hh i).continuous.mul ?_)
    ((hv i).continuous.mul ?_))
  · exact (hφ.component i).continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
  · exact (hφ.component i).timeDeriv.continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)

def timePair (V φ : Velocity) (t : ℝ) := ∫ x, pairValue V φ t x ∂dx

theorem timePair_ac (h : GlobalTrace V H) (hφ : Test univ φ)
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

theorem timePair_deriv (h : GlobalTrace V H) (hφ : Test univ φ)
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
