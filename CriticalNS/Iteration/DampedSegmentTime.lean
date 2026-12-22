module

public import CriticalNS.Iteration.DampedTimeControl
public import CriticalNS.Correction.BogovskiiRate
public import CriticalNS.Correction.UnitTestDual
import Mathlib.Tactic.Positivity

/-!
# 双线性线段算子的时间法则

在单位坐标中两个端点都落在半径 1/2 的球时，位移长度不超过 1。
因此在固定紧集上微分同一个积分，时间上只要求 Lipschitz 和所考察时刻的导数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Bogovskii

open CriticalNS.Damped MeasureTheory Set Metric Filter
open scoped Topology NNReal

variable {I : Set ℝ} {ρ f : Vec → ℝ} {F G : ℝ → Vec → ℝ} {t : ℝ}

def unitParameters : Set (ℝ × Vec) := Icc (0:ℝ) 1 ×ˢ closedBall 0 1

theorem unitParameters_compact : IsCompact unitParameters :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem unitParameters_measurable : MeasurableSet unitParameters :=
  unitParameters_compact.measurableSet

def timeFiber (ρ f : Vec → ℝ) (x : Vec) (p : ℝ × Vec) :=
  p.1 • fiber ρ f id p.1 x p.2

theorem timeFiber_integrable (hρ : Continuous ρ) (hf : Continuous f) (x : Vec) :
    Integrable (timeFiber ρ f x) (volume.restrict unitParameters) := by
  have hi : Continuous (timeFiber ρ f x) := by
    unfold timeFiber fiber
    fun_prop
  exact hi.continuousOn.integrableOn_compact unitParameters_compact

theorem weighted_time_eq (hρ : Continuous ρ) (hf : Continuous f)
    (h₀ : tsupport ρ ⊆ closedBall 0 (1/2)) (h₁ : tsupport f ⊆ closedBall 0 (1/2))
    (x : Vec) :
    weighted id ρ f id x = ∫ p in unitParameters, timeFiber ρ f x p := by
  have hi := timeFiber_integrable hρ hf x
  rw [Measure.volume_eq_prod,unitParameters,← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod,unitParameters,← Measure.prod_restrict,integral_prod _ hi,
    weighted,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [id_eq,timeFiber,integral_smul,slab_eq_setIntegral h₀ h₁,add_halves]

theorem timeFiber_bound (hF : TimeControl I F) (hG : TimeControl I G) :
    ∃ C : ℝ≥0, ∀ x p, p ∈ unitParameters →
      (∀ s ∈ I, ‖timeFiber (F s) (G s) x p‖ ≤ C) ∧
      LipschitzOnWith C (fun s => timeFiber (F s) (G s) x p) I := by
  let P (q : Vec × ℝ × Vec) := q.1 + q.2.1 • q.2.2
  let Q (q : Vec × ℝ × Vec) := q.1 + (q.2.1 - 1) • q.2.2
  obtain ⟨C,hC,hL⟩ := (hF.comp P).mul (hG.comp Q)
  refine ⟨C,fun x p hp => ?_⟩
  have h₀ : ‖p.1‖ ≤ 1 := (Real.norm_of_nonneg hp.1.1).trans_le hp.1.2
  have h₁ : ‖p.2‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hp.2
  have he (z : ℝ) : ‖p.1 • z • p.2‖ ≤ ‖z‖ := by
    rw [norm_smul,norm_smul]
    exact (mul_le_of_le_one_left (by positivity) h₀).trans
      (mul_le_of_le_one_right (norm_nonneg _) h₁)
  refine ⟨fun s hs => (he _).trans (hC s hs (x,p)),lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro s hs u hu
  rw [dist_eq_norm_sub]
  simp only [timeFiber,fiber,id_eq,← smul_sub,← sub_smul]
  exact (he _).trans ((dist_eq_norm_sub _ _).symm.trans_le ((hL (x,p)).dist_le_mul s hs u hu))

theorem weighted_time_control (hF : TimeControl I F) (hG : TimeControl I G)
    (hf : ∀ s ∈ I, Continuous (F s)) (hg : ∀ s ∈ I, Continuous (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2)) :
    TimeControl I (fun s => weighted id (F s) (G s) id) := by
  let μ := (volume : Measure (ℝ × Vec)).restrict unitParameters
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr unitParameters_compact.measure_lt_top.ne
  obtain ⟨C,hC⟩ := timeFiber_bound hF hG
  have hm := ae_restrict_mem (μ := (volume : Measure (ℝ × Vec))) unitParameters_measurable
  have he s hs := weighted_time_eq (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs)
  refine TimeControl.of_bounds (A := (C:ℝ) * μ.real univ) (C := (C:ℝ) * μ.real univ) ?_ ?_
  · intro s hs x
    rw [he s hs]
    exact norm_integral_le_of_norm_le_const (hm.mono fun p hp => (hC x p hp).1 s hs)
  intro s hs u hu x
  rw [he s hs,he u hu,← integral_sub (timeFiber_integrable (hf s hs) (hg s hs) x)
    (timeFiber_integrable (hf u hu) (hg u hu) x),mul_right_comm]
  exact norm_integral_le_of_norm_le_const (hm.mono fun p hp =>
    (dist_eq_norm_sub _ _).symm.trans_le ((hC x p hp).2.dist_le_mul s hs u hu))

theorem weighted_time_deriv (hI : I ∈ 𝓝 t) (hF : TimeControl I F) (hG : TimeControl I G)
    (hf : ∀ s ∈ I, Continuous (F s)) (hg : ∀ s ∈ I, Continuous (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2))
    (hρ : Continuous ρ) (hu : Continuous f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (1/2)) (hsu : tsupport f ⊆ closedBall 0 (1/2))
    (hF' : ∀ x, HasDerivAt (fun s => F s x) (ρ x) t)
    (hG' : ∀ x, HasDerivAt (fun s => G s x) (f x) t) (x : Vec) :
    HasDerivAt (fun s => weighted id (F s) (G s) id x)
      (weighted id ρ (G t) id x + weighted id (F t) f id x) t := by
  let μ := (volume : Measure (ℝ × Vec)).restrict unitParameters
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr unitParameters_compact.measure_lt_top.ne
  obtain ⟨C,hC⟩ := timeFiber_bound hF hG
  have ht := mem_of_mem_nhds hI
  have hi := timeFiber_integrable hρ (hg t ht) x
  have hj := timeFiber_integrable (hf t ht) hu x
  have hd (p : ℝ × Vec) :
      HasDerivAt (fun s => timeFiber (F s) (G s) x p)
        (timeFiber ρ (G t) x p + timeFiber (F t) f x p) t := by
    have he := (((hF' (x + p.1 • p.2)).fun_mul
      (hG' (x + (p.1-1) • p.2))).smul_const p.2).fun_const_smul p.1
    simpa only [timeFiber,fiber,id_eq,add_smul,smul_add] using he
  have he := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := fun s => timeFiber (F s) (G s) x) (bound := fun _ => (C:ℝ))
    (F' := fun p => timeFiber ρ (G t) x p + timeFiber (F t) f x p) hI
    (by filter_upwards [hI] with s hs; exact (timeFiber_integrable (hf s hs) (hg s hs) x).1)
    (timeFiber_integrable (hf t ht) (hg t ht) x)
    (hi.1.add hj.1)
    (by
      filter_upwards [ae_restrict_mem unitParameters_measurable] with p hp
      rw [Real.nnabs_coe]
      exact (hC x p hp).2)
    (integrable_const _) (ae_of_all _ hd)
  rw [weighted_time_eq hρ (hg t ht) hsρ (h₁ t ht),weighted_time_eq (hf t ht) hu (h₀ t ht) hsu,
    ← integral_add hi hj]
  refine he.2.congr_of_eventuallyEq ?_
  filter_upwards [hI] with s hs
  exact weighted_time_eq (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs) x

end CriticalNS.Bogovskii
