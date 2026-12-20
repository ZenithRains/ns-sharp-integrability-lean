module

public import Hexagon.PlainWindows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 第 441 至 451 行的脉冲保存条件。轨迹仅在全窗中使用，按物理速度控制单位环面距离。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical

namespace SavedWave

variable {w : SavedWave} {i : w.Index} {b l c C s t T : ℝ}

def start (w : SavedWave) (b : ℝ) (i : w.Index) :=
  w.origin + τ b*w.cell i - 2*τ b/3

def stop (w : SavedWave) (b : ℝ) (i : w.Index) :=
  w.origin + τ b*w.cell i + 2*τ b/3

theorem window_eq (w : SavedWave) (b : ℝ) (i : w.Index) :
    w.window b i = Icc (w.start b i) (w.stop b i) := by
  ext t
  rw [window_iff,tickWindow,mem_Icc,mem_Icc,start,stop]
  constructor <;> intro h <;> constructor <;> linarith

theorem window_order (w : SavedWave) (hb : 0 < b) (i : w.Index) :
    w.start b i ≤ w.stop b i := by
  unfold start stop
  linarith [τ_pos hb]

/-- 对时间窗外振幅取零延拓。斜率常数不参与下一步。 -/
structure Valid (w : SavedWave) (c C b l : ℝ) : Prop where
  kernel : ∀ i, (w.K i).rOut ≤ 1
  direction : ∀ i, ‖w.axis i‖ = 1
  lower : ∀ i, c ≤ b*w.radius i
  upper : ∀ i, w.radius i ≤ C*b^(-1+γ₂/3)
  nonneg : ∀ i t, 0 ≤ w.amp i t
  height : ∀ i t, w.amp i t ≤ C*b^(3/2:ℝ)
  mass : ∀ i t, w.amp i t * w.radius i^3 ≤ C * τ b
  energy : ∀ i t, w.amp i t ^ 2 * w.radius i^3 ≤ C
  lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (w.amp i)
  outside : ∀ i t, t ≤ w.start b i ∨ w.stop b i ≤ t → w.amp i t = 0
  speed : ∀ i, TorusLipschitzOn l (C/τ b) (w.window b i) (w.path i)

theorem Valid.radius_pos (h : w.Valid c C b l) (hb : 0 < b) (hc : 0 < c) (i : w.Index) :
    0 < w.radius i :=
  pos_of_mul_pos_right (hc.trans_le (h.lower i)) hb.le

theorem Valid.off (h : w.Valid c C b l) (ht : t ∉ w.window b i) :
    w.amp i t = 0 := by
  rw [window_eq,mem_Icc] at ht
  exact h.outside _ _ (by rcases not_and_or.mp ht with hh | hh
                          · exact Or.inl (le_of_not_ge hh)
                          · exact Or.inr (le_of_not_ge hh))

theorem Valid.small (h : w.Valid c C b l) (hb : 1 ≤ b) (hl : 0 < l)
    (hs : l*C ≤ 1/100) (i : w.Index) : l*w.radius i ≤ 1/100 := by
  have hu := mul_le_mul_of_nonneg_left (h.upper i) hl.le
  rw [← mul_assoc] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_)
  exact mul_le_of_le_one_right (by norm_num)
    (Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num [γ₂]))

theorem Valid.path_continuous (h : w.Valid c C b l) (hb : 0 < b) (hl : 0 < l)
    (hC : 0 < C) (i : w.Index) : ContinuousOn (w.path i) (w.window b i) := by
  have ht := τ_pos hb
  apply continuousOn_pi.mpr
  intro j
  apply LipschitzOnWith.continuousOn (K := (l*(C/τ b)).toNNReal)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht'
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq]
  exact (dist_le_flatDist _ _ _).trans (h.speed i s hs t ht')

def stroke (w : SavedWave) (l : ℝ) (i : w.Index) (t : ℝ) :=
  w.amp i t • profile l (w.radius i) (w.K i) (w.axis i) (w.path i t)

def wave (w : SavedWave) (b l : ℝ) (t : ℝ) :=
  ∑ i ∈ w.live b t, w.stroke l i t

theorem Valid.stroke_continuous (h : w.Valid c C b l) (hb : 0 < b) (hl : 0 < l)
    (hc : 0 < c) (hC : 0 < C) (hs : l*w.radius i ≤ 1/100) (x : Torus) :
    Continuous (fun t => w.stroke l i t x) := by
  let p := projIcc (w.start b i) (w.stop b i) (w.window_order hb i)
  have hp : Continuous (fun t => w.path i (p t)) :=
    (h.path_continuous hb hl hC i).comp_continuous
      (continuous_subtype_val.comp (LipschitzWith.projIcc (w.window_order hb i)).continuous)
      (fun t => by rw [window_eq]; exact (p t).property)
  have he : (fun t => w.stroke l i t x) =
      fun t => w.amp i t • profile l (w.radius i) (w.K i) (w.axis i) (w.path i (p t)) x := by
    funext t
    by_cases ht : t ∈ w.window b i
    · rw [window_eq] at ht
      simp only [stroke,Pi.smul_apply,p,projIcc_of_mem (w.window_order hb i) ht]
    simp only [stroke,Pi.smul_apply,h.off ht,zero_smul]
  rw [he]
  obtain ⟨_,ha⟩ := h.lip i
  refine ha.continuous.smul ?_
  have hr := mul_pos hl (h.radius_pos hb hc i)
  exact (smooth_periodVelocity hr (by nlinarith [h.kernel i] :
    l*w.radius i*(w.K i).rOut < 1/2) (w.axis i)).continuous.comp (continuous_const.sub hp)

theorem Valid.live_continuous (h : w.Valid c C b l) (hb : 1 ≤ b) (hl : 0 < l)
    (hc : 0 < c) (hC : 0 < C) (hs : l*C ≤ 1/100) (x : Torus)
    (P : w.Index → Prop) [DecidablePred P] :
    Continuous (fun t => ∑ i ∈ (w.live b t).filter P, w.stroke l i t x) := by
  have hb' := zero_lt_one.trans_le hb
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let K := (w.near (τ b) (t-w.origin)).filter P
  have he : (fun s => ∑ i ∈ (w.live b s).filter P, w.stroke l i s x) =ᶠ[𝓝 t]
      (fun s => ∑ i ∈ K, w.stroke l i s x) := by
    filter_upwards [Metric.closedBall_mem_nhds t
      (div_pos (τ_pos hb') (by norm_num : (0:ℝ) < 4))] with s hst
    rw [Metric.mem_closedBall,Real.dist_eq] at hst
    refine Finset.sum_subset (fun i hi => Finset.mem_filter.mpr
      ⟨near_of_close hb' hst ((mem_live hb').mp (Finset.mem_filter.mp hi).1),
        (Finset.mem_filter.mp hi).2⟩) ?_
    intro i hi hnot
    have ho : s ∉ w.window b i := fun hz =>
      hnot (Finset.mem_filter.mpr ⟨(mem_live hb').mpr hz,(Finset.mem_filter.mp hi).2⟩)
    simp [stroke,h.off ho]
  have hct := continuous_finsetSum K fun i _ =>
    h.stroke_continuous hb' hl hc hC (h.small hb hl hs i) x
  exact hct.continuousAt.congr he.symm

end SavedWave

end Hexagon.Positive.Plain
