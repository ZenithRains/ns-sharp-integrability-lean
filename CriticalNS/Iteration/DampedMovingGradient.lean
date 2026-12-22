module

public import CriticalNS.Iteration.DampedDiffusionBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 半径变化率的整梯度

把梯度视为标量微分的对偶向量，直接对任意单位方向运用欧氏估计。
半径的时间变化只多用一阶截断导数，梯度合并没有坐标因子。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Radial

open Damped CriticalNS.Fourier Chart Bogovskii MeasureTheory Set Metric Filter
open scoped ContDiff Real NNReal

variable {D r i j : ℝ} {R G : ℝ → ℝ} {t : ℝ}

theorem layerProfile_motion_dirs (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    {l : List Vec} (hl : ∀ z ∈ l, ‖z‖ ≤ 1) (x : Vec) :
    ‖dirs l (motion (layerProfile n i j)) x‖ ≤ layerMotionCost n i j l.length := by
  obtain ⟨h₁,h₂,_⟩ := layerProfile_data n hi hij hj
  refine (motion_shell_bound h₁ h₂ hl x).trans_eq ?_
  rw [show beta n + i*zeta n + (j-i)*zeta n = layerRatio n j from
    by unfold layerRatio; ring]
  simp only [layerMotionCost,layerCutCost,layerFactor,inv_pow,div_eq_mul_inv]

theorem placed_layerMotion_gradient (n : ℕ) (hr : 0 < r) (hr' : r < 1/2)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (l : List Axis) (x : Torus) :
    ‖gradientX (partials l (placed (motion (layerProfile n i j)) r)) x‖ ≤
      layerMotionCost n i j (l.length+1) / r^(l.length+1) := by
  have hf := smooth_motion (layerProfile_smooth n hi hij hj)
  have hs := resize_tsupport ((tsupport_motion _).trans (layerProfile_support n hi hij hj)) hr
  have hc := smooth_resize hf r
  rw [placed,partials_period hr' hs hc,← innerSL_apply_norm ℝ,
    gradientX_period_dual hr' ((tsupport_dirs _ _).trans hs) (contDiff_dirs hc _)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
    (div_nonneg (layerMotionCost_nonneg n hi hij hj _) (by positivity))
  intro v hv
  let k := v :: l.map Hill.axis
  have hm : ∀ z ∈ k, ‖z‖ ≤ 1 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hv.le
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact (Hill.axis_norm p).le
  change ‖dirs k (resize (motion (layerProfile n i j)) r) (rep x)‖ ≤ _
  have hk : k.length = l.length + 1 := by simp [k]
  rw [dirs_resize hf,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
    hk,inv_pow,inv_mul_eq_div,resize]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (layerProfile_motion_dirs n hi hij hj hm _).trans_eq (by rw [hk])

theorem gatedSlope_gradient {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ closedBall 0 1) (hr : 0 < R t) (hr' : R t < 1/2)
    (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    gradientX (partials l (gatedSlope f R G t)) x =
      deriv G t • gradientX (partials l (placed f (R t))) x +
      (G t * (deriv R t/R t)) • gradientX (partials l (placed (motion f) (R t))) x := by
  ext p
  exact gatedSlope_partials hf hs hr hr' G (p::l) x

theorem layerMotion_gradient (n : ℕ) (hr : 0 < R t) (hd : R t ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (hR : DifferentiableAt ℝ R t)
    (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    ‖gradientX (partials l (layerMotion n D i j R G t)) x‖ ≤
      (|deriv G t| * layerCutCost n i j (l.length+1) +
       |G t| * (|deriv R t| / R t) * layerMotionCost n i j (l.length+1)) /
        (R t / D)^(l.length+1) := by
  have hD : 0 < D := by linarith
  have hp := div_pos hr hD
  have hp' : R t/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hf := layerProfile_smooth n hi hij hj
  have hs := layerProfile_support n hi hij hj
  rw [layerMotion,gatedSlope_gradient (R := relativeRadius D R) (t := t) hf hs hp hp',relativeRadius_rate hR hD,relativeRadius,
    placed_layerProfile n hr hd hi hij hj]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hr,
    add_div,mul_div_assoc,mul_div_assoc (|G t| * _)]
  exact add_le_add (mul_le_mul_of_nonneg_left ((layerCut_jet n hr hd hi hij hj).grad l x)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left
      (placed_layerMotion_gradient n hp hp' hi hij hj l x) (by positivity))

theorem layerMotion_outside (n : ℕ) (hr : 0 < R t) (hd : R t ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (G : ℝ → ℝ) (x : Torus)
    (hx : R t/D < flatDist x 0) :
    layerMotion n D i j R G t x = 0 := by
  have hD : 0 < D := by linarith
  have hp : 0 < relativeRadius D R t := div_pos hr hD
  have hp' : relativeRadius D R t < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hs := layerProfile_support n hi hij hj
  rw [layerMotion,gatedSlope,Pi.add_apply,placed_outside hs hp hp' hx,
    placed_outside ((tsupport_motion _).trans hs) hp hp' hx,mul_zero,mul_zero,zero_add]

end CriticalNS.Radial

namespace CriticalNS.Scale

open CriticalNS.Fourier Radial Rotations Set Filter MeasureTheory
open scoped NNReal Real

variable {E : ℝ → ℝ} {b a c q t : ℝ} {K : ℝ≥0}

theorem movingGate_act (n : ℕ) (E : ℝ → ℝ) (c b a q t : ℝ) (g : Gamma) (x : Torus) :
    movingGate n E c b a q t (act g x) = movingGate n E c b a q t x := by
  rw [movingGate,layerGate,layerGate,layerCut,cutoff_act]

theorem movingGate_jet (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (t : ℝ) :
    CutJet (extendedRadius E c b a q t / (b/a)) (layerCutCost n 13 17)
      (movingGate n E c b a q t) := by
  have hp := extendedRadius_floor hc hb ha hq E t
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  exact (layerCut_jet n (hp.1.trans_le hp.2) (hd.1.trans hd.2.le)
    (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num)).smul
    (gateTime_abs E b a q t)

theorem movingSlope_jet (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) :
    let D := b/a
    let R := extendedRadius E c b a q
    let r := relativeRadius D R
    let L := c^2 * b^(-(1/2:ℝ)) * K
    ∀ᵐ t, CutJet (r t) (fun k => movingCost n k * (L / R t^2))
      (movingSlope n E c b a q t) ∧ |deriv r t / r t| ≤ (1/2)*(L/R t^2) := by
  intro D R r L
  filter_upwards [extendedRadius_rate hK hc hb ha hq,
    movingSlope_all n hE hK hc hsmall hb ha hq hδ] with t ht hs
  have hp := extendedRadius_floor hc hb ha hq E t
  have hr : 0 < R t := hp.1.trans_le hp.2
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hD : R t ≤ D/40 := hd.1.trans hd.2.le
  have hD₀ : 0 < D := div_pos hb ha
  have hr' : 0 < r t := div_pos hr hD₀
  have h₀ : r t < 1/2 := (div_lt_iff₀ hD₀).mpr (by linarith)
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have hj : (17:ℝ) ≤ 20 := by norm_num
  refine ⟨⟨gatedSlope_smooth (layerProfile_smooth n hi hij hj)
    (layerProfile_support n hi hij hj) hr' h₀ _,
    layerMotion_outside n hr hD hi hij hj _,hs,?_⟩,?_⟩
  · intro l x
    have hf := layerCutCost_nonneg n hij (l.length+1)
    have hm := layerMotionCost_nonneg n hi hij hj (l.length+1)
    have hx := layerMotion_gradient n hr hD hi hij hj ht.2.1 (gateTime E b a q) l x
    refine hx.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hg : |gateTime E b a q t| * (|deriv R t| / R t) ≤ L / (2*R t^2) :=
      (mul_le_of_le_one_left (by positivity) (gateTime_abs E b a q t)).trans ht.2.2.2.1
    refine (add_le_add (mul_le_mul_of_nonneg_right ht.2.2.1 hf)
      (mul_le_mul_of_nonneg_right hg hm)).trans_eq ?_
    unfold movingCost R L
    ring
  · rw [relativeRadius_rate ht.2.1 hD₀,abs_div,abs_of_pos hr]
    exact ht.2.2.2.1.trans_eq (by unfold L R; ring)

end CriticalNS.Scale
