module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.LayerMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 把实际参数接到时变局域算子。时间开关包括端点 2η 与 5η，
空间截断使用 13 至 17 层。满测集不依赖空间阶数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Set Filter
open scoped Topology NNReal


open Radial CriticalNS.Fourier MeasureTheory
variable {E : ℝ → ℝ} {b a c q t : ℝ} {K : ℝ≥0}

def movingGate (n : ℕ) (E : ℝ → ℝ) (c b a q : ℝ) :=
  layerGate n (b/a) 13 17 (extendedRadius E c b a q) (gateTime E b a q)

def movingSlope (n : ℕ) (E : ℝ → ℝ) (c b a q : ℝ) :=
  layerMotion n (b/a) 13 17 (extendedRadius E c b a q) (gateTime E b a q)

theorem gateTime_abs (E : ℝ → ℝ) (b a q t : ℝ) : |gateTime E b a q t| ≤ 1 := by
  have hh := switch_mem (energyTime E b a) q t
  rw [gateTime,abs_of_nonneg hh.1]
  exact hh.2

theorem moving_cut (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (u v : ℝ) :
    let r := relativeRadius (b/a) (extendedRadius E c b a q)
    MovingCut u v (1/40) r (deriv r) (movingGate n E c b a q) (movingSlope n E c b a q) := by
  obtain ⟨K,hK⟩ := hE.lipschitz
  obtain ⟨H,hH⟩ := gateTime_lipschitz hE.nonneg hK hb ha hq
  exact layer_moving n
    (fun t => let h := extendedRadius_floor hc hb ha hq E t; h.1.trans_le h.2)
    (fun t => let h := extendedRadius_upper hE hc hsmall hb ha hδ t; h.1.trans h.2.le)
    (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num)
    (gateTime_abs E b a q) (extendedRadius_lipschitz hK hc hb ha hq) hH u v

theorem moving_cut_step (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (N n : ℕ) (u v : ℝ) :
    let b := pace.B N n
    let a := pace.δ (1+supEnergy E) γ₁ N n
    let q := η b γ₁
    let r := relativeRadius (b/a) (extendedRadius E c b a q)
    MovingCut u v (1/40) r (deriv r) (movingGate n E c b a q) (movingSlope n E c b a q) := by
  refine moving_cut n hE hc hsmall (pace.B_pos N n) (pace.δ_pos (start_pos hE) _ _ _)
    (η_pos (pace.B_pos _ _) _) ?_ u v
  rw [η,← pace.δ_succ]
  exact pace.δ_le_start (start_pos hE) γ₁_pos.le N (n+1)

theorem moving_off (n : ℕ) (hq : 0 < q) (ht : energyTime E b a t ≤ 2*q) (c : ℝ) :
    movingGate n E c b a q t = 0 ∧ movingSlope n E c b a q t = 0 := by
  obtain ⟨hg,hd⟩ := gateTime_off hq ht
  constructor <;> ext x <;> simp [movingGate,layerGate,movingSlope,layerMotion,gatedSlope,hg,hd]

theorem moving_on (n : ℕ) (ha : 0 < a) (hq : 0 < q)
    (ht : 5*q ≤ energyTime E b a t) (c : ℝ) :
    movingGate n E c b a q t = layerCut n (b/a) (shellRadius E c b a t) 13 17 ∧
    deriv (gateTime E b a q) t = 0 := by
  have hg : gateTime E b a q t = 1 := switch_one hq ht
  constructor
  · ext x
    rw [movingGate,layerGate,hg,one_mul, extendedRadius_eq ha (by linarith : q ≤ energyTime E b a t)]
  · exact IsLocalMax.deriv_eq_zero (.of_forall fun s =>
      (switch_mem (energyTime E b a) q s).2.trans_eq hg.symm)


def movingCost (n k : ℕ) :=
  5/3 * transition_bound.choose * layerCutCost n 13 17 k +
    (1/2) * layerMotionCost n 13 17 k

theorem movingCost_nonneg (n k : ℕ) : 0 ≤ movingCost n k := by
  have hc := transition_bound.choose_spec.1
  have h₁ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) k
  have h₂ := layerMotionCost_nonneg n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) k
  unfold movingCost
  positivity

theorem movingSlope_all (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) :
    let D := b/a
    let R := extendedRadius E c b a q
    let L := c^2 * b^(-(1/2:ℝ)) * K
    ∀ᵐ t, ∀ l : List Axis, ∀ x : Torus,
      |partials l (movingSlope n E c b a q t) x| ≤
        movingCost n l.length * (L / R t^2) / (R t/D)^l.length := by
  intro D R L
  filter_upwards [extendedRadius_rate hK hc hb ha hq] with t ht
  intro l x
  have hp := extendedRadius_floor hc hb ha hq E t
  have hr : 0 < R t := hp.1.trans_le hp.2
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hD : R t ≤ D/40 := hd.1.trans hd.2.le
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have hj : (17:ℝ) ≤ 20 := by norm_num
  have hf := layerCutCost_nonneg n hij l.length
  have hm := layerMotionCost_nonneg n hi hij hj l.length
  have hx := layerMotion_partials n hr hD hi hij hj ht.2.1 (gateTime E b a q) l x
  refine hx.trans (div_le_div_of_nonneg_right ?_ (by unfold D; positivity))
  have hg : |gateTime E b a q t| * (|deriv R t| / R t) ≤ L / (2*R t^2) :=
    (mul_le_of_le_one_left (by positivity) (gateTime_abs E b a q t)).trans ht.2.2.2.1
  refine (add_le_add (mul_le_mul_of_nonneg_right ht.2.2.1 hf)
    (mul_le_mul_of_nonneg_right hg hm)).trans_eq ?_
  unfold movingCost R L
  ring


end CriticalNS.Scale
