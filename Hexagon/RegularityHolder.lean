module

public import Hexagon.RegularityTime
public import Hexagon.ThreeExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! 式 (other2)。先在 L² 上使用速度差作测试，再与次临界的 Lʳ 界插值。
同一参数选择覆盖 q=2 和 2<q<3。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Regularity

open MeasureTheory Filter Hexagon.Fourier Set
open scoped ENNReal Topology Real

variable {u : Velocity} {E : ℝ → ℝ} {p q r θ α : ℝ}

/-- 全时间 Hölder 范数有界，差与原函数均取单位环面上的 Lᵠ 范数。 -/
def HolderTimeLp (α q : ℝ) (u : Velocity) : Prop :=
  ContinuousLp q u ∧ ∃ A : ℝ, 0 < A ∧
    (∀ t, (eLpNorm (u t) (ENNReal.ofReal q) dx).toReal ≤ A) ∧
    ∀ x y : ℝ, (eLpNorm (u y - u x) (ENNReal.ofReal q) dx).toReal ≤ A * |y-x|^α

theorem time_weights (hq : 2 ≤ q) (hb : 2*α < 3/q-1) :
    let θ := 2*α + (3/q-1)
    let r := (1-θ)/(1/q-θ/2)
    4*α < θ ∧ θ < 1 ∧ 2 ≤ r ∧ r < 3 ∧ θ/2+(1-θ)/r = 1/q := by
  have hq' : 0 < q := by linarith
  have hi := one_div_le_one_div_of_le zero_lt_two hq
  have hh : 3/q = 3*(1/q) := by ring
  let θ := 2*α+(3/q-1)
  have ht : 4*α < θ := by unfold θ; linarith
  have ht' : θ < 1 := by unfold θ; linarith
  have hr : 1-θ < 3*(1/q-θ/2) := by unfold θ; linarith
  have hd : 0 < 1/q-θ/2 := by linarith
  have hn : 0 < 1-θ := by linarith
  refine ⟨ht,ht',(le_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr hr,?_⟩
  change θ/2+(1-θ)/((1-θ)/(1/q-θ/2)) = _
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hn.ne']
  ring

theorem time_gradient_exponent (ha : 0 < 2*α) (hθ : 4*α < θ) :
    let p := 3/(5/2-2*α/θ)
    1 < p ∧ p < 3/2 ∧ 0 < decay p 0 ∧ ((1-loss p)/2)*θ = α := by
  have ht : 0 < θ := by linarith
  have hb : 0 < 2*α/θ := div_pos ha ht
  have hb' : 2*α/θ < 1/2 := (div_lt_iff₀ ht).mpr (by linarith)
  have hd : 0 < 5/2-2*α/θ := by linarith
  have he : 1 - loss (3/(5/2-2*α/θ)) = 2*α/θ := by
    unfold loss
    field_simp
    ring
  refine ⟨(lt_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr (by linarith),?_,?_⟩
  · rw [decay,sub_zero,he]
    positivity
  rw [he]
  field_simp

theorem time_interpolate (hq : 1 ≤ q) (hr : 1 ≤ r) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (he : θ/2+(1-θ)/r = 1/q) (ha : ((1-loss p)/2)*θ = α)
    (hc : ContinuousLp q u) (hrc : ContinuousLp r u) (h₂ : ContinuousLp 2 u)
    (hs : IsCompact (timeSupport u))
    (hL : ∃ A : ℝ, 0 < A ∧ ∀ x y : ℝ, (eLpNorm (u y - u x) (ENNReal.ofReal 2) dx).toReal ≤
      A * |y-x|^((1-loss p)/2)) : HolderTimeLp α q u := by
  obtain ⟨A,hA,hA'⟩ := hL
  obtain ⟨R,hR,hR'⟩ := uniform_norm hrc hr hs
  obtain ⟨Q,hQ,hQ'⟩ := uniform_norm hc hq hs
  refine ⟨hc,max Q (A^θ * (R+R)^(1-θ)),lt_max_of_lt_left hQ,
    fun t => (hQ' t).trans (le_max_left _ _),fun x y => ?_⟩
  have hd := (sub_lp (hrc.1 y) (hrc.1 x) hr).trans (add_le_add (hR' y) (hR' x))
  have h := lp_interpolate_bound zero_lt_two (zero_lt_one.trans_le hq)
    (zero_lt_one.trans_le hr) hθ hθ' he ((h₂.1 y).sub (h₂.1 x))
    ((hrc.1 y).sub (hrc.1 x)) (hA' x y) hd
  rw [Real.mul_rpow hA.le (by positivity),← Real.rpow_mul (abs_nonneg _),ha,mul_right_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem holder_of_continuous (hu : SolvesOn univ u) (hs : IsCompact (timeSupport u))
    (hc : ∀ r : ℝ, 2 ≤ r → r < 3 → ContinuousLp r u)
    (hg : ∀ p : ℝ, 1 < p → p < 3/2 → ContinuousW1p p u)
    (hq : 2 ≤ q) (hq' : q < 3) (ha : 0 < 2*α) (hb : 2*α < 3/q-1) :
    HolderTimeLp α q u := by
  obtain ⟨ht,ht',hr,hr',he⟩ := time_weights hq hb
  obtain ⟨hp,hp',hd,he'⟩ := time_gradient_exponent ha ht
  exact time_interpolate (by linarith) (one_le_two.trans hr) (by linarith) ht'.le he he'
    (hc q hq hq') (hc _ hr hr') (hc 2 le_rfl (by norm_num)) hs
    (time_L2 hu hp (hp'.le.trans (by norm_num)) hd (hc _ (by linarith) (by linarith))
      (hg _ hp hp') hs)

theorem profile_holder (h : Profile E u) (hE : HasCompactSupport E)
    (hq : 2 ≤ q) (hq' : q < 3) (ha : 0 < 2*α) (hb : 2*α < 3/q-1) :
    HolderTimeLp α q u :=
  holder_of_continuous h.1 (h.2.2.2.1.symm ▸ hE)
    (fun r hr => h.2.2.2.2.1 r (one_le_two.trans hr))
    (fun p hp => h.2.2.2.2.2.1 p hp.le) hq hq' ha hb

end Hexagon.Regularity
