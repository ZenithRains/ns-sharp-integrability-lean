module

public import Hexagon.RegularityMomentum
public import Hexagon.RegularityHs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 速度差自身的有限频率投影可作无散测试。平方质量的低频项付两次
3(1/p−1/2) 的损失，高频项保留 2−6(1/p−1/2) 阶。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Regularity

open MeasureTheory Filter Hexagon.Fourier Set
open scoped ENNReal Topology Real RealInnerProductSpace

variable {u : Velocity} {w : Slice} {p q M U N t : ℝ}

theorem time_cube (hu : SolvesOn univ u) (hp : 1 < p) (hp' : p ≤ 2)
    (hc : ContinuousLp (2*p) u)
    (hU : ∀ t, (eLpNorm (u t) (ENNReal.ofReal (2*p)) dx).toReal ≤ U)
    (hM : ∀ t, gradientControl p M (u t)) (x y : ℝ) (n : ℕ) :
    squareMass n (u y - u x) ≤
      3*(U^2+M)*((2*(n:ℝ)+1)^(2*loss p)*(M+M))*|y-x| := by
  have hq : Real.HolderConjugate p (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have h₂ : 1 ≤ 2*p := by linarith
  have hi (t : ℝ) := (hc.1 t).integrable (by simpa using ENNReal.ofReal_le_ofReal h₂)
  have h := (hM y).sub (hM x) hp.le (hi y) (hi x)
  have hw := smooth_project n (u y - u x)
  have hx := temporal_pair_le hu hq hc hU hM hw (solenoidal_project_sub hu hc h₂ n x y)
    (derivative_Lq n ((hi y).sub (hi x)) hq hp' h) x y
  rw [← pair_sub (hi y) (hi x) hw,pair,mass_inner n ((hi y).sub (hi x)),
    abs_of_nonneg (squareMass_nonneg _ _)] at hx
  exact hx

def timeCost (p U M : ℝ) :=
  3*(U^2+M)*((5:ℝ)^(2*loss p)*(M+M)) + tailCost (decay p 0) (shellCost p 0 (M+M))

theorem timeCost_nonneg (ha : 0 < decay p 0) (hM : 0 ≤ M) (U : ℝ) :
    0 ≤ timeCost p U M :=
  add_nonneg (by positivity) (tailCost_nonneg ha (shellCost_nonneg _ _ _))

/-- 保留频率选择和低、高两项各自的代价。 -/
theorem time_balance (ha : 0 < decay p 0) (hl : 0 ≤ loss p) (ht : 0 < t) (ht' : t ≤ 1) :
    let n := ⌈t^(-(1/2:ℝ))⌉₊
    1 ≤ n ∧ (2*(n:ℝ)+1)^(2*loss p) * t ≤ (5:ℝ)^(2*loss p) * t^(1-loss p) ∧
    (n:ℝ)^(-decay p 0) ≤ t^(1-loss p) := by
  let z := t^(-(1/2:ℝ))
  have hz : 1 ≤ z := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht' (by norm_num)
  have hz' := zero_lt_one.trans_le hz
  have hn := Nat.le_ceil z
  refine ⟨Nat.ceil_pos.mpr hz',?_,?_⟩
  · have he : 2*(⌈z⌉₊:ℝ)+1 ≤ 5*z := by linarith [Nat.ceil_lt_add_one hz'.le]
    apply (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ 2*loss p)) ht.le).trans
    rw [Real.mul_rpow (by norm_num) hz'.le,mul_assoc]
    rw [show z = t^(-(1/2:ℝ)) from rfl,← Real.rpow_mul ht.le,
      ← Real.rpow_add_one ht.ne']
    ring_nf
    exact le_rfl
  · apply (Real.rpow_le_rpow_of_nonpos hz' hn (neg_nonpos.mpr ha.le)).trans
    rw [show z = t^(-(1/2:ℝ)) from rfl,← Real.rpow_mul ht.le,decay]
    ring_nf
    exact le_rfl

theorem time_square (hu : SolvesOn univ u) (hp : 1 < p) (hp' : p ≤ 2) (ha : 0 < decay p 0)
    (hc : ContinuousLp (2*p) u)
    (hU : ∀ t, (eLpNorm (u t) (ENNReal.ofReal (2*p)) dx).toReal ≤ U)
    (hM : ∀ t, gradientControl p M (u t)) (x y : ℝ) (ht : 0 < |y-x|) (ht' : |y-x| ≤ 1) :
    (eLpNorm (u y - u x) 2 dx).toReal ^ 2 ≤ timeCost p U M * |y-x|^(1-loss p) := by
  let n := ⌈|y-x|^(-(1/2:ℝ))⌉₊
  have h₂ : 2 ≤ ENNReal.ofReal (2*p) := by
    simpa using ENNReal.ofReal_le_ofReal (show 2 ≤ 2*p by linarith)
  have hl (t : ℝ) := (hc.1 t).mono_exponent h₂
  have hi (t : ℝ) := (hl t).integrable (by norm_num)
  have h := (hM y).sub (hM x) hp.le (hi y) (hi x)
  obtain ⟨hn,hf,hg⟩ := time_balance ha (loss_nonneg (by linarith) hp') ht ht'
  obtain ⟨g,_,_,hb⟩ := hM x 0
  have hm : 0 ≤ M := ENNReal.toReal_nonneg.trans hb
  apply (L2_tail ha hn ((hl y).sub (hl x)) hp hp' h).trans
  rw [timeCost,add_mul]
  refine add_le_add ((time_cube hu hp hp' hc hU hM x y n).trans ?_)
    (mul_le_mul_of_nonneg_left hg (tailCost_nonneg ha (shellCost_nonneg _ _ _)))
  rw [mul_assoc,mul_right_comm _ (M+M),mul_assoc (3*_),mul_right_comm _ (M+M)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)

theorem time_L2 (hu : SolvesOn univ u) (hp : 1 < p) (hp' : p ≤ 2) (ha : 0 < decay p 0)
    (hc : ContinuousLp (2*p) u) (hg : ContinuousW1p p u) (hs : IsCompact (timeSupport u)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y : ℝ, (eLpNorm (u y - u x) (ENNReal.ofReal 2) dx).toReal ≤
      A * |y-x|^((1-loss p)/2) := by
  obtain ⟨U,_,hU⟩ := uniform_norm hc (by linarith) hs
  obtain ⟨M,hm,hM⟩ := uniform_control hg hp.le hs
  have h₂ : ContinuousLp 2 u := hc.mono (by linarith)
  obtain ⟨R,hr,hR⟩ := uniform_norm h₂ (by norm_num) hs
  have hd : 0 < (1-loss p)/2 := by unfold decay at ha; linarith
  refine ⟨max (R+R) (√(timeCost p U M)),lt_max_of_lt_left (by positivity),fun x y => ?_⟩
  rcases le_total 1 |y-x| with ht | ht
  · refine ((sub_lp (h₂.1 y) (h₂.1 x) (by norm_num)).trans (add_le_add (hR y) (hR x))).trans ?_
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ht hd.le))
  by_cases he : y = x
  · simp [he,Real.zero_rpow hd.ne']
  have ht₀ := abs_pos.mpr (sub_ne_zero.mpr he)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (abs_nonneg _) _))
  rw [ENNReal.ofReal_ofNat,← Real.sqrt_sq ENNReal.toReal_nonneg,
    show |y-x|^((1-loss p)/2) = √(|y-x|^(1-loss p)) by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul (abs_nonneg _)]
      ring_nf,← Real.sqrt_mul (timeCost_nonneg ha hm.le U)]
  exact Real.sqrt_le_sqrt (time_square hu hp hp' ha hc hU hM x y ht₀ ht)

end Hexagon.Regularity
