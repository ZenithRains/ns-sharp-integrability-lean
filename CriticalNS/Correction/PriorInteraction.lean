module

public import CriticalNS.Transport.Interaction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 旧小核与新脉冲的相乘。先取偏导，再在每一点选用一个可控因子。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

open MeasureTheory Scale

variable {μ : Measure Torus} [IsFiniteMeasure μ] {u w : Torus → ℝ}
    {i : Axis} {x y : Torus} {a b d l F G M N P Q H J : ℝ}

def NearBound (u : Torus → ℝ) (x : Torus) (l d a : ℝ) : Prop :=
  ∀ t, flatDist t x / l ≤ d/2 → |u t| ≤ a

theorem near_of_separated (hl : 0 < l) (hxy : l*d ≤ flatDist x y)
    (hu : FarBound u y l d a) : NearBound u x l d a := by
  intro t ht
  exact hu t (far_of_separated hl hxy (by linarith [(div_le_iff₀ hl).mp ht]))

theorem contact_mass (hu : Continuous u) (hw : Continuous w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnear : NearBound u x l d a) (hfar : FarBound w x l d b)
    (hM : mass μ u ≤ M) (hN : mass μ w ≤ N) :
    mass μ (u*w) ≤ a*N + b*M := by
  refine (mass_mul_le hu hw ha hb (fun t => ?_)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hN ha) (mul_le_mul_of_nonneg_left hM hb))
  exact (le_total (flatDist t x/l) (d/2)).imp (hnear t) (hfar t)

/-- 前两项估计零阶，后四项分开记录导数落在旧核和新脉冲上的贡献。 -/
theorem contact_integral (hu : SmoothScalar u) (hw : SmoothScalar w)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h₁ : NearBound u x l d H) (h₂ : NearBound (spatialD l i u) x l d J)
    (h₃ : FarBound w x l d F) (h₄ : FarBound (spatialD l i w) x l d G)
    (hM : mass μ u ≤ M) (hN : mass μ (spatialD l i u) ≤ N)
    (hP : mass μ w ≤ P) (hQ : mass μ (spatialD l i w) ≤ Q) :
    mass μ (u*w) + mass μ (spatialD l i (u*w)) ≤
      (H*P + F*M) + ((J*P + F*N) + (H*Q + G*M)) := by
  have hdu := spatialD_continuous hu l i
  have hdw := spatialD_continuous hw l i
  rw [spatialD_mul hu hw]
  exact add_le_add (contact_mass hu.continuous hw.continuous hH hF h₁ h₃ hM hP)
    ((mass_add_le (hdu.mul hw.continuous) (hu.continuous.mul hdw) μ).trans
      (add_le_add (contact_mass hdu hw.continuous hJ hF h₂ h₃ hN hP)
        (contact_mass hu.continuous hdw hH hG h₁ h₄ hM hQ)))

def priorScale (b H J F G M N P Q : ℝ) :=
  (H*P + F*M)*b^(-(8/5:ℝ)) +
    ((J*P*b^(-(3/2:ℝ)) + F*N*b^(-(23/20:ℝ))) +
    (H*Q*b^(-(3/5:ℝ)) + G*M*b^(-(3/2:ℝ))))

theorem prior_integral (hu : SmoothScalar u) (hw : SmoothScalar w) (hb : 0 < b)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h₁ : NearBound u x l (separation b) (H*b^(-(1/10:ℝ))))
    (h₂ : NearBound (spatialD l i u) x l (separation b) J)
    (h₃ : FarBound w x l (separation b) (F*(τ b / separation b^3)))
    (h₄ : FarBound (spatialD l i w) x l (separation b) (G*(τ b / separation b^4)))
    (hM : mass μ u ≤ M*b^(-(2/5:ℝ))) (hN : mass μ (spatialD l i u) ≤ N*b^((1/20:ℝ)))
    (hP : mass μ w ≤ P*τ b) (hQ : mass μ (spatialD l i w) ≤ Q*b^(-(1/2:ℝ))) :
    mass μ (u*w) + mass μ (spatialD l i (u*w)) ≤ priorScale b H J F G M N P Q := by
  have hd := separation_pos hb
  have ht := τ_pos hb
  refine (contact_integral hu hw (by positivity) hJ (by positivity) (by positivity)
    h₁ h₂ h₃ h₄ hM hN hP hQ).trans (le_of_eq ?_)
  have ⟨h₁',h₂',h₃',h₄',h₅',h₆'⟩ := prior_new_exponents hb
  unfold priorScale
  rw [add_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_))
  · rw [← h₁']; ring
  · rw [← h₂']; ring
  · rw [← h₅']; ring
  · rw [← h₆']; ring
  · rw [← h₃']; ring
  · rw [← h₄']; ring
theorem priorScale_le (hb : 1 ≤ b)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hP : 0 ≤ P) :
    priorScale b H J F G M N P Q ≤
      (H*P + F*M + ((J*P + F*N) + (H*Q + G*M))) * b^(-(3/5:ℝ)) := by
  have aux {a v : ℝ} (ha : 0 ≤ a) (hv : 3/5 ≤ v) :
      a * b^(-v) ≤ a * b^(-(3/5:ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hv)) ha
  unfold priorScale
  rw [add_mul (H*P + F*M), add_mul (J*P + F*N), add_mul (J*P), add_mul (H*Q)]
  exact add_le_add (aux (by positivity) (by norm_num))
    (add_le_add (add_le_add (aux (by positivity) (by norm_num)) (aux (by positivity) (by norm_num)))
      (add_le_add le_rfl (aux (by positivity) (by norm_num))))

/-- 这里只用修正场的一致界 1。求导落在脉冲上时没有额外幂次余量。 -/
theorem correction_integral (hu : SmoothScalar u) (hw : SmoothScalar w) (hb : 1 ≤ b)
    (hP : 0 ≤ P) (hu₀ : ∀ t, |u t| ≤ 1) (hu₁ : ∀ t, |spatialD l i u t| ≤ 1)
    (hw₀ : mass μ w ≤ P*τ b) (hw₁ : mass μ (spatialD l i w) ≤ Q*b^(-(1/2:ℝ))) :
    mass μ (w*u) + mass μ (spatialD l i (w*u)) ≤
      (2*P + Q)*b^(-(1/2:ℝ)) := by
  have hh := bounded_partner hw hu hu₀ hu₁ zero_le_one zero_le_one hw₀ hw₁
  have ht : τ b ≤ b^(-(1/2:ℝ)) := by
    rw [τ_rpow (by linarith : 0 < b)]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  linarith [mul_le_mul_of_nonneg_left ht hP]

theorem drift_exponents (hb : 0 < b) :
    b^((19/20:ℝ))*τ b = b^(-(11/20:ℝ)) ∧
    b^((7/5:ℝ))*τ b = b^(-(1/10:ℝ)) ∧
    b^((19/20:ℝ))*τ b / separation b = b^(-(9/20:ℝ)) := by
  rw [τ_rpow hb, separation, ← Real.rpow_add hb, ← Real.rpow_add hb, ← Real.rpow_sub hb]
  norm_num

theorem drift_energy_margin : (11/20:ℝ) - 1/2 = 1/20 := by norm_num


end CriticalNS.Pulse
