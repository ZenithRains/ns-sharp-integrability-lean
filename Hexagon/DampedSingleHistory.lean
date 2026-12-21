module

public import Hexagon.PlainHistory
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 由有限列历史速度恢复旧修正

每一代的速度空间光滑，其差仍然光滑。减去该代真实脉冲即可恢复修正的
空间正则性。除一阶联合界外，无需对任何旧修正输入单独的导数控制。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Hexagon.Fourier Damped Scale Pulse Chart

variable {n N : ℕ} {b l c C d : ℝ} {W : SavedWave} {Y V : Velocity}
    {w : Fin n → SavedWave} {Z : Fin n → Velocity}

theorem SavedWave.Valid.smooth (h : W.Valid c C b l) (hb : 1 ≤ b)
    (hl : 0 < l) (hc : 0 < c) (hs : l*C ≤ 1/100) (t : ℝ) :
    SmoothSlice (W.wave b l t) := by
  unfold SavedWave.wave
  refine smoothSlice_sum _ fun i _ => ?_
  have hr := h.radius_pos (zero_lt_one.trans_le hb) hc i
  have ht : l*W.radius i*(W.K i).rOut < 1/2 :=
    (mul_le_of_le_one_right (mul_pos hl hr).le (h.kernel i)).trans_lt
      ((h.small hb hl hs i).trans_lt (by norm_num))
  exact (smooth_profile hl hr ht _ _).smul _

theorem GoodCorrection.of_increment (h : W.Valid c C (B N n) (L d γ₁ N n))
    (hd : 0 < d) (hc : 0 < c) (hs : Short d C N)
    (hsm : ∀ t, SmoothSlice (increment d N n W Y t))
    (hbound : ∀ t x y, ‖Y t x‖ + ‖spatialGradient (1/L d γ₁ N n) (Y t) y‖ ≤ 1) :
    GoodCorrection (1/L d γ₁ N n) Y := by
  refine ⟨fun t => ?_,hbound⟩
  have hb := B_pos N n
  have hl := L_pos hd γ₁ N n
  have h₀ : SmoothSlice (rescaledVelocity (B N n) (L d γ₁ N n)
      (increment d N n W Y) t) := (hsm _).smul _
  rw [increment,rescale_restore hb hl,Pi.add_apply] at h₀
  simpa only [add_sub_cancel_right] using h₀.sub (h.smooth (B_ge_one N n) hl hc (hs n) t)

/-- 有限个相邻速度给出历史。这里只假设旧修正满足正文的一阶联合界。 -/
theorem History.of_sequence (hd : 0 < d) (hc : 0 < c) (hs : Short d C N)
    (hw : Valid w d c C N)
    (hZ : ∀ j t x y, ‖Z j t x‖ + ‖spatialGradient (1/L d γ₁ N j) (Z j t) y‖ ≤ 1)
    (U : Fin (n+1) → Velocity) (h₀ : U 0 = 0)
    (hsm : ∀ j t, SmoothSlice (U j t))
    (hstep : ∀ j : Fin n, U j.succ = U j.castSucc + increment d N j (w j) (Z j)) :
    History w Z d c C N (U (Fin.last n)) := by
  have he (j : Fin n) : increment d N j (w j) (Z j) = U j.succ - U j.castSucc := by
    rw [hstep,add_sub_cancel_left]
  refine ⟨hw,fun j => GoodCorrection.of_increment (hw j) hd hc hs ?_ (hZ j),?_⟩
  · intro t
    rw [he,Pi.sub_apply]
    exact (hsm _ _).sub (hsm _ _)
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ U).symm.trans (Fin.sum_univ_castSucc U)
  rw [h₀,zero_add] at h
  rw [h,add_sub_cancel_left]

/-- 在与短半径相同的统一阈值下，保存的历史完全等价于逐代光滑速度差、
每格的脉冲条件与旧修正的一阶联合界。 -/
theorem history_iff_sequence (hd : 0 < d) (hc : 0 < c) (hs : Short d C N) :
    History w Z d c C N V ↔
      Valid w d c C N ∧
      (∀ j t x y, ‖Z j t x‖ + ‖spatialGradient (1/L d γ₁ N j) (Z j t) y‖ ≤ 1) ∧
      ∃ U : Fin (n+1) → Velocity, U 0 = 0 ∧ U (Fin.last n) = V ∧
        (∀ j t, SmoothSlice (U j t)) ∧
        ∀ j : Fin n, U j.succ = U j.castSucc + increment d N j (w j) (Z j) := by
  constructor
  · intro h
    let f (j : Fin n) := increment d N j (w j) (Z j)
    let I (k : Fin (n+1)) := Finset.univ.filter fun j : Fin n => j.val < k.val
    let U (k : Fin (n+1)) : Velocity := ∑ j ∈ I k, f j
    refine ⟨h.valid,fun j => (h.good j).bound,U,by simp [U,I],?_,?_,?_⟩
    · have hi : I (Fin.last n) = Finset.univ := by
        ext i
        simp [I]
      unfold U
      rw [hi]
      exact h.sum.symm
    · intro k t
      unfold U
      rw [Finset.sum_apply]
      refine smoothSlice_sum _ fun j _ => ?_
      have hw := (h.valid j).smooth (B_ge_one N j) (L_pos hd γ₁ N j) hc (hs j)
      exact (((h.good j).smooth _).add (hw _)).smul _
    intro j
    have hI : I j.succ = insert j (I j.castSucc) := by
      ext i
      simp only [I,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
        Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
      omega
    unfold U
    rw [hI,Finset.sum_insert (by simp [I]),add_comm]
  rintro ⟨hw,hZ,U,h₀,rfl,hsm,hstep⟩
  exact History.of_sequence hd hc hs hw hZ U h₀ hsm hstep

end Hexagon.Positive.Plain
