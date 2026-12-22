module

public import CriticalNS.Correction.DampedBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 从四轴行复原任意空间点和任意热龄的有符号和

每个空间坐标取 (1,2] 中的代表，向上取整后仍至少为一。
压缩的时间坐标向下取整，零端面取零。只在格点误差中出现原子数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set MeasureTheory

variable {n m : ℕ} {f : Torus → ℝ} {A B C r z : ℝ} {F : ℝ → Torus → ℝ}

def InteriorNode (n : ℕ) (i : ℤ) : Prop :=
  i ∈ Finset.Icc 0 (2^n : ℤ) ∧ 1 ≤ point 2 n i

def samplePoint (n : ℕ) (i j k : ℤ) := project ![point 2 n i, point 2 n j, point 2 n k]

theorem reconstruct_space (hB : 0 ≤ B)
    (h : ∀ z ∈ indices n, ∀ y ∈ indices n, ∀ x ∈ indices n,
      |spatialDiff n z y x f 0| ≤ B)
    {i j k : ℤ} (hi : InteriorNode n i) (hj : InteriorNode n j) (hk : InteriorNode n k) :
    |f (samplePoint n i j k)| ≤ (n+1 : ℝ)^3 * B := by
  let a := axisSet 0 0 (point 2 n i)
  let b := axisSet 1 a (point 2 n j)
  have h₁ (z : Index) (hz : z ∈ indices n) (y : Index) (hy : y ∈ indices n) :
      |axisDiff 1 n y (axisDiff 2 n z f) a| ≤ (n+1 : ℝ)*B :=
    reconstruct_ramp (f := fun t => axisDiff 1 n y (axisDiff 2 n z f) (axisSet 0 0 t))
      hB (h z hz y hy) hi.1 hi.2
  have h₂ (z : Index) (hz : z ∈ indices n) :
      |axisDiff 2 n z f b| ≤ (n+1 : ℝ) * ((n+1 : ℝ)*B) :=
    reconstruct_ramp (f := fun t => axisDiff 2 n z f (axisSet 1 a t))
      (by positivity) (h₁ z hz) hj.1 hj.2
  have h₃ := reconstruct_ramp (f := fun t => f (axisSet 2 b t)) (by positivity) h₂ hk.1 hk.2
  unfold b a at h₃
  rw [axisSet_three] at h₃
  exact h₃.trans_eq (by ring)

def reconstructionCost (n m : ℕ) : ℝ := (m+1 : ℝ)*(n+1 : ℝ)^3

theorem reconstruct_box (hB : 0 ≤ B) (hzero : F 0 = 0)
    (h : ∀ b ∈ boxIndices n m, |boxRow n m b F| ≤ B)
    {l i j k : ℤ} (hl : l ∈ Finset.Icc 0 (2^m : ℤ))
    (hi : InteriorNode n i) (hj : InteriorNode n j) (hk : InteriorNode n k) :
    |F (point 1 m l) (samplePoint n i j k)| ≤ reconstructionCost n m * B := by
  rw [reconstructionCost, mul_assoc]
  refine reconstruct (f := fun z => F z (samplePoint n i j k))
    (by simp [hzero]) (by positivity) (fun w hw => ?_) hl
  refine reconstruct_space (f := F (DyadicIntervals.hi 1 m w) - F (lo 1 m w))
    hB (fun z hz y hy x hx => ?_) hi hj hk
  exact h (w,z,y,x) (by simp [boxIndices, hw, hz, hy, hx])

theorem axis_estimate (hf : SmoothScalar f) (i : Axis) (a : Torus)
    (hb : ∀ x, |partialX i f x| ≤ A) {u v : ℝ} (huv : u ≤ v) :
    |f (axisSet i a v) - f (axisSet i a u)| ≤ (v-u)*A := by
  have hc := (hf.partialX i).continuous.comp
    (continuous_const.update i (AddCircle.continuous_mk' (1 : ℝ)) :
      Continuous (fun t : ℝ => axisSet i a t))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (fun t _ => hasDerivAt_axisSet hf i a t) (hc.intervalIntegrable _ _)
  rw [← he]
  refine (intervalIntegral.abs_integral_le_integral_abs huv).trans
    ((intervalIntegral.integral_mono_on huv (hc.abs.intervalIntegrable _ _)
      (intervalIntegrable_const (c := A)) (fun _ _ => hb _)).trans_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]

theorem approximate_axis (hf : SmoothScalar f) (hA : 0 ≤ A) (i : Axis) (a : Torus)
    (hb : ∀ x, |partialX i f x| ≤ A)
    (h : ∀ j, InteriorNode n j → |f (axisSet i a (point 2 n j))| ≤ B) :
    |f a| ≤ B + 2 / 2^n * A := by
  let x := (AddCircle.equivIoc (1:ℝ) 1 (a i)).val
  have hx : x ∈ Ioc (1 : ℝ) 2 := by
    rw [← one_add_one_eq_two]
    exact (AddCircle.equivIoc (1:ℝ) 1 (a i)).property
  have he : axisSet i a x = a := Function.update_eq_self_iff.mpr AddCircle.coe_equivIoc
  obtain ⟨j,hj,hle,hb'⟩ := point_above zero_lt_two ⟨zero_le_one.trans hx.1.le,hx.2⟩ n
  have hh := axis_estimate hf i a hb hle
  rw [he, abs_sub_comm] at hh
  exact sub_le_iff_le_add'.mp
    ((abs_sub_abs_le_abs_sub _ _).trans (hh.trans (mul_le_mul_of_nonneg_right hb' hA))) |>.trans
      (add_le_add (h _ ⟨hj,hx.1.le.trans hle⟩) le_rfl)


theorem approximate_space (hf : SmoothScalar f) (hA : 0 ≤ A)
    (hb : ∀ i x, |partialX i f x| ≤ A)
    (h : ∀ i j k, InteriorNode n i → InteriorNode n j → InteriorNode n k →
      |f (samplePoint n i j k)| ≤ B) (a : Torus) :
    |f a| ≤ B + 3 * (2 / 2^n * A) := by
  let E := 2 / (2:ℝ)^n * A
  rw [show B + 3 * (2 / 2^n * A) = B + E + E + E by unfold E; ring]
  refine approximate_axis (n := n) hf hA 0 a (hb 0) fun i hi => ?_
  refine approximate_axis (n := n) hf hA 1 _ (hb 1) fun j hj => ?_
  refine approximate_axis (n := n) hf hA 2 _ (hb 2) fun k hk => ?_
  rw [axisSet_three]
  exact h i j k hi hj hk

def samplingError (n m : ℕ) (r : ℝ) : ℝ := 3 * (2 / 2^n / r) + 1 / 2^m

theorem samplingError_nonneg (n m : ℕ) (hr : 0 < r) : 0 ≤ samplingError n m r := by
  unfold samplingError; positivity

theorem sampling_bound (hr : 0 < r) (hB : 0 ≤ B) (hC : 0 ≤ C) (hzero : F 0 = 0)
    (hsm : ∀ t ∈ Icc (0:ℝ) 1, SmoothScalar (F t))
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ∀ i a, |partialX i (F t) a| ≤ C / r)
    (ht : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → ∀ a, |F y a - F x a| ≤ (y-x) * C)
    (h : ∀ b ∈ boxIndices n m, |boxRow n m b F| ≤ B)
    (hz : z ∈ Icc (0:ℝ) 1) (a : Torus) :
    |F z a| ≤ reconstructionCost n m * B + samplingError n m r * C := by
  obtain ⟨l,hl,hle,hclose⟩ := point_below zero_lt_one hz m
  have h₀ := (point_zero 1 m).symm.trans_le
    (point_mono zero_le_one m (Finset.mem_Icc.mp hl).1)
  have hu := Set.mem_Icc.mpr ⟨h₀, hle.trans hz.2⟩
  have hx := approximate_space (n := n) (hsm _ hu) (div_nonneg hC hr.le) (hsp _ hu)
    (fun _ _ _ hi hj hk => reconstruct_box hB hzero h hl hi hj hk) a
  have hh := (ht _ _ h₀ hle hz.2 a).trans (mul_le_mul_of_nonneg_right hclose hC)
  refine ((sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hh)).trans
    (add_le_add hx le_rfl)).trans_eq ?_
  unfold samplingError; ring

theorem sampling_sum_bound {ι : Type*} {J : Finset ι} {G : ι → ℝ → Torus → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hC : 0 ≤ C) (hG : ∀ j ∈ J, ColumnControl r C (G j))
    (h : ∀ b ∈ boxIndices n m, |∑ j ∈ J, boxRow n m b (G j)| ≤ B)
    (hz : z ∈ Icc (0:ℝ) 1) (a : Torus) :
    |∑ j ∈ J, G j z a| ≤
      reconstructionCost n m * B + samplingError n m r * (J.card * C) := by
  let U := ∑ j ∈ J, G j
  have hu (z : ℝ) : U z = fun a => ∑ j ∈ J, G j z a := by
    funext a; simp only [U, Finset.sum_apply]
  have hb (b : BoxIndex) (hmem : b ∈ boxIndices n m) : |boxRow n m b U| ≤ B := by
    rw [show U = ∑ j ∈ J, G j from rfl, map_sum]
    exact h b hmem
  rw [← show U z a = ∑ j ∈ J, G j z a by rw [hu]]
  refine sampling_bound hr hB (by positivity) ?_ ?_ ?_ ?_ hb hz a
  · funext x
    rw [hu]
    exact Finset.sum_eq_zero fun j hj => by rw [(hG j hj).zero]; rfl
  · intro t ht
    rw [hu]
    exact ContDiff.sum (fun i hi => (hG i hi).smooth t ht)
  · intro t ht i x
    rw [hu, partialX_sum J (g := fun j => G j t) (fun j hj => (hG j hj).smooth t ht) i]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (C / r)
      fun j hj => (hG j hj).spatial _ ht i x).trans_eq ?_)
    rw [nsmul_eq_mul, mul_div_assoc]
  · intro x y hx hxy hy a
    rw [hu, hu, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((y-x)*C)
      fun j hj => (hG j hj).time x y hx hxy hy a).trans_eq ?_)
    rw [nsmul_eq_mul, mul_left_comm]

end CriticalNS.Damped
