module

public import CriticalNS.Transport.DampedBernstein
public import CriticalNS.Transport.DampedBands
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 由有限带宽正包络得到逐阶导数界

给定波长 r 的速度带，包络只需非负、频率半径为 Q、慢变且支配速度振幅。
各阶常数显式依赖 Q、慢变常数 A、次数 p、支配常数 C 与固定低通核的矩。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier UnitAddTorus

/-- 同阶所有方向的核矩的最大值。 -/
def momentMax (p n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun v : Fin n → Axis =>
    kernelMoment (derivsProfile (List.ofFn v) lowProfile) p

theorem moment_le_max (p : ℕ) (l : List Axis) :
    kernelMoment (derivsProfile l lowProfile) p ≤ momentMax p l.length := by
  have h := Finset.le_sup' (fun v : Fin l.length → Axis =>
    kernelMoment (derivsProfile (List.ofFn v) lowProfile) p) (Finset.mem_univ l.get)
  rw [List.ofFn_get] at h
  exact h

theorem momentMax_nonneg (p n : ℕ) : 0 ≤ momentMax p n :=
  (kernelMoment_nonneg _ _).trans (Finset.le_sup' (fun v : Fin n → Axis =>
    kernelMoment (derivsProfile (List.ofFn v) lowProfile) p)
      (Finset.mem_univ (fun _ => (0 : Axis))))

/-- j 从零计数，表示 j+1 阶空间偏导。 -/
def bernsteinCosts (p : ℕ) (Q A : ℝ) (j : ℕ) : ℝ :=
  Q ^ (j + 1) * momentMax p (j + 1) * A

theorem bernsteinCosts_nonneg (p : ℕ) {Q A : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (j : ℕ) : 0 ≤ bernsteinCosts p Q A j :=
  mul_nonneg (mul_nonneg (pow_nonneg hQ _) (momentMax_nonneg p _)) hA

/-- 主引理所需的共同上界，只在确定的六阶内取最大。 -/
def throughSix (P : ℕ → ℝ) :=
  (Finset.range 6).sup' (by simp) P

theorem le_throughSix (P : ℕ → ℝ) {j : ℕ} (hj : j < 6) : P j ≤ throughSix P :=
  Finset.le_sup' _ (Finset.mem_range.mpr hj)

theorem throughSix_nonneg {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j) : 0 ≤ throughSix P :=
  (hP 0).trans (le_throughSix _ (by decide))

variable {h L r Q A B C : ℝ} {p k : ℕ} {M : Torus → ℝ} {v : Slice}

theorem uniform_bernstein {f : Torus → ℝ}
    (hh : 0 < h) (hQ : 1 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : SmoothScalar f)
    (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0)
    (x : Torus) (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h) ^ p * (A * B))
    (l : List Axis) (hl : 1 ≤ l.length) :
    h ^ l.length * |partials l f x| ≤ bernsteinCosts p Q A (l.length - 1) * B := by
  refine (weighted_bernstein_band hh hQ hf hband (mul_nonneg hA hB) x hb l).trans ?_
  rw [bernsteinCosts, Nat.sub_add_cancel hl, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (moment_le_max p l) (pow_nonneg (zero_le_one.trans hQ) _)) hA) hB

theorem band_coord_support (hh : 0 < h) (v : Slice) (i : Axis) (k : Axis → ℤ)
    (hk : 2 < ‖scaledFrequency h k‖) :
    mFourierCoeff (fun y => (vectorMultiplier (bandSymbol h) v y i : ℂ)) k = 0 := by
  have he : bandSymbol h k = 0 :=
    by_contra fun hne => (bandSymbol_ne_zero_iff h k |>.mp hne).2.not_ge hk.le
  change mFourierCoeff
    (fun y => (scalarMultiplier (bandSymbol h) (fun z => v z i) y : ℂ)) k = 0
  rw [(finite_bandSymbol hh).coeff_scalar, he, zero_mul]


/-- 单个实际频带的导数估计。支配关系只用在零阶，导数由低通再生给出。 -/
theorem bounds_of_envelope (hL : 0 < L) (hr : 0 < r) (hQ : 1 ≤ Q)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : SmoothScalar M) (hn : ∀ y, 0 ≤ M y)
    (hband : ∀ q, Q < ‖scaledFrequency (r / L) q‖ →
      mFourierCoeff (fun y => (M y : ℂ)) q = 0)
    (hslow : ∀ y z, M z ≤ (1 + flatDist y z / (r / L)) ^ p * (A * M y))
    (hdom : ∀ y, ‖vectorMultiplier (bandSymbol (r / L)) v y‖ ≤ C * (r * M y))
    (y : Torus) (k : ℕ) :
    BandBoundsAt L r k (bernsteinCosts p Q A) (bernsteinCosts p 2 (A * C))
      (vectorMultiplier (bandSymbol (r / L)) v) M y := by
  have hh := div_pos hr hL
  refine ⟨hn y, ?_, ?_⟩
  · intro l hl _
    refine uniform_bernstein hh hQ hA (hn y) hM hband y (fun z => ?_) l hl
    rw [abs_of_nonneg (hn z)]
    exact hslow y z
  · intro j l hl _
    refine uniform_bernstein hh (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg hA hC)
      (mul_nonneg hr.le (hn y)) ((finite_bandSymbol hh).smooth_vector v j)
      (band_coord_support hh v j) y (fun z => ?_) l hl
    rw [← Real.norm_eq_abs]
    refine ((PiLp.norm_apply_le _ _).trans (hdom z)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hslow y z) hr.le)
      hC).trans_eq (by ring)

/-- 从有限个实际投影与对应慢变包络得到漂移和总包络的物理归一化逐点界。 -/
theorem majorized_of_envelopes {ι : Type} {J : Finset ι} {R : ι → ℝ} {d : ℝ}
    {v : Velocity} {M : ι → ℝ → Torus → ℝ} {t : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hR : ∀ j ∈ J, d ≤ R j)
    (hQ : 1 ≤ Q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM : ∀ j ∈ J, SmoothScalar (M j t)) (hn : ∀ j ∈ J, ∀ y, 0 ≤ M j t y)
    (hband : ∀ j ∈ J, ∀ q, Q < ‖scaledFrequency (R j / L) q‖ →
      mFourierCoeff (fun y => (M j t y : ℂ)) q = 0)
    (hslow : ∀ j ∈ J, ∀ y z,
      M j t z ≤ (1 + flatDist y z / (R j / L)) ^ p * (A * M j t y))
    (hdom : ∀ j ∈ J, ∀ y,
      ‖vectorMultiplier (bandSymbol (R j / L)) (v t) y‖ ≤ C * (R j * M j t y))
    (x : Vec) (k : ℕ) :
    MajorizedAt (d / L) k (bernsteinCosts p Q A) (bernsteinCosts p 2 (A * C))
      (bandDrift L J (fun j s => vectorMultiplier (bandSymbol (R j / L)) (v s)) t)
      (bandEnvelope J M t) x := by
  exact majorized_bands hL hd hR
    (fun j hj => (finite_bandSymbol (div_pos (hd.trans_le (hR j hj)) hL)).smooth_vector _)
    hM (fun j hj => bounds_of_envelope hL (hd.trans_le (hR j hj)) hQ hA hC (hM j hj)
      (hn j hj) (hband j hj) (hslow j hj) (hdom j hj) _ _)

end CriticalNS.Damped
