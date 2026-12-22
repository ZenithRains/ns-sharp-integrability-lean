module

public import CriticalNS.Correction.DampedAgeInput
public import CriticalNS.Vortex.DampedOrders
public import CriticalNS.Correction.DampedChosen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 选取前的实际列

先在输入端压缩热龄，输运终点始终固定在块末格时刻 u。
整列归一化系数 d²/(τ σ(d)) 使 L∞ 端点无尺度，L¹ 端点给出 d³。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d r₀ ν τ p c a b s u A C x y z : ℝ} {k : ℕ} {v : Velocity}
  {Y : ℝ → Slice} {f : Slice}

def columnScale (d τ : ℝ) : ℝ := d^2 / (τ * sigma d)

theorem columnScale_pos (hd : 0 < d) (hτ : 0 < τ) : 0 < columnScale d τ :=
  div_pos (pow_pos hd _) (mul_pos hτ (sigma_pos hd))

def ageColumn (L d r₀ ν τ p : ℝ) (v : Velocity) (a b s u : ℝ) (Y : ℝ → Slice)
    (z : ℝ) : Slice :=
  columnScale d τ • solution L (retained L r₀) (wavelength L) v a b u s
    (ageProfile (bandTime d ν) p u Y z)

theorem ageColumn_decode (hd : 0 < d) (hν : 0 < ν) (hp : 0 < p)
    (L r₀ τ : ℝ) (v : Velocity) (a b s u w : ℝ) (Y : ℝ → Slice) :
    ageColumn L d r₀ ν τ p v a b s u Y (Real.exp (-(p / bandTime d ν * w))) =
      (columnScale d τ * Real.exp (p / bandTime d ν * w)) •
        solution L (retained L r₀) (wavelength L) v a b u s (Y (u+w)) := by
  rw [ageColumn, ageProfile_decode (bandTime_pos hd hν) hp, solution_smul, smul_smul]

@[simp] theorem ageColumn_zero (L d r₀ ν τ p : ℝ) (v : Velocity)
    (a b s u : ℝ) (Y : ℝ → Slice) : ageColumn L d r₀ ν τ p v a b s u Y 0 = 0 := by
  rw [ageColumn, ageProfile_zero]
  change columnScale d τ • solutionLinear L (retained L r₀) (wavelength L) v a b u s 0 = 0
  rw [map_zero, smul_zero]

theorem ageColumn_center {ι : Type} [Fintype ι] {F : ι → ℝ → Slice} {w : ι → ℝ}
    (he : ∀ t, (∑ i, w i • F i t) = 0)
    (L d r₀ ν τ p : ℝ) (v : Velocity) (a b s u z : ℝ) :
    (∑ i, w i • ageColumn L d r₀ ν τ p v a b s u (F i) z) = 0 := by
  let U := solutionLinear L (retained L r₀) (wavelength L) v a b u s
  let t := age (bandTime d ν) p u z
  change (∑ i, w i • (columnScale d τ • U (z⁻¹ • F i t))) = 0
  simp_rw [smul_comm (w _) (columnScale d τ), ← U.map_smul, smul_comm (w _) z⁻¹]
  rw [← map_sum, ← Finset.smul_sum, ← Finset.smul_sum, he, smul_zero, smul_zero, map_zero]

theorem SliceSize.neg (hf : SliceSize L d k C f) : SliceSize L d k C (-f) := by
  simpa only [abs_neg, abs_one, one_mul, neg_one_smul] using hf.smul (-1)

def columnConstant (k : ℕ) (p A : ℝ) (hc : c < 1/4) : ℝ :=
  (normCost k).toReal * (1+p⁻¹) * ageConstant hc k * A

theorem columnConstant_nonneg (k : ℕ) (hp : 0 < p) (hA : 0 ≤ A) (hc : c < 1/4) :
    0 ≤ columnConstant k p A hc := by
  have hC := ageConstant_pos hc k
  unfold columnConstant
  positivity

theorem TransportOn.ageColumn_diff (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A) (hY : HeatImpulse L d ν s (A*τ) Y)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    SliceSize L d k ((y-x) * columnConstant k p A hc' *
      Real.exp (-(c / bandTime d ν * (u-s))) * d^3)
      (ageColumn L d r₀ ν τ p v a b s u Y y - ageColumn L d r₀ ν τ p v a b s u Y x) := by
  have hb := ((hY.age_diff hd hL hν (mul_nonneg hA hτ.le)
    hp hc hc' hsu hx hxy hy k).transport hv hL hd hr hk hs hu hsu).smul (columnScale d τ)
  rw [ageColumn, ageColumn, ← smul_sub, sub_eq_add_neg]
  rw [abs_of_pos (columnScale_pos hd hτ), sub_eq_add_neg (ageProfile _ _ _ _ _),
    solution_add, solution_neg] at hb
  refine hb.mono hd.le (le_of_eq ?_)
  have hsig := sigma_pos hd
  unfold columnConstant columnScale
  field_simp
  ring

/-- 选取时可丢去原子在本块内已经积累的热衰减，得到与块位置无关的界。 -/
theorem TransportOn.ageColumn_uniform (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A) (hY : HeatImpulse L d ν s (A*τ) Y)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    SliceSize L d k ((y-x) * columnConstant k p A hc' * d^3)
      (ageColumn L d r₀ ν τ p v a b s u Y y - ageColumn L d r₀ ν τ p v a b s u Y x) := by
  refine (hv.ageColumn_diff hL hd hr hk hs hu hsu hν hτ hA hY hp hc hc'
    hx hxy hy).mono hd.le ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg (sub_nonneg.mpr hxy) (columnConstant_nonneg k hp hA hc'))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (div_nonneg (by linarith) (bandTime_pos hd hν).le) (sub_nonneg.mpr hsu)))))
      (pow_pos hd _).le

/-- 角点有限差所需的局部条件。r=d/L，z 为压缩热龄。 -/
structure ColumnControl (r C : ℝ) (F : ℝ → Torus → ℝ) : Prop where
  zero : F 0 = 0
  smooth : ∀ z ∈ Icc (0:ℝ) 1, SmoothScalar (F z)
  spatial : ∀ z ∈ Icc (0:ℝ) 1, ∀ i a, |partialX i (F z) a| ≤ C / r
  time : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → ∀ a,
    |F y a - F x a| ≤ (y-x) * C
  mixed : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → ∀ m : List Axis, m.length ≤ 3 →
    (∫ a, |partials m (F y - F x) a| ∂dx) ≤ (y-x) * C * r^3 / r^m.length

@[simp] theorem scaledEntry_zero (r : ℝ) (l : List Axis) (i : Axis) :
    scaledEntry r l i 0 = 0 := by
  have h := scaledEntry_smul (f := 0) (fun _ => contDiff_const) r l i 0
  simpa only [zero_smul] using h

theorem columnControl_of_sizes {F : ℝ → Slice} (hL : 0 < L) (hd : 0 < d) (hC : 0 ≤ C)
    (hzero : F 0 = 0)
    (hb : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      SliceSize L d k ((y-x) * C * d^3) (F y - F x))
    (l : List Axis) (hl : 3 + l.length ≤ k) (i : Axis) :
    ColumnControl (d/L) C (fun z => scaledEntry (d/L) l i (F z)) := by
  have hs (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : SliceSize L d k (z * C * d^3) (F z) := by
    simpa only [hzero, sub_zero] using hb 0 z le_rfl hz.1 hz.2
  have ht (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      sliceNorm L d k ∞ (F z) ≤ ENNReal.ofReal C := by
    have h := (hs z hz).top
    rw [mul_div_cancel_right₀ _ (pow_pos hd _).ne'] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hC hz.2))
  refine ⟨by rw [hzero, scaledEntry_zero], fun z hz => smooth_scaledEntry (hs z hz).smooth _ _ _,
    ?_, ?_, ?_⟩
  · intro z hz j a
    simpa only [List.length_singleton, pow_one, partials_cons, partials_nil] using
      scaledEntry_partial_bound (l := l) (m := [j]) hL hd (hs z hz).smooth hC (ht z hz)
        (by simp; omega) i a
  · intro x y hx hxy hy a
    have h := hb x y hx hxy hy
    have htop := h.top
    rw [mul_div_cancel_right₀ _ (pow_pos hd _).ne'] at htop
    have he := scaledEntry_sub (hs y ⟨hx.trans hxy,hy⟩).smooth
      (hs x ⟨hx,hxy.trans hy⟩).smooth (d/L) l i
    rw [← Pi.sub_apply, ← he]
    exact scaledEntry_le_top hL hd.le h.smooth (mul_nonneg (sub_nonneg.mpr hxy) hC)
      htop (by omega) i a
  · intro x y hx hxy hy m hm
    have h := hb x y hx hxy hy
    rw [← scaledEntry_sub (hs y ⟨hx.trans hxy,hy⟩).smooth (hs x ⟨hx,hxy.trans hy⟩).smooth,
      div_pow, ← mul_div_assoc]
    exact scaledEntry_partial_integral hL hd h.smooth
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hC) (pow_pos hd _).le)
      h.one (by omega) i

theorem TransportOn.control_ageColumn (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A) (hY : HeatImpulse L d ν s (A*τ) Y)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (l : List Axis) (hl : l.length ≤ 3) (i : Axis) :
    ColumnControl (d/L) (columnConstant 6 p A hc')
      (fun z => scaledEntry (d/L) l i (ageColumn L d r₀ ν τ p v a b s u Y z)) :=
  columnControl_of_sizes hL hd (columnConstant_nonneg 6 hp hA hc')
    (ageColumn_zero _ _ _ _ _ _ _ _ _ _ _ _)
    (fun _ _ => hv.ageColumn_uniform hL hd hr le_rfl hs hu hsu hν hτ hA hY hp hc hc')
    l (by omega) i

theorem scaledEntry_center {ι : Type} [Fintype ι] {F : ι → Slice} {w : ι → ℝ}
    (hF : ∀ j, SmoothSlice (F j)) (he : (∑ j, w j • F j) = 0) (r : ℝ)
    (l : List Axis) (i : Axis) (x : Torus) :
    (∑ j, w j * scaledEntry r l i (F j) x) = 0 := by
  have hb := scaledEntry_sum (I := Finset.univ) (F := fun j => w j • F j)
    (fun j _ => (hF j).smul _) r l i
  rw [he, scaledEntry_zero] at hb
  simpa only [Finset.sum_apply, scaledEntry_smul (hF _), Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] using congrFun hb.symm x

end CriticalNS.Damped
