module

public import CriticalNS.Transport.DampedPeriodic
import Mathlib.Tactic.Ring

/-!
# 物理频带的包络合并

位置归一到周期 1。物理波长 r 对应单位环面上的 r/L，原速度振幅不变。
单位坐标中的漂移为 v/L，包络和时间不需重标度。对 r ≥ d 的每个保留波长，
包络的 j 阶导数带来 (d/r)^j，漂移的 j 阶导数带来 (d/r)^(j−1)。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set
open scoped ContDiff

variable {L d r : ℝ} {k : ℕ} {S V : ℕ → ℝ} {x : Vec}

/-- 一个波长的物理量估计。r 与 L 是物理长度，偏导在单位环面上计算。
阻尼尚未乘上全局常数。 -/
structure BandBoundsAt (L r : ℝ) (k : ℕ) (S V : ℕ → ℝ)
    (v : Slice) (M : Torus → ℝ) (y : Torus) : Prop where
  nonneg : 0 ≤ M y
  envelope : ∀ l : List Axis, 1 ≤ l.length → l.length ≤ k →
    (r / L) ^ l.length * |partials l M y| ≤ S (l.length - 1) * M y
  velocity : ∀ j (l : List Axis), 1 ≤ l.length → l.length ≤ k →
    (r / L) ^ l.length * |partials l (fun z => v z j) y| ≤ V (l.length - 1) * (r * M y)

theorem BandBoundsAt.majorized {v : Velocity} {t : ℝ} {M : Torus → ℝ}
    (h : BandBoundsAt L r k S V (v t) M (wrap x))
    (hv : SmoothSlice (v t)) (hM : SmoothScalar M) (hL : 0 < L) (hr : 0 < r) :
    MajorizedAt (r / L) k S V (drift L v t) (M ∘ wrap) x := by
  have hscale : 0 < r / L := div_pos hr hL
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro i p hp
    have hb := h.envelope (p ++ [i]) (by simp) (by simpa using hp)
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hb
    have hjet := jet_wrap (g := M) (G := M ∘ wrap) (fun _ => rfl) (smooth_wrap hM) (r / L) (p ++ [i]) x
    rw [jet_append, jet_cons, jet_nil] at hjet
    rw [hjet, abs_mul, abs_of_nonneg (pow_nonneg hscale.le _)]
    simpa only [List.length_append, List.length_singleton, Function.comp_apply] using hb
  · intro i j p hp
    let f (y : Torus) := v t y j
    have hf : ContDiff ℝ ∞ (f ∘ wrap) := smooth_wrap (hv j)
    have hb := h.velocity j (p ++ [i]) (by simp) (by simpa using hp)
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hb
    have hjet :
        jet (r / L) p (step 1 i (fun y => drift L v t y j)) x =
          L⁻¹ * ((r / L) ^ p.length * partials (p ++ [i]) f (wrap x)) := by
      have hf' := jet_wrap (g := f) (G := f ∘ wrap) (fun _ => rfl) hf 1 (p ++ [i]) x
      rw [jet_append, jet_cons, jet_nil, one_pow, one_mul] at hf'
      have hstep : step 1 i (fun y => drift L v t y j) =
          fun y => L⁻¹ * step 1 i (f ∘ wrap) y :=
        jet_const_mul hf 1 [i] L⁻¹
      have he := jet_scale (smooth_step hf 1 i) (r / L) 1 p
      rw [mul_one] at he
      rw [hstep, jet_const_mul (smooth_step hf 1 i), he]
      simp only [hf']
    rw [hjet, abs_mul, abs_of_nonneg (inv_pos.mpr hL).le, abs_mul,
      abs_of_nonneg (pow_nonneg hscale.le _)]
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = (r / L) ^ (p.length + 1) * |partials (p ++ [i]) f (wrap x)| := by
        rw [pow_succ, div_eq_mul_inv]; ring
      _ ≤ V p.length * (r * M (wrap x)) := hb
      _ = _ := mul_left_comm _ _ _


theorem MajorizedAt.rescale {v : Vec → Vec} {M : Vec → ℝ}
    (h : MajorizedAt r k S V v M x) (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MajorizedAt (ρ * r) k (fun j => ρ ^ (j + 1) * S j) (fun j => ρ ^ j * V j) v M x := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro i p hp
    have hs : step (ρ * r) i M = fun y => ρ * step r i M y := by
      funext y
      rw [step, step, mul_assoc]
    rw [hs, jet_const_mul (smooth_step hM r i), jet_scale (smooth_step hM r i),
      abs_mul, abs_of_nonneg hρ, abs_mul, abs_of_nonneg (pow_nonneg hρ _)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.envelope i p hp) (pow_nonneg hρ _)) hρ).trans
    exact le_of_eq (by rw [pow_succ]; ring)
  · intro i j p hp
    rw [jet_scale (smooth_step (smooth_coord hv j) 1 i), abs_mul,
      abs_of_nonneg (pow_nonneg hρ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.drift i j p hp) (pow_nonneg hρ _)

theorem MajorizedAt.shrink {v : Vec → Vec} {M : Vec → ℝ}
    (h : MajorizedAt r k S V v M x) (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M)
    (hr : 0 < r) (hd : 0 ≤ d) (hdr : d ≤ r) :
    MajorizedAt d k S V v M x := by
  have hρ := div_nonneg hd hr.le
  have hρ1 := (div_le_one hr).mpr hdr
  have h' := h.rescale hv hM hρ
  rw [div_mul_cancel₀ _ hr.ne'] at h'
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro i p hp
    refine (h'.envelope i p hp).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left ((abs_nonneg _).trans (h.envelope i p hp)) (pow_le_one₀ hρ hρ1)
  · intro i j p hp
    refine (h'.drift i j p hp).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left ((abs_nonneg _).trans (h.drift i j p hp)) (pow_le_one₀ hρ hρ1)

section Aggregate

variable {ι : Type} {J : Finset ι} {v : ι → Vec → Vec} {M : ι → Vec → ℝ}

theorem jet_step_sum (hM : ∀ j ∈ J, ContDiff ℝ ∞ (M j)) (w z : ℝ) (p : List Axis) (i : Axis) :
    jet w p (step z i (∑ j ∈ J, M j)) =
      ∑ j ∈ J, jet w p (step z i (M j)) := by
  have hs : step z i (∑ j ∈ J, M j) = ∑ j ∈ J, step z i (M j) :=
    jet_sum hM z [i]
  rw [hs]
  exact jet_sum (fun j hj => smooth_step (hM j hj) z i) w p

/-- 合并只使用每个波长的非负性和逐点界。没有频带数目的因子。 -/
theorem majorized_sum (hv : ∀ j ∈ J, ContDiff ℝ ∞ (v j))
    (hM : ∀ j ∈ J, ContDiff ℝ ∞ (M j))
    (h : ∀ j ∈ J, MajorizedAt d k S V (v j) (M j) x) :
    MajorizedAt d k S V (∑ j ∈ J, v j) (∑ j ∈ J, M j) x := by
  have hcoord (i : Axis) :
      (fun y => (∑ j ∈ J, v j) y i) = ∑ j ∈ J, (fun y => v j y i) := by
    funext y
    rw [Finset.sum_apply, Finset.sum_apply]
    exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => v j y) J
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j hj => (h j hj).nonneg
  · intro i p hp
    rw [jet_step_sum hM, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => (h j hj).envelope i p hp)
  · intro i l p hp
    rw [hcoord, jet_step_sum (M := fun j y => v j y l) (fun j hj => smooth_coord (hv j hj) l),
      Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => (h j hj).drift i l p hp)

end Aggregate

section Assembly

variable {ι : Type} {J : Finset ι} {v : ι → Velocity} {M : ι → ℝ → Torus → ℝ}
  {R : ι → ℝ} {a b : ℝ}

def bandDrift (L : ℝ) (J : Finset ι) (v : ι → Velocity) (t : ℝ) : Vec → Vec :=
  ∑ j ∈ J, drift L (v j) t

def bandEnvelope (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (t : ℝ) : Vec → ℝ :=
  ∑ j ∈ J, M j t ∘ wrap

theorem bandDrift_eq (L : ℝ) (J : Finset ι) (v : ι → Velocity) :
    bandDrift L J v = drift L (∑ j ∈ J, v j) := by
  funext t x
  simp only [bandDrift, drift, Finset.sum_apply, Finset.smul_sum]

theorem bandEnvelope_apply (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (t : ℝ) (x : Vec) :
    bandEnvelope J M t x = ∑ j ∈ J, M j t (wrap x) := by
  simp only [bandEnvelope, Finset.sum_apply, Function.comp_apply]

theorem periodic_bandEnvelope (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (I : Set ℝ) :
    PeriodicOn (bandEnvelope J M) I := by
  intro t ht x j
  rw [bandEnvelope_apply, bandEnvelope_apply, wrap_shift]

theorem majorized_bands (hL : 0 < L) (hd : 0 < d) (hR : ∀ j ∈ J, d ≤ R j)
    {t : ℝ} (hv : ∀ j ∈ J, SmoothSlice (v j t)) (hM : ∀ j ∈ J, SmoothScalar (M j t))
    (h : ∀ j ∈ J, BandBoundsAt L (R j) k S V (v j t) (M j t) (wrap x)) :
    MajorizedAt (d / L) k S V (bandDrift L J v t) (bandEnvelope J M t) x := by
  have hu (j : ι) (hj : j ∈ J) : ContDiff ℝ ∞ (drift L (v j) t) :=
    (ContDiff.comp (g := fun y => v j t (project y)) (hv j hj).contDiff
      (PiLp.contDiff_ofLp (p := 2))).const_smul _
  refine majorized_sum (v := fun j => drift L (v j) t) (M := fun j => M j t ∘ wrap) hu
    (fun j hj => smooth_wrap (hM j hj)) ?_
  intro j hj
  have hr := hd.trans_le (hR j hj)
  exact ((h j hj).majorized (hv j hj) (hM j hj) hL hr).shrink (hu j hj)
    (smooth_wrap (hM j hj)) (div_pos hr hL) (div_pos hd hL).le
    (div_le_div_of_nonneg_right (hR j hj) hL.le)

/-- 合并时间正则性、流生成所需的有限常数与散度约束。 -/
theorem regular_bands
    (hv : ∀ j ∈ J, SpatiallySmooth (fun t => v j t ∘ wrap) (Icc a b))
    (hM : ∀ j ∈ J, SpatiallySmooth (fun t => M j t ∘ wrap) (Icc a b))
    (hdiv : ∀ j ∈ J, ∀ t ∈ Icc a b, ∀ y, divergenceX (v j t) y = 0)
    (L : ℝ) :
    SpatiallySmooth (bandDrift L J v) (Icc a b) ∧
    SpatiallySmooth (bandEnvelope J M) (Icc a b) ∧
    PeriodicOn (bandDrift L J v) (Icc a b) ∧
    PeriodicOn (bandEnvelope J M) (Icc a b) ∧
    ∃ K : NNReal, PDE.Analysis.ODE.IsC1FieldOn (bandDrift L J v)
      (fun t => fderiv ℝ (bandDrift L J v t)) a b K ∧
      ∀ t ∈ Icc a b, ∀ x,
        LinearMap.trace ℝ Vec (fderiv ℝ (bandDrift L J v t) x).toLinearMap = 0 := by
  have hU (j : ι) (hj : j ∈ J) := smooth_drift L (hv j hj)
  have hsm : SpatiallySmooth (bandDrift L J v) (Icc a b) :=
    smooth_family_sum (F := fun j => drift L (v j)) hU
  have hp : PeriodicOn (bandDrift L J v) (Icc a b) := by
    rw [bandDrift_eq]
    exact periodic_drift _ _ _
  obtain ⟨K, hK⟩ := exists_C1_periodic hsm hp
  refine ⟨hsm, smooth_family_sum (F := fun j t => M j t ∘ wrap) hM,
    hp, periodic_bandEnvelope J M _, K, hK, ?_⟩
  refine trace_family_sum (v := fun j => drift L (v j)) hU ?_
  intro j hj t ht x
  have hresp : SmoothSlice (v j t) := fun i =>
    contDiff_of_lift (f := fun y => v j t y i) (fun _ => rfl) (((hv j hj).coord i).slice ht)
  rw [trace_drift L hresp, hdiv j hj t ht, mul_zero]

end Assembly

end CriticalNS.Damped
