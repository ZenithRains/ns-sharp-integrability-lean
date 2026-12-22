module

public import CriticalNS.Iteration.DampedDensityControl
import Mathlib.Tactic.Abel

/-!
# 随时间变化的局域化与乘法法则

χ 可以同时依赖时间和空间。χ' 要求和空间首导数一起是实际的时间导数。
R 已按单位环面归一，因而半径项的系数为 R'/R。时间截因子可以直接并入 χ。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open CriticalNS.Damped Bogovskii Chart MeasureTheory Set Filter Metric
open scoped Topology NNReal

variable {a b r σ t c : ℝ} {R : ℝ → ℝ} {K : ℝ≥0} {U : Velocity} {u : Slice}
  {χ : ℝ → Torus → ℝ} {ψ : Torus → ℝ}

def unitLocalMotion (hr : 0 < r) (χ ψ : Torus → ℝ) (q : ℝ) (u : Slice) : Slice :=
  unitLocal hr ψ u + q • unitCurlAdjRate hr (cutoffCross χ u)

theorem unitLocalMotion_smooth (hr : 0 < r) (h₀ : r/16 ≤ σ) (hσ : σ < 1/2)
    {φ : Torus → ℝ} (hφ : SmoothScalar φ) (hψ : SmoothScalar ψ)
    (hs : ∀ x, σ < flatDist x 0 → φ x = 0) (ht : ∀ x, σ < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (q : ℝ) : SmoothSlice (unitLocalMotion hr φ ψ q u) :=
  (unitLocal_smooth hr h₀ hσ hψ ht hu).add
    ((unitCurlAdjRate_smooth hr h₀ hσ (cutoffCross_smooth hφ hu)
      (cutoffCross_outside hs u)).smul q)

theorem cutoffCross_time_control (hU : TimeControl (Icc a b) U)
    (hχ : ∀ j, TimeControl (Icc a b) (fun s => partialX j (χ s))) :
    TimeControl (Icc a b) (fun s => cutoffCross (χ s) (U s)) := by
  refine TimeControl.of_coords fun i => ?_
  simp only [cutoffCross_apply]
  exact ((hU.coord (i+1)).mul (hχ (i+2))).sub ((hU.coord (i+2)).mul (hχ (i+1)))

theorem cutoffCross_time_deriv (hU : ∀ x, HasDerivAt (fun s => U s x) (u x) t)
    (hχ : ∀ j x, HasDerivAt (fun s => partialX j (χ s) x) (partialX j ψ x) t) (x : Torus) :
    HasDerivAt (fun s => cutoffCross (χ s) (U s) x)
      ((cutoffCross (χ t) u + cutoffCross ψ (U t)) x) t := by
  have he (i : Axis) : HasDerivAt (fun s => U s x i) (u x i) t :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hU x)
  apply hasDerivAt_vec
  intro i
  simp only [Pi.add_apply,PiLp.add_apply,cutoffCross_apply]
  exact (((he (i+1)).fun_mul (hχ (i+2) x)).fun_sub
    ((he (i+2)).fun_mul (hχ (i+1) x))).congr_deriv (add_sub_add_comm _ _ _ _)

theorem unitLocal_time_control (hR : ∀ s, 0 < R s) (hr : LipschitzOnWith K R (Icc a b))
    (h₀ : ∀ s ∈ Icc a b, R s/16 ≤ σ) (hσ : σ < 1/2)
    (hv : TimeControl (Icc a b) U) (hs : ∀ s ∈ Icc a b, SmoothSlice (U s))
    (hχ : TimeControl (Icc a b) χ)
    (hp : ∀ j, TimeControl (Icc a b) (fun s => partialX j (χ s)))
    (hsm : ∀ s ∈ Icc a b, SmoothScalar (χ s))
    (hm : ∀ s ∈ Icc a b, ∀ x, σ < flatDist x 0 → χ s x = 0) :
    TimeControl (Icc a b) (fun s => unitLocal (hR s) (χ s) (U s)) :=
  (hχ.smul hv).add (unitCurlAdj_time_control hR (density_time_control hR hr h₀) h₀ hσ
    (cutoffCross_time_control hv hp) (fun s h => cutoffCross_smooth (hsm s h) (hs s h))
    (fun s h => cutoffCross_outside (hm s h) (U s)))

theorem unitLocal_time_deriv (ht : t ∈ Ioo a b)
    (hR : ∀ s, 0 < R s) (hr : LipschitzOnWith K R (Icc a b))
    (h₀ : ∀ s ∈ Icc a b, R s/16 ≤ σ) (hσ : σ < 1/2)
    (hv : TimeControl (Icc a b) U) (hs : ∀ s ∈ Icc a b, SmoothSlice (U s))
    (hp : ∀ j, TimeControl (Icc a b) (fun s => partialX j (χ s)))
    (hsm : ∀ s ∈ Icc a b, SmoothScalar (χ s))
    (hm : ∀ s ∈ Icc a b, ∀ x, σ < flatDist x 0 → χ s x = 0)
    (hu : SmoothSlice u) (hψ : SmoothScalar ψ)
    (hR' : HasDerivAt R c t) (hU' : ∀ x, HasDerivAt (fun s => U s x) (u x) t)
    (hχ' : ∀ x, HasDerivAt (fun s => χ s x) (ψ x) t)
    (hp' : ∀ j x, HasDerivAt (fun s => partialX j (χ s) x) (partialX j ψ x) t)
    (x : Torus) :
    HasDerivAt (fun s => unitLocal (hR s) (χ s) (U s) x)
      (unitLocal (hR t) (χ t) u x + unitLocalMotion (hR t) (χ t) ψ (c / R t) (U t) x) t := by
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hi := Icc_mem_nhds ht.1 ht.2
  have hm' (y) (hy : σ < flatDist y 0) : ψ y = 0 := by
    have hz : (fun s => χ s y) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [hi] with s h
      exact hm s h y hy
    exact (hχ' y).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hz)
  have hA := cutoffCross_smooth (hsm t ht') hu
  have hB := cutoffCross_smooth hψ (hs t ht')
  have hsA := cutoffCross_outside (hm t ht') u
  have hsB := cutoffCross_outside hm' (U t)
  have hd := unitCurlAdj_time_deriv hi hR (density_time_control hR hr h₀) h₀ hσ
    (cutoffCross_time_control hv hp) (fun s h => cutoffCross_smooth (hsm s h) (hs s h))
    (fun s h => cutoffCross_outside (hm s h) (U s)) (hA.add hB)
    (fun y hy => by rw [Pi.add_apply,hsA y hy,hsB y hy,zero_add]) hR'
    (cutoffCross_time_deriv hU' hp') x
  refine (((hχ' x).smul (hU' x)).add hd).congr_deriv ?_
  rw [unitCurlAdj_add (hR t) (h₀ t ht') hσ hA hB hsA hsB]
  simp only [unitLocal,unitLocalMotion,Pi.add_apply,Pi.smul_apply]
  abel

end CriticalNS.Fourier
