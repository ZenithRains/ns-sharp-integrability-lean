module

public import CriticalNS.Iteration.DampedLinearStep
public import CriticalNS.Iteration.AdvectionCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# 移动开关在场与测试分布上的同一作用

先保持压力投影及有限带求和，再将时间窗口的标量因子提出。
低通不穿过局域化。混合项对截断前后的修正均为线性。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Radial Pulse Rotations CriticalNS.Scheme MeasureTheory Set
open scoped Real RealInnerProductSpace

variable {D R r b g : ℝ} {u v z w : Slice} {χ : Torus → ℝ}

theorem cutoffCross_const_mul (hχ : SmoothScalar χ) (c : ℝ) (u : Slice) :
    cutoffCross (fun x => c * χ x) u = c • cutoffCross χ u := by
  ext x i
  simp only [cutoffCross_apply,partialX_const_mul hχ,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem unitLocal_const_mul (hr : 0 < r) (hχ : SmoothScalar χ) (c : ℝ) (u : Slice) :
    unitLocal hr (fun x => c * χ x) u = c • unitLocal hr χ u := by
  funext x
  simp only [unitLocal,cutoffCross_const_mul hχ,unitCurlAdj_smul,Pi.smul_apply,mul_smul,smul_add]

theorem projected_const_mul (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (c : ℝ) :
    leray (unitLocal hr (fun x => c * χ x) u) = c • leray (unitLocal hr χ u) := by
  rw [unitLocal_const_mul hr hχ,leray_smul (unitLocal_smooth hr h₀ hb hχ hc hu)]

theorem boxPair_unitLocal (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (φ : SpatialTest) :
    boxPair D φ (unitLocal hr χ u) = boxPair D (localizeTest hr hb hχ hc φ) u := by
  rw [boxPair,boxPair,integral_boxVolume (inv_pos.mpr hD),integral_boxVolume (inv_pos.mpr hD)]
  refine congrArg (fun x : ℝ => ((D⁻¹)^3)⁻¹ * x) ?_
  exact congrArg (fun L : Residual => L φ) (localizeResidual_force hr hb hχ hc h₀ hu).symm

def gatedLayer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (g : ℝ) : Residual →ₗ[ℝ] Residual :=
  g • activeLayer n hR hD

theorem gatedLayer_apply (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (g : ℝ)
    (F : Residual) (φ : SpatialTest) :
    gatedLayer n hR hD g F φ = g * F
      (layerTest n hR hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num) φ) := rfl

theorem gatedLayer_projected (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (g : ℝ)
    (hu : SmoothSlice u) (φ : SpatialTest) :
    let hr := div_pos hR (by linarith : 0 < D)
    boxPair D φ (leray (unitLocal hr (fun x => g * layerCut n D R 13 17 x) u)) =
      gatedLayer n hR hD g (sliceResidual D hu) φ := by
  intro hr
  have hd : 0 < D := by linarith
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have hχ := layerCut_smooth n hR hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num)
  have hc := layerCut_outside n hR hd (by norm_num : (13:ℝ) < 17)
  rw [projected_const_mul hr h₀ hb hχ hc hu,boxPair_smul,
    boxPair_leray hd φ (unitLocal_smooth hr h₀ hb hχ hc hu),
    boxPair_unitLocal hd hr h₀ hb hχ hc hu]
  rfl

theorem advectiveResidual_sum {ι : Type} [Fintype ι] {Z : ι → Slice} (hD : 0 < D)
    (hv : SmoothSlice v) (hz : ∀ i, SmoothSlice (Z i)) :
    stressResidual D (smooth_advectiveStress hv (smoothSlice_sum Finset.univ (fun i _ => hz i))) =
      ∑ i, stressResidual D (smooth_advectiveStress hv (hz i)) :=
  (stressResidual_sum_of_eq hD (fun i => smooth_advectiveStress hv (hz i))
    (smooth_advectiveStress hv (smoothSlice_sum Finset.univ (fun i _ => hz i)))
    (advectiveStress_sum v Z).symm).symm

theorem advectionCommutator_sum {ι : Type} [Fintype ι] {Z W : ι → Slice}
    (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hv : SmoothSlice v)
    (hz : ∀ i, SmoothSlice (Z i)) (hw : ∀ i, SmoothSlice (W i)) :
    advectionCommutator n hR hD hv (smoothSlice_sum Finset.univ (fun i _ => hz i))
      (smoothSlice_sum Finset.univ (fun i _ => hw i)) =
        ∑ i, advectionCommutator n hR hD hv (hz i) (hw i) := by
  have hd : 0 < D := by linarith
  unfold advectionCommutator
  rw [advectiveResidual_sum hd hv hw,advectiveResidual_sum hd hv hz,map_sum,
    Finset.sum_sub_distrib]

theorem advectiveResidual_zero (hD : 0 < D) (hv : SmoothSlice v)
    (hz : SmoothSlice z) (he : v = 0) :
    stressResidual D (smooth_advectiveStress hv hz) = 0 := by
  ext φ
  rw [stressResidual_entries hD]
  simp [advectiveStress,outerTensor,he]

theorem advection_gated (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hg : g = 1 ∨ v = 0) :
    stressResidual D (smooth_advectiveStress hv hw) =
      gatedLayer n hR hD g (stressResidual D (smooth_advectiveStress hv hz)) +
        advectionCommutator n hR hD hv hz hw := by
  rw [advectionCommutator,gatedLayer,LinearMap.smul_apply]
  rcases hg with rfl | he
  · rw [one_smul]
    abel
  rw [advectiveResidual_zero (by linarith : 0 < D) hv hz he,map_zero,smul_zero,zero_add,sub_zero]

namespace MovingCut

variable {α β σ : ℝ} {n : ℕ} {G S S' : ℝ → ℝ} {ψ : ℝ → Torus → ℝ}

theorem localInput_layer (m : MovingCut α β σ (relativeRadius D S) S'
    (layerGate n D 13 17 S G) ψ) (V : Velocity) {t : ℝ} (hr : 0 < S t) (hD : S t ≤ D/40) :
    m.localInput V t = G t • unitLocal (m.pos t) (layerCut n D (S t) 13 17) (V t) :=
  unitLocal_const_mul (m.pos t)
    (layerCut_smooth n hr hD (by norm_num) (by norm_num) (by norm_num)) _ _

theorem projected_layer (m : MovingCut α β σ (relativeRadius D S) S'
    (layerGate n D 13 17 S G) ψ) {V : Velocity} {t : ℝ} (hr : 0 < S t) (hD : S t ≤ D/40)
    (hv : SmoothSlice (V t)) :
    m.projected V t = G t • leray (unitLocal (m.pos t) (layerCut n D (S t) 13 17) (V t)) := by
  have hd : 0 < D := by linarith
  exact projected_const_mul (m.pos t)
    (layer_bounds n hr hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
    (layer_small n hr hD (by norm_num) (by norm_num))
    (layerCut_smooth n hr hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num))
    (layerCut_outside n hr hd (by norm_num)) hv (G t)

theorem projected_boxPair (m : MovingCut α β σ (relativeRadius D S) S'
    (layerGate n D 13 17 S G) ψ) {V : Velocity} {t : ℝ} (hr : 0 < S t) (hD : S t ≤ D/40)
    (hv : SmoothSlice (V t)) (φ : SpatialTest) :
    boxPair D φ (m.projected V t) = gatedLayer n hr hD (G t) (sliceResidual D hv) φ :=
  gatedLayer_projected n hr hD (G t) hv φ

end MovingCut
end CriticalNS.Fourier

namespace CriticalNS.Scale

open Damped CriticalNS.Fourier Chart Radial MeasureTheory Set Filter
open scoped Real

variable {E : ℝ → ℝ} {b a c q t : ℝ}

theorem moving_projected (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (α β : ℝ) {Z : Velocity}
    (hz : SmoothSlice (Z t)) :
    let D := b/a
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    m.projected Z t = gateTime E b a q t •
      leray (unitLocal (m.pos t) (layerCut n D (R t) 13 17) (Z t)) := by
  intro D R m
  have hp := extendedRadius_floor hc hb ha hq E t
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  exact m.projected_layer (V := Z) (t := t) (hp.1.trans_le hp.2) (hd.1.trans hd.2.le) hz

end CriticalNS.Scale
