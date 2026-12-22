module

public import CriticalNS.Iteration.RadialPath
public import CriticalNS.Iteration.ExtendedRadius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 半径以物理长度 R 表示，环面坐标使用 R/D。过渡层 i 到 j 的两个系数
分别取 β+iζ 和 (j−i)ζ。对静止时段仍保留正的剖面半径。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Bogovskii Chart CriticalNS.Fourier
open scoped NNReal
variable {D R i j a b : ℝ}

def layerProfile (n : ℕ) (i j : ℝ) := shell (beta n + i*zeta n) ((j-i)*zeta n)

theorem layerProfile_data (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < (j-i)*zeta n ∧ (j-i)*zeta n ≤ beta n + i*zeta n ∧
    beta n + i*zeta n + (j-i)*zeta n < 3/4 := by
  have h := layer_width n zero_lt_one hi hij hj
  have h' := (layer_range n zero_lt_one (hi.trans hij.le) hj).2
  simp only [layer,mul_one] at h h'
  exact ⟨h.1,h.2,by linarith⟩

theorem layerProfile_smooth (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    ContDiff ℝ ∞ (layerProfile n i j) := by
  obtain ⟨h₁,h₂,_⟩ := layerProfile_data n hi hij hj
  exact shell_smooth (h₁.trans_le h₂) h₁

theorem layerProfile_support (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    tsupport (layerProfile n i j) ⊆ closedBall 0 1 := by
  obtain ⟨h₁,_,h₂⟩ := layerProfile_data n hi hij hj
  exact (shell_support h₁).trans (closedBall_subset_closedBall (by linarith))

theorem placed_layerProfile (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    placed (layerProfile n i j) (R/D) = layerCut n D R i j := by
  have hd : 0 < D := by linarith
  have hr := div_pos hR hd
  have hs := resize_tsupport (layerProfile_support n hi hij hj) hr
  ext x
  rw [placed,period_eq_rep (by rw [div_lt_iff₀ hd]; linarith : R/D < 1/2) hs,
    resize,layerProfile,shell,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (R/D)⁻¹),
    rep_norm,layerCut,cutoff,layer]
  congr 1
  field_simp

def relativeRadius (D : ℝ) (r : ℝ → ℝ) (s : ℝ) := r s / D

theorem relativeRadius_lip {r : ℝ → ℝ} {K : ℝ≥0} (hr : LipschitzWith K r) (hD : 0 < D) :
    LipschitzWith ⟨K / D, by positivity⟩ (relativeRadius D r) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq,relativeRadius,relativeRadius,← sub_div,abs_div,abs_of_pos hD]
  change _ ≤ (K : ℝ) / D * _
  rw [div_mul_eq_mul_div,← Real.dist_eq]
  exact div_le_div_of_nonneg_right (hr.dist_le_mul s t) hD.le

theorem relativeRadius_rate {r : ℝ → ℝ} {t : ℝ} (hr : DifferentiableAt ℝ r t) (hD : 0 < D) :
    deriv (relativeRadius D r) t / relativeRadius D r t = deriv r t / r t := by
  rw [show deriv (relativeRadius D r) t = deriv r t / D from
    (hr.hasDerivAt.div_const D).deriv, relativeRadius,div_div_div_cancel_right₀ hD.ne']

def layerMotion (n : ℕ) (D i j : ℝ) (r G : ℝ → ℝ) :=
  gatedSlope (layerProfile n i j) (relativeRadius D r) G

def layerGate (n : ℕ) (D i j : ℝ) (r G : ℝ → ℝ) (s : ℝ) (x : Torus) :=
  G s * layerCut n D (r s) i j x

theorem layer_moving {r G : ℝ → ℝ} {K H : ℝ≥0} (n : ℕ)
    (hr : ∀ s, 0 < r s) (hd : ∀ s, r s ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hg : ∀ s, |G s| ≤ 1) (hR : LipschitzWith K r) (hG : LipschitzWith H G) (a b : ℝ) :
    MovingCut a b (1/40) (relativeRadius D r) (deriv (relativeRadius D r))
      (layerGate n D i j r G) (layerMotion n D i j r G) := by
  have hD : 0 < D := by linarith [hr 0,hd 0]
  have he : layerGate n D i j r G =
      gated (layerProfile n i j) (relativeRadius D r) G := by
    funext s x
    rw [layerGate,gated,relativeRadius,placed_layerProfile n (hr s) (hd s) hi hij hj]
  rw [he]
  exact gated_moving (layerProfile_smooth n hi hij hj) (layerProfile_support n hi hij hj)
    (fun s => div_pos (hr s) hD)
    (fun s => (div_le_iff₀ hD).mpr (by linarith [hd s])) (by norm_num) hg
    (relativeRadius_lip hR hD) hG a b


end CriticalNS.Radial
