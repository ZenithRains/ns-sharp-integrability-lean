module

public import CriticalNS.Vortex.RadialCutoff
public import CriticalNS.Foundation.CoreGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 5 节所有同心球共用一套半径，以 ζR 为一格。过渡带支持任意实数格宽。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


def beta (n : ℕ) : ℝ := 3/4 - 1/(4*(n+1:ℝ))

def zeta (n : ℕ) : ℝ := 1/(80*(n+1:ℝ)*(n+2:ℝ))

def layer (n : ℕ) (R i : ℝ) : ℝ := (beta n + i*zeta n) * R

def layerCut (n : ℕ) (D R i j : ℝ) :=
  cutoff D (layer n R i) ((j-i)*zeta n*R)

theorem beta_mem (n : ℕ) : beta n ∈ Ico (1/2:ℝ) (3/4) := by
  unfold beta
  constructor
  · rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact sub_lt_self _ (by positivity)

theorem zeta_pos (n : ℕ) : 0 < zeta n := by unfold zeta; positivity

theorem zeta_inv (n : ℕ) : (zeta n)⁻¹ = 80*(n+1:ℝ)*(n+2:ℝ) := by
  simp [zeta]

theorem zeta_eq (n : ℕ) : zeta n = (beta (n+1)-beta n)/20 := by
  unfold zeta beta
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  field_simp
  ring

theorem layer_zero (n : ℕ) (R : ℝ) : layer n R 0 = beta n * R := by simp [layer]

theorem layer_twenty (n : ℕ) (R : ℝ) : layer n R 20 = beta (n+1) * R := by
  rw [layer,zeta_eq];ring

theorem layer_gap (n : ℕ) (R i j : ℝ) :
    layer n R i + (j-i)*zeta n*R = layer n R j := by unfold layer; ring

variable {D R i j : ℝ}

theorem layer_strict (n : ℕ) (hR : 0 < R) : StrictMono (layer n R) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_right hij (zeta_pos n)) (beta n)) hR

theorem layer_range (n : ℕ) (hR : 0 < R) (hi : 0 ≤ i) (hi' : i ≤ 20) :
    layer n R i ∈ Ico (R/2) (3*R/4) := by
  have h := (layer_strict n hR).monotone
  constructor
  · refine le_trans ?_ (h hi)
    rw [layer_zero]
    linarith [mul_le_mul_of_nonneg_right (beta_mem n).1 hR.le]
  · refine lt_of_le_of_lt (h hi') ?_
    rw [layer_twenty]
    linarith [mul_lt_mul_of_pos_right (beta_mem (n+1)).2 hR]

theorem layer_width (n : ℕ) (hR : 0 < R) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < (j-i)*zeta n*R ∧ (j-i)*zeta n*R ≤ layer n R i := by
  refine ⟨mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR,?_⟩
  linarith [(layer_range n hR hi (hij.le.trans hj)).1, (layer_range n hR (hi.trans hij.le) hj).2,
    layer_gap n R i j]

theorem layer_small (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hi' : i ≤ 20) :
    layer n R i / D < 1/2 := by
  rw [div_lt_iff₀ (show 0 < D by linarith)]
  linarith [(layer_range n hR hi hi').2]

theorem layerCut_smooth (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hij : i < j)
    (hj : j ≤ 20) : SmoothScalar (layerCut n D R i j) := by
  obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
  exact cutoff_smooth (by linarith : 0 < D) (hb.trans_le hba) hb
    (by rw [layer_gap];exact layer_small n hR hD (hi.trans hij.le) hj)

theorem layerCut_one (n : ℕ) (hR : 0 < R) (hij : i < j) {x : Torus}
    (hx : D * flatDist x 0 ≤ layer n R i) : layerCut n D R i j x = 1 :=
  cutoff_one (mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR) hx

theorem layerCut_zero (n : ℕ) (hR : 0 < R) (hij : i < j) {x : Torus}
    (hx : layer n R j ≤ D * flatDist x 0) : layerCut n D R i j x = 0 :=
  cutoff_zero (mul_pos (mul_pos (sub_pos.mpr hij) (zeta_pos n)) hR) (by rw [layer_gap]; exact hx)

theorem layerCut_partials (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hi : 0 ≤ i) (hij : i < j)
    (hj : j ≤ 20) (js : List Axis) (x : Torus) :
    |partials js (layerCut n D R i j) x| ≤ cost js.length * (D/((j-i)*zeta n*R))^js.length := by
  obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
  exact cutoff_partials (by linarith : 0 < D) hb hba
    (by rw [layer_gap];exact layer_small n hR hD (hi.trans hij.le) hj) js x

theorem layer_distance (n : ℕ) (hD : 0 < D) {x y : Torus}
    (hx : layer n R j ≤ D * flatDist x 0) (hy : D * flatDist y 0 ≤ layer n R i) :
    (j-i)*zeta n*R ≤ D * flatDist x y := by
  linarith [layer_gap n R i j,mul_le_mul_of_nonneg_left (flatDist_triangle x y 0) hD.le]


end CriticalNS.Radial
