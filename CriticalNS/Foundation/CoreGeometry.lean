module

public import CriticalNS.Foundation.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 平坦环面的距离和小球体积。使用三个单位圆的归一化 Haar 测度。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem haar_unit_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1)).symm

theorem flatDist_nonneg (x y : Torus) : 0 ≤ flatDist x y := Real.sqrt_nonneg _

theorem flatDist_self (x : Torus) : flatDist x x = 0 := by simp [flatDist]

theorem flatDist_comm (x y : Torus) : flatDist x y = flatDist y x := by
  unfold flatDist
  simp_rw [dist_comm (x _) (y _)]

theorem flatDist_sub (x y z : Torus) : flatDist (x - z) (y - z) = flatDist x y := by
  simp [flatDist]

theorem flatDist_sq (x y : Torus) :
    flatDist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem dist_le_flatDist (x y : Torus) (i : Axis) : dist (x i) (y i) ≤ flatDist x y := by
  refine le_of_sq_le_sq ?_ (flatDist_nonneg _ _)
  rw [flatDist_sq]
  exact Finset.single_le_sum (f := fun j => dist (x j) (y j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem flatDist_triangle (x y z : Torus) :
    flatDist x z ≤ flatDist x y + flatDist y z := by
  let v : Torus → Torus → Vec := fun u w => WithLp.toLp 2 (fun i => dist (u i) (w i))
  have hv (u w : Torus) : flatDist u w = ‖v u w‖ := by
    rw [EuclideanSpace.norm_eq]
    simp [flatDist, v, Real.norm_of_nonneg dist_nonneg]
  rw [hv x z, hv x y, hv y z]
  refine le_trans ?_ (norm_add_le (v x y) (v y z))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  change ‖dist (x i) (z i)‖ ≤ ‖dist (x i) (y i) + dist (y i) (z i)‖
  rw [Real.norm_of_nonneg dist_nonneg,
    Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle _ _ _

/-- 边长 r 的坐标立方体。 -/
def coreCube (y : Torus) (r : ℝ) : Set Torus :=
  univ.pi fun i => Metric.closedBall (y i) (r / 2)

theorem coreCube_volume (y : Torus) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    dx.real (coreCube y r) = r ^ 3 := by
  rw [Measure.real_def, coreCube, dx, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [haar_unit_eq_volume, AddCircle.volume_closedBall, mul_div_cancel₀ r (by norm_num : (2 : ℝ) ≠ 0),
    min_eq_right hr', ENNReal.toReal_ofReal hr]
  simp [Axis]

theorem coreCube_subset (y : Torus) {r : ℝ} (hr : 0 ≤ r) :
    coreCube y r ⊆ {x | flatDist x y ≤ r} := by
  intro x hx
  change flatDist x y ≤ r
  apply le_of_sq_le_sq _ hr
  rw [flatDist_sq]
  calc
    _ ≤ ∑ _i : Axis, (r / 2) ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp (hx i (mem_univ i))) _
    _ ≤ r ^ 2 := by simp [Axis]; nlinarith [sq_nonneg r]

theorem flat_ball_lower (y : Torus) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 3 ≤ dx.real {x | flatDist x y ≤ r} :=
  (coreCube_volume y hr hr').symm.le.trans (measureReal_mono (coreCube_subset y hr))

end CriticalNS
