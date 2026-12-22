module

public import CriticalNS.Foundation.Rotations
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# 同一轨道内的分离

对每个非恒等元，先由三维行列式恒等式得到不动轴，再由反射分解排除
二维不动子空间。位移在轴的正交补上可逆，逆范数在有限群上一致有界。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Rotations

open Module Submodule
open scoped RealInnerProductSpace

def displacement (g : Gamma) : Vec →ₗ[ℝ] Vec :=
  LinearMap.id - (rotate g).toLinearEquiv.toLinearMap

def fixedSpace (g : Gamma) : Submodule ℝ Vec := (displacement g).ker

def normalPlane (g : Gamma) : Submodule ℝ Vec := (fixedSpace g)ᗮ

theorem displacement_apply (g : Gamma) (x : Vec) : displacement g x = x - rotate g x := rfl

theorem mem_fixedSpace {g : Gamma} {x : Vec} : x ∈ fixedSpace g ↔ rotate g x = x := by
  rw [fixedSpace, LinearMap.mem_ker, displacement_apply, sub_eq_zero, eq_comm]

/-- 三维时 det(I − O) 与其相反数相等。 -/
theorem det_displacement (g : Gamma) : LinearMap.det (displacement g) = 0 := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ Axis), displacement, map_sub,
    LinearMap.toMatrix_id, toMatrix_rotate]
  have h : 1 - matrix g = -((1 - matrix g).transpose * matrix g) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      transpose_mul_matrix, neg_sub]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_transpose, det_matrix, Fintype.card_fin] at hd
  linarith

theorem fixedSpace_ne_bot (g : Gamma) : fixedSpace g ≠ ⊥ :=
  LinearMap.det_eq_zero_iff_ker_ne_bot.mp (det_displacement g)

theorem rotate_ne_one {g : Gamma} (hg : g ≠ 1) : rotate g ≠ 1 := by
  intro he
  apply hg
  apply rotate_injective
  ext x i
  rw [he, rotate_one]
  rfl

/-- 余维至多一的非平凡正交变换是一次反射，行列式为负。 -/
theorem two_le_finrank_normalPlane {g : Gamma} (hg : g ≠ 1) :
    2 ≤ finrank ℝ (normalPlane g) := by
  by_contra! h
  obtain ⟨l, hl, he⟩ := (rotate g).reflections_generate_dim_aux
    (n := 1) (show finrank ℝ (normalPlane g) ≤ 1 by omega)
  cases l with
  | nil => exact rotate_ne_one hg (by simpa using he)
  | cons v l =>
    have hl' : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst l
    have hv : rotate g = (ℝ ∙ v)ᗮ.reflection := by simpa using he
    by_cases hv0 : v = 0
    · apply rotate_ne_one hg
      rw [hv]
      apply LinearIsometryEquiv.ext
      intro x
      exact reflection_mem_subspace_eq_self (by simp [hv0])
    · have hd := det_rotate g
      rw [hv, det_reflection, orthogonal_orthogonal, finrank_span_singleton hv0] at hd
      norm_num at hd

theorem finrank_normalPlane {g : Gamma} (hg : g ≠ 1) : finrank ℝ (normalPlane g) = 2 := by
  have hpos : finrank ℝ (fixedSpace g) ≠ 0 :=
    mt Submodule.finrank_eq_zero.mp (fixedSpace_ne_bot g)
  have hdim : finrank ℝ (fixedSpace g) + finrank ℝ (normalPlane g) = 3 :=
    (fixedSpace g).finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
  have h := two_le_finrank_normalPlane hg
  omega

theorem finrank_fixedSpace {g : Gamma} (hg : g ≠ 1) : finrank ℝ (fixedSpace g) = 1 := by
  have hdim : finrank ℝ (fixedSpace g) + finrank ℝ (normalPlane g) = 3 :=
    (fixedSpace g).finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
  rw [finrank_normalPlane hg] at hdim
  omega

theorem displacement_mem_normalPlane (g : Gamma) (x : Vec) : displacement g x ∈ normalPlane g := by
  intro u hu
  have h := rotate_inner g u x
  rw [mem_fixedSpace.mp hu] at h
  rw [displacement_apply, inner_sub_right, h, sub_self]

theorem range_displacement (g : Gamma) : LinearMap.range (displacement g) = normalPlane g := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact displacement_mem_normalPlane g x
  · have hd := (displacement g).finrank_range_add_finrank_ker
    rw [← (fixedSpace g).finrank_add_finrank_orthogonal, add_comm] at hd
    exact Nat.add_left_cancel hd

theorem rank_displacement {g : Gamma} (hg : g ≠ 1) :
    finrank ℝ (LinearMap.range (displacement g)) = 2 := by
  rw [range_displacement, finrank_normalPlane hg]


/-- 即使在恒等元处也可统一定义，此时正交补为零空间。 -/
def planeMap (g : Gamma) : normalPlane g →ₗ[ℝ] normalPlane g :=
  (displacement g).restrict (fun x _ => displacement_mem_normalPlane g x)

theorem planeMap_injective (g : Gamma) : Function.Injective (planeMap g) := by
  intro x y h
  have hz : (↑(x - y) : Vec) ∈ fixedSpace g := by
    rw [fixedSpace, LinearMap.mem_ker, Submodule.coe_sub, map_sub]
    exact sub_eq_zero.mpr (congrArg (fun v : normalPlane g => (v : Vec)) h)
  exact sub_eq_zero.mp ((mem_left_iff_eq_zero_of_disjoint
    (fixedSpace g).orthogonal_disjoint).mp hz)

def planeEquiv (g : Gamma) : normalPlane g ≃L[ℝ] normalPlane g :=
  (LinearEquiv.ofBijective (planeMap g) ⟨planeMap_injective g,
    LinearMap.injective_iff_surjective.mp (planeMap_injective g)⟩).toContinuousLinearEquiv

theorem planeEquiv_apply (g : Gamma) (x : normalPlane g) :
    (planeEquiv g x : Vec) = displacement g x := rfl

theorem displacement_projection (g : Gamma) (x : Vec) :
    displacement g ((normalPlane g).starProjection x) = displacement g x := by
  rw [normalPlane, starProjection_orthogonal_val, map_sub]
  have h : (fixedSpace g).starProjection x ∈ fixedSpace g :=
    (fixedSpace g).starProjection_apply_mem x
  rw [show displacement g ((fixedSpace g).starProjection x) = 0 from h, sub_zero]

theorem norm_projection_le_inverse (g : Gamma) (x : Vec) :
    ‖(normalPlane g).starProjection x‖ ≤
      ‖(planeEquiv g).symm.toContinuousLinearMap‖ * ‖displacement g x‖ := by
  let y : normalPlane g := (normalPlane g).orthogonalProjectionOnto x
  have h := (planeEquiv g).symm.toContinuousLinearMap.le_opNorm (planeEquiv g y)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  change ‖(normalPlane g).starProjection x‖ ≤
    ‖(planeEquiv g).symm.toContinuousLinearMap‖ *
      ‖displacement g ((normalPlane g).starProjection x)‖ at h
  rwa [displacement_projection] at h

theorem exists_uniform_inverse :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Gamma) (x : Vec),
      ‖(normalPlane g).starProjection x‖ ≤ C * ‖x - rotate g x‖ := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun g => ‖(planeEquiv g).symm.toContinuousLinearMap‖)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun g x => ?_⟩
  exact (norm_projection_le_inverse g x).trans
    (mul_le_mul_of_nonneg_right ((hC g).trans (le_max_right _ _)) (norm_nonneg _))

/-- 两个不同副本的距离可归结为相对旋转的位移。 -/
theorem dist_rotate_rotate (g h : Gamma) (x : Vec) :
    dist (rotate g x) (rotate h x) = ‖displacement (g⁻¹ * h) x‖ := by
  rw [← (rotate g).symm.isometry.dist_eq, LinearIsometryEquiv.symm_apply_apply,
    displacement_apply, rotate_mul, rotate_inv, dist_eq_norm]

theorem separated_iff (x : Vec) (d : ℝ) :
    (∀ g h : Gamma, g ≠ h → d ≤ dist (rotate g x) (rotate h x)) ↔
      ∀ g : Gamma, g ≠ 1 → d ≤ ‖displacement g x‖ := by
  constructor
  · intro H g hg
    simpa only [dist_rotate_rotate, inv_one, one_mul] using H 1 g (Ne.symm hg)
  · intro H g h hgh
    rw [dist_rotate_rotate]
    exact H _ (mt inv_mul_eq_one.mp hgh)

/-- 若同轨道内两条路径接近，位移的正交投影必在投影曲线的窄邻域内。 -/
theorem collision_projection_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Gamma) (x y : Vec) (d : ℝ),
      ‖displacement g (x + y)‖ < d →
      dist ((normalPlane g).starProjection y) ((normalPlane g).starProjection (-x)) < C * d := by
  obtain ⟨C, hC, h⟩ := exists_uniform_inverse
  refine ⟨C, hC, fun g x y d hd => ?_⟩
  rw [dist_eq_norm, ← map_sub, sub_neg_eq_add, add_comm]
  exact (h g (x + y)).trans_lt (mul_lt_mul_of_pos_left hd hC)
