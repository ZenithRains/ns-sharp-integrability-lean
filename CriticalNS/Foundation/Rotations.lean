module

public import CriticalNS.Foundation.Statement
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# 局域化构造中的保向带符号置换群

按输出坐标记录输入坐标及符号。实向量、整数频率和环面点共用同一作用公式。
轨道求和遍历群元素，因此即使若干理想轨道重合也保留全部重数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Rotations

open MeasureTheory Module
open scoped RealInnerProductSpace

/-- 第 i 行的唯一非零元在第 perm i 列，等于 ε i。 -/
@[ext]
structure Gamma where
  perm : Equiv.Perm Axis
  ε : Axis → ℤˣ
  oriented : ∏ i, ε i = Equiv.Perm.sign perm
  deriving DecidableEq

/-- 任选排列与前两个符号后，行列式条件唯一确定第三个符号。 -/
def fromSigns (p : Equiv.Perm Axis) (a b : ℤˣ) : Gamma where
  perm := p
  ε := ![a, b, (a * b)⁻¹ * Equiv.Perm.sign p]
  oriented := by
    rw [Fin.prod_univ_three]
    exact mul_inv_cancel_left _ _

def coordinates : Gamma ≃ Equiv.Perm Axis × ℤˣ × ℤˣ where
  toFun g := (g.perm, g.ε 0, g.ε 1)
  invFun t := fromSigns t.1 t.2.1 t.2.2
  left_inv g := by
    refine Gamma.ext rfl (funext fun i => ?_)
    fin_cases i
    · rfl
    · rfl
    · change (g.ε 0 * g.ε 1)⁻¹ * Equiv.Perm.sign g.perm = g.ε 2
      rw [← g.oriented, Fin.prod_univ_three, inv_mul_cancel_left]
  right_inv _ := rfl

instance : Fintype Gamma := Fintype.ofEquiv _ coordinates.symm

@[simp] theorem card_gamma : Fintype.card Gamma = 24 := by
  rw [Fintype.card_congr coordinates, Fintype.card_prod, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_units_int, Fintype.card_fin]
  rfl

instance : One Gamma := ⟨⟨1, fun _ => 1, by simp⟩⟩

instance : Mul Gamma where
  mul g h := ⟨h.perm * g.perm, fun i => g.ε i * h.ε (g.perm i), by
    rw [Finset.prod_mul_distrib, Equiv.prod_comp g.perm, g.oriented, h.oriented,
      Equiv.Perm.sign_mul, mul_comm]⟩

instance : Inv Gamma where
  inv g := ⟨g.perm.symm, fun i => g.ε (g.perm.symm i), by
    rw [g.perm.symm.prod_comp, g.oriented, Equiv.Perm.sign_symm]⟩

@[simp] theorem perm_one : (1 : Gamma).perm = 1 := rfl
@[simp] theorem ε_one (i : Axis) : (1 : Gamma).ε i = 1 := rfl
@[simp] theorem perm_mul (g h : Gamma) : (g * h).perm = h.perm * g.perm := rfl
@[simp] theorem ε_mul (g h : Gamma) (i : Axis) : (g * h).ε i = g.ε i * h.ε (g.perm i) := rfl
@[simp] theorem perm_inv (g : Gamma) : g⁻¹.perm = g.perm.symm := rfl
@[simp] theorem ε_inv (g : Gamma) (i : Axis) : g⁻¹.ε i = g.ε (g.perm.symm i) := rfl

instance : Group Gamma where
  mul_assoc g h k := Gamma.ext (by simp [mul_assoc]) (by funext i; simp [mul_assoc])
  one_mul g := Gamma.ext (by simp) (by funext i; simp)
  mul_one g := Gamma.ext (by simp) (by funext i; simp)
  inv_mul_cancel g := Gamma.ext (by ext i; simp) (by funext i; simp [Int.units_mul_self])

variable {A : Type*} [AddCommGroup A]

/-- 此定义也作用于整数晶格和不同周期的环面。 -/
def act (g : Gamma) (x : Axis → A) : Axis → A :=
  fun i => (g.ε i : ℤ) • x (g.perm i)

@[simp] theorem act_one (x : Axis → A) : act 1 x = x := by
  funext i
  simp [act]

theorem act_mul (g h : Gamma) (x : Axis → A) : act (g * h) x = act g (act h x) := by
  funext i
  simp [act, mul_zsmul]

@[simp] theorem act_inv_act (g : Gamma) (x : Axis → A) : act g⁻¹ (act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] theorem act_act_inv (g : Gamma) (x : Axis → A) : act g (act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

def actEquiv (g : Gamma) : (Axis → A) ≃+ (Axis → A) where
  toFun := act g
  invFun := act g⁻¹
  left_inv := act_inv_act g
  right_inv := act_act_inv g
  map_add' x y := by funext i; simp [act, smul_add]

@[simp] theorem act_zero (g : Gamma) : act g (0 : Axis → A) = 0 := map_zero (actEquiv g)

theorem act_add (g : Gamma) (x y : Axis → A) : act g (x + y) = act g x + act g y :=
  map_add (actEquiv g) x y

theorem act_sub (g : Gamma) (x y : Axis → A) : act g (x - y) = act g x - act g y :=
  map_sub (actEquiv g) x y

/-- Γ 在欧氏空间上的作用。 -/
def rotate (g : Gamma) : Vec ≃ₗᵢ[ℝ] Vec where
  toFun x := WithLp.toLp 2 (act g x.ofLp)
  invFun x := WithLp.toLp 2 (act g⁻¹ x.ofLp)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    ext i
    simp [act, smul_add]
  map_smul' c x := by
    ext i
    simp [act, mul_left_comm]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Equiv.sum_comp g.perm (fun i => ‖x i‖ ^ 2)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [act, h]

theorem rotate_apply (g : Gamma) (x : Vec) (i : Axis) :
    rotate g x i = (g.ε i : ℤ) * x (g.perm i) :=
  zsmul_eq_mul _ _

@[simp] theorem rotate_one (x : Vec) : rotate 1 x = x := by
  change WithLp.toLp 2 (act 1 x.ofLp) = x
  rw [act_one, WithLp.toLp_ofLp]

theorem rotate_mul (g h : Gamma) (x : Vec) : rotate (g * h) x = rotate g (rotate h x) :=
  congrArg (WithLp.toLp 2) (act_mul g h x.ofLp)

@[simp] theorem rotate_inv (g : Gamma) : rotate g⁻¹ = (rotate g).symm := by ext x i; rfl

@[simp] theorem rotate_inner (g : Gamma) (x y : Vec) :
    ⟪rotate g x, rotate g y⟫ = ⟪x, y⟫ :=
  (rotate g).inner_map_map x y

/-- 暂不限定行列式的带符号置换矩阵。 -/
def signedMatrix (p : Equiv.Perm Axis) (s : Axis → ℤˣ) : Matrix Axis Axis ℝ :=
  (Matrix.diagonal fun i => ((s i : ℤ) : ℝ)).submatrix id p.symm

theorem signedMatrix_apply (p : Equiv.Perm Axis) (s : Axis → ℤˣ) (i j : Axis) :
    signedMatrix p s i j = if p i = j then ((s i : ℤ) : ℝ) else 0 := by
  simp [signedMatrix, Matrix.diagonal_apply, p.eq_symm_apply]

theorem det_signedMatrix_eq_one_iff (p : Equiv.Perm Axis) (s : Axis → ℤˣ) :
    (signedMatrix p s).det = 1 ↔ ∏ i, s i = Equiv.Perm.sign p := by
  have hs : ∏ i, (s i : ℤ) = ((∏ i, s i : ℤˣ) : ℤ) :=
    (map_prod (Units.coeHom ℤ) s Finset.univ).symm
  rw [signedMatrix, Matrix.det_permute', Equiv.Perm.sign_symm, Matrix.det_diagonal,
    ← Int.cast_prod, hs, ← Int.cast_mul, ← Units.val_mul, Int.cast_eq_one,
    Units.val_eq_one, mul_eq_one_iff_inv_eq, Int.units_inv_eq_self, eq_comm]

def matrix (g : Gamma) : Matrix Axis Axis ℝ := signedMatrix g.perm g.ε

theorem matrix_apply (g : Gamma) (i j : Axis) :
    matrix g i j = if g.perm i = j then ((g.ε i : ℤ) : ℝ) else 0 :=
  signedMatrix_apply _ _ _ _

theorem mem_range_matrix_iff (M : Matrix Axis Axis ℝ) :
    M ∈ Set.range matrix ↔ M.det = 1 ∧ ∃ p s, M = signedMatrix p s := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(det_signedMatrix_eq_one_iff _ _).mpr g.oriented, g.perm, g.ε, rfl⟩
  · rintro ⟨h, p, s, rfl⟩
    exact ⟨⟨p, s, (det_signedMatrix_eq_one_iff _ _).mp h⟩, rfl⟩

theorem matrix_injective : Function.Injective matrix := by
  intro g h he
  have hm (i : Axis) := congrArg (fun M : Matrix Axis Axis ℝ => M i (h.perm i)) he
  have hp (i : Axis) : g.perm i = h.perm i := by
    by_contra hi
    simpa [matrix_apply, hi, (h.ε i).ne_zero] using (hm i).symm
  refine Gamma.ext (Equiv.ext hp) (funext fun i => Units.ext ?_)
  simpa [matrix_apply, hp] using hm i

theorem ncard_matrices : (Set.range matrix).ncard = 24 := by
  rw [Set.ncard_range_of_injective matrix_injective, Nat.card_eq_fintype_card, card_gamma]

@[simp] theorem det_matrix (g : Gamma) : (matrix g).det = 1 :=
  (det_signedMatrix_eq_one_iff _ _).mpr g.oriented

theorem toMatrix_rotate (g : Gamma) :
    LinearMap.toMatrix (PiLp.basisFun 2 ℝ Axis) (PiLp.basisFun 2 ℝ Axis)
      (rotate g).toLinearEquiv.toLinearMap = matrix g := by
  ext i j
  rw [LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
  change rotate g _ i = matrix g i j
  rw [rotate_apply, PiLp.single_apply, matrix_apply, mul_ite, mul_one, mul_zero]

@[simp] theorem det_rotate (g : Gamma) :
    LinearMap.det (rotate g).toLinearEquiv.toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ Axis), toMatrix_rotate, det_matrix]

theorem rotate_injective : Function.Injective rotate := by
  intro g h he
  apply matrix_injective
  rw [← toMatrix_rotate, ← toMatrix_rotate, he]

@[simp] theorem matrix_one : matrix 1 = 1 := by
  ext i j
  simp [matrix_apply, Matrix.one_apply]

theorem matrix_mul (g h : Gamma) : matrix (g * h) = matrix g * matrix h := by
  rw [← toMatrix_rotate, ← toMatrix_rotate, ← toMatrix_rotate, ← LinearMap.toMatrix_mul]
  congr 1
  exact LinearMap.ext (rotate_mul g h)

theorem matrix_unitary (g : Gamma) : matrix g ∈ Matrix.unitaryGroup Axis ℝ := by
  rw [← toMatrix_rotate]
  exact (rotate g).toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun Axis ℝ)
    (EuclideanSpace.basisFun Axis ℝ)

@[simp] theorem matrix_mul_transpose (g : Gamma) : matrix g * (matrix g).transpose = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Matrix.mem_unitaryGroup_iff.mp (matrix_unitary g)

@[simp] theorem transpose_mul_matrix (g : Gamma) : (matrix g).transpose * matrix g = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Matrix.mem_unitaryGroup_iff'.mp (matrix_unitary g)

@[simp] theorem matrix_inv (g : Gamma) : matrix g⁻¹ = (matrix g).transpose := by
  rw [← Matrix.inv_eq_right_inv (matrix_mul_transpose g)]
  exact (Matrix.inv_eq_left_inv (by rw [← matrix_mul, inv_mul_cancel, matrix_one])).symm


/-- 由两个坐标半转即可排除共同不动向量。 -/
theorem eq_zero_of_fixed {x : Vec} (h : ∀ g, rotate g x = x) : x = 0 := by
  have ha := h (fromSigns 1 (-1) 1)
  have hb := h (fromSigns 1 1 (-1))
  apply PiLp.ext
  intro i
  have h₁ := congrArg (fun v : Vec => v i) ha
  have h₂ := congrArg (fun v : Vec => v i) hb
  fin_cases i <;> simp [rotate_apply, fromSigns] at h₁ h₂ ⊢ <;> linarith

theorem sum_mul_left {M : Type*} [AddCommMonoid M] (g : Gamma) (f : Gamma → M) :
    ∑ h, f (g * h) = ∑ h, f h :=
  Equiv.sum_comp (Equiv.mulLeft g) f

theorem sum_mul_right {M : Type*} [AddCommMonoid M] (g : Gamma) (f : Gamma → M) :
    ∑ h, f (h * g) = ∑ h, f h :=
  Equiv.sum_comp (Equiv.mulRight g) f

theorem sum_rotate (x : Vec) : ∑ g, rotate g x = 0 := by
  apply eq_zero_of_fixed
  intro h
  rw [map_sum]
  simp_rw [← rotate_mul]
  exact sum_mul_left h (fun g => rotate g x)

theorem sum_orbit_rotate {M : Type*} [AddCommMonoid M] (h : Gamma) (x : Vec) (f : Vec → M) :
    ∑ g, f (rotate g (rotate h x)) = ∑ g, f (rotate g x) := by
  simp_rw [← rotate_mul]
  exact sum_mul_right h (fun g => f (rotate g x))

theorem matrix_mulVec (g : Gamma) (x : Vec) :
    (matrix g).mulVec x.ofLp = (rotate g x).ofLp := by
  funext i
  simp [Matrix.mulVec, dotProduct, matrix_apply, rotate_apply]

/-- 整数频率的作用与欧氏嵌入相容。 -/
def frequency (k : Axis → ℤ) : Vec := WithLp.toLp 2 fun i => (k i : ℝ)

theorem frequency_act (g : Gamma) (k : Axis → ℤ) :
    frequency (act g k) = rotate g (frequency k) := by
  ext i
  simp [frequency, act, rotate_apply]

theorem lattice_invariant (g : Gamma) :
    rotate g '' Set.range frequency = Set.range frequency := by
  rw [← Set.range_comp, show (rotate g) ∘ frequency = frequency ∘ act g by
    funext k; exact (frequency_act g k).symm]
  exact (actEquiv (A := ℤ) g).surjective.range_comp frequency

theorem project_act (g : Gamma) (x : Axis → ℝ) : project (act g x) = act g (project x) := by
  funext i
  rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [project, act, h]

theorem flatDist_act (g : Gamma) (x y : Torus) :
    flatDist (act g x) (act g y) = flatDist x y := by
  unfold flatDist
  rw [← Equiv.sum_comp g.perm (fun i => dist (x i) (y i) ^ 2)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [act, h]

theorem continuous_act (g : Gamma) : Continuous (act g : Torus → Torus) :=
  continuous_pi fun i => (continuous_apply (g.perm i)).zsmul (g.ε i)

def torusEquiv (g : Gamma) : Torus ≃ᵐ Torus where
  toEquiv := (actEquiv g).toEquiv
  measurable_toFun := (continuous_act g).measurable
  measurable_invFun := (continuous_act g⁻¹).measurable

theorem measurePreserving_act (g : Gamma) : MeasurePreserving (act g) dx dx := by
  unfold dx
  exact AddMonoidHom.measurePreserving (f := (actEquiv (A := UnitAddCircle) g).toAddMonoidHom)
    (continuous_act g) (actEquiv (A := UnitAddCircle) g).surjective rfl

theorem integral_act {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Gamma) (f : Torus → F) : (∫ x, f (act g x) ∂dx) = ∫ x, f x ∂dx :=
  (measurePreserving_act g).integral_comp (torusEquiv g).measurableEmbedding f

def Equivariant (f : Slice) : Prop := ∀ g x, f (act g x) = rotate g (f x)

theorem Equivariant.integral_eq_zero {f : Slice} (hf : Equivariant f) :
    (∫ x, f x ∂dx) = 0 := by
  apply eq_zero_of_fixed
  intro g
  calc
    rotate g (∫ x, f x ∂dx) = ∫ x, rotate g (f x) ∂dx :=
      ((rotate g).toLinearIsometry.integral_comp_comm f).symm
    _ = ∫ x, f (act g x) ∂dx := by simp_rw [hf g]
    _ = ∫ x, f x ∂dx := integral_act g f

theorem meanZero_of_equivariant {u : Velocity} (hu : ∀ t, Equivariant (u t)) : MeanZero u :=
  fun t => (hu t).integral_eq_zero

/-- 单个场随初始点和方向一起旋转。 -/
def push (g : Gamma) (f : Slice) : Slice := fun x => rotate g (f (act g⁻¹ x))

@[simp] theorem push_one (f : Slice) : push 1 f = f := by
  funext x
  simp [push]

theorem push_mul (g h : Gamma) (f : Slice) : push (g * h) f = push g (push h f) := by
  funext x
  rw [push, mul_inv_rev, act_mul, rotate_mul]
  rfl

theorem equivariant_iff_push (f : Slice) : Equivariant f ↔ ∀ g, push g f = f := by
  constructor
  · intro hf g
    funext x
    rw [push, ← hf, act_act_inv]
  · intro hf g x
    have h := congrFun (hf g) (act g x)
    rwa [push, act_inv_act, eq_comm] at h

/-- 每个离散选项内对完整轨道求和。 -/
def orbit (f : Slice) : Slice := fun x => ∑ g, push g f x

theorem orbit_equivariant (f : Slice) : Equivariant (orbit f) := by
  rw [equivariant_iff_push]
  intro g
  funext x
  change rotate g (∑ h, push h f (act g⁻¹ x)) = ∑ h, push h f x
  rw [map_sum]
  change ∑ h, push g (push h f) x = ∑ h, push h f x
  simp_rw [← push_mul]
  exact sum_mul_left g (fun h => push h f x)

theorem orbit_push (g : Gamma) (f : Slice) : orbit (push g f) = orbit f := by
  funext x
  simp_rw [orbit, ← push_mul]
  exact sum_mul_right g (fun h => push h f x)

/-- 非空选项的概率除以群阶后，对应的期望为群平均。 -/
def average (f : Slice) : Slice := (24 : ℝ)⁻¹ • orbit f

theorem average_equivariant (f : Slice) : Equivariant (average f) := by
  intro g x
  simp only [average, Pi.smul_apply, orbit_equivariant f g x, map_smul]

theorem Equivariant.average_eq_self {f : Slice} (hf : Equivariant f) : average f = f := by
  funext x
  simp [average, orbit, (equivariant_iff_push f).mp hf, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem average_idempotent (f : Slice) : average (average f) = average f :=
  (average_equivariant f).average_eq_self

theorem norm_average_le (f : Slice) (x : Torus) :
    ‖average f x‖ ≤ (24 : ℝ)⁻¹ * ∑ g : Gamma, ‖f (act g⁻¹ x)‖ := by
  rw [average, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [orbit, push] using norm_sum_le Finset.univ (fun g => push g f x)

/-- 若原场支撑在原点附近，群平均保持同样的半径。 -/
theorem average_eq_zero_of_radius {f : Slice} {r : ℝ} (hf : ∀ x, r < flatDist x 0 → f x = 0)
    {x : Torus} (hx : r < flatDist x 0) : average f x = 0 := by
  have h (g : Gamma) : f (act g⁻¹ x) = 0 := by
    apply hf
    rw [← act_zero g⁻¹, flatDist_act]
    exact hx
  simp [average, orbit, push, h]

end CriticalNS.Rotations
