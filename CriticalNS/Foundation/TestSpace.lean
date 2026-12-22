module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.Positivity.Core
public import CriticalNS.Statement
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-Time Test Functions, Energy Profiles, Scoped Notation, and Cube Symmetry

Monograph chapter `CriticalNS.Foundation.TestSpace` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_Profile

/-!
# Basic Properties of Prescribed-Energy Profiles and Lebesgue Interpolation

Establishes probability-measure normalization on `𝕋³`, zero-solution properties, equivalence
between kinetic-energy vanishing and almost-everywhere rest, internal localization-constant
scaling (`small_coefficient`), and `L^p`–`L^∞` norm interpolation.
-/

namespace CriticalNS
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal

/-! Torus fundamental-cube radial shell collar margin (`1 / 40`), ensuring six nested
localization collars around any center fit inside the fundamental domain `[-1/2, 1/2)³`. -/
@[expose] def shellCollarMargin : ℝ := 1 / 40

private theorem shellCollarMargin_pos : 0 < shellCollarMargin := by norm_num [shellCollarMargin]

instance dxProbability : IsProbabilityMeasure dx := by
  unfold dx
  infer_instance

theorem volume_one : dx.real univ = 1 := by simp [measureReal_def]

private theorem energy_const (v : Vec) (t : ℝ) :
    energy (fun _ _ => v) t = ‖v‖ ^ 2 := by
  simp [energy, integral_const]

private theorem const_not_meanZero {v : Vec} (hv : v ≠ 0) :
    ¬ MeanZero (fun _ _ => v) := by
  intro h
  exact hv (by simpa [integral_const, volume_one] using h 0)

theorem energy_nonneg (u : Velocity) (t : ℝ) : 0 ≤ energy u t :=
  integral_nonneg fun _ => sq_nonneg _

theorem energy_eq_zero_iff {u : Velocity} {t : ℝ} (h : MemLp (u t) 2 dx) :
    energy u t = 0 ↔ AtRest (u t) := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  unfold energy AtRest
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp only [EventuallyEq, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero]

theorem Profile.memLp_two {E : ℝ → ℝ} {u : Velocity} (h : Profile E u) (t : ℝ) :
    MemLp (u t) 2 dx := by
  simpa using (h.continuous_lp 2 (by norm_num) (by norm_num)).memLp t

theorem Profile.rest_iff {E : ℝ → ℝ} {u : Velocity} (h : Profile E u) (t : ℝ) :
    AtRest (u t) ↔ E t = 0 := by
  rw [← h.energy_eq t, energy_eq_zero_iff (h.memLp_two t)]

theorem LipEnergy.of_smooth {E : ℝ → ℝ} (h0 : ∀ t, 0 ≤ E t) (hs : ContDiff ℝ ∞ E)
    (hc : HasCompactSupport E) : LipEnergy E :=
  ⟨h0, hc, hs.lipschitzWith_of_hasCompactSupport hc (by simp)⟩

theorem timeSupport_of_energy {u : Velocity} {E : ℝ → ℝ}
    (h : ∀ t, MemLp (u t) 2 dx) (he : ∀ t, energy u t = E t) :
    timeSupport u = tsupport E := by
  unfold timeSupport tsupport
  congr 1
  ext t
  change (¬ AtRest (u t)) ↔ E t ≠ 0
  rw [← he t, ne_eq, energy_eq_zero_iff (h t)]

theorem curlSupport_empty_of_rest {f : Slice} (h : AtRest f) : curlSupport f = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  refine hx ⟨univ, isOpen_univ, mem_univ _, ?_⟩
  intro ψ _ _ i j
  apply integral_congr_ae
  filter_upwards [show f =ᵐ[dx] 0 from h] with y hy
  simp [hy]

theorem solvesOn_zero (I : Set ℝ) : SolvesOn I 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact aestronglyMeasurable_zero
  · intro K _ _
    exact MemLp.zero
  · intro ψ _
    have hz : divPair 0 ψ = 0 := by ext z; simp [divPair]
    simp [hz]
  · intro φ _ _
    have hz : momentumPair 0 φ = 0 := by ext z; simp [momentumPair]
    simp [hz]

theorem continuousLp_zero (p : ℝ) : ContinuousLp p 0 := by
  refine ⟨fun _ => MemLp.zero, fun _ => ?_⟩
  simp

private theorem continuousW1p_zero (p : ℝ) : ContinuousW1p p 0 := by
  refine ⟨continuousLp_zero p, fun _ => ⟨0, continuousLp_zero p, ?_⟩⟩
  simp [WeakPartial]

private theorem profile_zero : Profile 0 0 := by
  have he : ∀ t, energy 0 t = (0 : ℝ → ℝ) t := by simp [energy]
  exact ⟨solvesOn_zero _, by simp [MeanZero], he,
    timeSupport_of_energy (fun _ => MemLp.zero) he,
    fun q _ _ => continuousLp_zero q, fun p _ _ => continuousW1p_zero p,
    by simp⟩

private theorem localized_zero (x₀ : Torus) (c : ℝ) :
    ∃ u : Velocity, Profile 0 u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (0 : ℝ)} := by
  refine ⟨0, profile_zero, fun t => ?_⟩
  rw [curlSupport_empty_of_rest (f := (0 : Velocity) t) EventuallyEq.rfl]
  exact empty_subset _

/-- Shrinks any user-prescribed localization factor `c > 0` to an admissible internal collar
factor `0 < b ≤ c` satisfying `b √a < 1 / 40`. -/
theorem small_coefficient (a c : ℝ) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ b ≤ c ∧ b * Real.sqrt a < 1 / 40 := by
  have hp : 0 < Real.sqrt a + 1 := by positivity
  refine ⟨min c ((1 / 40) / (Real.sqrt a + 1)), lt_min hc (by positivity), min_le_left _ _, ?_⟩
  have h := (le_div_iff₀ hp).mp (min_le_right c ((1 / 40) / (Real.sqrt a + 1)))
  have hpos : 0 < min c ((1 / 40) / (Real.sqrt a + 1)) := lt_min hc (by positivity)
  nlinarith

theorem continuous_flatDist (x₀ : Torus) : Continuous (fun x => flatDist x x₀) := by
  unfold flatDist
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).dist continuous_const).pow 2)

section
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
variable {f : X → F} {p q A D : ℝ}

theorem lp_rpow_eq_integral (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hi _),
    Real.rpow_inv_rpow hi hp.ne']

theorem integral_norm_power (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- Interpolation of `L^q` between `L^p` and `L^∞` (`0 < p ≤ q`). -/
theorem lp_interpolate (hp : 0 < p) (hpq : p ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ha : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ A)
    (hd : ∀ᵐ x ∂μ, ‖f x‖ ≤ D)
    (hf' : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤ A ^ (p / q) * D ^ (1 - p / q) := by
  have hq := hp.trans_le hpq
  have hp' := sub_nonneg.mpr hpq
  have hi : (∫ x, ‖f x‖ ^ q ∂μ) ≤ (∫ x, ‖f x‖ ^ p ∂μ) * D ^ (q - p) := by
    rw [← integral_mul_const]
    refine integral_mono_ae (integral_norm_power hq hf)
      ((integral_norm_power hp hf').mul_const _) ?_
    filter_upwards [hd] with x hx
    have he : ‖f x‖ ^ q = ‖f x‖ ^ p * ‖f x‖ ^ (q - p) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hp.le hp', add_sub_cancel]
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx hp') (by positivity)
  apply (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity) hq).mp
  rw [lp_rpow_eq_integral hq hf, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hA, ← Real.rpow_mul hD, div_mul_cancel₀ _ hq.ne',
    sub_mul, one_mul, div_mul_cancel₀ _ hq.ne']
  rw [← lp_rpow_eq_integral hp hf'] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg ha hp.le)
    (by positivity))

end

end CriticalNS

end Shard_Profile

section Shard_Rotations

/-!
# Orientation-Preserving Signed Permutation Group for Localization

Elements record the input coordinate and sign for each output coordinate, giving a unified action
on Euclidean vectors, integer frequencies, and torus points. Orbit sums range over the group
directly so multiplicities are preserved even when distinct nominal orbits coincide.
-/

namespace CriticalNS.Rotations

open MeasureTheory Module
open scoped RealInnerProductSpace

/-! The unique nonzero entry in row `i` lies in column `perm i` and equals `ε i`. -/
@[ext]
structure Gamma where
  perm : Equiv.Perm Axis
  ε : Axis → ℤˣ
  oriented : ∏ i, ε i = Equiv.Perm.sign perm
  deriving DecidableEq

/-- Given a permutation and the first two signs, the orientation constraint uniquely determines the third sign. -/
@[expose] def fromSigns (p : Equiv.Perm Axis) (a b : ℤˣ) : Gamma where
  perm := p
  ε := ![a, b, (a * b)⁻¹ * Equiv.Perm.sign p]
  oriented := by
    rw [Fin.prod_univ_three]
    exact mul_inv_cancel_left _ _

@[expose] def coordinates : Gamma ≃ Equiv.Perm Axis × ℤˣ × ℤˣ where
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

/-- Coordinatewise group action, applying equally to integer frequencies and tori of arbitrary period. -/
@[expose] def act (g : Gamma) (x : Axis → A) : Axis → A :=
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

@[expose] def actEquiv (g : Gamma) : (Axis → A) ≃+ (Axis → A) where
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

/-- Isometric linear action of `Γ` on Euclidean space `Vec`. -/
@[expose] def rotate (g : Gamma) : Vec ≃ₗᵢ[ℝ] Vec where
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

/-- Signed permutation matrix without an orientation restriction. -/
@[expose] def signedMatrix (p : Equiv.Perm Axis) (s : Axis → ℤˣ) : Matrix Axis Axis ℝ :=
  (Matrix.diagonal fun i => ((s i : ℤ) : ℝ)).submatrix id p.symm

private theorem signedMatrix_apply (p : Equiv.Perm Axis) (s : Axis → ℤˣ) (i j : Axis) :
    signedMatrix p s i j = if p i = j then ((s i : ℤ) : ℝ) else 0 := by
  simp [signedMatrix, Matrix.diagonal_apply, p.eq_symm_apply]

private theorem det_signedMatrix_eq_one_iff (p : Equiv.Perm Axis) (s : Axis → ℤˣ) :
    (signedMatrix p s).det = 1 ↔ ∏ i, s i = Equiv.Perm.sign p := by
  have hs : ∏ i, (s i : ℤ) = ((∏ i, s i : ℤˣ) : ℤ) :=
    (map_prod (Units.coeHom ℤ) s Finset.univ).symm
  rw [signedMatrix, Matrix.det_permute', Equiv.Perm.sign_symm, Matrix.det_diagonal,
    ← Int.cast_prod, hs, ← Int.cast_mul, ← Units.val_mul, Int.cast_eq_one,
    Units.val_eq_one, mul_eq_one_iff_inv_eq, Int.units_inv_eq_self, eq_comm]

@[expose] def matrix (g : Gamma) : Matrix Axis Axis ℝ := signedMatrix g.perm g.ε

theorem matrix_apply (g : Gamma) (i j : Axis) :
    matrix g i j = if g.perm i = j then ((g.ε i : ℤ) : ℝ) else 0 :=
  signedMatrix_apply _ _ _ _

private theorem mem_range_matrix_iff (M : Matrix Axis Axis ℝ) :
    M ∈ Set.range matrix ↔ M.det = 1 ∧ ∃ p s, M = signedMatrix p s := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(det_signedMatrix_eq_one_iff _ _).mpr g.oriented, g.perm, g.ε, rfl⟩
  · rintro ⟨h, p, s, rfl⟩
    exact ⟨⟨p, s, (det_signedMatrix_eq_one_iff _ _).mp h⟩, rfl⟩

private theorem matrix_injective : Function.Injective matrix := by
  intro g h he
  have hm (i : Axis) := congrArg (fun M : Matrix Axis Axis ℝ => M i (h.perm i)) he
  have hp (i : Axis) : g.perm i = h.perm i := by
    by_contra hi
    simpa [matrix_apply, hi, (h.ε i).ne_zero] using (hm i).symm
  refine Gamma.ext (Equiv.ext hp) (funext fun i => Units.ext ?_)
  simpa [matrix_apply, hp] using hm i

private theorem ncard_matrices : (Set.range matrix).ncard = 24 := by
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

private theorem matrix_mul (g h : Gamma) : matrix (g * h) = matrix g * matrix h := by
  rw [← toMatrix_rotate, ← toMatrix_rotate, ← toMatrix_rotate, ← LinearMap.toMatrix_mul]
  congr 1
  exact LinearMap.ext (rotate_mul g h)

private theorem matrix_unitary (g : Gamma) : matrix g ∈ Matrix.unitaryGroup Axis ℝ := by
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


/-- Two coordinate half-turns suffice to rule out nontrivial fixed vectors. -/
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

private theorem sum_orbit_rotate {M : Type*} [AddCommMonoid M] (h : Gamma) (x : Vec) (f : Vec → M) :
    ∑ g, f (rotate g (rotate h x)) = ∑ g, f (rotate g x) := by
  simp_rw [← rotate_mul]
  exact sum_mul_right h (fun g => f (rotate g x))

theorem matrix_mulVec (g : Gamma) (x : Vec) :
    (matrix g).mulVec x.ofLp = (rotate g x).ofLp := by
  funext i
  simp [Matrix.mulVec, dotProduct, matrix_apply, rotate_apply]

/-- Compatibility of the `Γ`-action on integer frequencies with the Euclidean embedding. -/
@[expose] def frequency (k : Axis → ℤ) : Vec := WithLp.toLp 2 fun i => (k i : ℝ)

theorem frequency_act (g : Gamma) (k : Axis → ℤ) :
    frequency (act g k) = rotate g (frequency k) := by
  ext i
  simp [frequency, act, rotate_apply]

private theorem lattice_invariant (g : Gamma) :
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

@[expose] def torusEquiv (g : Gamma) : Torus ≃ᵐ Torus where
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

@[expose] def Equivariant (f : Slice) : Prop := ∀ g x, f (act g x) = rotate g (f x)

theorem Equivariant.integral_eq_zero {f : Slice} (hf : Equivariant f) :
    (∫ x, f x ∂dx) = 0 := by
  apply eq_zero_of_fixed
  intro g
  calc
    rotate g (∫ x, f x ∂dx) = ∫ x, rotate g (f x) ∂dx :=
      ((rotate g).toLinearIsometry.integral_comp_comm f).symm
    _ = ∫ x, f (act g x) ∂dx := by simp_rw [hf g]
    _ = ∫ x, f x ∂dx := integral_act g f

private theorem meanZero_of_equivariant {u : Velocity} (hu : ∀ t, Equivariant (u t)) : MeanZero u :=
  fun t => (hu t).integral_eq_zero

/-- Pushforward of a vector field on the torus, rotating both base point and vector value. -/
@[expose] def push (g : Gamma) (f : Slice) : Slice := fun x => rotate g (f (act g⁻¹ x))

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

/-- Sum over the full `Gamma`-orbit of a slice. -/
@[expose] def orbit (f : Slice) : Slice := fun x => ∑ g, push g f x

theorem orbit_equivariant (f : Slice) : Equivariant (orbit f) := by
  rw [equivariant_iff_push]
  intro g
  funext x
  change rotate g (∑ h, push h f (act g⁻¹ x)) = ∑ h, push h f x
  rw [map_sum]
  change ∑ h, push g (push h f) x = ∑ h, push h f x
  simp_rw [← push_mul]
  exact sum_mul_left g (fun h => push h f x)

private theorem orbit_push (g : Gamma) (f : Slice) : orbit (push g f) = orbit f := by
  funext x
  simp_rw [orbit, ← push_mul]
  exact sum_mul_right g (fun h => push h f x)

/-- Group average over `Gamma`, matching the expectation when weighted by the inverse group order `24⁻¹`. -/
@[expose] def average (f : Slice) : Slice := (24 : ℝ)⁻¹ • orbit f

theorem average_equivariant (f : Slice) : Equivariant (average f) := by
  intro g x
  simp only [average, Pi.smul_apply, orbit_equivariant f g x, map_smul]

theorem Equivariant.average_eq_self {f : Slice} (hf : Equivariant f) : average f = f := by
  funext x
  simp [average, orbit, (equivariant_iff_push f).mp hf, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private theorem average_idempotent (f : Slice) : average (average f) = average f :=
  (average_equivariant f).average_eq_self

private theorem norm_average_le (f : Slice) (x : Torus) :
    ‖average f x‖ ≤ (24 : ℝ)⁻¹ * ∑ g : Gamma, ‖f (act g⁻¹ x)‖ := by
  rw [average, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [orbit, push] using norm_sum_le Finset.univ (fun g => push g f x)

/-- Group averaging preserves radial support around the origin. -/
theorem average_eq_zero_of_radius {f : Slice} {r : ℝ} (hf : ∀ x, r < flatDist x 0 → f x = 0)
    {x : Torus} (hx : r < flatDist x 0) : average f x = 0 := by
  have h (g : Gamma) : f (act g⁻¹ x) = 0 := by
    apply hf
    rw [← act_zero g⁻¹, flatDist_act]
    exact hx
  simp [average, orbit, push, h]

end CriticalNS.Rotations

end Shard_Rotations

section Shard_Notation

/-!
# Scoped Analytic Notation, `ENNReal` Norm Ergonomics, and Domain `positivity` Extensions

Provides:
* `open scoped CriticalNS` notation for torus integration (`∫𝕋 x, f`), spatial `L^p` / weak-`L³`
  norms (`‖f‖_{L[p]}`, `‖f‖_{L[3,∞]}`), directional derivatives (`∂[j]`), and spatial Laplacian (`Δₓ`);
* `ℝ`-valued `eLpNorm (...).toReal` triangle, monotonicity, and `L²` Cauchy–Schwarz helpers avoiding
  manual `ENNReal.toReal_add` / `eLpNorm_ne_top` boilerplate;
* `positivity` tactic extensions for `CriticalNS.energy`, `CriticalNS.superlevel`, and
  `CriticalNS.flatDist`.
-/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section ScopedNotation
set_option quotPrecheck false

/-! Torus Haar integral `∫ x, f ∂dx`. -/
scoped[CriticalNS] notation "∫𝕋 " x ", " f => ∫ x, f ∂CriticalNS.dx

/-- Real-valued spatial `L^p(𝕋³)` norm `(eLpNorm f p dx).toReal`. -/
scoped[CriticalNS] notation "‖" f "‖_{L[" p "]}" =>
  ENNReal.toReal (MeasureTheory.eLpNorm f p CriticalNS.dx)

/-- Canonical `ℝ≥0∞`-valued weak-`L³` quasi-seminorm `eWeakLpNorm f 3 dx`. -/
scoped[CriticalNS] notation "‖" f "‖_{L[3,∞]}" => CriticalNS.eWeakLpNorm f 3 CriticalNS.dx

/-- Spatial directional derivative `partialX j` on `𝕋³`. -/
scoped[CriticalNS] notation "∂[" j "]" => CriticalNS.partialX j

/-- Spatial Laplacian `laplacianX` on `𝕋³`. -/
scoped[CriticalNS] notation "Δₓ" => CriticalNS.laplacianX

end ScopedNotation

theorem superlevel_nonneg (f : Slice) (r : ℝ) : 0 ≤ superlevel f r :=
  measureReal_nonneg

theorem flatDist_nonneg (x y : Torus) : 0 ≤ flatDist x y :=
  Real.sqrt_nonneg _

section ENNRealNormErgonomics

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
  {f g : α → E} {p : ℝ≥0∞}

/-- Real-valued `L^p` triangle inequality without manual `ENNReal.toReal_add` plumbing. -/
theorem eLpNorm_toReal_add_le (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    (eLpNorm (f + g) p μ).toReal ≤ (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

/-- Real-valued `L^p` difference triangle inequality without manual `ENNReal.toReal_add` plumbing. -/
theorem eLpNorm_toReal_sub_le (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    (eLpNorm (f - g) p μ).toReal ≤ (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  simpa only [sub_eq_add_neg, eLpNorm_neg] using eLpNorm_toReal_add_le hf hg.neg hp

/-- Real-valued `L²` Cauchy–Schwarz bound for products of norms `∫ ‖f‖ ‖g‖ dμ ≤ ‖f‖_{L²} ‖g‖_{L²}`. -/
theorem integral_norm_mul_le_eLpNorm_two {F : Type*} [NormedAddCommGroup F]
    {g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hint : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
  have hnn : ∀ x, 0 ≤ ‖f x‖ * ‖g x‖ := fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let _ : ENNReal.HolderTriple 2 2 1 :=
    ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have heq : ENNReal.ofReal (∫ x, ‖f x‖ * ‖g x‖ ∂μ) =
      eLpNorm (fun x => ‖f x‖ • ‖g x‖) 1 μ := by
    have habs : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = ∫ x, ‖‖f x‖ * ‖g x‖‖ ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => (Real.norm_of_nonneg (hnn x)).symm)
    rw [habs, ofReal_integral_norm_eq_lintegral_eNorm hint,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    rfl
  have hle : ENNReal.ofReal (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      eLpNorm (fun x => ‖f x‖) 2 μ * eLpNorm (fun x => ‖g x‖) 2 μ := by
    rw [heq]
    exact eLpNorm_smul_le_mul_eLpNorm hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
  have hfin : eLpNorm (fun x => ‖f x‖) 2 μ * eLpNorm (fun x => ‖g x‖) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.norm.eLpNorm_ne_top hg.norm.eLpNorm_ne_top
  have htr := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_mul,
    eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable] at htr

@[simp]
theorem ofReal_le_ofReal_pos_iff {a b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b ↔ a ≤ b :=
  ENNReal.ofReal_le_ofReal_iff hb

end ENNRealNormErgonomics

end CriticalNS

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `CriticalNS.energy u t ≥ 0`. -/
@[positivity CriticalNS.energy _ _]
meta def evalCriticalNSEnergy : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.energy $v $t) =>
    assertInstancesCommute
    pure (.nonnegative q(CriticalNS.energy_nonneg $v $t))
  | _, _, _ => throwError "not CriticalNS.energy"

/-- `positivity` extension: `CriticalNS.superlevel f r ≥ 0`. -/
@[positivity CriticalNS.superlevel _ _]
meta def evalCriticalNSSuperlevel : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.superlevel $f $r) =>
    assertInstancesCommute
    pure (.nonnegative q(CriticalNS.superlevel_nonneg $f $r))
  | _, _, _ => throwError "not CriticalNS.superlevel"

/-- `positivity` extension: `CriticalNS.flatDist x y ≥ 0`. -/
@[positivity CriticalNS.flatDist _ _]
meta def evalCriticalNSFlatDist : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.flatDist $x $y) =>
    assertInstancesCommute
    pure (.nonnegative q(CriticalNS.flatDist_nonneg $x $y))
  | _, _, _ => throwError "not CriticalNS.flatDist"

end Mathlib.Meta.Positivity

end Shard_Notation

section Shard_Series

/-! Series limits shared by Sections 4.3 and 5.3, with representatives independent of `p`. -/

namespace CriticalNS
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! Partial-sum velocity entering stage `n`, starting from zero. -/
@[expose] def approx (w : ℕ → Velocity) (n : ℕ) : Velocity :=
  fun t x => ∑ k ∈ Finset.range n, w k t x

@[expose] def limitField (w : ℕ → Velocity) : Velocity := fun t x => ∑' n, w n t x

theorem approx_zero (w : ℕ → Velocity) : approx w 0 = 0 := by ext; simp [approx]

theorem approx_succ (w : ℕ → Velocity) (n : ℕ) :
    approx w (n + 1) = approx w n + w n := by
  funext t x
  exact Finset.sum_range_succ _ _

theorem measurable_limitField {w : ℕ → Velocity}
    (h : ∀ n, Measurable (Function.uncurry (w n))) :
    Measurable (Function.uncurry (limitField w)) :=
  Measurable.tsum (f := fun n => Function.uncurry (w n)) h

/-- Uniform-in-time `Lᵖ` summability of stage increments via a summable real majorant. -/
@[expose] def SummableIn (p : ℝ) (w : ℕ → Velocity) : Prop :=
  (∀ n, ContinuousLp p (w n)) ∧
  ∃ a : ℕ → ℝ, Summable a ∧ ∀ n t, (eLpNorm (w n t) (ENNReal.ofReal p) dx).toReal ≤ a n

theorem ContinuousLp.mono {p q : ℝ} {u : Velocity} (h : ContinuousLp q u) (hp : p ≤ q) :
    ContinuousLp p u := by
  have hpq := ENNReal.ofReal_le_ofReal hp
  exact ⟨fun t => (h.memLp t).mono_exponent hpq, fun t =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto t)
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hpq)⟩

theorem SummableIn.mono {p q : ℝ} {w : ℕ → Velocity} (h : SummableIn q w) (hp : p ≤ q) :
    SummableIn p w := by
  obtain ⟨hw, a, hs, ha⟩ := h
  exact ⟨fun n => (hw n).mono hp, a, hs, fun n t =>
    (ENNReal.toReal_mono ((hw n).memLp t).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp))).trans (ha n t)⟩

/-- Strong `Lᵖ` convergence formulated without fixing `Lp` class representatives. -/
@[expose] def StrongLimit {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    (f : ℕ → X → Vec) (u : X → Vec) : Prop :=
  (∀ n, MemLp (f n) p μ) ∧ MemLp u p μ ∧
    Tendsto (fun n => eLpNorm (f n - u) p μ) atTop (𝓝 0)

theorem StrongLimit.tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : ℕ → X → Vec} {u : X → Vec} (h : StrongLimit μ p f u) :
    Tendsto (fun n => (h.1 n).toLp (f n)) atTop (𝓝 (h.2.1.toLp u)) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [Lp.edist_toLp_toLp]
  exact h.2.2

theorem StrongLimit.mono {p q : ℝ≥0∞} {f : ℕ → Slice} {u : Slice}
    (h : StrongLimit dx q f u) (hp : p ≤ q) : StrongLimit dx p f u := by
  exact ⟨fun n => (h.1 n).mono_exponent hp, h.2.1.mono_exponent hp,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hp)⟩

/-- At each time `t`, the `Lᵖ` limit agrees a.e. with the pointwise series, yielding a single representative across all exponents. -/
theorem SummableIn.limit {p : ℝ} {w : ℕ → Velocity} (h : SummableIn p w) (hp : 1 ≤ p) :
    ContinuousLp p (limitField w) ∧
      ∀ t, StrongLimit dx (ENNReal.ofReal p) (fun n => approx w n t) (limitField w t) := by
  let P := ENNReal.ofReal p
  have : Fact (1 ≤ P) := ⟨by simpa [P] using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨hw, a, hs, ha⟩ := h
  let v : ℕ → ℝ → Lp Vec P dx := fun n t => ((hw n).memLp t).toLp (w n t)
  have hc (n : ℕ) : Continuous (v n) := by
    rw [continuous_iff_continuousAt]
    intro t
    unfold ContinuousAt
    rw [tendsto_iff_edist_tendsto_0]
    simp only [v, Lp.edist_toLp_toLp]
    exact (hw n).tendsto t
  have hb (n : ℕ) (t : ℝ) : ‖v n t‖ ≤ a n := by
    simpa only [v, Lp.norm_toLp] using ha n t
  have hsum (t : ℝ) : Summable (fun n => ‖v n t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n t) hs
  let V : ℝ → Lp Vec P dx := fun t => ∑' n, v n t
  have hV : Continuous V := continuous_tsum hc hs hb
  have hv (t : ℝ) : V t =ᵐ[dx] limitField w t := by
    refine (Lp.coeFn_tsum (f := fun n => v n t)
      (tsum_eNorm_ne_top_iff_summable_norm.mpr (hsum t))).trans ?_
    have he : ∀ᵐ x ∂dx, ∀ n, v n t x = w n t x :=
      ae_all_iff.mpr fun n => ((hw n).memLp t).coeFn_toLp
    filter_upwards [he] with x hx
    exact tsum_congr hx
  have hmem (t : ℝ) : MemLp (limitField w t) P dx :=
    (memLp_congr_ae (hv t)).mp (Lp.memLp (V t))
  have hed (t s : ℝ) : edist (V s) (V t) =
      eLpNorm (limitField w s - limitField w t) P dx :=
    (Lp.edist_def _ _).trans (eLpNorm_congr_ae ((hv s).sub (hv t)))
  constructor
  · refine ⟨hmem, fun t => ?_⟩
    have hct := tendsto_iff_edist_tendsto_0.mp (hV.tendsto t)
    simp_rw [hed] at hct
    exact hct
  · intro t
    refine ⟨fun n => memLp_finsetSum (f := fun k => w k t) _ (fun k _ => (hw k).memLp t),
      hmem t, ?_⟩
    have ht := (hsum t).of_norm.tendsto_sum_tsum_nat
    have hd := tendsto_iff_edist_tendsto_0.mp ht
    refine hd.congr' (Eventually.of_forall fun n => ?_)
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    apply EventuallyEq.sub _ (hv t)
    refine (Lp.coeFn_fun_finsetSum (Finset.range n) (fun k => v k t)).trans ?_
    have he : ∀ᵐ x ∂dx, ∀ k, v k t x = w k t x :=
      ae_all_iff.mpr fun k => ((hw k).memLp t).coeFn_toLp
    filter_upwards [he] with x hx
    exact Finset.sum_congr rfl (fun k _ => hx k)

end CriticalNS

end Shard_Series

section Shard_TailMoment

/-! Strict superlevel sets on finite-measure spaces, keeping arbitrary moments and exponent gaps before optimizing near the endpoint. -/
namespace CriticalNS.Tail

open MeasureTheory Filter
open scoped ENNReal Real Topology

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} {p s ε C G R : ℝ}

theorem strict_level (hp : 0 < p) (hr : 0 < R) (hf : MemLp f (ENNReal.ofReal p) μ) :
    R^p * μ.real {x | R < ‖f x‖} ≤ (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  rw [lp_rpow_eq_integral hp hf]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.rpow_nonneg hr.le p)).trans
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun x => Real.rpow_nonneg (norm_nonneg _) p)
      (integral_norm_power hp hf) (R^p))
  intro x hx
  exact Real.rpow_le_rpow hr.le (le_of_lt hx) hp.le

private theorem level_moment (hr : 0 < R) (hp : 0 < s-ε)
    (hf : MemLp f (ENNReal.ofReal (s-ε)) μ) {M : ℝ}
    (hM : (eLpNorm f (ENNReal.ofReal (s-ε)) μ).toReal ^ (s-ε) ≤ M) :
    R^s * μ.real {x | R < ‖f x‖} ≤ M * Real.exp (ε * Real.log R) := by
  have h := (strict_level hp hr hf).trans hM
  rw [mul_comm ε, ← Real.rpow_def_of_pos hr]
  exact le_trans (le_of_eq (by rw [mul_right_comm, ← Real.rpow_add hr, sub_add_cancel]))
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le ε))

private theorem level_lp (hr : 0 < R) (hε : 0 ≤ ε) (hp : 0 < s-ε) (hC : 1 ≤ C) (hG : 0 ≤ G)
    (hf : MemLp f (ENNReal.ofReal (s-ε)) μ)
    (hM : (eLpNorm f (ENNReal.ofReal (s-ε)) μ).toReal ≤ C * Real.exp G) :
    R^s * μ.real {x | R < ‖f x‖} ≤ C^s * Real.exp (s*G + ε*Real.log R) := by
  have hC₀ := zero_le_one.trans hC
  have h := Real.rpow_le_rpow ENNReal.toReal_nonneg hM hp.le
  have h' := Real.rpow_le_rpow_of_exponent_le
    (one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp hG)) (sub_le_self s hε)
  refine (level_moment hr hp hf (h.trans h')).trans_eq ?_
  rw [Real.mul_rpow hC₀ (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
    ← Real.exp_add, mul_comm G]

private theorem level_velocity {u : Slice} (hr : 0 < R) (hε : 0 ≤ ε) (hp : 0 < 3-ε)
    (hC : 1 ≤ C) (hG : 0 ≤ G) (hu : MemLp u (ENNReal.ofReal (3-ε)) dx)
    (hM : (eLpNorm u (ENNReal.ofReal (3-ε)) dx).toReal ≤ C * Real.exp G) :
    R^3 * superlevel u R ≤ C^3 * Real.exp (3*G + ε*Real.log R) := by
  simpa only [superlevel,Real.rpow_ofNat] using level_lp hr hε hp hC hG hu hM

end CriticalNS.Tail

end Shard_TailMoment

section Shard_Tests

/-! Continuous test functions and spatial derivatives on the torus induced via periodic lifts. -/

namespace CriticalNS
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal

theorem project_add (x y : Axis → ℝ) : project (x + y) = project x + project y := by
  ext i
  exact AddCircle.coe_add 1 (x i) (y i)

theorem project_surjective : Function.Surjective project := by
  let f : Axis → ℝ → UnitAddCircle := fun _ y => (y : UnitAddCircle)
  exact Function.Surjective.piMap (f := f)
    (fun _ => QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)))

theorem project_continuous : Continuous project :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

private theorem project_open : IsOpenMap project := by
  let f : Axis → ℝ → UnitAddCircle := fun _ y => (y : UnitAddCircle)
  exact IsOpenMap.piMap (f := f)
    (fun _ => QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))
    (Eventually.of_forall fun _ =>
      QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)))

theorem project_quotient : Topology.IsQuotientMap project :=
  project_open.isQuotientMap project_continuous project_surjective

theorem time_project_quotient :
    Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) project) := by
  apply (IsOpenMap.id.prodMap project_open).isQuotientMap
  · exact continuous_id.prodMap project_continuous
  · rintro ⟨t, x⟩
    obtain ⟨y, rfl⟩ := project_surjective x
    exact ⟨(t, y), rfl⟩

private theorem smooth_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (h : ContDiff ℝ ∞ f) (v : X) :
    ContDiff ℝ ∞ (fun x => deriv (fun a : ℝ => f (x + a • v)) 0) := by
  change ContDiff ℝ ∞ (fun x => lineDeriv ℝ f x v)
  have hd := h.differentiable (by simp)
  simp_rw [hd.differentiableAt.lineDeriv_eq_fderiv]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem single_direction (i : Axis) (a : ℝ) :
    a • (Pi.single i 1 : Axis → ℝ) = Pi.single i a := by
  ext k
  by_cases h : k = i <;> simp [h]

theorem SmoothScalar.continuous {f : Torus → ℝ} (hf : SmoothScalar f) : Continuous f :=
  project_quotient.continuous_iff.mpr (ContDiff.continuous hf)

theorem SmoothScalar.partialX {f : Torus → ℝ} (hf : SmoothScalar f) (i : Axis) :
    SmoothScalar (CriticalNS.partialX i f) := by
  have h := smooth_line hf (Pi.single i 1)
  simp_rw [single_direction, project_add] at h
  exact h

theorem SmoothScalar.memLp {f : Torus → ℝ} (hf : SmoothScalar f) (p : ℝ≥0∞) :
    MemLp f p dx :=
  hf.continuous.memLp_of_hasCompactSupport (isClosed_tsupport f).isCompact

theorem Test.continuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {φ : ℝ → Torus → F} (h : Test I φ) :
    Continuous (Function.uncurry φ) :=
  time_project_quotient.continuous_iff.mpr h.smooth.continuous

theorem Test.component {I : Set ℝ} {φ : Velocity} (h : Test I φ) (i : Axis) :
    Test I (fun t x => φ t x i) := by
  obtain ⟨hd, K, hk, hi, hz⟩ := h
  refine ⟨?_, K, hk, hi, fun t ht x => by simp [hz t ht x]⟩
  exact (EuclideanSpace.proj i).contDiff.comp hd

theorem Test.partialX {I : Set ℝ} {f : ℝ → Torus → ℝ} (hf : Test I f) (i : Axis) :
    Test I (fun t => CriticalNS.partialX i (f t)) := by
  obtain ⟨hd, K, hk, hi, hz⟩ := hf
  refine ⟨?_, K, hk, hi, ?_⟩
  · have h := smooth_line hd (0, Pi.single i 1)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero, single_direction, project_add] at h
    exact h
  · intro t ht x
    simp [CriticalNS.partialX, hz t ht]

theorem Test.timeDeriv {I : Set ℝ} {f : ℝ → Torus → ℝ} (hf : Test I f) :
    Test I (fun t x => deriv (fun s => f s x) t) := by
  obtain ⟨hd, K, hk, hi, hz⟩ := hf
  refine ⟨?_, K, hk, hi, ?_⟩
  · have h := smooth_line hd (1, 0)
    have he (x : Torus) (t : ℝ) :
        deriv (fun a => f (t + a) x) 0 = deriv (fun s => f s x) t := by
      simpa using deriv_comp_const_add (fun s => f s x) t 0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero, smul_eq_mul, mul_one, he] at h
    exact h
  · intro t ht x
    have he : (fun s => f s x) =ᶠ[𝓝 t] (fun _ => 0) :=
      (hk.isClosed.isOpen_compl.eventually_mem ht).mono (fun s hs => hz s hs x)
    rw [he.deriv_eq, deriv_const]

theorem Test.add {I : Set ℝ} {f g : ℝ → Torus → ℝ} (hf : Test I f) (hg : Test I g) :
    Test I (fun t x => f t x + g t x) := by
  obtain ⟨hf, A, ha, hi, hf0⟩ := hf
  obtain ⟨hg, B, hb, hj, hg0⟩ := hg
  refine ⟨hf.add hg, A ∪ B, ha.union hb, union_subset hi hj, ?_⟩
  intro t ht x
  rw [hf0 t (fun h => ht (Or.inl h)), hg0 t (fun h => ht (Or.inr h)), zero_add]

theorem Test.laplacianX {I : Set ℝ} {f : ℝ → Torus → ℝ} (hf : Test I f) :
    Test I (fun t => CriticalNS.laplacianX (f t)) := by
  change Test I (fun t x => ∑ i : Fin 3, CriticalNS.partialX i (CriticalNS.partialX i (f t)) x)
  simp only [Fin.sum_univ_three]
  exact (((hf.partialX 0).partialX 0).add ((hf.partialX 1).partialX 1)).add
    ((hf.partialX 2).partialX 2)

theorem Test.linear {I : Set ℝ} {φ : Velocity} (h : Test I φ) (i : Axis) :
    Test I (fun t x => deriv (fun r => φ r x i) t +
      CriticalNS.laplacianX (fun y => φ t y i) x) :=
  (h.component i).timeDeriv.add (h.component i).laplacianX

theorem Test.compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {φ : ℝ → Torus → F} (h : Test I φ) :
    HasCompactSupport (Function.uncurry φ) := by
  obtain ⟨_, K, hk, _, hz⟩ := h
  refine (hk.prod (isCompact_univ (X := Torus))).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal ?_ (hk.isClosed.prod isClosed_univ))
  exact fun z hz' => ⟨by by_contra hn; exact hz' (hz z.1 hn z.2), trivial⟩

instance timeSpace_finiteOnCompacts (I : Set ℝ) : IsFiniteMeasureOnCompacts (timeSpace I) := by
  unfold timeSpace
  infer_instance

theorem Test.memLp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {φ : ℝ → Torus → F} (h : Test I φ) (p : ℝ≥0∞) :
    MemLp (Function.uncurry φ) p (timeSpace I) :=
  h.continuous.memLp_of_hasCompactSupport h.compact


end CriticalNS

end Shard_Tests

section Shard_Pairing

/-! Strong-limit stability for linear and quadratic test pairings, shared between spacetime and fixed-time slices. -/

namespace CriticalNS

open MeasureTheory Filter Set
open scoped ENNReal Topology

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ≥0∞}
    {f : ℕ → X → Vec} {u : X → Vec} {ψ : X → ℝ}

theorem memLp_component (hu : MemLp u p μ) (i : Axis) : MemLp (fun x => u x i) p μ :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).comp_memLp' hu

theorem StrongLimit.component [Fact (1 ≤ p)] (h : StrongLimit μ p f u) (i : Axis) :
    Tendsto (fun n => (memLp_component (h.1 n) i).toLp (fun x => f n x i))
      atTop (𝓝 ((memLp_component h.2.1 i).toLp (fun x => u x i))) := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have he {v : X → Vec} (hv : MemLp v p μ) :
      L.compLpL p μ (hv.toLp v) = (memLp_component hv i).toLp (fun x => v x i) := by
    apply Lp.ext
    refine (L.coeFn_compLpL (hv.toLp v)).trans ?_
    exact (hv.coeFn_toLp.fun_comp L).trans (memLp_component hv i).coeFn_toLp.symm
  have ht := ((L.compLpL p μ).continuous.tendsto _).comp h.tendsto
  simp only [Function.comp_def, he] at ht
  exact ht

private theorem pairing_eq [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {v : X → ℝ} (hv : MemLp v p μ) (hψ : MemLp ψ q μ) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hv.toLp v) (hψ.toLp ψ) =
      ∫ x, v x * ψ x ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (hv.coeFn_toLp.mul hψ.coeFn_toLp)

theorem StrongLimit.pair [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (h : StrongLimit μ p f u) (i : Axis) (hψ : MemLp ψ q μ) :
    Tendsto (fun n => ∫ x, f n x i * ψ x ∂μ) atTop (𝓝 (∫ x, u x i * ψ x ∂μ)) := by
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q
  have ht := (B.flip (hψ.toLp ψ)).continuous.tendsto _ |>.comp (h.component i)
  simp only [Function.comp_def, ContinuousLinearMap.flip_apply, B, pairing_eq] at ht
  exact ht

private theorem product_toLp {v w : X → ℝ} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 (hv.toLp v) (hw.toLp w) =
      (hv.mul (r := 1) hw).toLp (v * w) := by
  apply Lp.ext
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) (hv.toLp v) (hw.toLp w)).trans ?_
  exact (hv.coeFn_toLp.mul hw.coeFn_toLp).trans (hv.mul hw).coeFn_toLp.symm

/-! Strong `L²` convergence implies componentwise strong `L¹` convergence of the quadratic tensor product. -/
theorem StrongLimit.product (h : StrongLimit μ 2 f u) (i j : Axis) :
    Tendsto (fun n => ((memLp_component (h.1 n) i).mul (r := 1)
        (memLp_component (h.1 n) j)).toLp (fun x => f n x i * f n x j))
      atTop (𝓝 (((memLp_component h.2.1 i).mul (r := 1) (memLp_component h.2.1 j)).toLp
        (fun x => u x i * u x j))) := by
  let B := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1
  have ht := (B.continuous₂.tendsto _).comp ((h.component i).prodMk_nhds (h.component j))
  simp only [Function.comp_def, Function.uncurry, B, product_toLp] at ht
  exact ht

theorem StrongLimit.quadratic (h : StrongLimit μ 2 f u) (i j : Axis) (hψ : MemLp ψ ∞ μ) :
    Tendsto (fun n => ∫ x, f n x i * f n x j * ψ x ∂μ)
      atTop (𝓝 (∫ x, u x i * u x j * ψ x ∂μ)) := by
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ∞
  have ht := (B.flip (hψ.toLp ψ)).continuous.tendsto _ |>.comp (h.product i j)
  simp only [Function.comp_def, ContinuousLinearMap.flip_apply, B, pairing_eq] at ht
  exact ht

end

section
variable {p : ℝ≥0∞} {f g : ℕ → Slice} {u v : Slice}

/-- Distributional partial derivatives are closed under strong `Lᵖ` slice convergence for `p ≥ 1`. -/
theorem StrongLimit.weakPartial (hf : StrongLimit dx p f u) (hg : StrongLimit dx p g v)
    (hp : 1 ≤ p) (j : Axis) (hw : ∀ n, WeakPartial j (f n) (g n)) :
    WeakPartial j u v := by
  intro i ψ hψ
  have h1 := (hg.mono hp).pair i (hψ.memLp ∞)
  have h2 := ((hf.mono hp).pair i ((hψ.partialX j).memLp ∞)).neg
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall fun n => hw n i ψ hψ)) h2

theorem StrongLimit.mean (hf : StrongLimit dx p f u) (hp : 1 ≤ p)
    (h0 : ∀ n, (∫ x, f n x ∂dx) = 0) : (∫ x, u x ∂dx) = 0 := by
  ext i
  have h := (hf.mono hp).pair i (memLp_const (1 : ℝ) (p := ∞) (μ := dx))
  simp only [mul_one] at h
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have he (n : ℕ) : (∫ x, f n x i ∂dx) = 0 := by
    change (∫ x, L (f n x) ∂dx) = 0
    rw [L.integral_comp_comm ((hf.1 n).integrable hp), h0, map_zero]
  change L (∫ x, u x ∂dx) = 0
  rw [← L.integral_comp_comm (hf.2.1.integrable hp)]
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).symm))

/-- Vanishing of the distributional vorticity pairing outside a closed set `K`. -/
@[expose] def CurlOff (K : Set Torus) (v : Slice) : Prop :=
  ∀ ψ : Torus → ℝ, SmoothScalar ψ → tsupport ψ ⊆ Kᶜ → ∀ i j : Axis,
    (∫ y, v y j * partialX i ψ y ∂dx) = (∫ y, v y i * partialX j ψ y ∂dx)

theorem CurlOff.subset {K : Set Torus} (h : CurlOff K u) (hc : IsClosed K) :
    curlSupport u ⊆ K := by
  intro x hx
  by_contra hnot
  exact hx ⟨Kᶜ, hc.isOpen_compl, hnot, h⟩

theorem partialX_of_notMem_tsupport {ψ : Torus → ℝ} {x : Torus} (hx : x ∉ tsupport ψ)
    (i : Axis) : partialX i ψ x = 0 := by
  have hi : Continuous (fun a : ℝ => (Pi.single i a : Axis → ℝ)) := by
    simpa only [single_direction] using
      (show Continuous (fun a : ℝ => a • (Pi.single i 1 : Axis → ℝ)) from
        continuous_id.smul continuous_const)
  have ht : Tendsto (fun a : ℝ => x + project (Pi.single i a)) (𝓝 0) (𝓝 x) := by
    have hzero : project 0 = 0 := by ext j; rfl
    have hc : Continuous (fun a : ℝ => x + project (Pi.single i a)) :=
      continuous_const.add (project_continuous.comp hi)
    simpa only [Pi.single_zero, hzero, add_zero] using hc.tendsto (0 : ℝ)
  have he : (fun a : ℝ => ψ (x + project (Pi.single i a))) =ᶠ[𝓝 0] fun _ => 0 :=
    (ht.eventually ((isClosed_tsupport ψ).isOpen_compl.eventually_mem hx)).mono
      (fun _ h => image_eq_zero_of_notMem_tsupport h)
  unfold partialX
  rw [he.deriv_eq, deriv_const]

theorem curlOff_of_compact {K : Set Torus} (hu : ∀ x ∉ K, u x = 0) : CurlOff K u := by
  intro ψ _ hψ i j
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · have hs : x ∉ tsupport ψ := fun h => hψ h hx
    simp [partialX_of_notMem_tsupport hs]
  · simp [hu x hx]

private theorem StrongLimit.curlOff {K : Set Torus} (hf : StrongLimit dx p f u) (hp : 1 ≤ p)
    (h : ∀ᶠ n in atTop, CurlOff K (f n)) : CurlOff K u := by
  intro ψ hψ hs i j
  have h1 := (hf.mono hp).pair j ((hψ.partialX i).memLp ∞)
  have h2 := (hf.mono hp).pair i ((hψ.partialX j).memLp ∞)
  exact tendsto_nhds_unique (h1.congr' (h.mono fun n hn => hn ψ hψ hs i j)) h2

/-- Final localization step for Section 5.3: it suffices for the vorticity to vanish outside a
strictly smaller fixed closed ball eventually; the zero-radius case reduces to vanishing velocity. -/
theorem StrongLimit.localized {x₀ : Torus} {r : ℝ}
    (hf : StrongLimit dx p f u) (hp : 1 ≤ p) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, CurlOff {x | flatDist x x₀ ≤ 3 / 4 * r} (f n)) :
    curlSupport u ⊆ closure {x | flatDist x x₀ < r} := by
  have hc : IsClosed {x | flatDist x x₀ ≤ 3 / 4 * r} :=
    isClosed_le (continuous_flatDist x₀) continuous_const
  refine ((hf.curlOff hp h).subset hc).trans (Subset.trans ?_ subset_closure)
  intro x hx
  change flatDist x x₀ ≤ 3 / 4 * r at hx
  change flatDist x x₀ < r
  linarith

end


end CriticalNS

end Shard_Pairing

section Shard_CoreGeometry

/-! Flat torus distance and small-ball volume estimates with respect to the normalized Haar measure `dx`. -/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem haar_unit_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1)).symm


theorem flatDist_self (x : Torus) : flatDist x x = 0 := by simp [flatDist]

theorem flatDist_comm (x y : Torus) : flatDist x y = flatDist y x := by
  unfold flatDist
  simp_rw [dist_comm (x _) (y _)]

theorem flatDist_sub (x y z : Torus) : flatDist (x - z) (y - z) = flatDist x y := by
  simp [flatDist]

private theorem flatDist_sq (x y : Torus) :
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

/-! Coordinate cube of side length `r` centered at `y`. -/
@[expose] def coreCube (y : Torus) (r : ℝ) : Set Torus :=
  univ.pi fun i => Metric.closedBall (y i) (r / 2)

private theorem coreCube_volume (y : Torus) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    dx.real (coreCube y r) = r ^ 3 := by
  rw [Measure.real_def, coreCube, dx, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [haar_unit_eq_volume, AddCircle.volume_closedBall, mul_div_cancel₀ r (by norm_num : (2 : ℝ) ≠ 0),
    min_eq_right hr', ENNReal.toReal_ofReal hr]
  simp [Axis]

private theorem coreCube_subset (y : Torus) {r : ℝ} (hr : 0 ≤ r) :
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

end Shard_CoreGeometry

section Shard_WeakLimit

/-! Closure of the weak momentum equation and divergence-free condition under strong `L²` convergence. -/

namespace CriticalNS

open MeasureTheory Filter Set
open scoped ENNReal Topology

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

@[expose] def IntegralLimit (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  (∀ n, Integrable (f n) μ) ∧ Integrable g μ ∧
  Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))

theorem IntegralLimit.add {f f' : ℕ → X → ℝ} {g g' : X → ℝ}
    (h : IntegralLimit μ f g) (h' : IntegralLimit μ f' g') :
    IntegralLimit μ (fun n x => f n x + f' n x) (fun x => g x + g' x) := by
  refine ⟨fun n => (h.1 n).add (h'.1 n), h.2.1.add h'.2.1, ?_⟩
  simp only [integral_add (h.1 _) (h'.1 _), integral_add h.2.1 h'.2.1]
  exact h.2.2.add h'.2.2

theorem IntegralLimit.sum {I : Type*} [Fintype I] {f : I → ℕ → X → ℝ} {g : I → X → ℝ}
    (h : ∀ i, IntegralLimit μ (f i) (g i)) :
    IntegralLimit μ (fun n x => ∑ i, f i n x) (fun x => ∑ i, g i x) := by
  refine ⟨fun n => integrable_finsetSum _ (fun i _ => (h i).1 n),
    integrable_finsetSum _ (fun i _ => (h i).2.1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).2.1)]
  refine (tendsto_finsetSum Finset.univ (fun i _ => (h i).2.2)).congr' ?_
  exact Eventually.of_forall fun n =>
    (integral_finsetSum _ (fun i _ => (h i).1 n)).symm

theorem IntegralLimit.zero {f : ℕ → X → ℝ} {g : X → ℝ} (h : IntegralLimit μ f g)
    (hf : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    Integrable g μ ∧ (∫ x, g x ∂μ) = 0 :=
  ⟨h.2.1, tendsto_nhds_unique h.2.2 hf⟩

variable {f : ℕ → X → Vec} {u : X → Vec} {ψ : X → ℝ}

private theorem StrongLimit.linearTest (h : StrongLimit μ 2 f u) (i : Axis) (hψ : MemLp ψ 2 μ) :
    IntegralLimit μ (fun n x => f n x i * ψ x) (fun x => u x i * ψ x) :=
  ⟨fun n => (memLp_component (h.1 n) i).integrable_mul hψ,
    (memLp_component h.2.1 i).integrable_mul hψ, h.pair i hψ⟩

theorem StrongLimit.productTest (h : StrongLimit μ 2 f u) (i j : Axis) (hψ : MemLp ψ ∞ μ) :
    IntegralLimit μ (fun n x => f n x i * f n x j * ψ x) (fun x => u x i * u x j * ψ x) :=
  ⟨fun n => ((memLp_component (h.1 n) i).mul (r := 1) (memLp_component (h.1 n) j)).integrable_mul hψ,
    ((memLp_component h.2.1 i).mul (r := 1) (memLp_component h.2.1 j)).integrable_mul hψ,
    h.quadratic i j hψ⟩

end

variable {I : Set ℝ} {v : ℕ → Velocity} {u : Velocity}

private theorem divPair_limit (h : StrongLimit (timeSpace I)
    (2 : ℝ≥0∞) (fun n => Function.uncurry (v n)) (Function.uncurry u))
    {ψ : ℝ → Torus → ℝ} (hψ : Test I ψ) :
    IntegralLimit (timeSpace I) (fun n => divPair (v n) ψ) (divPair u ψ) := by
  unfold divPair
  exact IntegralLimit.sum (fun i => h.linearTest i ((hψ.partialX i).memLp 2))

private theorem momentumPair_limit (h : StrongLimit (timeSpace I)
    (2 : ℝ≥0∞) (fun n => Function.uncurry (v n)) (Function.uncurry u))
    {φ : Velocity} (hφ : Test I φ) :
    IntegralLimit (timeSpace I) (fun n => momentumPair (v n) φ) (momentumPair u φ) := by
  unfold momentumPair
  exact IntegralLimit.sum fun i =>
    (h.linearTest i ((hφ.linear i).memLp 2)).add (IntegralLimit.sum fun j =>
      h.productTest i j (((hφ.component i).partialX j).memLp ∞))

private theorem localL2_of_global (h : MemLp (Function.uncurry u) 2 (timeSpace I)) :
    LocalL2 I u := by
  refine ⟨h.aestronglyMeasurable, fun K _ hk => h.mono_measure ?_⟩
  exact Measure.prod_mono (Measure.restrict_mono hk le_rfl) le_rfl

/-! Approximate solutions converge to a weak solution once they are weakly divergence-free and the momentum residuals vanish. -/
theorem solvesOn_of_strongLimit (h : StrongLimit (timeSpace I)
    (2 : ℝ≥0∞) (fun n => Function.uncurry (v n)) (Function.uncurry u))
    (hd : ∀ ψ : ℝ → Torus → ℝ, Test I ψ →
      Tendsto (fun n => ∫ z, divPair (v n) ψ z ∂timeSpace I) atTop (𝓝 0))
    (hm : ∀ φ : Velocity, Test I φ → SolenoidalTest φ →
      Tendsto (fun n => ∫ z, momentumPair (v n) φ z ∂timeSpace I) atTop (𝓝 0)) :
    SolvesOn I u :=
  ⟨localL2_of_global h.2.1, fun _ hψ => (divPair_limit h hψ).zero (hd _ hψ),
    fun _ hφ hs => (momentumPair_limit h hφ).zero (hm _ hφ hs)⟩

/-- Truncation of a locally `L²` velocity to the compact time support of a test function. -/
private theorem LocalL2.truncate {ψ : ℝ → Torus → ℝ} (h : LocalL2 I u) (hψ : Test I ψ) :
    ∃ f : ℝ × Torus → Vec, MemLp f 2 (timeSpace I) ∧
      ∀ z, f z = u z.1 z.2 ∨ ψ z.1 z.2 = 0 := by
  obtain ⟨K, hk, hi, hz⟩ := hψ.compact_time
  let S := K ×ˢ (univ : Set Torus)
  have hs : MeasurableSet S := hk.measurableSet.prod MeasurableSet.univ
  refine ⟨S.indicator (Function.uncurry u),
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr ?_, ?_⟩
  · unfold timeSpace S
    rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hk.measurableSet,
      inter_eq_left.mpr hi]
    exact h.memLp_compact K hk hi
  · intro z
    by_cases hx : z.1 ∈ K
    · exact Or.inl (indicator_of_mem (show z ∈ S from ⟨hx, trivial⟩) _)
    · exact Or.inr (hz _ hx _)

private theorem LocalL2.linearTest {ψ : ℝ → Torus → ℝ} (h : LocalL2 I u) (i : Axis)
    (hψ : Test I ψ) :
    Integrable (fun z : ℝ × Torus => u z.1 z.2 i * ψ z.1 z.2) (timeSpace I) := by
  obtain ⟨f, hf, he⟩ := h.truncate hψ
  refine ((memLp_component hf i).integrable_mul (hψ.memLp 2)).congr (ae_of_all _ fun z => ?_)
  rcases he z with hz | hz <;> simp [Function.uncurry, hz]

theorem LocalL2.productTest {ψ : ℝ → Torus → ℝ} (h : LocalL2 I u) (i j : Axis)
    (hψ : Test I ψ) :
    Integrable (fun z : ℝ × Torus => u z.1 z.2 i * u z.1 z.2 j * ψ z.1 z.2)
      (timeSpace I) := by
  obtain ⟨f, hf, he⟩ := h.truncate hψ
  refine (((memLp_component hf i).mul (r := 1) (memLp_component hf j)).integrable_mul
    (hψ.memLp ∞)).congr (ae_of_all _ fun z => ?_)
  rcases he z with hz | hz <;> simp [Function.uncurry, hz]

theorem LocalL2.integrable_divPair (h : LocalL2 I u) {ψ : ℝ → Torus → ℝ} (hψ : Test I ψ) :
    Integrable (divPair u ψ) (timeSpace I) :=
  integrable_finsetSum _ fun i _ => h.linearTest i (hψ.partialX i)

theorem LocalL2.integrable_momentumPair (h : LocalL2 I u) {φ : Velocity} (hφ : Test I φ) :
    Integrable (momentumPair u φ) (timeSpace I) :=
  integrable_finsetSum _ fun i _ =>
    (h.linearTest i (hφ.linear i)).add (integrable_finsetSum _ fun j _ =>
      h.productTest i j ((hφ.component i).partialX j))

/-- Explicit reformulation of `SolvesOn` exposing `LocalL2`, the divergence-free identity, and the momentum equation. -/
theorem solvesOn_iff :
    SolvesOn I u ↔ LocalL2 I u ∧
      (∀ ψ : ℝ → Torus → ℝ, Test I ψ → (∫ z, divPair u ψ z ∂timeSpace I) = 0) ∧
      (∀ φ : Velocity, Test I φ → SolenoidalTest φ →
        (∫ z, momentumPair u φ z ∂timeSpace I) = 0) := by
  constructor
  · rintro ⟨hu, hd, hm⟩
    exact ⟨hu, fun ψ hψ => (hd ψ hψ).2, fun φ hφ hs => (hm φ hφ hs).2⟩
  · rintro ⟨hu, hd, hm⟩
    exact ⟨hu, fun ψ hψ => ⟨hu.integrable_divPair hψ, hd ψ hψ⟩,
      fun φ hφ hs => ⟨hu.integrable_momentumPair hφ, hm φ hφ hs⟩⟩


end CriticalNS

end Shard_WeakLimit

section Shard_Chart

/-! Measure-preserving chart identifying the unit torus with the centered half-open cube and associated change of variables. -/

namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace


@[expose] def lower (_ : Axis) : ℝ := -(1/2)
@[expose] def cube : Set Vec := {x | ∀ i, x i ∈ Ioc (lower i) (lower i + 1)}
@[expose] def wrap (x : Vec) : Torus := project x.ofLp
@[expose] def rep (x : Torus) : Vec :=
  WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc lower x).1

theorem wrap_rep (x : Torus) : wrap (rep x) = x :=
  (UnitAddTorus.measurableEquivPiIoc lower).symm_apply_apply x

theorem rep_mem (x : Torus) : rep x ∈ cube :=
  (UnitAddTorus.measurableEquivPiIoc lower x).2

theorem rep_wrap {x : Vec} (hx : x ∈ cube) : rep (wrap x) = x := by
  have h := (UnitAddTorus.measurableEquivPiIoc lower).apply_symm_apply ⟨x.ofLp,hx⟩
  exact congrArg (fun z => WithLp.toLp 2 z.val) h

theorem wrap_add (x y : Vec) : wrap (x+y) = wrap x + wrap y :=
  project_add x.ofLp y.ofLp

theorem wrap_sub (x y : Vec) : wrap (x-y) = wrap x - wrap y := by
  rw [eq_sub_iff_add_eq, ← wrap_add, sub_add_cancel]

theorem wrap_zero : wrap 0 = 0 := rfl

theorem wrap_continuous : Continuous wrap :=
  project_continuous.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).continuous

theorem cube_measurable : MeasurableSet cube := by
  rw [cube, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioc.preimage (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.measurable

private theorem cube_pi_measurable :
    MeasurableSet {x : Axis → ℝ | ∀ i, x i ∈ Ioc (lower i) (lower i + 1)} :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

theorem rep_emb : MeasurableEmbedding rep :=
  (MeasurableEquiv.toLp 2 (Axis → ℝ)).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe cube_pi_measurable).comp
      (UnitAddTorus.measurableEquivPiIoc lower).measurableEmbedding)

theorem rep_preserving : MeasurePreserving rep dx (volume.restrict cube) :=
  ((PiLp.volume_preserving_toLp Axis).restrict_preimage cube_measurable).comp
    ((measurePreserving_subtype_coe cube_pi_measurable).comp
      (UnitAddTorus.measurePreserving_equivPiIoc lower))

theorem wrap_preserving : MeasurePreserving wrap (volume.restrict cube) dx := by
  refine ⟨wrap_continuous.measurable, ?_⟩
  rw [← rep_preserving.map_eq, Measure.map_map wrap_continuous.measurable
    rep_preserving.measurable, show wrap ∘ rep = id from funext wrap_rep, Measure.map_id]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_rep (f : Vec → F) : (∫ x, f (rep x) ∂dx) = ∫ y in cube, f y :=
  rep_preserving.integral_comp rep_emb f

theorem integral_wrap (f : Torus → F) : (∫ x : Torus, f x ∂dx) = ∫ y in cube, f (wrap y) := by
  simpa only [wrap_rep] using integral_rep (fun y => f (wrap y))

omit [NormedSpace ℝ F] in
theorem integrable_rep {f : Vec → F} : Integrable (fun x => f (rep x)) dx ↔ IntegrableOn f cube :=
  rep_preserving.integrable_comp_emb rep_emb

omit [NormedSpace ℝ F] in
private theorem integrable_wrap {f : Torus → F} :
    Integrable f dx ↔ IntegrableOn (fun y => f (wrap y)) cube := by
  simpa only [wrap_rep] using integrable_rep (f := fun y => f (wrap y))

theorem cube_coord {x : Vec} (hx : x ∈ cube) (i : Axis) : |x i| ≤ 1/2 := by
  have h := hx i
  simp only [mem_Ioc, lower] at h
  exact abs_le.mpr ⟨h.1.le, by linarith⟩

theorem cube_of_norm_lt {x : Vec} (h : ‖x‖ < 1/2) : x ∈ cube := by
  intro i
  have hh := abs_lt.mp (((Real.norm_eq_abs (x i)).symm.trans_le (PiLp.norm_apply_le x i)).trans_lt h)
  simp only [mem_Ioc,lower]
  exact ⟨hh.1, by linarith⟩

theorem cube_norm_le {x : Vec} (hx : x ∈ cube) : ‖x‖ ≤ 1 := by
  have h : ‖x‖ ^ 2 ≤ ∑ _ : Axis, (1/2:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (by rw [Real.norm_eq_abs]; exact cube_coord hx i) _
  norm_num [Axis] at h
  nlinarith

theorem wrap_flatDist {x : Vec} (hx : x ∈ cube) : flatDist (wrap x) 0 = ‖x‖ := by
  have he (i : Axis) : dist (wrap x i) ((0 : Torus) i) = ‖x i‖ := by
    rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
    exact (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      (by simpa using cube_coord hx i)
  rw [flatDist, EuclideanSpace.norm_eq]
  simp_rw [he]

theorem rep_norm (x : Torus) : ‖rep x‖ = flatDist x 0 := by
  rw [← wrap_flatDist (rep_mem x), wrap_rep]

theorem rep_dist (x y : Torus) : ‖rep (x-y)‖ = flatDist x y := by
  rw [rep_norm, ← flatDist_sub x y y, sub_self]

abbrev Index := Axis → ℤ

@[expose] def lattice : Index →+ Vec where
  toFun := Rotations.frequency
  map_zero' := by ext i; simp [Rotations.frequency]
  map_add' k h := by ext i; simp [Rotations.frequency]

theorem lattice_apply (k : Index) (j : Axis) : lattice k j = (k j : ℝ) := rfl

theorem lattice_injective : Function.Injective lattice := by
  intro k h he
  ext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun y : Vec => y i) he)

private theorem wrap_lattice (k : Index) : wrap (lattice k) = 0 := by
  ext i
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨k i, by rw [zsmul_eq_mul, mul_one]; rfl⟩

theorem wrap_shift (x : Vec) (k : Index) : wrap (x + lattice k) = wrap x := by
  rw [wrap_add, wrap_lattice, add_zero]

private theorem exists_lattice_of_wrap_zero {x : Vec} (hx : wrap x = 0) : ∃ k : Index, lattice k = x := by
  have hh (i : Axis) : ∃ n : ℤ, (n:ℝ) = x i := by
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x := x i)).mp (congrFun hx i)
    exact ⟨n, by simpa [zsmul_eq_mul] using hn⟩
  choose k hk using hh
  exact ⟨k, PiLp.ext hk⟩

theorem wrap_eq_iff (x y : Vec) : wrap x = wrap y ↔ ∃ k : Index, x = y + lattice k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := exists_lattice_of_wrap_zero (show wrap (x-y) = 0 by
      rw [wrap_sub,h,sub_self])
    exact ⟨k, by rw [hk, add_sub_cancel]⟩
  · rintro ⟨k,rfl⟩
    exact wrap_shift _ _

theorem unique_representative (x : Vec) : ∃! k : Index, x + lattice k ∈ cube := by
  obtain ⟨k, hk⟩ := (wrap_eq_iff (rep (wrap x)) x).mp (wrap_rep _)
  refine ⟨k, by change x + lattice k ∈ cube; rw [← hk]; exact rep_mem _, fun h hh => ?_⟩
  have he := rep_wrap hh
  rw [wrap_shift, hk] at he
  exact (lattice_injective (add_left_cancel he)).symm

theorem periodic_rep {F : Type*} {f : Vec → F}
    (hf : ∀ x k, f (x + lattice k) = f x) (x : Vec) : f (rep (wrap x)) = f x := by
  obtain ⟨k,hk⟩ := (wrap_eq_iff _ _).mp (wrap_rep (wrap x))
  rw [hk, hf]

theorem rep_centered (x y : Torus) : wrap (rep (x-y)) + y = x := by
  rw [wrap_rep, sub_add_cancel]

theorem cube_volume : volume cube = 1 := by
  have h := rep_preserving.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  simpa [dx] using h.symm


end CriticalNS.Chart

namespace CriticalNS.Rotations

open Chart

theorem flatDist_wrap_le (x y : Vec) : flatDist (wrap x) (wrap y) ≤ dist x y := by
  rw [← flatDist_sub _ _ (wrap y), sub_self, ← wrap_sub, dist_eq_norm, flatDist,
    EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ _
  rw [Pi.zero_apply, dist_zero_right]
  exact QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))

end CriticalNS.Rotations

end Shard_Chart
