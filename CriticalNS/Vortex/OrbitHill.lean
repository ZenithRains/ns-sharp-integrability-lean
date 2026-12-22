module

public import CriticalNS.Vortex.HillPeriodic
import Mathlib.Tactic.Ring

/-!
# Hill 涡及其周期化的旋转等变性

单位涡与平滑步骤允许欧氏正交变换。周期化还要求整数晶格不变。
先在任意提升上重排格点和，再回到环面，避免在半开立方体边界选取代表。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open Rotations MeasureTheory
open scoped RealInnerProductSpace

namespace Hill

theorem input_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x : Vec) :
    input (O ξ) (O x) = O (input ξ x) := by
  simp [input, k, cut]

theorem V_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x : Vec) :
    V (O ξ) (O x) = O (V ξ x) := by
  simp [V, a, b, cut, R, z, O.inner_map_map]

theorem pot_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x : Vec) :
    pot (O ξ) (O x) = pot ξ x := by
  simp [pot, k, a, cut, R, z, O.inner_map_map]

theorem q_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x : Vec) :
    q (O ξ) (O x) = q ξ x := by
  simp [q, V_isometry, k, cut, s, z, O.inner_map_map]

theorem dV_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x h : Vec) :
    dV (O ξ) (O x) (O h) = O (dV ξ x h) := by
  simp [dV, dk, db, b, R, z, O.inner_map_map]

theorem dq_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x h : Vec) :
    dq (O ξ) (O x) (O h) = dq ξ x h := by
  simp [dq, V_isometry, dV_isometry, dk, s, z, k, cut, O.inner_map_map]

private theorem axis_sign (g : Gamma) (i j : Axis) :
    ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * axis (g.perm i) (g.perm j) = axis i j := by
  by_cases hij : i = j
  · subst j
    rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [h]
  · simp [hij]

theorem flux_rotate (g : Gamma) (ξ x : Vec) (i j : Axis) :
    flux (rotate g ξ) i j (rotate g x) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * flux ξ (g.perm i) (g.perm j) x := by
  simp only [flux, input_isometry, V_isometry, q_isometry, rotate_apply]
  rw [← axis_sign g i j]
  ring

theorem dflux_rotate (g : Gamma) (ξ x h : Vec) (i j : Axis) :
    dflux (rotate g ξ) i j (rotate g x) (rotate g h) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * dflux ξ (g.perm i) (g.perm j) x h := by
  simp only [dflux, dV_isometry, V_isometry, dq_isometry, rotate_apply,
    rotate_inner, dk, LinearIsometryEquiv.norm_map]
  rw [← axis_sign g i j]
  ring

/-- 卷积的变量同时旋转。R 可取向量作用、标量恒等映射或张量作用。 -/
theorem average_covariant {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (O : Vec ≃ₗᵢ[ℝ] Vec) (R : F ≃L[ℝ] G) (K : Kernel)
    (hK : ∀ y, K.normed volume (O y) = K.normed volume y)
    {f : Vec → F} {f' : Vec → G} (hf : ∀ y, f' (O y) = R (f y)) (x : Vec) :
    average K f' (O x) = R (average K f x) := by
  rw [average_eq, average_eq,
    ← O.measurePreserving.integral_comp O.toMeasurableEquiv.measurableEmbedding
      (fun y => K.normed volume y • f' (O x - y)),
    ← R.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards with y
  rw [hK, ← map_sub, hf, map_smul]

end Hill

namespace Rotations

/-- 矩阵的旋转作用与两个输出坐标上的符号一致。 -/
theorem conjugate_apply (g : Gamma) (M : Matrix Axis Axis ℝ) (i j : Axis) :
    (matrix g * M * (matrix g).transpose) i j =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * M (g.perm i) (g.perm j) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, matrix_apply]
  ring

theorem conjugate_outer (g : Gamma) (u v : Vec) :
    matrix g * Matrix.of (fun i j => u i * v j) * (matrix g).transpose =
      Matrix.of (fun i j => rotate g u i * rotate g v j) := by
  ext i j
  simp only [conjugate_apply, Matrix.of_apply, rotate_apply]
  ring

theorem conjugate_flux (g : Gamma) (ξ x : Vec) :
    matrix g * Matrix.of (fun i j => Hill.flux ξ i j x) * (matrix g).transpose =
      Matrix.of (fun i j => Hill.flux (rotate g ξ) i j (rotate g x)) := by
  ext i j
  simp only [conjugate_apply, Matrix.of_apply, Hill.flux_rotate]

end Rotations

namespace Chart

theorem lattice_act (g : Gamma) (k : Index) : lattice (act g k) = rotate g (lattice k) :=
  frequency_act g k

theorem wrap_rotate (g : Gamma) (x : Vec) : wrap (rotate g x) = act g (wrap x) :=
  project_act g x.ofLp

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Vec → F} {f' : Vec → G}

theorem period_hasSum_iff (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (x : Vec) (v : F) :
    HasSum (fun k : Index => f' (rotate g x + lattice k)) (R v) ↔
      HasSum (fun k : Index => f (x + lattice k)) v := by
  rw [← (actEquiv (A := ℤ) g).toEquiv.hasSum_iff]
  change HasSum (fun k : Index => f' (rotate g x + lattice (act g k))) (R v) ↔ _
  simp_rw [lattice_act, ← map_add, hf]
  exact R.hasSum'

theorem period_summable_iff (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (x : Vec) :
    Summable (fun k : Index => f' (rotate g x + lattice k)) ↔
      Summable (fun k : Index => f (x + lattice k)) := by
  rw [← (actEquiv (A := ℤ) g).toEquiv.summable_iff]
  change Summable (fun k : Index => f' (rotate g x + lattice (act g k))) ↔ _
  simp_rw [lattice_act, ← map_add, hf]
  exact R.summable

theorem periodSum_rotate (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (x : Vec) :
    periodSum f' (rotate g x) = R (periodSum f x) := by
  unfold periodSum
  rw [← (actEquiv (A := ℤ) g).toEquiv.tsum_eq (fun k => f' (rotate g x + lattice k)),
    R.map_tsum]
  refine tsum_congr fun k => ?_
  change f' (rotate g x + lattice (act g k)) = _
  rw [lattice_act, ← map_add, hf]

theorem period_rotate (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (p : Torus) :
    period f' (act g p) = R (period f p) := by
  obtain ⟨x, rfl⟩ : ∃ x, wrap x = p := ⟨rep p, wrap_rep p⟩
  rw [← wrap_rotate, period_wrap, period_wrap, periodSum_rotate g R hf]

theorem scaled_rotate (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (a : ℝ) (x : Vec) :
    scaled a f' (rotate g x) = R (scaled a f x) := by
  rw [scaled, scaled, ← map_smul, hf]

theorem averaged_rotate (g : Gamma) (R : F ≃L[ℝ] G) (a : ℝ) (K : Hill.Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (p : Torus) :
    averaged a K f' (act g p) = R (averaged a K f p) :=
  period_rotate g R (scaled_rotate g R
    (Hill.average_covariant (rotate g) R K hK hf) a) p

end Chart


namespace Hill

theorem average_input_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (K : Kernel)
    (hK : ∀ y, K.normed volume (O y) = K.normed volume y) (ξ x : Vec) :
    average K (input (O ξ)) (O x) = O (average K (input ξ) x) :=
  average_covariant O O.toContinuousLinearEquiv K hK (input_isometry O ξ) x

theorem average_V_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (K : Kernel)
    (hK : ∀ y, K.normed volume (O y) = K.normed volume y) (ξ x : Vec) :
    average K (V (O ξ)) (O x) = O (average K (V ξ) x) :=
  average_covariant O O.toContinuousLinearEquiv K hK (V_isometry O ξ) x

theorem average_q_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (K : Kernel)
    (hK : ∀ y, K.normed volume (O y) = K.normed volume y) (ξ x : Vec) :
    average K (q (O ξ)) (O x) = average K (q ξ) x :=
  average_covariant O (ContinuousLinearEquiv.refl ℝ ℝ) K hK (q_isometry O ξ) x

end Hill

namespace Chart

theorem averaged_rotate_factor (g : Gamma) (a : ℝ) (K : Hill.Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    {f f' : Vec → ℝ} {c : ℝ} (hf : ∀ y, f' (rotate g y) = c * f y) (p : Torus) :
    averaged a K f' (act g p) = c * averaged a K f p := by
  have h : ∀ y, f' (rotate g y) =
      ContinuousLinearEquiv.refl ℝ ℝ (f y * c) := by
    intro y
    rw [hf, mul_comm]
    rfl
  have he := averaged_rotate (f := fun y => f y * c) g (ContinuousLinearEquiv.refl ℝ ℝ)
    a K hK h p
  rw [averaged_mul_const] at he
  exact he.trans (mul_comm _ _)

theorem averaged_flux_rotate (g : Gamma) (a : ℝ) (K : Hill.Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    (ξ : Vec) (i j : Axis) (p : Torus) :
    averaged a K (Hill.flux (rotate g ξ) i j) (act g p) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) *
        averaged a K (Hill.flux ξ (g.perm i) (g.perm j)) p :=
  averaged_rotate_factor g a K hK (fun y => Hill.flux_rotate g ξ y i j) p

end Chart

namespace Rotations

open Fourier

theorem push_eq_of_rotate {u v : Slice} (g : Gamma)
    (h : ∀ x, v (act g x) = rotate g (u x)) : push g u = v := by
  funext x
  rw [push, ← h, act_act_inv]

theorem push_translated (g : Gamma) (u : Slice) (p : Torus) (A : ℝ) :
    push g (fun x => A • u (x - p)) = fun x => A • push g u (x - act g p) := by
  funext x
  simp only [push, act_sub, act_inv_act, map_smul]

/-- 旋转方向和中心后按全部 24 个副本求和。 -/
def pulseOrbit (u : Vec → Slice) (ξ : Vec) (p : Torus) (A : ℝ) : Slice :=
  fun x => ∑ g, A • u (rotate g ξ) (x - act g p)

theorem pulseOrbit_eq {u : Vec → Slice} {ξ : Vec} (hu : ∀ g, push g (u ξ) = u (rotate g ξ))
    (p : Torus) (A : ℝ) : pulseOrbit u ξ p A = orbit (fun x => A • u ξ (x - p)) := by
  funext x
  simp only [pulseOrbit, orbit, push_translated, hu]

theorem pulseOrbit_equivariant {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) (p : Torus) (A : ℝ) :
    Equivariant (pulseOrbit u ξ p A) := by
  rw [pulseOrbit_eq hu]
  exact orbit_equivariant _

theorem pulseOrbit_leray {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) (hs : SmoothSlice (u ξ))
    (p : Torus) (A : ℝ) :
    leray (pulseOrbit u ξ p A) = pulseOrbit (fun η => leray (u η)) ξ p A := by
  have ht : SmoothSlice (fun x => u ξ (x + -p)) := fun i => smooth_translate (hs i) (-p)
  have hp (g : Gamma) : push g (leray (u ξ)) = leray (u (rotate g ξ)) := by
    rw [← leray_push hs, hu]
  rw [pulseOrbit_eq hu, pulseOrbit_eq (u := fun η => leray (u η)) hp]
  simp only [sub_eq_add_neg]
  change leray (orbit (A • fun x => u ξ (x + -p))) =
    orbit (A • fun x => leray (u ξ) (x + -p))
  rw [leray_orbit (ht.smul A), leray_smul ht, leray_translate hs]

theorem pulseOrbit_smooth {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) (hs : SmoothSlice (u ξ))
    (p : Torus) (A : ℝ) : SmoothSlice (pulseOrbit u ξ p A) := by
  rw [pulseOrbit_eq hu]
  simp only [sub_eq_add_neg]
  have ht : SmoothSlice (fun x => u ξ (x + -p)) := fun i => smooth_translate (hs i) (-p)
  exact smooth_orbit (ht.smul A)

theorem pulseOrbit_zero {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) {r : ℝ}
    (hs : ∀ x, r ≤ flatDist x 0 → u ξ x = 0) (p : Torus) (A : ℝ) {x : Torus}
    (hx : flatDist p 0 + r ≤ flatDist x 0) : pulseOrbit u ξ p A x = 0 := by
  rw [pulseOrbit_eq hu, orbit]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [push, hs, smul_zero, map_zero]
  have h := flatDist_triangle (act g⁻¹ x) p 0
  have he : flatDist (act g⁻¹ x) 0 = flatDist x 0 := by
    simpa only [act_zero] using flatDist_act g⁻¹ x 0
  have hdist : flatDist (act g⁻¹ x - p) 0 = flatDist (act g⁻¹ x) p := by
    simpa only [sub_self] using flatDist_sub (act g⁻¹ x) p p
  linarith

theorem pulseOrbit_curlOff {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) (hs : SmoothSlice (u ξ)) {r : ℝ}
    (hz : ∀ x, r ≤ flatDist x 0 → u ξ x = 0) (p : Torus) (A : ℝ) :
    CurlOff {x | flatDist x 0 ≤ flatDist p 0 + r}
      (pulseOrbit (fun η => leray (u η)) ξ p A) := by
  rw [← pulseOrbit_leray hu hs, curlOff_leray_iff (pulseOrbit_smooth hu hs p A)]
  exact curlOff_of_compact fun _ hx => pulseOrbit_zero hu hz p A (le_of_not_ge hx)

end Rotations

namespace Hill

open Chart Fourier

variable {a : ℝ} {K : Kernel}

theorem periodInput_rotate (g : Gamma) (a : ℝ) (K : Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) (p : Torus) :
    periodInput a K (rotate g ξ) (act g p) = rotate g (periodInput a K ξ p) :=
  averaged_rotate g (rotate g).toContinuousLinearEquiv a K hK (input_isometry (rotate g) ξ) p

theorem periodInput_push (g : Gamma) (a : ℝ) (K : Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) :
    push g (periodInput a K ξ) = periodInput a K (rotate g ξ) :=
  push_eq_of_rotate g (periodInput_rotate g a K hK ξ)

theorem periodVelocity_push (g : Gamma) (ha : 0 < a) (hs : a * K.rOut < 1 / 2)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) :
    push g (periodVelocity a K ξ) = periodVelocity a K (rotate g ξ) := by
  rw [periodVelocity, ← leray_push (smooth_periodInput ha hs ξ), periodInput_push g a K hK]
  rfl

theorem periodVelocity_rotate (g : Gamma) (ha : 0 < a) (hs : a * K.rOut < 1 / 2)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) (p : Torus) :
    periodVelocity a K (rotate g ξ) (act g p) = rotate g (periodVelocity a K ξ p) := by
  rw [← periodVelocity_push g ha hs hK, push, act_inv_act]

theorem periodPressure_rotate (g : Gamma) (a : ℝ) (K : Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) (p : Torus) :
    periodPressure a K (rotate g ξ) (act g p) = periodPressure a K ξ p :=
  averaged_rotate g (ContinuousLinearEquiv.refl ℝ ℝ) a K hK (q_isometry (rotate g) ξ) p

theorem periodTensor_rotate (g : Gamma) (a : ℝ) (K : Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    (ξ : Vec) (i j : Axis) (p : Torus) :
    periodTensor a K (rotate g ξ) i j (act g p) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * periodTensor a K ξ (g.perm i) (g.perm j) p := by
  apply averaged_rotate_factor g a K hK
  intro y
  rw [V_isometry, rotate_apply, rotate_apply]
  ring

theorem periodError_rotate (g : Gamma) (ha : 0 < a) (hs : a * K.rOut < 1 / 2)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    (ξ : Vec) (i j : Axis) (p : Torus) :
    periodError a K (rotate g ξ) i j (act g p) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * periodError a K ξ (g.perm i) (g.perm j) p := by
  simp only [periodError, Pi.sub_apply, squareTensor, periodVelocity_rotate g ha hs hK,
    periodTensor_rotate g a K hK, rotate_apply]
  ring

variable {ε : ℝ}

/-- 显式径向核给出全部旋转副本所需的同一平滑。 -/
theorem bump_periodInput_push (hε : 0 < ε) (a : ℝ) (ξ : Vec) (g : Gamma) :
    push g (periodInput a (bump hε) ξ) = periodInput a (bump hε) (rotate g ξ) :=
  periodInput_push g a (bump hε) (bump_normed_isometry hε (rotate g)) ξ

theorem bump_periodVelocity_push (hε : 0 < ε) (ha : 0 < a) (hs : a * ε < 1 / 2)
    (ξ : Vec) (g : Gamma) :
    push g (periodVelocity a (bump hε) ξ) = periodVelocity a (bump hε) (rotate g ξ) :=
  periodVelocity_push (K := bump hε) g ha hs (bump_normed_isometry hε (rotate g)) ξ

theorem input_orbit_equivariant (hε : 0 < ε) (a : ℝ) (ξ : Vec) (p : Torus) (A : ℝ) :
    Equivariant (pulseOrbit (periodInput a (bump hε)) ξ p A) :=
  pulseOrbit_equivariant (bump_periodInput_push hε a ξ) p A

theorem velocity_orbit_equivariant (hε : 0 < ε) (ha : 0 < a) (hs : a * ε < 1 / 2)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    Equivariant (pulseOrbit (periodVelocity a (bump hε)) ξ p A) :=
  pulseOrbit_equivariant (bump_periodVelocity_push hε ha hs ξ) p A

theorem leray_input_orbit (hε : 0 < ε) (ha : 0 < a) (hs : a * ε < 1 / 2)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    leray (pulseOrbit (periodInput a (bump hε)) ξ p A) =
      pulseOrbit (periodVelocity a (bump hε)) ξ p A :=
  pulseOrbit_leray (bump_periodInput_push hε a ξ)
    (smooth_periodInput (K := bump hε) ha hs ξ) p A

theorem input_orbit_zero (hε : 0 < ε) (ha : 0 < a) (ξ : Vec) (p : Torus) (A : ℝ)
    {x : Torus} (hx : flatDist p 0 + a * (1 + ε) ≤ flatDist x 0) :
    pulseOrbit (periodInput a (bump hε)) ξ p A x = 0 :=
  pulseOrbit_zero (bump_periodInput_push hε a ξ) (r := a * (1 + ε))
    (fun _ hy => periodInput_zero ha (bump hε) ξ hy) p A hx

theorem velocity_orbit_curlOff (hε : 0 < ε) (ha : 0 < a) (hs : a * ε < 1 / 2)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    CurlOff {x | flatDist x 0 ≤ flatDist p 0 + a * (1 + ε)}
      (pulseOrbit (periodVelocity a (bump hε)) ξ p A) :=
  pulseOrbit_curlOff (bump_periodInput_push hε a ξ)
    (smooth_periodInput (K := bump hε) ha hs ξ) (r := a * (1 + ε))
    (fun _ hy => periodInput_zero ha (bump hε) ξ hy) p A

end Hill

end CriticalNS
