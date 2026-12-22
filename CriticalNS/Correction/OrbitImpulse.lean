module

public import CriticalNS.Correction.OrbitOptions
public import CriticalNS.Correction.RotatedMeasures
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旋转同时作用于初始位置、方向及整个理想轨道。两种对偶代价分别相加。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Directions
open scoped ENNReal RealInnerProductSpace

theorem windowImpulse_push {a b : ℝ} {A : ℝ → ℝ} {ξ : Vec} {X : ℝ → Vec}
    (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (D r : ℝ) (y : Torus) (g : Gamma) :
    pushResidual g (windowImpulse hab hX hA D r y) =
      windowImpulse hab (hX.rotated g) hA D r (act g y) := by
  ext φ
  rw [pushResidual_apply]
  simp only [windowImpulse, LinearMap.coe_mk, AddHom.coe_mk, probe, pushTest_apply,
    push, inv_inv, scaledWrap_rotate, ← act_add]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← rotate_inner g ξ,rotate_inv,LinearIsometryEquiv.apply_symm_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : SpatialTest →ₗ[ℝ] E} {F G : Residual} {x y : ℝ}

theorem dual_add (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : dualSize J F ≤ ENNReal.ofReal x) (hg : dualSize J G ≤ ENNReal.ofReal y) :
    dualSize J (F+G) ≤ ENNReal.ofReal (x+y) := by
  refine (dualSize_le_iff (add_nonneg hx hy)).mpr fun φ hφ => ?_
  rw [LinearMap.add_apply]
  exact (abs_add_le _ _).trans (add_le_add
    ((dualSize_le_iff hx).mp hf φ hφ) ((dualSize_le_iff hy).mp hg φ hφ))

theorem dual_sub (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : dualSize J F ≤ ENNReal.ofReal x) (hg : dualSize J G ≤ ENNReal.ofReal y) :
    dualSize J (F-G) ≤ ENNReal.ofReal (x+y) := by
  refine (dualSize_le_iff (add_nonneg hx hy)).mpr fun φ hφ => ?_
  rw [LinearMap.sub_apply]
  exact (abs_sub _ _).trans (add_le_add
    ((dualSize_le_iff hx).mp hf φ hφ) ((dualSize_le_iff hy).mp hg φ hφ))

theorem dual_orbit (hx : 0 ≤ x) (hf : dualSize J F ≤ ENNReal.ofReal x)
    (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1) :
    dualSize J (residualOrbit F) ≤ ENNReal.ofReal (24*x) := by
  refine (dualSize_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [residualOrbit_apply, LinearMap.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun g _ => (dualSize_le_iff hx).mp hf _ (hJ g⁻¹ φ hφ))).trans_eq ?_)
  simp

variable {ι : Type*} {A : Unit ⊕ ι → ℝ → ℝ} {D γ Q R τ a b : ℝ} {d : ι → ℝ}

def forcePrice (γ τ R a b : ℝ) (f : ℝ → ℝ) :=
  24 * (2*π*γ*τ*primaryVariation + 2*π*R^3 * ∫ t in Ioc a b, |deriv f t|)

def stressPrice (γ Q τ R a b : ℝ) (f : ℝ → ℝ) :=
  24 * (2*π*γ*travel Q*τ*c₂ + 2*π*R^3 * ∫ t in Ioc a b, f t ^ 2)

theorem option_bounds (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)
    (hD : 0 < D) (hg : 0 < γ) (Q : ℝ) (ht : 0 < τ) (hR : 0 ≤ R)
    (hd : ∀ b, 0 < d b) (o : OptionSpace ι) :
    forceNorm (orbitOption hab hA hac D γ Q τ R d o) ≤
      ENNReal.ofReal (forcePrice γ τ R a b (A (kind o.1))) ∧
    stressNorm D (orbitOption hab hA hac D γ Q τ R d o) ≤
      ENNReal.ofReal (stressPrice γ Q τ R a b (A (kind o.1))) := by
  have ht' := travel_pos Q
  have hp := primaryVariation_nonneg
  have hc := c₂_pos
  have hx := idealPath_motion (a := a) (b := b) (hA (kind o.1)).continuousOn 0 o.2.val
  obtain ⟨hf,hs⟩ := primary_bounds hD hg ht Q hd o.1
  have hf' := windowImpulse_force_le hab hx (hac _) hR (vector_norm o.2) D 0
  have hs' := windowImpulse_stress_le hab hx (hac _) (ha _) (hb _) hD hR (vector_norm o.2) 0
  have hV : 0 ≤ ∫ t in Ioc a b, |deriv (A (kind o.1)) t| := integral_nonneg fun _ => abs_nonneg _
  have hM : 0 ≤ ∫ t in Ioc a b, A (kind o.1) t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  exact ⟨dual_orbit (by positivity) (dual_add (by positivity) (by positivity) hf hf')
    forceTest_push_le, dual_orbit (by positivity) (dual_add (by positivity) (by positivity)
      hs hs') (stressTest_push_le D)⟩


end CriticalNS.Scheme
