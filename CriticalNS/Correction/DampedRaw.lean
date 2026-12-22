module

public import CriticalNS.Correction.DampedTest
public import CriticalNS.Correction.DampedIntegral
public import CriticalNS.Correction.OrbitImpulse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 投影之前的逐时脉冲

在所有向量场上保留原子作用及其总变差界。限制到光滑零均值无散场后，
积分恰为供选择使用的残差。叠加与整轨道变换均可在限制之前完成。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme CriticalNS.Rotations Pulse Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Real NNReal

abbrev RawForce := Slice →ₗ[ℝ] ℝ

def projectForce (U : RawForce) : Residual := U.comp projectedTests.subtype

def rawPush (g : Gamma) (U : RawForce) : RawForce where
  toFun f := U (push g⁻¹ f)
  map_add' f h := by
    rw [show push g⁻¹ (f+h) = push g⁻¹ f + push g⁻¹ h by
      funext x; simp [push,map_add],map_add]
  map_smul' c f := by
    rw [show push g⁻¹ (c • f) = c • push g⁻¹ f by
      funext x; simp [push,map_smul],map_smul]
    rfl

def rawOrbit (U : RawForce) : RawForce := ∑ g, rawPush g U

theorem projectForce_apply (U : RawForce) (φ : SpatialTest) : projectForce U φ = U φ.val := rfl

theorem projectForce_push (g : Gamma) (U : RawForce) :
    projectForce (rawPush g U) = pushResidual g (projectForce U) := rfl

theorem projectForce_orbit (U : RawForce) :
    projectForce (rawOrbit U) = residualOrbit (projectForce U) := by
  ext φ
  rw [projectForce_apply,rawOrbit,LinearMap.sum_apply,residualOrbit_apply,LinearMap.sum_apply]
  rfl

theorem rawOrbit_apply (U : RawForce) (f : Slice) :
    rawOrbit U f = ∑ g : Gamma, U (push g⁻¹ f) := by
  rw [rawOrbit, LinearMap.sum_apply]
  rfl

structure RawImpulse (a b K : ℝ) (U : ℝ → RawForce) (q : Residual) : Prop where
  nonneg : 0 ≤ K
  supported : ∀ t ∉ Ioc a b, U t = 0
  mass : ∀ t (f : Slice), (∀ x, ‖f x‖ ≤ 1) → |U t f| ≤ K
  integrable : ∀ φ : SpatialTest, Integrable (fun t => U t φ.val)
  moment : ∀ φ : SpatialTest, (∫ t in Ioc a b, U t φ.val) = q φ

variable {a b K M : ℝ} {U V : ℝ → RawForce} {q p : Residual}

namespace RawImpulse

theorem force (h : RawImpulse a b K U q) (t : ℝ) :
    forceNorm (projectForce (U t)) ≤ ENNReal.ofReal K :=
  (forceNorm_le_iff h.nonneg).mpr fun φ hφ => h.mass t φ.val hφ

theorem source (h : RawImpulse a b K U q) (S : Finset Freq) :
    BandSource S a b K (fun t => projectForce (U t)) := by
  refine ⟨h.nonneg,fun φ _ => (h.integrable φ).aestronglyMeasurable,
    Eventually.of_forall h.force, Eventually.of_forall fun t ht => ?_⟩
  rw [h.supported t ht]
  rfl

theorem zero (a b : ℝ) (hK : 0 ≤ K) :
    RawImpulse a b K (fun _ => 0) 0 := by
  refine ⟨hK,fun _ _ => rfl,fun _ _ _ => ?_,fun _ => ?_,fun _ => ?_⟩ <;> simp [hK]

theorem mono (h : RawImpulse a b K U q) (hm : K ≤ M) : RawImpulse a b M U q :=
  ⟨h.nonneg.trans hm,h.supported,fun t f hf => (h.mass t f hf).trans hm,h.integrable,h.moment⟩

theorem add (h : RawImpulse a b K U q) (g : RawImpulse a b M V p) :
    RawImpulse a b (K+M) (fun t => U t + V t) (q+p) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,fun t ht => ?_,fun t f hf => ?_,fun φ => ?_,fun φ => ?_⟩
  · rw [h.supported t ht,g.supported t ht,add_zero]
  · exact (abs_add_le _ _).trans (add_le_add (h.mass t f hf) (g.mass t f hf))
  · exact (h.integrable φ).add (g.integrable φ)
  · simp only [LinearMap.add_apply]
    rw [integral_add (h.integrable φ).integrableOn (g.integrable φ).integrableOn,h.moment,g.moment]

theorem orbit (h : RawImpulse a b K U q) :
    RawImpulse a b (24*K) (fun t => rawOrbit (U t)) (residualOrbit q) := by
  have hm (g : Gamma) (φ : SpatialTest) :
      Integrable (fun t => U t (push g⁻¹ φ.val)) := h.integrable (pushTest g⁻¹ φ)
  refine ⟨mul_nonneg (by norm_num) h.nonneg,fun t ht => ?_,fun t f hf => ?_,
    fun φ => ?_,fun φ => ?_⟩
  · rw [h.supported t ht]
    ext f
    simp [rawOrbit_apply]
  · rw [rawOrbit_apply]
    have hb (g : Gamma) : |U t (push g⁻¹ f)| ≤ K := h.mass t _ fun x => by
      rw [push, LinearIsometryEquiv.norm_map]
      exact hf _
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun g _ => hb g)).trans_eq ?_)
    simp
  · simp only [rawOrbit_apply]
    exact integrable_finsetSum _ fun g _ => hm g φ
  · simp only [rawOrbit_apply,residualOrbit_apply,LinearMap.sum_apply]
    rw [integral_finsetSum _ fun g _ => (hm g φ).integrableOn]
    exact Finset.sum_congr rfl fun g _ => h.moment (pushTest g⁻¹ φ)

end RawImpulse

def forceAt (z : Torus) (c : Vec) : RawForce where
  toFun f := ⟪c,f z⟫
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := real_inner_smul_right _ _ _

def pointImpulse (a b D r : ℝ) (y : Torus) (ξ : Vec) (X : ℝ → Vec) (A : ℝ → ℝ)
    (t : ℝ) : RawForce :=
  if t ∈ Ioc a b then
    (2*π*r^3*deriv A t) • forceAt (y + scaledWrap D⁻¹ (X t)) ξ
  else 0

variable {D r : ℝ} {ξ : Vec} {X : ℝ → Vec} {A : ℝ → ℝ}

theorem pointImpulse_apply (a b D r : ℝ) (y : Torus) (ξ : Vec)
    (X : ℝ → Vec) (A : ℝ → ℝ) (φ : SpatialTest) :
    (fun t => pointImpulse a b D r y ξ X A t φ.val) =
      (Ioc a b).indicator (fun t => 2*π*r^3 * (deriv A t * probe D y ξ φ (X t))) := by
  funext t
  by_cases ht : t ∈ Ioc a b <;>
    simp [pointImpulse,ht,probe,forceAt,mul_assoc]

theorem pointImpulse_mass (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) (y : Torus)
    (ht : t ∈ Ioc a b) (f : Slice) (hf : ∀ x, ‖f x‖ ≤ 1) :
    |pointImpulse a b D r y ξ X A t f| ≤ 2*π * (r^3 * |deriv A t|) := by
  rw [pointImpulse,ite_eq_left ht,LinearMap.smul_apply,smul_eq_mul,abs_mul,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π*r^3)]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans_eq (by ring)
  change |⟪ξ,f _⟫| ≤ 1
  exact (abs_real_inner_le_norm _ _).trans (by rw [hξ,one_mul]; exact hf _)

theorem pointImpulse_moment (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (D r : ℝ) (y : Torus) (φ : SpatialTest) :
    (∫ t in Ioc a b, pointImpulse a b D r y ξ X A t φ.val) =
      windowImpulse hab hX hA D r y φ := by
  rw [pointImpulse_apply, setIntegral_indicator measurableSet_Ioc, inter_self, integral_const_mul]
  rfl

theorem pointImpulse_raw (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1)
    (hK : 0 ≤ K) (hd : ∀ t ∈ Ioc a b, r^3 * |deriv A t| ≤ K) (D : ℝ) (y : Torus) :
    RawImpulse a b (2*π*K) (pointImpulse a b D r y ξ X A) (windowImpulse hab hX hA D r y) := by
  refine ⟨by positivity,fun t ht => by rw [pointImpulse,ite_eq_right ht],fun t f hf => ?_,
    fun φ => ?_,pointImpulse_moment hab hX hA D r y⟩
  · by_cases ht : t ∈ Ioc a b
    · exact (pointImpulse_mass hr hξ y ht f hf).trans
        (mul_le_mul_of_nonneg_left (hd t ht) (by positivity))
    rw [pointImpulse,ite_eq_right ht,LinearMap.zero_apply,abs_zero]
    positivity
  · rw [pointImpulse_apply]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      ((probe_integrable hab hX hA D y φ).const_mul _)

theorem pointImpulse_lipschitz (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1)
    {K : ℝ≥0} (hl : LipschitzWith K A) (D : ℝ) (y : Torus) :
    RawImpulse a b (2*π*(r^3*K)) (pointImpulse a b D r y ξ X A)
      (windowImpulse hab hX hA D r y) := by
  refine pointImpulse_raw hab hX hA hr hξ (by positivity) (fun t _ => ?_) D y
  rw [← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hl) (by positivity)

theorem rawOrbit_const (U : RawForce) (z : Vec) : rawOrbit U (fun _ => z) = 0 := by
  have he : (∑ g : Gamma, push g⁻¹ (fun _ => z)) = 0 := by
    funext x
    rw [Finset.sum_apply]
    change (∑ g : Gamma, rotate g⁻¹ z) = 0
    exact (Equiv.sum_comp (Equiv.inv Gamma) (fun g => rotate g z)).trans (sum_rotate z)
  rw [rawOrbit_apply,← map_sum, he, map_zero]

theorem rawOrbit_equivariant (U : RawForce) (g : Gamma) : rawPush g (rawOrbit U) = rawOrbit U := by
  ext f
  change rawOrbit U (push g⁻¹ f) = rawOrbit U f
  rw [rawOrbit_apply,rawOrbit_apply]
  simp_rw [← push_mul,← mul_inv_rev]
  exact sum_mul_left g (fun h => U (push h⁻¹ f))

theorem rawPush_pointImpulse (g : Gamma) (a b D r : ℝ) (y : Torus)
    (ξ : Vec) (X : ℝ → Vec) (A : ℝ → ℝ) (t : ℝ) :
    rawPush g (pointImpulse a b D r y ξ X A t) =
      pointImpulse a b D r (act g y) (rotate g ξ) (fun u => rotate g (X u)) A t := by
  ext f
  change pointImpulse a b D r y ξ X A t (push g⁻¹ f) = _
  by_cases ht : t ∈ Ioc a b
  · simp only [pointImpulse,ite_eq_left ht,LinearMap.smul_apply,forceAt,
      LinearMap.coe_mk,AddHom.coe_mk,push,inv_inv,scaledWrap_rotate,act_add]
    rw [← rotate_inner g ξ,rotate_inv,LinearIsometryEquiv.apply_symm_apply]
  simp [pointImpulse,ht]

end CriticalNS.Damped
