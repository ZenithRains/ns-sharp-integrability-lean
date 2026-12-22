module

public import CriticalNS.Correction.BogovskiiDual
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! 三维旋度与线段上的时间原函数。对一般输入明确保留散度项。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory Fourier Hill ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

def crossL : Vec →L[ℝ] Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => LinearMap.toContinuousLinearMap
        { toFun := fun y => crossVec x y
          map_add' := by
            intro y z
            ext i
            simp only [cross_coord,PiLp.add_apply]
            ring
          map_smul' := by
            intro c y
            ext i
            simp only [cross_coord,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
            ring }
      map_add' := by
        intro x y
        ext z i
        change crossVec (x+y) z i = (crossVec x z + crossVec y z) i
        simp only [cross_coord,PiLp.add_apply]
        ring
      map_smul' := by
        intro c x
        ext z i
        change crossVec (c • x) z i = (c • crossVec x z) i
        simp only [cross_coord,PiLp.smul_apply,smul_eq_mul]
        ring }

theorem crossL_apply (x y : Vec) : crossL x y = crossVec x y := rfl

def curlL : (Vec →L[ℝ] Vec) →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => WithLp.toLp 2 fun i =>
        D (axis (i+1)) (i+2) - D (axis (i+2)) (i+1)
      map_add' := by
        intro D E
        ext i
        simp only [add_apply,PiLp.add_apply]
        ring
      map_smul' := by
        intro c D
        ext i
        simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }

theorem curlL_apply (D : Vec →L[ℝ] Vec) (i : Axis) :
    curlL D i = D (axis (i+1)) (i+2) - D (axis (i+2)) (i+1) := rfl

def curl (f : Vec → Vec) (x : Vec) : Vec := curlL (fderiv ℝ f x)

def div (f : Vec → Vec) (x : Vec) := ∑ i, fderiv ℝ f x (axis i) i

theorem curlL_cross (a : Vec) : curlL (crossL a) = (2:ℝ) • a := by
  ext i
  fin_cases i <;> norm_num [curlL_apply,crossL_apply,cross_coord,PiLp.smul_apply,Axis] <;>
    simp only [show (0 : Fin 3)+1=1 by rfl,show (0 : Fin 3)+2=2 by rfl,
      show (1 : Fin 3)+1=2 by rfl,show (1 : Fin 3)+2=0 by rfl,
      show (2 : Fin 3)+1=0 by rfl,show (2 : Fin 3)+2=1 by rfl] <;> ring

theorem curlL_cross_flip (D : Vec →L[ℝ] Vec) (b : Vec) :
    curlL ((crossL.flip b).comp D) =
      D b - (∑ i, D (axis i) i) • b := by
  have he : b = b 0 • axis 0 + b 1 • axis 1 + b 2 • axis 2 := by
    ext i
    fin_cases i <;> norm_num [Axis,PiLp.smul_apply,PiLp.add_apply]
  have hD : D b = b 0 • D (axis 0) + b 1 • D (axis 1) + b 2 • D (axis 2) := by
    conv_lhs => rw [he]
    simp only [map_add,map_smul]
  rw [hD]
  ext i
  fin_cases i <;>
    norm_num [curlL_apply,comp_apply,flip_apply,crossL_apply,cross_coord,PiLp.smul_apply,
      PiLp.sub_apply,PiLp.add_apply,Axis,Fin.sum_univ_three] <;>
    simp only [show (0 : Fin 3)+1=1 by rfl,show (0 : Fin 3)+2=2 by rfl,
      show (1 : Fin 3)+1=2 by rfl,show (1 : Fin 3)+2=0 by rfl,
      show (2 : Fin 3)+1=0 by rfl,show (2 : Fin 3)+2=1 by rfl] <;> ring

variable {φ : Vec → Vec}

theorem fderiv_ray (hφ : ContDiff ℝ ∞ φ) (y u : Vec) (t : ℝ) :
    fderiv ℝ (fun z => ray φ z u t) y =
      t • (crossL (φ ((1-t) • u + t • y)) +
        t • (crossL.flip (y-u)).comp (fderiv ℝ φ ((1-t) • u+t • y))) := by
  let p := (1-t) • u+t • y
  let D := fderiv ℝ φ p
  have hp : HasFDerivAt (fun z => (1-t) • u + t • z) (t • ContinuousLinearMap.id ℝ Vec) y :=
    ((hasFDerivAt_id y).const_smul t).const_add _
  have hf : HasFDerivAt (fun z => φ ((1-t) • u + t • z)) (t • D) y := by
    refine ((hφ.differentiable (by simp) p).hasFDerivAt.comp y hp).congr_fderiv ?_
    ext1 v
    simp only [comp_apply,smul_apply,id_apply,map_smul]
    rfl
  have h := (((crossL.hasFDerivAt.comp y hf).clm_apply
    ((hasFDerivAt_id y).sub_const u)).const_smul t)
  refine (h.congr_fderiv ?_).fderiv
  ext1 v
  simp only [smul_apply,add_apply,comp_apply,Function.comp_apply,flip_apply,id_apply,map_smul]
  rfl

theorem curl_ray (hφ : ContDiff ℝ ∞ φ) (y u : Vec) (t : ℝ) :
    curl (fun z => ray φ z u t) y =
      (2*t) • φ ((1-t) • u+t • y) +
      t^2 • (fderiv ℝ φ ((1-t) • u+t • y) (y-u) - div φ ((1-t) • u+t • y) • (y-u)) := by
  rw [curl,fderiv_ray hφ,map_smul,map_add,map_smul,curlL_cross,curlL_cross_flip]
  unfold div
  module

def Solenoidal (φ : Vec → Vec) : Prop := ∀ x, div φ x = 0

theorem ray_primitive (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y u : Vec) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s^2 • φ ((1-s) • u + s • y)) (curl (fun z => ray φ z u t) y) t := by
  have hp : HasDerivAt (fun s : ℝ => (1-s) • u + s • y) (y-u) t := by
    refine ((((hasDerivAt_id' t).const_sub 1).smul_const u).add
      ((hasDerivAt_id' t).smul_const y)).congr_deriv ?_
    module
  have hf := (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp
  refine (((hasDerivAt_id' t).pow 2).smul hf).congr_deriv ?_
  rw [curl_ray hφ,hdiv,zero_smul,sub_zero]
  simp only [Function.comp_apply]
  norm_num
  module

theorem curl_rayIntegral (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y u : Vec) :
    curl (fun z => rayIntegral φ z u) y = φ y := by
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => ray φ p.1 u p.2) :=
    (contDiff_ray hφ).comp (f := fun p : Vec × ℝ => ((p.1,u),p.2)) (by fun_prop)
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (x₀ := y) (μ := volume)
    (a := 0) (b := 1) (f := fun z => ray φ z u) Filter.univ_mem (h.of_le (by simp)).contDiffOn
  have hc := continuous_partial_fderiv h y
  have ht : Continuous (fun t => curl (fun z => ray φ z u t) y) :=
    curlL.continuous.comp hc
  unfold curl rayIntegral
  rw [hd.fderiv,← curlL.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  change (∫ t in (0:ℝ)..1, curl (fun z => ray φ z u t) y) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ray_primitive hφ hdiv y u t) (ht.intervalIntegrable _ _)]
  simp

theorem curl_curlLift_mass {ρ : Vec → ℝ} {A : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y : Vec) :
    curl (curlLift ρ φ) y = (∫ u, ρ u) • φ y := by
  have h : ContDiff ℝ ∞ (fun p : Vec × Vec => ρ p.2 • rayIntegral φ p.1 p.2) :=
    (hρ.comp contDiff_snd).smul (contDiff_rayIntegral hφ)
  have hC := isCompact_closedBall (0 : Vec) A
  have hd := hasFDerivAt_integral_of_contDiffOn (x₀ := y) (μ := volume)
    (f := fun z u => ρ u • rayIntegral φ z u) Filter.univ_mem hC hC.measure_lt_top.ne
    Subset.rfl (h.of_le (by simp)).contDiffOn
  have hc := continuous_partial_fderiv h y
  have hI : (∫ u in closedBall (0:Vec) A, ρ u) = ∫ u, ρ u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      by_contra hn
      exact hu (hsρ (subset_tsupport _ hn))
  rw [curl,show curlLift ρ φ = _ from funext (curlLift_restrict hsρ φ),hd.fderiv,
    ← curlL.integral_comp_comm (hc.continuousOn.integrableOn_compact hC),
    ← hI,← integral_smul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hU : ContDiff ℝ ∞ (fun z => rayIntegral φ z u) :=
    (contDiff_rayIntegral hφ).comp (f := fun z : Vec => (z,u)) (by fun_prop)
  change curlL (fderiv ℝ (ρ u • (fun z => rayIntegral φ z u)) y) = ρ u • φ y
  rw [((hU.differentiable (by simp) y).hasFDerivAt.const_smul (ρ u)).fderiv,map_smul]
  exact congrArg (fun v => ρ u • v) (curl_rayIntegral hφ hdiv y u)

theorem curl_curlLift {R : ℝ} (hR : 0 < R)
    (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y : Vec) :
    curl (curlLift (density hR) φ) y = φ y := by
  rw [curl_curlLift_mass (density_smooth hR) (density_tsupport hR).subset hφ hdiv,
    density_unit,one_smul]

end CriticalNS.Bogovskii
