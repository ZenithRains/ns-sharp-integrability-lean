module

public import CriticalNS.Vortex.BogovskiiCurlAdj
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Ring

/-! 用向量叉积表达转置的被积函数。分量估计与转置关系共用同一方向约定。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory Fourier
open scoped ContDiff RealInnerProductSpace Matrix

variable {ρ : Vec → ℝ} {f : Vec → Vec} {A B : ℝ}

theorem cross_coord (x y : Vec) (i : Axis) :
    crossVec x y i = x (i+1) * y (i+2) - x (i+2) * y (i+1) :=
  cross_apply_cyclic _ _ _

theorem contDiff_cross : ContDiff ℝ ∞ (fun p : Vec × Vec => crossVec p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have h₁ (j : Axis) : ContDiff ℝ ∞ (fun p : Vec × Vec => p.1 j) :=
    (contDiff_piLp 2).mp contDiff_fst j
  have h₂ (j : Axis) : ContDiff ℝ ∞ (fun p : Vec × Vec => p.2 j) :=
    (contDiff_piLp 2).mp contDiff_snd j
  simp_rw [cross_coord]
  exact ((h₁ _).mul (h₂ _)).sub ((h₁ _).mul (h₂ _))

theorem cross_pairing (a b y u : Vec) :
    ⟪a, crossVec b (u-y)⟫ = ⟪b, crossVec a (y-u)⟫ := by
  simp [PiLp.inner_apply, Axis, Fin.sum_univ_three, crossVec, crossProduct]
  ring

def curlFiber (ρ : Vec → ℝ) (f : Vec → Vec) (t : ℝ) (x z : Vec) :=
  ρ (x+t • z) • crossVec (f (x+(t-1) • z)) z

def curlSlab (ρ : Vec → ℝ) (f : Vec → Vec) (t : ℝ) (x : Vec) :=
  ∫ z, curlFiber ρ f t x z

theorem integrable_curlFiber (hρ : Continuous ρ) (hf : Continuous f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (t : ℝ) (x : Vec) : Integrable (curlFiber ρ f t x) := by
  have hc : Continuous (curlFiber ρ f t x) :=
    (hρ.comp (continuous_const.add (continuous_id.const_smul t))).smul
      (contDiff_cross.continuous.comp
        ((hf.comp (continuous_const.add (continuous_id.const_smul (t-1)))).prodMk continuous_id))
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 (A+B)) ?_)
  intro z hz
  ext i
  have h := fun j => fiber_eq_zero hsρ ((tsupport_coord f j).trans hsf)
    (id : Vec → Vec) t x z hz
  have h₁ := congrArg (fun q : Vec => q (i+2)) (h (i+1))
  have h₂ := congrArg (fun q : Vec => q (i+1)) (h (i+2))
  simp only [fiber,id_eq,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply] at h₁ h₂
  simp only [curlFiber,PiLp.smul_apply,smul_eq_mul,cross_coord,PiLp.zero_apply,
    mul_sub,← mul_assoc,h₁,h₂,sub_zero]

theorem curlSlab_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (t : ℝ) (x : Vec) (i : Axis) :
    curlSlab ρ f t x i =
      slab ρ (fun y => f y (i+1)) id t x (i+2) -
      slab ρ (fun y => f y (i+2)) id t x (i+1) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Axis)
  have hi (j : Axis) := integrable_fiber hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id t x
  have hc := integrable_curlFiber hρ.continuous hf.continuous hsρ hsf t x
  change L i (∫ z, curlFiber ρ f t x z) =
    L (i+2) (∫ z, fiber ρ (fun y => f y (i+1)) id t x z) -
    L (i+1) (∫ z, fiber ρ (fun y => f y (i+2)) id t x z)
  rw [← (L i).integral_comp_comm hc,← (L _).integral_comp_comm (hi _),
    ← (L _).integral_comp_comm (hi _),
    ← integral_sub ((L (i+2)).integrable_comp (hi (i+1))) ((L (i+1)).integrable_comp (hi (i+2)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change curlFiber ρ f t x z i =
    fiber ρ (fun y => f y (i+1)) id t x z (i+2) - fiber ρ (fun y => f y (i+2)) id t x z (i+1)
  simp only [fiber,curlFiber,id_eq,PiLp.smul_apply,smul_eq_mul,cross_coord,mul_sub,mul_assoc]

theorem continuous_curlSlab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (x : Vec) : Continuous (fun t => curlSlab ρ f t x) := by
  have hi (i j : Axis) : Continuous (fun t => slab ρ (fun y => f y i) id t x j) :=
    (EuclideanSpace.proj j).continuous.comp
      (continuous_slab_time hρ ((contDiff_piLp 2).mp hf i) hsρ
        ((tsupport_coord _ i).trans hsf) contDiff_id x)
  have he : Continuous (fun t => (curlSlab ρ f t x).ofLp) := by
    apply continuous_pi
    intro i
    simp_rw [curlSlab_apply hρ hf hsρ hsf]
    exact (hi _ _).sub (hi _ _)
  exact (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp he

theorem curlAdj_integral (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (x : Vec) : curlAdj ρ f x = ∫ t in (0:ℝ)..1, t • curlSlab ρ f t x := by
  have hc : Continuous (fun t => t • curlSlab ρ f t x) :=
    continuous_id.smul (continuous_curlSlab hρ hf hsρ hsf x)
  have hi (i : Axis) : Continuous (fun t => t • slab ρ (fun y => f y i) id t x) :=
    continuous_id.smul (continuous_slab_time hρ ((contDiff_piLp 2).mp hf i) hsρ
      ((tsupport_coord _ i).trans hsf) contDiff_id x)
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Axis)
  ext i
  rw [curlAdj_apply]
  change L (i+2) (∫ t in (0:ℝ)..1, t • slab ρ (fun y => f y (i+1)) id t x) -
    L (i+1) (∫ t in (0:ℝ)..1, t • slab ρ (fun y => f y (i+2)) id t x) =
    L i (∫ t in (0:ℝ)..1, t • curlSlab ρ f t x)
  rw [← (L _).intervalIntegral_comp_comm ((hi _).intervalIntegrable _ _),
    ← (L _).intervalIntegral_comp_comm ((hi _).intervalIntegrable _ _),
    ← (L _).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_sub
      (((L (i+2)).continuous.comp' (hi (i+1))).intervalIntegrable _ _)
      (((L (i+1)).continuous.comp' (hi (i+2))).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [map_smul]
  change t • _ - t • _ = t • curlSlab ρ f t x i
  rw [← smul_sub,curlSlab_apply hρ hf hsρ hsf]
  rfl

end CriticalNS.Bogovskii
