module

public import CriticalNS.Vortex.BogovskiiUse
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Module

/-! 第五节的线段算子。用位移 z 和线段参数 t 作积分变量，
两个端点分别为 x+t z 与 x+(t−1)z。在 t=0,1 都无需除法。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {w : ℝ → ℝ} {A B t : ℝ}

def fiber (ρ f : Vec → ℝ) (K : Vec → F) (t : ℝ) (x z : Vec) : F :=
  (ρ (x + t • z) * f (x + (t-1) • z)) • K z

def slab (ρ f : Vec → ℝ) (K : Vec → F) (t : ℝ) (x : Vec) : F :=
  ∫ z, fiber ρ f K t x z

/-- K=id 与 w=1 给散度逆，w=t 的各个分量用于旋度原像的转置。 -/
def weighted (w : ℝ → ℝ) (ρ f : Vec → ℝ) (K : Vec → F) (x : Vec) : F :=
  ∫ t in (0 : ℝ)..1, w t • slab ρ f K t x

theorem ends_sub (x z : Vec) (t : ℝ) :
    x + t • z - (x + (t-1) • z) = z := by module

theorem affine_ends (x z : Vec) (t : ℝ) :
    (1-t) • (x + t • z) + t • (x + (t-1) • z) = x := by module

theorem fiber_ne_zero {x z : Vec} (h : fiber ρ f K t x z ≠ 0) :
    x + t • z ∈ tsupport ρ ∧ x + (t-1) • z ∈ tsupport f := by
  refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
  · intro he
    exact h (by simp [fiber, he])
  · intro he
    exact h (by simp [fiber, he])

theorem displacement_le (hρ : tsupport ρ ⊆ closedBall 0 A)
    (hf : tsupport f ⊆ closedBall 0 B) {x z : Vec} (h : fiber ρ f K t x z ≠ 0) :
    ‖z‖ ≤ A+B := by
  obtain ⟨h₁,h₂⟩ := fiber_ne_zero h
  have hx := hρ h₁
  have hy := hf h₂
  rw [mem_closedBall, dist_zero_right] at hx hy
  calc
    _ = ‖x + t • z - (x + (t-1) • z)‖ := by rw [ends_sub]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hx hy)

theorem fiber_eq_zero (hρ : tsupport ρ ⊆ closedBall 0 A)
    (hf : tsupport f ⊆ closedBall 0 B) (K : Vec → F) (t : ℝ) (x z : Vec)
    (hz : z ∉ closedBall (0 : Vec) (A+B)) : fiber ρ f K t x z = 0 := by
  by_contra h
  exact hz (by rw [mem_closedBall, dist_zero_right]; exact displacement_le hρ hf h)

theorem slab_eq_setIntegral (hρ : tsupport ρ ⊆ closedBall 0 A)
    (hf : tsupport f ⊆ closedBall 0 B) (K : Vec → F) (t : ℝ) (x : Vec) :
    slab ρ f K t x = ∫ z in closedBall (0 : Vec) (A+B), fiber ρ f K t x z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fiber_eq_zero hρ hf K t x)).symm

theorem support_slab (ρ f : Vec → ℝ) (K : Vec → F) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.support (slab ρ f K t) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  intro x hx
  by_contra h
  have he (z : Vec) : fiber ρ f K t x z = 0 := by
    by_contra hn
    exact h ⟨⟨⟨x + t • z,x + (t-1) • z⟩,t⟩,⟨fiber_ne_zero hn,ht⟩,affine_ends x z t⟩
  exact hx (by simp [slab, he])

theorem support_weighted (w : ℝ → ℝ) (ρ f : Vec → ℝ) (K : Vec → F) :
    Function.support (weighted w ρ f K) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  intro x hx
  by_contra h
  apply hx
  unfold weighted
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
  have he : slab ρ f K q x = 0 := by
    by_contra hn
    exact h (support_slab ρ f K (Ioc_subset_Icc_self hq) hn)
  rw [he, smul_zero]

theorem tsupport_weighted (w : ℝ → ℝ) (hρ : HasCompactSupport ρ)
    (hf : HasCompactSupport f) (K : Vec → F) :
    tsupport (weighted w ρ f K) ⊆ segJoin (tsupport ρ) (tsupport f) :=
  closure_minimal (support_weighted w ρ f K) (isCompact_segJoin hρ hf).isClosed

section Family
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {u v : P → Vec → ℝ}

theorem contDiffOn_slab_family (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u.uncurry (U ×ˢ univ)) (hv : ContDiffOn ℝ ∞ v.uncurry (U ×ˢ univ))
    (hsu : ∀ p ∈ U, tsupport (u p) ⊆ closedBall 0 A)
    (hsv : ∀ p ∈ U, tsupport (v p) ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (fun q : (P × Vec) × ℝ =>
      slab (u q.1.1) (v q.1.1) K q.2 q.1.2) ((U ×ˢ univ) ×ˢ univ) := by
  let g := fun (q : (P × Vec) × ℝ) z => fiber (u q.1.1) (v q.1.1) K q.2 q.1.2 z
  let T := ((P × Vec) × ℝ) × Vec
  let C : Set Vec := closedBall 0 (A+B)
  have he : ContDiff ℝ ∞ (fun q : T => (q.1.1.1, q.1.1.2 + q.1.2 • q.2)) := by
    unfold T; fun_prop
  have hg : ContDiff ℝ ∞ (fun q : T => (q.1.1.1, q.1.1.2 + (q.1.2-1) • q.2)) := by
    unfold T; fun_prop
  have h : ContDiffOn ℝ ∞ g.uncurry (((U ×ˢ univ) ×ˢ univ) ×ˢ C) := by
    refine ((hu.comp he.contDiffOn ?_).mul (hv.comp hg.contDiffOn ?_)).smul
      (hK.comp contDiff_snd).contDiffOn
    all_goals exact fun _ hq => ⟨hq.1.1.1,mem_univ _⟩
  have hC := isCompact_closedBall (0 : Vec) (A+B)
  refine (ContDiffOn.parametric_integral (μ := volume) (f := g)
    ((hU.prod isOpen_univ).prod isOpen_univ) hC Subset.rfl h hC.measure_lt_top.ne).congr ?_
  intro q hq
  exact slab_eq_setIntegral (hsu _ hq.1.1) (hsv _ hq.1.1) _ _ _

theorem contDiffOn_weighted_family (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u.uncurry (U ×ˢ univ)) (hv : ContDiffOn ℝ ∞ v.uncurry (U ×ˢ univ))
    (hsu : ∀ p ∈ U, tsupport (u p) ⊆ closedBall 0 A)
    (hsv : ∀ p ∈ U, tsupport (v p) ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (fun q : P × Vec => weighted w (u q.1) (v q.1) K q.2)
      (U ×ˢ univ) := by
  have h := contDiffOn_slab_family hU hu hv hsu hsv hK
  refine ContDiffOn.parametric_intervalIntegral (f := fun q : P × Vec => fun t =>
    w t • slab (u q.1) (v q.1) K t q.2) (hU.prod isOpen_univ) ?_
  exact ((hw.comp contDiff_snd).contDiffOn.smul h).mono (prod_mono_right (subset_univ _))

theorem contDiff_slab_family (hu : ContDiff ℝ ∞ u.uncurry) (hv : ContDiff ℝ ∞ v.uncurry)
    (hsu : ∀ p, tsupport (u p) ⊆ closedBall 0 A) (hsv : ∀ p, tsupport (v p) ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun q : (P × Vec) × ℝ =>
      slab (u q.1.1) (v q.1.1) K q.2 q.1.2) := by
  simpa [contDiffOn_univ] using contDiffOn_slab_family isOpen_univ hu.contDiffOn hv.contDiffOn
    (fun p _ => hsu p) (fun p _ => hsv p) hK

theorem contDiff_weighted_family (hu : ContDiff ℝ ∞ u.uncurry) (hv : ContDiff ℝ ∞ v.uncurry)
    (hsu : ∀ p, tsupport (u p) ⊆ closedBall 0 A) (hsv : ∀ p, tsupport (v p) ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun q : P × Vec => weighted w (u q.1) (v q.1) K q.2) := by
  have h := contDiff_slab_family hu hv hsu hsv hK
  exact ((hw.comp contDiff_snd).smul h).parametric_intervalIntegral

end Family

theorem contDiff_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun q : Vec × ℝ => slab ρ f K q.2 q.1) := by
  have h := contDiff_slab_family (u := fun _ : ℝ => ρ) (v := fun _ : ℝ => f)
    (hρ.comp contDiff_snd) (hf.comp contDiff_snd) (fun _ => hsρ) (fun _ => hsf) hK
  exact h.comp (f := fun q : Vec × ℝ => ((0,q.1),q.2)) (by fun_prop)

theorem contDiff_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (weighted w ρ f K) := by
  have h := contDiff_slab hρ hf hsρ hsf hK
  exact ((hw.comp contDiff_snd).smul h).parametric_intervalIntegral

end CriticalNS.Bogovskii
