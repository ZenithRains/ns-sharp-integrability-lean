module

public import Hexagon.SobolevContinuity
public import Hexagon.PositiveRepresentative
public import Hexagon.TorusFourier
import Mathlib.Tactic.NormNum

/-! 用傅里叶唯一性使全部次临界梯度指数共用一个弱偏导代表。每个时刻均成立。 -/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter Hexagon.Fourier Hexagon.Positive UnitAddTorus
open scoped Real ENNReal Topology

variable {u v : Velocity} {f g h : Slice} {j : Axis} {p : ℝ} {E : ℝ → ℝ}

theorem WeakPartial.unique (hf : Integrable f dx) (hg : Integrable g dx) (hh : Integrable h dx)
    (hd : WeakPartial j f g) (hd' : WeakPartial j f h) : g =ᵐ[dx] h := by
  have he (i : Axis) : (fun x => g x i) =ᵐ[dx] fun x => h x i := by
    let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    apply ae_eq_of_coeff (L.integrable_comp hg) (L.integrable_comp hh)
    intro k
    exact (mFourierCoeff_weakPartial hf hg hd k i).trans
      (mFourierCoeff_weakPartial hf hh hd' k i).symm
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact PiLp.ext fun i => hx i

theorem ContinuousLp.congr_each (hu : ContinuousLp p u) (he : ∀ t, u t =ᵐ[dx] v t) :
    ContinuousLp p v := by
  refine ⟨fun t => (hu.1 t).ae_eq (he t),fun t => (hu.2 t).congr' ?_⟩
  exact Eventually.of_forall fun s => eLpNorm_congr_ae ((he s).sub (he t))

theorem Profile.common_gradient (hu : Profile E u) :
    ∃ G : Axis → Velocity, (∀ j t, WeakPartial j (u t) (G j t)) ∧
      ∀ p : ℝ, 1 ≤ p → p < 3/2 → ∀ j, ContinuousLp p (G j) := by
  have h1 := hu.2.2.2.2.2.1 1 le_rfl (by norm_num)
  choose G hg hd using h1.2
  refine ⟨G,hd,fun p hp hp' j => ?_⟩
  obtain ⟨v,w,d⟩ := (hu.2.2.2.2.2.1 p hp hp').2 j
  apply w.congr_each
  intro t
  exact WeakPartial.unique ((h1.1.1 t).integrable (by simp))
    ((w.1 t).integrable (by simpa using ENNReal.ofReal_le_ofReal hp))
    (((hg j).1 t).integrable (by simp)) (d t) (hd j t)

end Hexagon
