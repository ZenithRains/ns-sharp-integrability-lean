module

public import PDE.Analysis.ODE.Flow.Variation
public import CriticalNS.Transport.FlowVolume
public import CriticalNS.Transport.FlowTorus

/-!
# 由非自治变分方程推出环面保体积

flowOn v a b t s 表示由 s 到 t。向量场只需时间连续，
一阶空间导数联合连续且一致有界。两个时刻均可为端点。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Flow

open Set MeasureTheory PDE.Analysis.ODE
open scoped NNReal

variable {a b s t r : ℝ} {K : ℝ≥0}

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ → E → E} {Dv : ℝ → E → E →L[ℝ] E}

theorem bijective_flowOn (hv : IsLipschitzFieldOn v a b K) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : Function.Bijective (flowOn v a b t s) :=
  ⟨Function.LeftInverse.injective (hv.flowOn_flowOn_self ht hs),
    Function.RightInverse.surjective (hv.flowOn_flowOn_self hs ht)⟩

theorem measurePreserving_flowOn [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hv : IsC1FieldOn v Dv a b K)
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ E (Dv r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    MeasurePreserving (flowOn v a b t s) μ μ :=
  measurePreserving_of_variation μ (J := fun x u => variationOn v Dv a b u s x)
    (A := fun x u => Dv u (flowOn v a b u s x)) (convex_Icc a b) hs ht
    (bijective_flowOn hv.isLipschitzFieldOn hs ht) (hv.hasFDerivAt_flowOn ht hs)
    (hv.variationOn_self hs) (fun x _ hu => hv.hasDerivWithinAt_variationOn hu hs x)
    (fun _ u hu => htr u hu _)

theorem flowOn_add_of_periodic (hv : IsLipschitzFieldOn v a b K) {c : E}
    (hc : ∀ r ∈ Icc a b, ∀ x, v r (x + c) = v r x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    flowOn v a b t s (x + c) = flowOn v a b t s x + c := by
  symm
  refine hv.eq_flowOn_of_hasDerivWithinAt (γ := fun u => flowOn v a b u s x + c)
    subset_rfl hs (by rw [hv.flowOn_self hs]) ?_ t ht
  intro u hu
  rw [hc u hu]
  exact (hv.hasDerivWithinAt_flowOn hu hs x).add_const c

end Euclidean

open Chart

def torusFlow (v : ℝ → Vec → Vec) (a b t s : ℝ) (y : Torus) : Torus :=
  wrap (flowOn v a b t s (rep y))

variable {v : ℝ → Vec → Vec} {Dv : ℝ → Vec → Vec →L[ℝ] Vec}

theorem torusFlow_wrap (hv : IsLipschitzFieldOn v a b K)
    (hp : ∀ r ∈ Icc a b, ∀ x k, v r (x + lattice k) = v r x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Vec) :
    torusFlow v a b t s (wrap x) = wrap (flowOn v a b t s x) :=
  wrap_map_rep (F := flowOn v a b t s)
    (fun y k => flowOn_add_of_periodic hv (fun u hu z => hp u hu z k) hs ht y) x

theorem torusFlow_self (hv : IsLipschitzFieldOn v a b K) (ht : t ∈ Icc a b) (y : Torus) :
    torusFlow v a b t t y = y := by
  rw [torusFlow, hv.flowOn_self ht, wrap_rep]

theorem torusFlow_comp (hv : IsLipschitzFieldOn v a b K)
    (hp : ∀ r ∈ Icc a b, ∀ x k, v r (x + lattice k) = v r x)
    (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (y : Torus) :
    torusFlow v a b t r (torusFlow v a b r s y) = torusFlow v a b t s y := by
  change torusFlow v a b t r (wrap (flowOn v a b r s (rep y))) = wrap (flowOn v a b t s (rep y))
  rw [torusFlow_wrap hv hp hr ht, hv.flowOn_flowOn ht hr hs]

theorem measurePreserving_torusFlow (hv : IsC1FieldOn v Dv a b K)
    (hp : ∀ r ∈ Icc a b, ∀ x k, v r (x + lattice k) = v r x)
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Dv r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    MeasurePreserving (torusFlow v a b t s) dx dx :=
  measurePreserving_torus_map (F := flowOn v a b t s)
    (fun y k => flowOn_add_of_periodic hv.isLipschitzFieldOn
      (fun u hu z => hp u hu z k) hs ht y) (measurePreserving_flowOn volume hv htr hs ht)

end CriticalNS.Flow
