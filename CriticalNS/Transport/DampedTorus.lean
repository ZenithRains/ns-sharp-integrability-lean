module

public import PDE.Analysis.ODE.Flow.Variation
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.HeatSobolev
public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Transport.HillVortex
public import CriticalNS.Transport.PulseInteraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume-Preserving Torus Flows, Damped Transport Multipliers, and Physical Envelopes

Monograph chapter `CriticalNS.Transport.DampedTorus` consolidating 14 topological layer sections.
-/

public section
noncomputable section

section Shard_AtlasFlow

/-!
# Volume Preservation on the Torus via Nonautonomous Variational Equations

Here flowOn v a b t s maps from time s to time t. The vector field is assumed
merely continuous in time, with jointly continuous and uniformly bounded
first-order spatial derivatives; both times may lie at the endpoints.
-/

namespace CriticalNS.Flow

open Set MeasureTheory PDE.Analysis.ODE
open scoped NNReal

variable {a b s t r : ℝ} {K : ℝ≥0}

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ → E → E} {Dv : ℝ → E → E →L[ℝ] E}

private theorem bijective_flowOn (hv : IsLipschitzFieldOn v a b K) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : Function.Bijective (flowOn v a b t s) :=
  ⟨Function.LeftInverse.injective (hv.flowOn_flowOn_self ht hs),
    Function.RightInverse.surjective (hv.flowOn_flowOn_self hs ht)⟩

private theorem measurePreserving_flowOn [MeasurableSpace E] [BorelSpace E]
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

private theorem flowOn_add_of_periodic (hv : IsLipschitzFieldOn v a b K) {c : E}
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

@[expose] def torusFlow (v : ℝ → Vec → Vec) (a b t s : ℝ) (y : Torus) : Torus :=
  wrap (flowOn v a b t s (rep y))

variable {v : ℝ → Vec → Vec} {Dv : ℝ → Vec → Vec →L[ℝ] Vec}

private theorem torusFlow_wrap (hv : IsLipschitzFieldOn v a b K)
    (hp : ∀ r ∈ Icc a b, ∀ x k, v r (x + lattice k) = v r x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Vec) :
    torusFlow v a b t s (wrap x) = wrap (flowOn v a b t s x) :=
  wrap_map_rep (F := flowOn v a b t s)
    (fun y k => flowOn_add_of_periodic hv (fun u hu z => hp u hu z k) hs ht y) x

private theorem torusFlow_self (hv : IsLipschitzFieldOn v a b K) (ht : t ∈ Icc a b) (y : Torus) :
    torusFlow v a b t t y = y := by
  rw [torusFlow, hv.flowOn_self ht, wrap_rep]

private theorem torusFlow_comp (hv : IsLipschitzFieldOn v a b K)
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

end Shard_AtlasFlow

section Shard_DampedTransport

/-!
# Characteristic Formula and Full-Order Commutation for Damped Transport

Jointly continuous spatial smoothness is first established for the characteristic
formula, and spatial derivatives are then commuted successively along
trajectories. No second-order time derivatives are needed, nor time
differentiability of the drift or damping coefficient.
-/

namespace CriticalNS.Damped

open Hill Set PDE.Analysis PDE.Analysis.ODE
open scoped ContDiff NNReal

/-! Every spatial partial derivative is jointly continuous in time and space. -/
@[expose] def SpatiallySmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Vec → E) (I : Set ℝ) : Prop :=
  ∀ n : ℕ, IsSmoothFamilyOn n F I

variable {I : Set ℝ} {a b s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {κ Y G : ℝ → Vec → ℝ}

namespace SpatiallySmooth

theorem slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hF : SpatiallySmooth F I) (ht : t ∈ I) :
    ContDiff ℝ ∞ (F t) :=
  contDiff_infty.mpr fun n => (hF n).contDiff ht

theorem scaled (hY : SpatiallySmooth Y I) (c : ℝ) :
    SpatiallySmooth (fun r x => c * Y r x) I :=
  fun n => (hY n).const_smul c

theorem mul (hY : SpatiallySmooth Y I) (hG : SpatiallySmooth G I) :
    SpatiallySmooth (fun r => Y r * G r) I :=
  fun n => IsSmoothFamilyOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) (hY n) (hG n)

theorem sub (hY : SpatiallySmooth Y I) (hG : SpatiallySmooth G I) :
    SpatiallySmooth (fun r => Y r - G r) I :=
  fun n => (hY n).sub (hG n)

theorem sum {ι : Type} {S : Finset ι} {Z : ι → ℝ → Vec → ℝ}
    (hZ : ∀ j ∈ S, SpatiallySmooth (Z j) I) :
    SpatiallySmooth (fun r => ∑ j ∈ S, Z j r) I := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => isSmoothFamilyOn_const contDiff_const
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact fun n => (hZ j (Finset.mem_insert_self _ _) n).add
      (ih (fun i hi => hZ i (Finset.mem_insert_of_mem hi)) n)

theorem coord (hu : SpatiallySmooth u I) (j : Axis) :
    SpatiallySmooth (fun r x => u r x j) I :=
  fun n => IsSmoothFamilyOn.clm_comp (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (hu n)

theorem step (hY : SpatiallySmooth Y I) (w : ℝ) (i : Axis) :
    SpatiallySmooth (fun r => Damped.step w i (Y r)) I := by
  intro n
  have hF := (isSmoothFamilyOn_succ_iff.mp (hY (n+1))).2.2
  exact (IsSmoothFamilyOn.clm_comp (ContinuousLinearMap.apply ℝ ℝ (axis i)) hF).const_smul w

theorem jet (hY : SpatiallySmooth Y I) (w : ℝ) (l : List Axis) :
    SpatiallySmooth (fun r => Damped.jet w l (Y r)) I := by
  induction l with
  | nil => exact hY
  | cons i l ih => exact ih.step w i

theorem remainder (hu : SpatiallySmooth u I) (hκ : SpatiallySmooth κ I)
    (hY : SpatiallySmooth Y I) (w : ℝ) (l : List Axis) :
    SpatiallySmooth (fun r => Damped.remainder w (u r) (κ r) (Y r) l) I := by
  induction l with
  | nil => exact fun _ => isSmoothFamilyOn_const contDiff_const
  | cons i l ih =>
    refine ((ih.step w i).sub ((hκ.step w i).mul (hY.jet w l))).sub ?_
    exact sum (S := Finset.univ)
      (Z := fun j r => Damped.step 1 i (fun y => u r y j) * Damped.jet w (j :: l) (Y r))
      fun j _ => ((hu.coord j).step 1 i).mul (hY.jet w (j :: l))

end SpatiallySmooth


/-- Trajectory starting at x at time s with terminal time t. -/
@[expose] def attenuation (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (x : Vec) : ℝ :=
  Real.exp (-(∫ r in s..t, κ r (flowOn u a b r s x)))

/-- Characteristic formula on Euclidean space, using the same time-ordering convention as flowOn. -/
@[expose] def transport (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ)
    (f : Vec → ℝ) (x : Vec) : ℝ :=
  let y := flowOn u a b s t x
  attenuation u κ a b t s y * f y

theorem transport_flow (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (f : Vec → ℝ) (x : Vec) :
    transport u κ a b t s f (flowOn u a b t s x) = attenuation u κ a b t s x * f x := by
  simp only [transport, hv.flowOn_flowOn_self ht hs]

theorem transport_self (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (hs : s ∈ Icc a b) (f : Vec → ℝ) : transport u κ a b s s f = f := by
  funext x
  simp [transport, attenuation, hv.flowOn_self hs]

theorem smooth_attenuation (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) :
    SpatiallySmooth (fun t => attenuation u κ a b t s) (Icc a b) := by
  intro n
  have hI := smooth_primitive ((hκ n).comp (hv.isSmoothFamilyOn_flowOn (hu n) hs)) hs
  have hE : IsSmoothFamilyOn n (fun _ => Real.exp) (Icc a b) :=
    isSmoothFamilyOn_const Real.contDiff_exp
  exact (hE.comp (hI.const_smul (-1))).congr fun t _ => by
    funext x
    simp only [attenuation, neg_smul, one_smul]

theorem smooth_transport (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) :
    SpatiallySmooth (fun t => transport u κ a b t s f) (Icc a b) := by
  have hF : SpatiallySmooth (fun _ => f) (Icc a b) :=
    fun n => isSmoothFamilyOn_const (contDiff_infty.mp hf n)
  have h := (smooth_attenuation hv hu hκ hs).mul hF
  exact fun n => (h n).comp (smooth_flow_initial hv (hu n) hs)

theorem transport_deriv (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (hs : s ∈ Icc a b) (f : Vec → ℝ) (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => transport u κ a b r s f (flowOn u a b r s x))
      (-(κ t (flowOn u a b t s x) * transport u κ a b t s f (flowOn u a b t s x)))
      (Icc a b) t := by
  have h : ContinuousOn (fun r => κ r (flowOn u a b r s x)) (Icc a b) :=
    hκ.comp (continuousOn_id.prodMk (hv.continuousOn_flowOn_time hs x))
      fun r hr => ⟨hr, mem_univ _⟩
  have hd := (((primitive_deriv h hs ht).neg).exp).mul_const (f x)
  refine (hd.congr_of_mem (fun r hr => transport_flow hv κ hr hs f x) ht).congr_deriv ?_
  rw [transport_flow hv κ ht hs, attenuation, Pi.neg_apply]
  ring

theorem axes_sum (v : Vec) : (∑ i, v i • axis i) = v := by
  ext i
  change (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (∑ j, v j • axis j) = v i
  rw [map_sum]
  change ∑ j, (v j • axis j) i = v i
  simp [PiLp.smul_apply, axis_apply]

theorem coordinate_contraction {v : Vec → Vec} {D : Vec →L[ℝ] Vec}
    {x : Vec} (hv : HasFDerivAt v D x) (g : Vec → ℝ) (w : ℝ) (i : Axis) :
    w * fderiv ℝ g x (D (axis i)) =
      ∑ j, step 1 i (fun y => v y j) x * step w j g x := by
  have hcoord (j : Axis) : step 1 i (fun y => v y j) x = D (axis i) j := by
    change 1 * fderiv ℝ ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ) ∘ v) x (axis i) = _
    rw [one_mul, (((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).hasFDerivAt).comp x hv).fderiv]
    rfl
  conv_lhs => rw [← axes_sum (D (axis i)), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hcoord, map_smul, smul_eq_mul, step]
  ring

/-- Single material commutation step; with scaled derivatives, the drift enters only through its unweighted first derivative. -/
private theorem material_step (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (hs : s ∈ Icc a b)
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt
      (fun z => Y z (flowOn u a b z s x)) (G r (flowOn u a b r s x)) (Icc a b) r)
    (w : ℝ) (i : Axis) (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => step w i (Y r) (flowOn u a b r s x))
      (step w i (G t) (flowOn u a b t s x) -
        ∑ j, step 1 i (fun y => u t y j) (flowOn u a b t s x) *
          step w j (Y t) (flowOn u a b t s x)) (Icc a b) t := by
  have hd := material_fderiv hv (hu 1) hs (hG 1)
    (fun _ hr => (hY.slice hr).differentiable (by simp)) heq x ht
  have h := (hd.clm_apply (hasDerivWithinAt_const t (Icc a b) (axis i))).const_mul w
  refine h.congr_deriv ?_
  rw [map_zero, add_zero, sub_apply, ContinuousLinearMap.comp_apply, mul_sub,
    coordinate_contraction (hv.hasFDerivAt _ ht _)]
  rfl


/-- The zeroth-order characteristic equation implies explicit equations for every ordered partial derivative. -/
private theorem jet_equation (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hY : SpatiallySmooth Y (Icc a b))
    (hs : s ∈ Icc a b)
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt
      (fun z => Y z (flowOn u a b z s x))
      (-(κ r (flowOn u a b r s x) * Y r (flowOn u a b r s x))) (Icc a b) r)
    (w : ℝ) (l : List Axis) (x : Vec) :
    JetEquation u κ Y (fun r => flowOn u a b r s x) w l (Icc a b) := by
  induction l generalizing x with
  | nil =>
    intro t ht
    simp only [remainder, jet_nil, Pi.zero_apply, zero_sub]
    exact heq _ _ ht
  | cons i l ih =>
    intro t ht
    let R (r : ℝ) := remainder w (u r) (κ r) (Y r) l
    let Z (r : ℝ) := jet w l (Y r)
    have hR : SpatiallySmooth R (Icc a b) := hu.remainder hκ hY w l
    have hZ : SpatiallySmooth Z (Icc a b) := hY.jet w l
    have hd := material_step hv hu hZ (hR.sub (hκ.mul hZ)) hs ih w i x ht
    refine hd.congr_deriv ?_
    have hK : ContDiff ℝ ∞ (κ t * Z t) := (hκ.slice ht).mul (hZ.slice ht)
    have hsub : step w i (R t - κ t * Z t) =
        step w i (R t) - step w i (κ t * Z t) := jet_sub (hR.slice ht) hK w [i]
    rw [hsub, step_mul (hκ.slice ht) (hZ.slice ht), remainder]
    simp only [jet_cons, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, R, Z]
    ring

/-- Full-order equations follow directly from the characteristic formula without assuming additional space-time differentiability of the solution. -/
private theorem transport_jet_equation (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : ℝ) (l : List Axis) (x : Vec) :
    JetEquation u κ (fun r => transport u κ a b r s f) (fun r => flowOn u a b r s x)
      w l (Icc a b) :=
  jet_equation hv hu hκ (smooth_transport hv hu hκ hs hf) hs
    (fun x _ ht => transport_deriv hv.isLipschitzFieldOn (hκ 0).continuousOn hs f x ht) w l x


/-- Weighted local estimate from the explicit characteristic formula: the
right-hand side requires only bounds on spatial derivatives of the initial datum
at the starting time. The original time interval is preserved, allowing
comparisons between any two times within it. -/
theorem transport_estimate {c θ d A : ℝ} {S V : ℕ → ℝ} {k : ℕ} {m : ℝ → Vec → ℝ}
    {f : Vec → ℝ} (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hf : ContDiff ℝ ∞ f)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (x : Vec)
    (hmaj : ∀ r ∈ Icc s t, MajorizedAt d k S V (u r) (m r) (flowOn u a b r s x))
    (hA : ∀ p : List Axis, p.length ≤ k → |jet (θ * d) p f x| ≤ A)
    {l : List Axis} (hl : l.length ≤ k) :
    Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (flowOn u a b r s x)) *
      |jet (θ * d) l (transport u (fun r y => c * m r y) a b t s f) (flowOn u a b t s x)| ≤ A := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hY := smooth_transport hv hu (hm.scaled c) hs hf
  have hX := (hm 0).comp (hv.isSmoothFamilyOn_flowOn (hu 0) hs)
  refine characteristic_estimate (u := u) (X := fun r => flowOn u a b r s x)
    (Y := fun r => transport u (fun r y => c * m r y) a b r s f)
    hst hc hθ hS hV (fun _ hr => hu.slice (hsub hr)) (fun _ hr => hm.slice (hsub hr))
    (fun _ hr => hY.slice (hsub hr)) ((continuousOn_slice hX x).mono hsub) hmaj ?_ ?_ hl
  · intro p _ r hr
    exact (transport_jet_equation hv hu (hm.scaled c) hs hf (θ * d) p x r
      (hsub hr)).mono hsub
  · intro p hp
    rw [transport_self hv.isLipschitzFieldOn _ hs, hv.isLipschitzFieldOn.flowOn_self hs]
    exact hA p hp

end CriticalNS.Damped

end Shard_DampedTransport

section Shard_DampedTorus

/-!
# Periodic Damped Transport

The operator is defined on velocity slices for all given representatives.
Periodicity of the drift and envelope ensures that the characteristic formula
holds upon lifting to Euclidean space, so the single-trajectory estimate applies
to every toroidal partial derivative.
-/

namespace CriticalNS.Damped

open Chart Flow Fourier Set PDE.Analysis PDE.Analysis.ODE
open scoped ContDiff NNReal

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {κ m : ℝ → Vec → ℝ} {f : Slice}

/-! Periodic under integer translations on the given time set. -/
@[expose] def PeriodicOn {E : Type} (F : ℝ → Vec → E) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, ∀ x j, F r (x + lattice j) = F r x

theorem PeriodicOn.scaled (hm : PeriodicOn m (Icc a b)) (c : ℝ) :
    PeriodicOn (fun r x => c * m r x) (Icc a b) := by
  intro r hr x j
  exact congrArg (c * ·) (hm r hr x j)

/-- Damping multiplier at position at time t, evaluated by tracing back to time s. -/
@[expose] def weight (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (y : Torus) : ℝ :=
  attenuation u κ a b t s (rep (torusFlow u a b s t y))

/-- Forward solution operator defined componentwise. -/
@[expose] def advect (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (f : Slice) : Slice :=
  weight u κ a b t s • (f ∘ torusFlow u a b s t)

theorem advect_apply (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ)
    (a b t s : ℝ) (f : Slice) (x : Torus) :
    advect u κ a b t s f x = weight u κ a b t s x • f (torusFlow u a b s t x) := rfl

private theorem advect_sub (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (f g : Slice) :
    advect u κ a b t s (f - g) = advect u κ a b t s f - advect u κ a b t s g := by
  funext x
  rw [advect_apply, Pi.sub_apply, Pi.sub_apply, advect_apply, advect_apply, smul_sub]

theorem advect_self (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (hs : s ∈ Icc a b) (f : Slice) : advect u κ a b s s f = f := by
  funext x
  simp [advect, weight, attenuation, torusFlow_self hv hs]

private theorem weight_le_one (hst : s ≤ t) (hn : ∀ r ∈ Icc s t, ∀ x, 0 ≤ κ r x)
    (u : ℝ → Vec → Vec) (a b : ℝ) (y : Torus) :
    ‖weight u κ a b t s y‖ ≤ 1 := by
  rw [weight, attenuation, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hst fun r hr => hn r hr _

private theorem periodic_attenuation (hv : IsLipschitzFieldOn u a b K)
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Vec) (j : Index) :
    attenuation u κ a b t s (x + lattice j) = attenuation u κ a b t s x := by
  unfold attenuation
  congr 2
  refine intervalIntegral.integral_congr (fun r hr => ?_)
  have hr' := uIcc_subset_Icc hs ht hr
  rw [flowOn_add_of_periodic hv (fun z hz y => hp z hz y j) hs hr', hq r hr']

private theorem weight_wrap (hv : IsLipschitzFieldOn u a b K)
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Vec) :
    weight u κ a b t s (wrap x) = attenuation u κ a b t s (flowOn u a b s t x) := by
  rw [weight, torusFlow_wrap hv hp ht hs, periodic_rep (periodic_attenuation hv hp hq hs ht)]

private theorem smooth_weight (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn κ (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    SmoothScalar (weight u κ a b t s) :=
  contDiff_of_lift (weight_wrap hv.isLipschitzFieldOn hp hq hs ht)
    (((smooth_attenuation hv hu hκ hs).slice ht).comp
      (contDiff_infty.mpr fun n => hv.contDiff_flowOn_of_family (hu n) hs ht))

theorem advect_wrap (hv : IsLipschitzFieldOn u a b K)
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (f : Slice) (i : Axis) (x : Vec) :
    advect u κ a b t s f (wrap x) i =
      transport u κ a b t s (fun y => f (wrap y) i) x := by
  simp only [advect_apply, PiLp.smul_apply, smul_eq_mul,
    weight_wrap hv hp hq hs ht, torusFlow_wrap hv hp ht hs, transport]

theorem smooth_wrap {f : Torus → ℝ} (hf : SmoothScalar f) : ContDiff ℝ ∞ (f ∘ wrap) :=
  ContDiff.comp (g := fun y => f (project y)) hf PiLp.contDiff_ofLp

theorem smooth_advect (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn κ (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) : SmoothSlice (advect u κ a b t s f) := by
  intro i
  exact contDiff_of_lift (f := fun y => advect u κ a b t s f y i)
    (advect_wrap hv.isLipschitzFieldOn hp hq hs ht f i)
    ((smooth_transport hv hu hκ hs (smooth_wrap (hf i))).slice ht)

/-- Ordered partial derivatives commute with periodic lifting. -/
theorem jet_wrap {g : Torus → ℝ} {G : Vec → ℝ} (h : ∀ x, g (wrap x) = G x)
    (hG : ContDiff ℝ ∞ G) (w : ℝ) (l : List Axis) (x : Vec) :
    jet w l G x = w ^ l.length * partials l g (wrap x) := by
  have h₁ (p : List Axis) (y : Vec) : partials p g (wrap y) = jet 1 p G y := by
    induction p generalizing y with
    | nil => exact h y
    | cons i p ih =>
      rw [partials_cons, partialX_lift ih ((smooth_jet hG 1 p).differentiable (by simp)),
        jet_cons, step, one_mul]
  rw [h₁]
  simpa only [mul_one] using congrFun (jet_scale hG w 1 l) x

/-- Lifts componentwise triangle bounds to vector bounds without losing dimensional constants. -/
theorem norm_le_sum_of_coords {ι : Type*} {p : Finset ι} {U : ι → Vec} {z : Vec}
    (h : ∀ i, |z i| ≤ ∑ j ∈ p, |U j i|) : ‖z‖ ≤ ∑ j ∈ p, ‖U j‖ := by
  let B (j : ι) : Vec := WithLp.toLp 2 fun i => |U j i|
  have hB (j : ι) : ‖B j‖ = ‖U j‖ := by
    simp [EuclideanSpace.norm_eq, B]
  have hs (i : Axis) : (∑ j ∈ p, B j) i = ∑ j ∈ p, |U j i| :=
    map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) B p
  calc
    ‖z‖ ≤ ‖∑ j ∈ p, B j‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => ?_))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_le_sq, hs]
      exact (h i).trans (le_abs_self _)
    _ ≤ ∑ j ∈ p, ‖B j‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun j _ => hB j

private theorem advect_decay (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (x : Vec)
    (hmaj : ∀ r ∈ Icc s t, MajorizedAt d k S V (u r) (m r) (flowOn u a b r s x))
    {l : List Axis} (hl : l.length ≤ k) :
    Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (flowOn u a b r s x)) *
      (θ * d) ^ l.length * ‖partialsSlice l (advect u (fun r y => c * m r y) a b t s f)
        (torusFlow u a b t s (wrap x))‖ ≤
      ∑ p ∈ words k, (θ * d) ^ p.length * ‖partialsSlice p f (wrap x)‖ := by
  let κ (r : ℝ) (y : Vec) := c * m r y
  let Z := advect u κ a b t s f
  let J := Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (flowOn u a b r s x))
  have hJ : 0 < J := Real.exp_pos _
  let U (p : List Axis) := (θ * d) ^ p.length • partialsSlice p f (wrap x)
  let z := (J * (θ * d) ^ l.length) • partialsSlice l Z (wrap (flowOn u a b t s x))
  have h (i : Axis) : |z i| ≤ ∑ p ∈ words k, |U p i| := by
    let F (y : Vec) := f (wrap y) i
    have hF : ContDiff ℝ ∞ F := smooth_wrap (hf i)
    have hA (p : List Axis) (hpk : p.length ≤ k) :
        |jet (θ * d) p F x| ≤ ∑ j ∈ words k, |U j i| := by
      rw [jet_wrap (g := fun y => f y i) (fun _ => rfl) hF]
      refine le_trans (b := |U p i|) ?_
        (Finset.single_le_sum (fun j _ => abs_nonneg (U j i)) (mem_words.mpr hpk))
      simp only [U, PiLp.smul_apply, smul_eq_mul, partialsSlice_apply]
      exact le_rfl
    have hY := (smooth_transport hv hu (hm.scaled c) hs hF).slice ht
    have hb := transport_estimate hv hu hm hF hs ht hst hc hθ hS hV x hmaj hA hl
    rw [jet_wrap (g := fun y => Z y i)
      (advect_wrap hv.isLipschitzFieldOn hp (hq.scaled c) hs ht f i) hY] at hb
    change |((J * (θ * d) ^ l.length) • partialsSlice l Z (wrap (flowOn u a b t s x))) i| ≤ _
    rw [PiLp.smul_apply, smul_eq_mul, partialsSlice_apply, mul_assoc, abs_mul,
      abs_of_pos hJ]
    exact hb
  have hbound := norm_le_sum_of_coords (U := U) (z := z) h
  rw [torusFlow_wrap hv.isLipschitzFieldOn hp hs ht]
  simpa only [U, z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (mul_nonneg hθ hd) _),
    abs_of_nonneg (mul_nonneg hJ.le (pow_nonneg (mul_nonneg hθ hd) _))] using hbound


theorem MajorizedAt.mono {v : Vec → Vec} {M : Vec → ℝ} {x : Vec}
    (h : MajorizedAt d k S V v M x) {n : ℕ} (hn : n ≤ k) :
    MajorizedAt d n S V v M x :=
  ⟨h.nonneg, fun i p hp => h.envelope i p (hp.trans_le hn),
    fun i j p hp => h.drift i j p (hp.trans_le hn)⟩

/-- Restores the length weight d: each order uses only derivatives of the initial datum of the same or lower order, with exact constant 1 at order zero. -/
private theorem advect_pointwise (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 < θ)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (hcost : cost c θ S V k ≤ c)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x)
    {l : List Axis} (hl : l.length ≤ k) (y : Torus) :
    d ^ l.length * ‖partialsSlice l (advect u (fun r z => c * m r z) a b t s f)
      (torusFlow u a b t s y)‖ ≤
    θ⁻¹ ^ l.length * ∑ p ∈ words l.length, (θ * d) ^ p.length * ‖partialsSlice p f y‖ := by
  have hdec := advect_decay hv hu hm hp hq hs ht hst hf hd hc hθ.le hS hV (rep y)
    (fun r hr => (hmaj r hr _).mono hl) (l := l) le_rfl
  rw [wrap_rep, mul_assoc] at hdec
  have hc' := (cost_mono hc hθ.le hS hV hl).trans hcost
  have hM : 0 ≤ ∫ r in s..t, m r (flowOn u a b r s (rep y)) :=
    intervalIntegral.integral_nonneg hst fun r hr => (hmaj r hr _).nonneg
  have h' := (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (mul_nonneg hθ.le hd) _)
    (norm_nonneg _)) (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hc') hM))).trans hdec
  have h := mul_le_mul_of_nonneg_left h' (pow_nonneg (inv_pos.mpr hθ).le l.length)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hθ.ne'] at h

end CriticalNS.Damped

end Shard_DampedTorus

section Shard_DampedNorm

/-!
# Simultaneous Lᵖ Estimates from Pointwise Control

Valid for all 1 ≤ p ≤ ∞, including the endpoint p = ∞. Triangle bounds are
first retained for each individual derivative, followed by an explicit constant
for the sum over all ordered derivatives.
-/

namespace CriticalNS.Damped

open Chart Flow Fourier Set MeasureTheory PDE.Analysis.ODE
open scoped ENNReal NNReal

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {m : ℝ → Vec → ℝ} {f : Slice} {p : ℝ≥0∞}

/-! Finite triangle bound under a measure-preserving map. -/
theorem transfer_bound {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → X}
    {ι : Type*} {J : Finset ι} {h : X → E} {g : ι → X → E}
    {A B : ℝ} {C : ι → ℝ} (hp : 1 ≤ p) (hF : MeasurePreserving F μ μ)
    (hh : AEStronglyMeasurable h μ) (hg : ∀ i ∈ J, AEStronglyMeasurable (g i) μ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : ∀ i ∈ J, 0 ≤ C i)
    (hb : ∀ᵐ x ∂μ, A * ‖h (F x)‖ ≤ B * ∑ i ∈ J, C i * ‖g i x‖) :
    ENNReal.ofReal A * eLpNorm h p μ ≤
      ENNReal.ofReal B * ∑ i ∈ J, ENNReal.ofReal (C i) * eLpNorm (g i) p μ := by
  let Z (i : ι) := C i • (fun x => ‖g i x‖)
  have h : eLpNorm (A • (h ∘ F)) p μ ≤ eLpNorm (B • ∑ i ∈ J, Z i) p μ := by
    refine eLpNorm_mono_ae_real ((hh.comp_measurePreserving hF).const_smul A) ?_
    filter_upwards [hb] with x hx
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hA,
      Function.comp_apply, smul_eq_mul, Finset.sum_apply, Z] using hx
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg hA,
    Real.eNorm_of_nonneg hB, eLpNorm_comp_measurePreserving hh hF] at h
  refine h.trans (mul_le_mul_right ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum ?_)) _)
  intro i hi
  unfold Z
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (hC i hi),
    eLpNorm_norm _ (hg i hi)]

/-- Explicit constant when summing over all orders, depending only on θ and k. -/
@[expose] def factor (θ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal (θ⁻¹) ^ l.length

private theorem factor_ne_top (θ : ℝ) (k : ℕ) : factor θ k ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- Norm of each ordered derivative summed with the corresponding power of d. -/
@[expose] def weightedNorm (d : ℝ) (k : ℕ) (p : ℝ≥0∞) (g : List Axis → Slice) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal d ^ l.length * eLpNorm (g l) p dx

theorem weightedNorm_mono {g : List Axis → Slice} {d' : ℝ} {k' : ℕ}
    (hd : d' ≤ d) (hk : k' ≤ k) : weightedNorm d' k' p g ≤ weightedNorm d k p g := by
  unfold weightedNorm
  refine (Finset.sum_le_sum (fun l hl => mul_le_mul_left (pow_le_pow_left'
    (ENNReal.ofReal_le_ofReal hd) l.length) (eLpNorm (g l) p dx))).trans ?_
  exact Finset.sum_le_sum_of_subset fun l hl => mem_words.mpr ((mem_words.mp hl).trans hk)

/-- Exact weights for a given order and all lower orders, without introducing extra constants depending on p or iteration parameters. -/
private theorem order_bound {F : Torus → Torus} {g : List Axis → Slice} {h : Slice}
    {l : List Axis} (hp : 1 ≤ p) (hF : MeasurePreserving F dx dx)
    (hh : AEStronglyMeasurable h dx)
    (hg : ∀ j : List Axis, j.length ≤ l.length → AEStronglyMeasurable (g j) dx)
    (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (hb : ∀ᵐ x ∂dx, d ^ l.length * ‖h (F x)‖ ≤
      θ⁻¹ ^ l.length * ∑ j ∈ words l.length, (θ * d) ^ j.length * ‖g j x‖) :
    ENNReal.ofReal d ^ l.length * eLpNorm h p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g := by
  have hbound := transfer_bound hp hF hh (J := words l.length)
    (g := g) (C := fun j => (θ * d) ^ j.length)
    (fun j hj => hg _ (mem_words.mp hj)) (pow_nonneg hd l.length)
    (pow_nonneg (inv_nonneg.mpr hθ) l.length)
    (fun _ _ => pow_nonneg (mul_nonneg hθ hd) _) hb
  simpa only [ENNReal.ofReal_pow hd, ENNReal.ofReal_pow (inv_nonneg.mpr hθ),
    ENNReal.ofReal_pow (mul_nonneg hθ hd), weightedNorm] using hbound

private theorem weightedNorm_le_of_orders {g h : List Axis → Slice}
    (hd : 0 ≤ d) (hθ : θ ≤ 1)
    (hb : ∀ l : List Axis, l.length ≤ k → ENNReal.ofReal d ^ l.length * eLpNorm (h l) p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g) :
    weightedNorm d k p h ≤ factor θ k * weightedNorm d k p g := by
  rw [weightedNorm, factor, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => (hb l (mem_words.mp hl)).trans ?_
  exact mul_le_mul_right (weightedNorm_mono (mul_le_of_le_one_left hd hθ) (mem_words.mp hl)) _

private theorem advect_order_bound (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b))
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Du r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hf : SmoothSlice f)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 < θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hcost : cost c θ S V k ≤ c)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x)
    {l : List Axis} (hl : l.length ≤ k) (hp' : 1 ≤ p) :
    ENNReal.ofReal d ^ l.length *
      eLpNorm (partialsSlice l (advect u (fun r z => c * m r z) a b t s f)) p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length *
        weightedNorm (θ * d) l.length p (fun j => partialsSlice j f) := by
  have hY := smooth_advect hv hu (hm.scaled c) hp (hq.scaled c) hs ht hf
  refine order_bound (l := l) hp' (measurePreserving_torusFlow hv hp htr hs ht)
    (smooth_partialsSlice hY l).continuous.aestronglyMeasurable
    (fun j _ => (smooth_partialsSlice hf j).continuous.aestronglyMeasurable) hd hθ.le ?_
  exact .of_forall (advect_pointwise hv hu hm hp hq hs ht hst hf hd hc hθ hS hV hcost hmaj hl)

/-- Weighted transport bound for smooth data: existence of the backward flow
is used only to define the solution, and quantitative constants are free of
time-window lengths, bandwidths, or global Lipschitz constants. -/
theorem advect_bound (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b))
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Du r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hf : SmoothSlice f)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (hcost : cost c θ S V k ≤ c)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x) (hp' : 1 ≤ p) :
    weightedNorm d k p (fun l => partialsSlice l (advect u (fun r z => c * m r z) a b t s f)) ≤
      factor θ k * weightedNorm d k p (fun l => partialsSlice l f) :=
  weightedNorm_le_of_orders hd hθ1 fun _ hl =>
    advect_order_bound hv hu hm hp hq htr hs ht hst hf hd hc hθ hS hV hcost hmaj hl hp'

end CriticalNS.Damped

end Shard_DampedNorm

section Shard_DampedPeriodic

/-!
# Periodic Drift on the Unit Torus

Denoting the physical spatial period by L, rescaling position by L⁻¹ rescales
the drift by L⁻¹ while leaving time and damping unchanged. Derivatives of a
spatially smooth family are bounded on a period cell, providing the finite
constant needed for flow existence.
-/

namespace CriticalNS.Damped

open Chart Hill CriticalNS.Fourier Set PDE.Analysis PDE.Analysis.ODE
open scoped NNReal ContDiff

variable {a b : ℝ} {I : Set ℝ} {u : ℝ → Vec → Vec}

theorem PeriodicOn.fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hF : PeriodicOn F I) :
    PeriodicOn (fun r => _root_.fderiv ℝ (F r)) I := by
  intro r hr x k
  change _root_.fderiv ℝ (F r) (x + lattice k) = _
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext fun y => hF r hr y k

/-! This constant K is used only to generate the flow; the final weighted estimates are independent of K. -/
theorem exists_C1_periodic (hu : SpatiallySmooth u (Icc a b))
    (hp : PeriodicOn u (Icc a b)) :
    ∃ K : ℝ≥0, IsC1FieldOn u (fun r => fderiv ℝ (u r)) a b K := by
  obtain ⟨M, hM, hbound⟩ := (hu 1).exists_norm_fderiv_le isCompact_Icc subset_rfl
    (isCompact_closedBall (0 : Vec) 1)
  refine ⟨⟨M, hM⟩, (hu 1).continuousOn,
    (isSmoothFamilyOn_succ_iff.mp (hu 1)).2.2.continuousOn,
    fun _ hr x => ((hu.slice hr).differentiable (by simp) x).hasFDerivAt, ?_⟩
  intro r hr x
  change ‖fderiv ℝ (u r) x‖ ≤ M
  rw [← periodic_rep (f := fderiv ℝ (u r)) (hp.fderiv r hr) x]
  exact hbound r hr _ (by simpa [Metric.mem_closedBall] using cube_norm_le (rep_mem (wrap x)))

theorem trace_coord (D : Vec →L[ℝ] Vec) :
    LinearMap.trace ℝ Vec D.toLinearMap = ∑ i, D (axis i) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (PiLp.basisFun 2 ℝ Axis), Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
    rfl

theorem trace_wrap {v : Slice} (hv : SmoothSlice v) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (v ∘ wrap) x).toLinearMap =
      divergenceX v (wrap x) := by
  have hV : ContDiff ℝ ∞ (v ∘ wrap) :=
    ContDiff.comp (g := fun y => v (project y)) hv.contDiff PiLp.contDiff_ofLp
  rw [trace_coord, divergenceX]
  refine Finset.sum_congr rfl fun i _ => ?_
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [partialX_lift (v := P ∘ (v ∘ wrap)) (fun _ => rfl)
      (P.differentiable.comp (hV.differentiable (by simp))),
    (P.hasFDerivAt.comp x (hV.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

/-- Action of the physical drift on unit position coordinates. -/
@[expose] def drift (L : ℝ) (v : Velocity) (r : ℝ) (x : Vec) : Vec :=
  L⁻¹ • v r (wrap x)

theorem periodic_drift (L : ℝ) (v : Velocity) (I : Set ℝ) :
    PeriodicOn (drift L v) I := by
  intro r hr x j
  rw [drift, drift, wrap_shift]

theorem smooth_drift {v : Velocity} (L : ℝ)
    (hv : SpatiallySmooth (fun r => v r ∘ wrap) I) :
    SpatiallySmooth (drift L v) I :=
  fun n => (hv n).const_smul L⁻¹

private theorem trace_drift {v : Velocity} {r : ℝ} (L : ℝ) (hv : SmoothSlice (v r)) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (drift L v r) x).toLinearMap =
      L⁻¹ * divergenceX (v r) (wrap x) := by
  have hV : ContDiff ℝ ∞ (v r ∘ wrap) :=
    ContDiff.comp (g := fun y => v r (project y)) hv.contDiff PiLp.contDiff_ofLp
  change LinearMap.trace ℝ Vec (fderiv ℝ (L⁻¹ • (v r ∘ wrap)) x).toLinearMap = _
  rw [fderiv_const_smul (hV.differentiable (by simp) x), ← trace_wrap hv]
  exact (LinearMap.trace ℝ Vec).map_smul L⁻¹ _

private theorem C1_drift {v : Velocity} (L : ℝ)
    (hv : SpatiallySmooth (fun r => v r ∘ wrap) (Icc a b))
    (hdiv : ∀ r ∈ Icc a b, ∀ y, divergenceX (v r) y = 0) :
    ∃ K : ℝ≥0, IsC1FieldOn (drift L v) (fun r => fderiv ℝ (drift L v r)) a b K ∧
      ∀ r ∈ Icc a b, ∀ x,
        LinearMap.trace ℝ Vec (fderiv ℝ (drift L v r) x).toLinearMap = 0 := by
  obtain ⟨K, hK⟩ := exists_C1_periodic (smooth_drift L hv) (periodic_drift L v _)
  refine ⟨K, hK, fun r hr x => ?_⟩
  have hsm : SmoothSlice (v r) := fun i =>
    contDiff_of_lift (f := fun y => v r y i) (fun _ => rfl) ((hv.coord i).slice hr)
  rw [trace_drift L hsm, hdiv r hr, mul_zero]


section Sum

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Finset ι}
  {F : ι → ℝ → Vec → E}

/-- Finite sums allow the empty set, so the same interface covers zero drift when no long wavelengths are present. -/
theorem smooth_family_sum (hF : ∀ j ∈ J, SpatiallySmooth (F j) I) :
    SpatiallySmooth (fun r => ∑ j ∈ J, F j r) I := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => isSmoothFamilyOn_const contDiff_const
  | @insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact fun n => (hF j (Finset.mem_insert_self _ _) n).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) n)

omit [NormedSpace ℝ E] in
private theorem periodic_family_sum (hF : ∀ j ∈ J, PeriodicOn (F j) I) :
    PeriodicOn (fun r => ∑ j ∈ J, F j r) I := by
  intro r hr x k
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => hF j hj r hr x k

private theorem trace_family_sum {v : ι → ℝ → Vec → Vec}
    (hv : ∀ j ∈ J, SpatiallySmooth (v j) I)
    (htr : ∀ j ∈ J, ∀ r ∈ I, ∀ x, LinearMap.trace ℝ Vec
      (fderiv ℝ (v j r) x).toLinearMap = 0)
    (r : ℝ) (hr : r ∈ I) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (∑ j ∈ J, v j r) x).toLinearMap = 0 := by
  rw [fderiv_sum (fun j hj => ((hv j hj).slice hr).differentiable (by simp) x),
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  exact Finset.sum_eq_zero fun j hj => htr j hj r hr x

end Sum

end CriticalNS.Damped

end Shard_DampedPeriodic

section Shard_DampedSobolev

/-!
# Damped Transport Bound of Lemma 3.1

For the same family of weak derivatives, sharp order-by-order bounds and
weighted-sum estimates are obtained simultaneously for 1 ≤ p ≤ ∞, using ordered
derivatives of length at most k with weighted-sum constant ∑_{j=0}^k (3/θ)^j.
-/

namespace CriticalNS.Damped

open Chart Flow Set MeasureTheory PDE.Analysis.ODE
open scoped ENNReal NNReal

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {m : ℝ → Vec → ℝ} {g G : List Axis → Slice} {p : ℝ≥0∞}

/-! The number of ordered partial derivatives of order j is 3^j. -/
theorem factor_eq (θ : ℝ) (k : ℕ) :
    factor θ k = ∑ j ∈ Finset.range (k + 1), (3 * ENNReal.ofReal (θ⁻¹)) ^ j := by
  unfold factor words
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image List.ofFn_injective.injOn]
    simp only [List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Axis, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    rintro z hi hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, _, he⟩ := Finset.mem_image.mp hj
    exact hij (by simpa using congrArg List.length he.symm)

private theorem memLp_of_weightedNorm (hd : 0 < d)
    (hfinite : weightedNorm d k p G ≠ ∞) {l : List Axis} (hl : l.length ≤ k) :
    MemLp (G l) p dx := by
  have h : ENNReal.ofReal d ^ l.length * eLpNorm (G l) p dx < ∞ :=
    (Finset.single_le_sum (fun _ _ => bot_le) (mem_words.mpr hl)).trans_lt
      (lt_top_iff_ne_top.mpr hfinite)
  by_contra hn
  have he := not_lt.mp hn
  change ∞ ≤ eLpNorm (G l) p dx at he
  rw [top_unique he, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hd).ne')] at h
  exact lt_irrefl _ h

/-- Extracts the triangle bound for every integrability exponent from the same family of weak derivatives. -/
private theorem weak_order_bound {F : Torus → Torus} {J : Torus → ℝ} {l : List Axis}
    (hp : 1 ≤ p) (hF : MeasurePreserving F dx dx) (hd : 0 ≤ d) (hθ : 0 < θ)
    (hg : ∀ j : List Axis, j.length ≤ l.length → Integrable (g j) dx)
    (hG : Integrable (G l) dx) (hJ : ∀ y, 1 ≤ J y)
    (hb : ∀ᵐ y ∂dx, J y * (θ * d) ^ l.length * ‖G l (F y)‖ ≤
      ∑ j ∈ words l.length, (θ * d) ^ j.length * ‖g j y‖) :
    ENNReal.ofReal d ^ l.length * eLpNorm (G l) p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g := by
  refine order_bound (l := l) hp hF hG.aestronglyMeasurable
    (fun j hj => (hg j hj).aestronglyMeasurable) hd hθ.le ?_
  filter_upwards [hb] with y hy
  rw [mul_assoc] at hy
  have h := (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (mul_nonneg hθ.le hd) _)
    (norm_nonneg _)) (hJ y)).trans hy
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (inv_pos.mpr hθ).le l.length)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hθ.ne'] at h'

/-- Fixes the damping coefficient given uniform constants for the envelope and drift up to order six. -/
@[expose] def star (A D : ℝ) : ℝ := max 1 (126 * (A + 3 * D))

private theorem one_le_star (A D : ℝ) : 1 ≤ star A D := le_max_left _ _

private theorem star_reserve {A D : ℝ} (hk : k ≤ 6) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hS : ∀ j < k, S j ≤ A) (hV : ∀ j < k, V j ≤ D) :
    star A D / 2 ≤ star A D - cost (star A D) (star A D)⁻¹ S V k :=
  half_reserve hk (one_le_star A D) (le_max_right _ _) hA hD hS hV

end CriticalNS.Damped

end Shard_DampedSobolev

section Shard_DampedBands

/-!
# Envelope Aggregation over Physical Frequency Bands

Positions are normalized to period 1: physical wavelength r corresponds to r/L
on the unit torus with unchanged velocity amplitude, drift v/L in unit
coordinates, and unrescaled envelope and time. Each retained wavelength r ≥ d
contributes (d/r)^j to j-th order envelope derivatives and (d/r)^(j−1) to
j-th order drift derivatives.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set
open scoped ContDiff

variable {L d r : ℝ} {k : ℕ} {S V : ℕ → ℝ} {x : Vec}

/-! Physical estimates for a single wavelength: r and L are physical lengths,
partial derivatives are computed on the unit torus, and the damping has not
yet been multiplied by the global constant. -/
structure BandBoundsAt (L r : ℝ) (k : ℕ) (S V : ℕ → ℝ)
    (v : Slice) (M : Torus → ℝ) (y : Torus) : Prop where
  nonneg : 0 ≤ M y
  envelope : ∀ l : List Axis, 1 ≤ l.length → l.length ≤ k →
    (r / L) ^ l.length * |partials l M y| ≤ S (l.length - 1) * M y
  velocity : ∀ j (l : List Axis), 1 ≤ l.length → l.length ≤ k →
    (r / L) ^ l.length * |partials l (fun z => v z j) y| ≤ V (l.length - 1) * (r * M y)

theorem BandBoundsAt.majorized {v : Velocity} {t : ℝ} {M : Torus → ℝ}
    (h : BandBoundsAt L r k S V (v t) M (wrap x))
    (hv : SmoothSlice (v t)) (hM : SmoothScalar M) (hL : 0 < L) (hr : 0 < r) :
    MajorizedAt (r / L) k S V (drift L v t) (M ∘ wrap) x := by
  have hscale : 0 < r / L := div_pos hr hL
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro i p hp
    have hb := h.envelope (p ++ [i]) (by simp) (by simpa using hp)
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hb
    have hjet := jet_wrap (g := M) (G := M ∘ wrap) (fun _ => rfl) (smooth_wrap hM) (r / L) (p ++ [i]) x
    rw [jet_append, jet_cons, jet_nil] at hjet
    rw [hjet, abs_mul, abs_of_nonneg (pow_nonneg hscale.le _)]
    simpa only [List.length_append, List.length_singleton, Function.comp_apply] using hb
  · intro i j p hp
    let f (y : Torus) := v t y j
    have hf : ContDiff ℝ ∞ (f ∘ wrap) := smooth_wrap (hv j)
    have hb := h.velocity j (p ++ [i]) (by simp) (by simpa using hp)
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hb
    have hjet :
        jet (r / L) p (step 1 i (fun y => drift L v t y j)) x =
          L⁻¹ * ((r / L) ^ p.length * partials (p ++ [i]) f (wrap x)) := by
      have hf' := jet_wrap (g := f) (G := f ∘ wrap) (fun _ => rfl) hf 1 (p ++ [i]) x
      rw [jet_append, jet_cons, jet_nil, one_pow, one_mul] at hf'
      have hstep : step 1 i (fun y => drift L v t y j) =
          fun y => L⁻¹ * step 1 i (f ∘ wrap) y :=
        jet_const_mul hf 1 [i] L⁻¹
      have he := jet_scale (smooth_step hf 1 i) (r / L) 1 p
      rw [mul_one] at he
      rw [hstep, jet_const_mul (smooth_step hf 1 i), he]
      simp only [hf']
    rw [hjet, abs_mul, abs_of_nonneg (inv_pos.mpr hL).le, abs_mul,
      abs_of_nonneg (pow_nonneg hscale.le _)]
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = (r / L) ^ (p.length + 1) * |partials (p ++ [i]) f (wrap x)| := by
        rw [pow_succ, div_eq_mul_inv]; ring
      _ ≤ V p.length * (r * M (wrap x)) := hb
      _ = _ := mul_left_comm _ _ _


theorem MajorizedAt.rescale {v : Vec → Vec} {M : Vec → ℝ}
    (h : MajorizedAt r k S V v M x) (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MajorizedAt (ρ * r) k (fun j => ρ ^ (j + 1) * S j) (fun j => ρ ^ j * V j) v M x := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro i p hp
    have hs : step (ρ * r) i M = fun y => ρ * step r i M y := by
      funext y
      rw [step, step, mul_assoc]
    rw [hs, jet_const_mul (smooth_step hM r i), jet_scale (smooth_step hM r i),
      abs_mul, abs_of_nonneg hρ, abs_mul, abs_of_nonneg (pow_nonneg hρ _)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.envelope i p hp) (pow_nonneg hρ _)) hρ).trans
    exact le_of_eq (by rw [pow_succ]; ring)
  · intro i j p hp
    rw [jet_scale (smooth_step (smooth_coord hv j) 1 i), abs_mul,
      abs_of_nonneg (pow_nonneg hρ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.drift i j p hp) (pow_nonneg hρ _)

private theorem MajorizedAt.shrink {v : Vec → Vec} {M : Vec → ℝ}
    (h : MajorizedAt r k S V v M x) (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M)
    (hr : 0 < r) (hd : 0 ≤ d) (hdr : d ≤ r) :
    MajorizedAt d k S V v M x := by
  have hρ := div_nonneg hd hr.le
  have hρ1 := (div_le_one hr).mpr hdr
  have h' := h.rescale hv hM hρ
  rw [div_mul_cancel₀ _ hr.ne'] at h'
  refine ⟨h.nonneg, ?_, ?_⟩
  · intro i p hp
    refine (h'.envelope i p hp).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left ((abs_nonneg _).trans (h.envelope i p hp)) (pow_le_one₀ hρ hρ1)
  · intro i j p hp
    refine (h'.drift i j p hp).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left ((abs_nonneg _).trans (h.drift i j p hp)) (pow_le_one₀ hρ hρ1)

section Aggregate

variable {ι : Type} {J : Finset ι} {v : ι → Vec → Vec} {M : ι → Vec → ℝ}

private theorem jet_step_sum (hM : ∀ j ∈ J, ContDiff ℝ ∞ (M j)) (w z : ℝ) (p : List Axis) (i : Axis) :
    jet w p (step z i (∑ j ∈ J, M j)) =
      ∑ j ∈ J, jet w p (step z i (M j)) := by
  have hs : step z i (∑ j ∈ J, M j) = ∑ j ∈ J, step z i (M j) :=
    jet_sum hM z [i]
  rw [hs]
  exact jet_sum (fun j hj => smooth_step (hM j hj) z i) w p

/-- Aggregation uses only nonnegativity and pointwise bounds per wavelength, incurring no factor for the number of bands. -/
private theorem majorized_sum (hv : ∀ j ∈ J, ContDiff ℝ ∞ (v j))
    (hM : ∀ j ∈ J, ContDiff ℝ ∞ (M j))
    (h : ∀ j ∈ J, MajorizedAt d k S V (v j) (M j) x) :
    MajorizedAt d k S V (∑ j ∈ J, v j) (∑ j ∈ J, M j) x := by
  have hcoord (i : Axis) :
      (fun y => (∑ j ∈ J, v j) y i) = ∑ j ∈ J, (fun y => v j y i) := by
    funext y
    rw [Finset.sum_apply, Finset.sum_apply]
    exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => v j y) J
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j hj => (h j hj).nonneg
  · intro i p hp
    rw [jet_step_sum hM, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => (h j hj).envelope i p hp)
  · intro i l p hp
    rw [hcoord, jet_step_sum (M := fun j y => v j y l) (fun j hj => smooth_coord (hv j hj) l),
      Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => (h j hj).drift i l p hp)

end Aggregate

section Assembly

variable {ι : Type} {J : Finset ι} {v : ι → Velocity} {M : ι → ℝ → Torus → ℝ}
  {R : ι → ℝ} {a b : ℝ}

@[expose] def bandDrift (L : ℝ) (J : Finset ι) (v : ι → Velocity) (t : ℝ) : Vec → Vec :=
  ∑ j ∈ J, drift L (v j) t

@[expose] def bandEnvelope (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (t : ℝ) : Vec → ℝ :=
  ∑ j ∈ J, M j t ∘ wrap

theorem bandDrift_eq (L : ℝ) (J : Finset ι) (v : ι → Velocity) :
    bandDrift L J v = drift L (∑ j ∈ J, v j) := by
  funext t x
  simp only [bandDrift, drift, Finset.sum_apply, Finset.smul_sum]

theorem bandEnvelope_apply (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (t : ℝ) (x : Vec) :
    bandEnvelope J M t x = ∑ j ∈ J, M j t (wrap x) := by
  simp only [bandEnvelope, Finset.sum_apply, Function.comp_apply]

theorem periodic_bandEnvelope (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (I : Set ℝ) :
    PeriodicOn (bandEnvelope J M) I := by
  intro t ht x j
  rw [bandEnvelope_apply, bandEnvelope_apply, wrap_shift]

private theorem majorized_bands (hL : 0 < L) (hd : 0 < d) (hR : ∀ j ∈ J, d ≤ R j)
    {t : ℝ} (hv : ∀ j ∈ J, SmoothSlice (v j t)) (hM : ∀ j ∈ J, SmoothScalar (M j t))
    (h : ∀ j ∈ J, BandBoundsAt L (R j) k S V (v j t) (M j t) (wrap x)) :
    MajorizedAt (d / L) k S V (bandDrift L J v t) (bandEnvelope J M t) x := by
  have hu (j : ι) (hj : j ∈ J) : ContDiff ℝ ∞ (drift L (v j) t) :=
    (ContDiff.comp (g := fun y => v j t (project y)) (hv j hj).contDiff
      (PiLp.contDiff_ofLp (p := 2))).const_smul _
  refine majorized_sum (v := fun j => drift L (v j) t) (M := fun j => M j t ∘ wrap) hu
    (fun j hj => smooth_wrap (hM j hj)) ?_
  intro j hj
  have hr := hd.trans_le (hR j hj)
  exact ((h j hj).majorized (hv j hj) (hM j hj) hL hr).shrink (hu j hj)
    (smooth_wrap (hM j hj)) (div_pos hr hL) (div_pos hd hL).le
    (div_le_div_of_nonneg_right (hR j hj) hL.le)

/-- Combines time regularity, the finite constant needed for flow generation, and the divergence-free constraint. -/
private theorem regular_bands
    (hv : ∀ j ∈ J, SpatiallySmooth (fun t => v j t ∘ wrap) (Icc a b))
    (hM : ∀ j ∈ J, SpatiallySmooth (fun t => M j t ∘ wrap) (Icc a b))
    (hdiv : ∀ j ∈ J, ∀ t ∈ Icc a b, ∀ y, divergenceX (v j t) y = 0)
    (L : ℝ) :
    SpatiallySmooth (bandDrift L J v) (Icc a b) ∧
    SpatiallySmooth (bandEnvelope J M) (Icc a b) ∧
    PeriodicOn (bandDrift L J v) (Icc a b) ∧
    PeriodicOn (bandEnvelope J M) (Icc a b) ∧
    ∃ K : NNReal, PDE.Analysis.ODE.IsC1FieldOn (bandDrift L J v)
      (fun t => fderiv ℝ (bandDrift L J v t)) a b K ∧
      ∀ t ∈ Icc a b, ∀ x,
        LinearMap.trace ℝ Vec (fderiv ℝ (bandDrift L J v t) x).toLinearMap = 0 := by
  have hU (j : ι) (hj : j ∈ J) := smooth_drift L (hv j hj)
  have hsm : SpatiallySmooth (bandDrift L J v) (Icc a b) :=
    smooth_family_sum (F := fun j => drift L (v j)) hU
  have hp : PeriodicOn (bandDrift L J v) (Icc a b) := by
    rw [bandDrift_eq]
    exact periodic_drift _ _ _
  obtain ⟨K, hK⟩ := exists_C1_periodic hsm hp
  refine ⟨hsm, smooth_family_sum (F := fun j t => M j t ∘ wrap) hM,
    hp, periodic_bandEnvelope J M _, K, hK, ?_⟩
  refine trace_family_sum (v := fun j => drift L (v j)) hU ?_
  intro j hj t ht x
  have hresp : SmoothSlice (v j t) := fun i =>
    contDiff_of_lift (f := fun y => v j t y i) (fun _ => rfl) (((hv j hj).coord i).slice ht)
  rw [trace_drift L hresp, hdiv j hj t ht, mul_zero]

end Assembly

end CriticalNS.Damped

end Shard_DampedBands

section Shard_DampedFrequency

/-!
# Time Regularity for Finite-Spectrum Families

Only continuity in time of each retained Fourier coefficient is required; joint
continuity of spatial derivatives of arbitrary order in time follows from finite
summation. For the drift, finite multipliers are first shown to commute with
divergence, including when the zero frequency is retained.
-/

namespace CriticalNS.Damped

open Chart Hill CriticalNS.Fourier Set MeasureTheory UnitAddTorus PDE.Analysis
open scoped ContDiff

variable {I : Set ℝ} {a b : ℝ} {m : (Axis → ℤ) → ℂ}

private theorem smooth_time_only {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f I) : SpatiallySmooth (fun t _ => f t) I := by
  intro n
  have hc : ContinuousOn (fun z : ℝ × Vec => f z.1) (I ×ˢ univ) :=
    hf.comp continuousOn_fst (fun _ hz => hz.1)
  cases n with
  | zero => exact isSmoothFamilyOn_zero_iff.mpr hc
  | succ n =>
    rw [isSmoothFamilyOn_succ_iff]
    refine ⟨fun _ _ => differentiable_const _, hc, ?_⟩
    simp only [fderiv_fun_const]
    exact isSmoothFamilyOn_const contDiff_const

theorem smooth_finite_synthesis {c : ℝ → (Axis → ℤ) → ℂ} (J : Finset (Axis → ℤ))
    (h : ∀ t ∈ I, ∀ k ∉ J, c t k = 0)
    (hc : ∀ k ∈ J, ContinuousOn (fun t => c t k) I) :
    SpatiallySmooth (fun t => realSynthesis (c t) ∘ wrap) I := by
  let Z (k : Axis → ℤ) (t : ℝ) (x : Vec) := c t k * mFourier k (wrap x)
  have hZ (k : Axis → ℤ) (hk : k ∈ J) : SpatiallySmooth (Z k) I := by
    have hmode : ContDiff ℝ ∞ (fun x => mFourier k (wrap x)) :=
      (contDiff_mFourier_project k).comp PiLp.contDiff_ofLp
    exact fun n => IsSmoothFamilyOn.bilinear (ContinuousLinearMap.mul ℝ ℂ)
      (smooth_time_only (hc k hk) n) (isSmoothFamilyOn_const (contDiff_infty.mp hmode n))
  intro n
  refine (IsSmoothFamilyOn.clm_comp Complex.reCLM
    (smooth_family_sum (F := Z) hZ n)).congr (fun t ht => ?_)
  funext x
  change Complex.re ((∑ k ∈ J, Z k t) x) = realSynthesis (c t) (wrap x)
  simp only [Finset.sum_apply, realSynthesis, synthesis]
  rw [tsum_eq_sum (s := J) (fun k hk => by rw [h t ht k hk, zero_mul])]

private theorem smooth_scalar_multiplier {f : ℝ → Torus → ℝ} (hm : FiniteSymbol m)
    (hf : ∀ k, m k ≠ 0 → ContinuousOn
      (fun t => mFourierCoeff (fun y => (f t y : ℂ)) k) I) :
    SpatiallySmooth (fun t => scalarMultiplier m (f t) ∘ wrap) I := by
  refine smooth_finite_synthesis (c := fun t k =>
    m k * mFourierCoeff (fun y => (f t y : ℂ)) k) hm.1.toFinset ?_ ?_
  · intro t ht k hk
    have hz : m k = 0 := by simpa [Function.mem_support] using hk
    rw [hz, zero_mul]
  · intro k hk
    exact continuousOn_const.mul (hf k (by simpa [Function.mem_support] using hk))

private theorem smooth_vector_multiplier {v : Velocity} (hm : FiniteSymbol m)
    (hv : ∀ k, m k ≠ 0 → ∀ i, ContinuousOn
      (fun t => mFourierCoeff (fun y => (v t y i : ℂ)) k) I) :
    SpatiallySmooth (fun t => vectorMultiplier m (v t) ∘ wrap) I := by
  let Z (i : Axis) (t : ℝ) (x : Vec) := vectorMultiplier m (v t) (wrap x) i • axis i
  have hZ (i : Axis) (_ : i ∈ Finset.univ) : SpatiallySmooth (Z i) I :=
    fun n => IsSmoothFamilyOn.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (axis i))
      (smooth_scalar_multiplier (f := fun t y => v t y i) hm (fun k hk => hv _ hk i) n)
  intro n
  refine (smooth_family_sum (F := Z) hZ n).congr fun t _ => ?_
  funext x
  rw [Finset.sum_apply]
  exact axes_sum _

private theorem divergence_multiplier {v : Slice} (hm : FiniteSymbol m) (hv : SmoothSlice v) :
    divergenceX (vectorMultiplier m v) = scalarMultiplier m (divergenceX v) := by
  refine smooth_ext_of_mFourierCoeff (smooth_divergenceX (hm.smooth_vector _))
    (hm.smooth_scalar _) (fun k => ?_)
  rw [hm.coeff_scalar]
  unfold divergenceX
  rw [mFourierCoeff_divergence (hm.smooth_vector v),
    mFourierCoeff_divergence hv]
  simp only [vectorMultiplier_apply, hm.coeff_scalar, mul_left_comm _ (m k), ← Finset.mul_sum]

theorem divergence_multiplier_zero {v : Slice} (hm : FiniteSymbol m) (hv : SmoothSlice v)
    (hdiv : divergenceX v = 0) : divergenceX (vectorMultiplier m v) = 0 := by
  rw [divergence_multiplier hm hv, hdiv]
  funext y
  rw [hm.scalar_eq_integral (show Integrable (0 : Torus → ℝ) dx from integrable_zero _ _ _)]
  simp

/-! On a closed time interval, joint continuity implies continuity of every Fourier coefficient. -/
private theorem continuousOn_coeff {f : ℝ → Torus → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) (k : Axis → ℤ) :
    ContinuousOn (fun t => mFourierCoeff (fun y => (f t y : ℂ)) k) (Icc a b) := by
  let G (t : ℝ) (y : Torus) := (f t y : ℂ) * mFourier (-k) y
  have hc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).mul
      ((mFourier (-k)).continuous.comp continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  simp_rw [mFourierCoeff_eq_integral_dx]
  refine continuousOn_of_dominated (F := G) (bound := fun _ => C) ?_
    (fun t ht => .of_forall fun y => hC (t,y) ⟨ht, mem_univ _⟩) (integrable_const _) ?_
  · intro t ht
    have hct : Continuous (G t) := hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)
    exact hct.aestronglyMeasurable
  · exact .of_forall fun y => hc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht, mem_univ _⟩)

private theorem continuousOn_coeff_vector {v : Velocity}
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (k : Axis → ℤ) (i : Axis) :
    ContinuousOn (fun t => mFourierCoeff (fun y => (v t y i : ℂ)) k) (Icc a b) :=
  continuousOn_coeff (f := fun t y => v t y i)
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp_continuousOn hv) k

theorem smooth_multiplier_of_continuous {v : Velocity} (hm : FiniteSymbol m)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    SpatiallySmooth (fun t => vectorMultiplier m (v t) ∘ wrap) (Icc a b) := by
  exact smooth_vector_multiplier hm (fun k _ i => continuousOn_coeff_vector hv k i)

/-- Continuity of the coefficients for low-regularity data suffices for joint continuity of the finite projection on the torus. -/
private theorem continuousOn_scalar_multiplier {f : ℝ → Torus → ℝ} (hm : FiniteSymbol m)
    (hf : ∀ k, m k ≠ 0 → ContinuousOn
      (fun t => mFourierCoeff (fun y => (f t y : ℂ)) k) I) :
    ContinuousOn (fun q : ℝ × Torus => scalarMultiplier m (f q.1) q.2) (I ×ˢ univ) := by
  let J := hm.1.toFinset
  let c (k : Axis → ℤ) (q : ℝ × Torus) :=
    m k * mFourierCoeff (fun y => (f q.1 y : ℂ)) k * mFourier k q.2
  have hc (k : Axis → ℤ) (hk : k ∈ J) : ContinuousOn (c k) (I ×ˢ univ) := by
    have hn : m k ≠ 0 := by simpa [J, Function.mem_support] using hk
    exact (continuousOn_const.mul ((hf k hn).comp (continuousOn_fst (s := I ×ˢ (univ : Set Torus)))
      (fun _ hq => hq.1))).mul
      ((mFourier k).continuous.comp continuous_snd).continuousOn
  refine (Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum J hc)).congr
    (fun q _ => ?_)
  symm
  change Complex.re (∑ k ∈ J, c k q) = scalarMultiplier m (f q.1) q.2
  unfold scalarMultiplier realSynthesis synthesis
  exact congrArg Complex.re (tsum_eq_sum (s := J) (fun k hk => by
    have he : m k = 0 := by simpa [J, Function.mem_support] using hk
    simp only [c, he, zero_mul])).symm

private theorem continuousOn_vector_multiplier {v : Velocity} (hm : FiniteSymbol m)
    (hv : ∀ k, m k ≠ 0 → ∀ i, ContinuousOn
      (fun t => mFourierCoeff (fun y => (v t y i : ℂ)) k) I) :
    ContinuousOn (fun q : ℝ × Torus => vectorMultiplier m (v q.1) q.2) (I ×ˢ univ) := by
  let Z (i : Axis) (q : ℝ × Torus) := vectorMultiplier m (v q.1) q.2 i • axis i
  have hZ (i : Axis) (_ : i ∈ Finset.univ) : ContinuousOn (Z i) (I ×ˢ univ) :=
    (continuousOn_scalar_multiplier (f := fun t y => v t y i) hm
      (fun k hk => hv k hk i)).smul continuousOn_const
  exact (continuousOn_finsetSum _ hZ).congr fun q _ => (axes_sum _).symm

end CriticalNS.Damped

end Shard_DampedFrequency

section Shard_DampedEnvelope

/-!
# Order-by-Order Derivative Bounds from Band-Limited Positive Envelopes

For a velocity band of wavelength r, the envelope need only be nonnegative, of
frequency radius Q, slowly varying, and dominating the velocity amplitude.
Constants at each order depend explicitly on Q, the slow-variation constant A,
the degree p, the domination constant C, and moments of the fixed low-pass kernel.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier UnitAddTorus

/-! Maximum of kernel moments over all directions of a given order. -/
@[expose] def momentMax (p n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun v : Fin n → Axis =>
    kernelMoment (derivsProfile (List.ofFn v) lowProfile) p

private theorem moment_le_max (p : ℕ) (l : List Axis) :
    kernelMoment (derivsProfile l lowProfile) p ≤ momentMax p l.length := by
  have h := Finset.le_sup' (fun v : Fin l.length → Axis =>
    kernelMoment (derivsProfile (List.ofFn v) lowProfile) p) (Finset.mem_univ l.get)
  rw [List.ofFn_get] at h
  exact h

theorem momentMax_nonneg (p n : ℕ) : 0 ≤ momentMax p n :=
  (kernelMoment_nonneg _ _).trans (Finset.le_sup' (fun v : Fin n → Axis =>
    kernelMoment (derivsProfile (List.ofFn v) lowProfile) p)
      (Finset.mem_univ (fun _ => (0 : Axis))))

/-- Index j starts at 0 and corresponds to spatial partial derivatives of order j + 1. -/
@[expose] def bernsteinCosts (p : ℕ) (Q A : ℝ) (j : ℕ) : ℝ :=
  Q ^ (j + 1) * momentMax p (j + 1) * A

private theorem bernsteinCosts_nonneg (p : ℕ) {Q A : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (j : ℕ) : 0 ≤ bernsteinCosts p Q A j :=
  mul_nonneg (mul_nonneg (pow_nonneg hQ _) (momentMax_nonneg p _)) hA

/-- Common upper bound for the main lemma, maximized only over the fixed six orders. -/
@[expose] def throughSix (P : ℕ → ℝ) :=
  (Finset.range 6).sup' (by simp) P

private theorem le_throughSix (P : ℕ → ℝ) {j : ℕ} (hj : j < 6) : P j ≤ throughSix P :=
  Finset.le_sup' _ (Finset.mem_range.mpr hj)

private theorem throughSix_nonneg {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j) : 0 ≤ throughSix P :=
  (hP 0).trans (le_throughSix _ (by decide))

variable {h L r Q A B C : ℝ} {p k : ℕ} {M : Torus → ℝ} {v : Slice}

theorem uniform_bernstein {f : Torus → ℝ}
    (hh : 0 < h) (hQ : 1 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : SmoothScalar f)
    (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0)
    (x : Torus) (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h) ^ p * (A * B))
    (l : List Axis) (hl : 1 ≤ l.length) :
    h ^ l.length * |partials l f x| ≤ bernsteinCosts p Q A (l.length - 1) * B := by
  refine (weighted_bernstein_band hh hQ hf hband (mul_nonneg hA hB) x hb l).trans ?_
  rw [bernsteinCosts, Nat.sub_add_cancel hl, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (moment_le_max p l) (pow_nonneg (zero_le_one.trans hQ) _)) hA) hB

private theorem band_coord_support (hh : 0 < h) (v : Slice) (i : Axis) (k : Axis → ℤ)
    (hk : 2 < ‖scaledFrequency h k‖) :
    mFourierCoeff (fun y => (vectorMultiplier (bandSymbol h) v y i : ℂ)) k = 0 := by
  have he : bandSymbol h k = 0 :=
    by_contra fun hne => (bandSymbol_ne_zero_iff h k |>.mp hne).2.not_ge hk.le
  change mFourierCoeff
    (fun y => (scalarMultiplier (bandSymbol h) (fun z => v z i) y : ℂ)) k = 0
  rw [(finite_bandSymbol hh).coeff_scalar, he, zero_mul]


/-- Derivative estimates for a single physical band: domination is required only at order zero, with derivatives supplied by low-pass reproduction. -/
private theorem bounds_of_envelope (hL : 0 < L) (hr : 0 < r) (hQ : 1 ≤ Q)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : SmoothScalar M) (hn : ∀ y, 0 ≤ M y)
    (hband : ∀ q, Q < ‖scaledFrequency (r / L) q‖ →
      mFourierCoeff (fun y => (M y : ℂ)) q = 0)
    (hslow : ∀ y z, M z ≤ (1 + flatDist y z / (r / L)) ^ p * (A * M y))
    (hdom : ∀ y, ‖vectorMultiplier (bandSymbol (r / L)) v y‖ ≤ C * (r * M y))
    (y : Torus) (k : ℕ) :
    BandBoundsAt L r k (bernsteinCosts p Q A) (bernsteinCosts p 2 (A * C))
      (vectorMultiplier (bandSymbol (r / L)) v) M y := by
  have hh := div_pos hr hL
  refine ⟨hn y, ?_, ?_⟩
  · intro l hl _
    refine uniform_bernstein hh hQ hA (hn y) hM hband y (fun z => ?_) l hl
    rw [abs_of_nonneg (hn z)]
    exact hslow y z
  · intro j l hl _
    refine uniform_bernstein hh (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg hA hC)
      (mul_nonneg hr.le (hn y)) ((finite_bandSymbol hh).smooth_vector v j)
      (band_coord_support hh v j) y (fun z => ?_) l hl
    rw [← Real.norm_eq_abs]
    refine ((PiLp.norm_apply_le _ _).trans (hdom z)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hslow y z) hr.le)
      hC).trans_eq (by ring)

/-- Deduces physically normalized pointwise bounds for the drift and total envelope from finitely many physical projections and their slowly varying envelopes. -/
private theorem majorized_of_envelopes {ι : Type} {J : Finset ι} {R : ι → ℝ} {d : ℝ}
    {v : Velocity} {M : ι → ℝ → Torus → ℝ} {t : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hR : ∀ j ∈ J, d ≤ R j)
    (hQ : 1 ≤ Q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM : ∀ j ∈ J, SmoothScalar (M j t)) (hn : ∀ j ∈ J, ∀ y, 0 ≤ M j t y)
    (hband : ∀ j ∈ J, ∀ q, Q < ‖scaledFrequency (R j / L) q‖ →
      mFourierCoeff (fun y => (M j t y : ℂ)) q = 0)
    (hslow : ∀ j ∈ J, ∀ y z,
      M j t z ≤ (1 + flatDist y z / (R j / L)) ^ p * (A * M j t y))
    (hdom : ∀ j ∈ J, ∀ y,
      ‖vectorMultiplier (bandSymbol (R j / L)) (v t) y‖ ≤ C * (R j * M j t y))
    (x : Vec) (k : ℕ) :
    MajorizedAt (d / L) k (bernsteinCosts p Q A) (bernsteinCosts p 2 (A * C))
      (bandDrift L J (fun j s => vectorMultiplier (bandSymbol (R j / L)) (v s)) t)
      (bandEnvelope J M t) x := by
  exact majorized_bands hL hd hR
    (fun j hj => (finite_bandSymbol (div_pos (hd.trans_le (hR j hj)) hL)).smooth_vector _)
    hM (fun j hj => bounds_of_envelope hL (hd.trans_le (hR j hj)) hQ hA hC (hM j hj)
      (hn j hj) (hband j hj) (hslow j hj) (hdom j hj) _ _)

end CriticalNS.Damped

end Shard_DampedEnvelope

section Shard_DampedConvolution

/-!
# Single-Band Envelope from a Positive Convolution Kernel

At spatial scale r/L, the slow-variation bound of the positive kernel yields that
of the nonnegative convolution, while pointwise domination by the reproducing
kernel bounds the velocity band. Absolute values enter only the convolution
input, avoiding spatial differentiation of |v|.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory UnitAddTorus Rotations
open scoped Real FourierTransform

variable {L r h A B C Q a b : ℝ} {p : ℕ} {σ : (Axis → ℤ) → ℂ}
  {v : Slice} {f : Torus → ℝ}

theorem nonneg_convolution (hσ : FiniteSymbol σ) (hn : ∀ x, 0 ≤ kernel σ x)
    (hf : Integrable f dx) (hf' : ∀ x, 0 ≤ f x) (x : Torus) :
    0 ≤ scalarMultiplier σ f x := by
  rw [hσ.scalar_eq_integral hf]
  exact integral_nonneg fun y => mul_nonneg (hn _) (hf' y)

theorem slow_convolution (hσ : FiniteSymbol σ)
    (hs : ∀ x y, kernel σ y ≤ (1 + flatDist x y / h) ^ p * (A * kernel σ x))
    (hf : Integrable f dx) (hf' : ∀ x, 0 ≤ f x) (x y : Torus) :
    scalarMultiplier σ f y ≤ (1 + flatDist x y / h) ^ p * (A * scalarMultiplier σ f x) := by
  have hi (z : Torus) : Integrable (fun w => kernel σ (z-w) * f w) dx :=
    integrable_smul_convolution hσ.smooth_kernel.continuous hf z
  rw [hσ.scalar_eq_integral hf, hσ.scalar_eq_integral hf,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hi y) (((hi x).const_mul A).const_mul _) (fun z => ?_)
  have h' := hs (x-z) (y-z)
  rw [flatDist_sub] at h'
  exact (mul_le_mul_of_nonneg_right h' (hf' z)).trans_eq (by ring)

private theorem low_reproduces_band (hh : 0 < h) (v : Slice) :
    vectorMultiplier (lowSymbol (h/2)) (vectorMultiplier (bandSymbol h) v) =
      vectorMultiplier (bandSymbol h) v := by
  ext x i
  rw [vectorMultiplier_apply]
  exact congrFun (reproduced_of_bound hh (by norm_num : (0 : ℝ) < 2)
    ((finite_bandSymbol hh).smooth_vector v i) (band_coord_support hh v i)) x

/-! Divides the modulus of the raw physical velocity band by the physical wavelength before applying the positive kernel. -/
@[expose] def envelope (σ : (Axis → ℤ) → ℂ) (r : ℝ) (v : Slice) : Torus → ℝ :=
  scalarMultiplier σ (fun y => r⁻¹ * ‖v y‖)

theorem envelope_smooth (hσ : FiniteSymbol σ) (r : ℝ) (v : Slice) :
    SmoothScalar (envelope σ r v) :=
  hσ.smooth_scalar _

private theorem envelope_eq (hσ : FiniteSymbol σ) (r : ℝ) (v : Slice) (y : Torus) :
    envelope σ r v y = r⁻¹ * scalarMultiplier σ (fun z => ‖v z‖) y :=
  congrFun (hσ.scalar_const_mul _ _) y

private theorem envelope_nonneg (hσ : FiniteSymbol σ) (hn : ∀ x, 0 ≤ kernel σ x)
    (hr : 0 < r) (hv : Integrable v dx) (x : Torus) :
    0 ≤ envelope σ r v x :=
  nonneg_convolution hσ hn (hv.norm.const_mul r⁻¹) (fun _ => by positivity) x

private theorem envelope_slow (hσ : FiniteSymbol σ) (hr : 0 < r) (hv : Integrable v dx)
    (hs : ∀ x y, kernel σ y ≤ (1 + flatDist x y / h) ^ p * (A * kernel σ x))
    (x y : Torus) :
    envelope σ r v y ≤ (1 + flatDist x y / h) ^ p * (A * envelope σ r v x) :=
  slow_convolution hσ hs (hv.norm.const_mul r⁻¹) (fun _ => by positivity) x y

private theorem envelope_band (hσ : FiniteSymbol σ)
    (hs : ∀ k, Q < ‖scaledFrequency h k‖ → σ k = 0)
    (r : ℝ) (v : Slice) (k : Axis → ℤ) (hk : Q < ‖scaledFrequency h k‖) :
    mFourierCoeff (fun x => (envelope σ r v x : ℂ)) k = 0 := by
  rw [envelope, hσ.coeff_scalar, hs k hk, zero_mul]

private theorem envelope_dominates (hσ : FiniteSymbol σ) (hr : 0 < r) (hh : 0 < h)
    (hlow : ∀ x, |kernel (lowSymbol (h/2)) x| ≤ C * kernel σ x)
    (v : Slice) (x : Torus) :
    ‖vectorMultiplier (bandSymbol h) v x‖ ≤
      C * (r * envelope σ r (vectorMultiplier (bandSymbol h) v) x) := by
  let w := vectorMultiplier (bandSymbol h) v
  have hw : Integrable w dx := ((finite_bandSymbol hh).smooth_vector v).integrable
  have hl := finite_lowSymbol (half_pos hh)
  have hrep : w x = ∫ y, kernel (lowSymbol (h/2)) (x-y) • w y ∂dx :=
    (congrFun (low_reproduces_band hh v) x).symm.trans (hl.vector_eq_integral hw x)
  rw [envelope_eq hσ, mul_inv_cancel_left₀ hr.ne', hσ.scalar_eq_integral hw.norm,
    ← integral_const_mul]
  change ‖w x‖ ≤ _
  rw [hrep]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_smul_convolution hl.smooth_kernel.continuous hw x).norm
      ((integrable_smul_convolution hσ.smooth_kernel.continuous hw.norm x).const_mul C) ?_)
  intro y
  simp only [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hlow _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- Physical wavelength r corresponds to h = r/L; the pushforward factor for the reproducing wavelength h/2 equals πh. -/
private theorem low_compare_scaled {W : Vec → ℝ} {c : ℝ}
    (hσ : FiniteSymbol σ) (hh : 0 < h) (hW : Integrable W)
    (ht : ∀ k, 𝓕 (fun y => (W y : ℂ)) (h • frequency k) = σ k)
    (hc : 0 < c) (hl : ∀ z, c / (1 + ‖z‖) ^ p ≤ W z) (x : Torus) :
    |kernel (lowSymbol (h/2)) x| ≤ comparisonCost p c * kernel σ x := by
  obtain ⟨hi, hF⟩ := Kernel.inverse_kernel smooth_lowProfile compactSupport_lowProfile
  refine (finite_lowSymbol (half_pos hh)).compare_scaled hσ hi hW
    (mul_pos Real.pi_pos hh) hh ?_ ht ?_ x
  · intro k
    rw [hF, show π * h = 2 * π * (h / 2) by ring]
    rfl
  · intro z
    rw [mul_div_cancel_right₀ _ hh.ne']
    exact low_dominated hc hl z

private theorem envelope_mass_le (hσ : FiniteSymbol σ) (hr : 0 < r) (hv : Integrable v dx) :
    (∫ x, |envelope σ r v x| ∂dx) ≤
      (∫ x, |kernel σ x| ∂dx) * (r⁻¹ * ∫ y, ‖v y‖ ∂dx) := by
  have h := hσ.integral_abs_scalar_le (hv.norm.const_mul r⁻¹)
  simpa only [envelope, abs_mul, abs_of_pos (inv_pos.mpr hr), abs_norm, integral_const_mul] using h

private theorem envelope_sup_le (hσ : FiniteSymbol σ) (hr : 0 < r) (hv : Integrable v dx)
    (hb : ∀ᵐ y ∂dx, ‖v y‖ ≤ B) (x : Torus) :
    |envelope σ r v x| ≤ (∫ z, |kernel σ z| ∂dx) * (r⁻¹ * B) := by
  refine hσ.abs_scalar_le (hv.norm.const_mul r⁻¹) ?_ x
  filter_upwards [hb] with y hy
  rw [abs_mul, abs_of_pos (inv_pos.mpr hr), abs_norm]
  exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr hr).le


/-- Total mass of the envelope is read directly from the zero frequency. -/
private theorem envelope_mass (hσ : FiniteSymbol σ) (r : ℝ) (v : Slice) :
    (∫ x, envelope σ r v x ∂dx) =
      (∫ x, kernel σ x ∂dx) * (r⁻¹ * ∫ y, ‖v y‖ ∂dx) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hσ.integral_kernel, ← mFourierCoeff_zero_frequency,
    ← integral_const_mul, ← mFourierCoeff_zero_frequency]
  exact hσ.coeff_scalar _ _

/-- Taking the modulus precedes projection, preserving joint continuity of every spatial derivative in time. -/
private theorem smooth_envelope_band {v : Velocity}
    (hσ : FiniteSymbol σ) (hh : 0 < h) (r : ℝ)
    (hv : ∀ k, bandSymbol h k ≠ 0 → ∀ i, ContinuousOn
      (fun t => mFourierCoeff (fun y => (v t y i : ℂ)) k) (Icc a b)) :
    SpatiallySmooth (fun t => envelope σ r (vectorMultiplier (bandSymbol h) (v t)) ∘ wrap)
      (Icc a b) := by
  let f (t : ℝ) (x : Torus) := r⁻¹ * ‖vectorMultiplier (bandSymbol h) (v t) x‖
  have hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_vector_multiplier (finite_bandSymbol hh) hv).norm
  exact smooth_scalar_multiplier (f := f) hσ (fun k _ => continuousOn_coeff hf k)

end CriticalNS.Damped

end Shard_DampedConvolution

section Shard_DampedKernel

/-!
# From Euclidean Positive Kernels to Physical Drift Envelopes

A single real kernel W serves all wavelengths. The frequency radius R follows
Mathlib's Fourier convention, kernel moments use scaledFrequency including the
2π phase, and the slow-variation factor is 1.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory UnitAddTorus Rotations
open scoped Real FourierTransform ComplexConjugate

/-! Properties of the Euclidean positive kernel required in applications; W is not assumed differentiable. -/
structure EuclideanEnvelope (W : Vec → ℝ) (p : ℕ) (c R : ℝ) : Prop where
  pos : 0 < c
  integrable : Integrable W
  lower : ∀ z, c / (1 + ‖z‖) ^ p ≤ W z
  slow : ∀ z w, W (z-w) ≤ (1 + ‖w‖) ^ p * W z
  band : ∀ ξ, R < ‖ξ‖ → 𝓕 (fun y => (W y : ℂ)) ξ = 0

@[expose] def envelopeSymbol (W : Vec → ℝ) (h : ℝ) (k : Axis → ℤ) : ℂ :=
  𝓕 (fun y => (W y : ℂ)) (h • frequency k)

@[expose] def envelopeRadius (R : ℝ) : ℝ := max 1 (2 * π * R)

theorem one_le_radius (R : ℝ) : 1 ≤ envelopeRadius R := le_max_left _ _

variable {h L r c R a b : ℝ} {p : ℕ} {W : Vec → ℝ}

private theorem envelopeSymbol_conj (W : Vec → ℝ) (h : ℝ) (k : Axis → ℤ) :
    envelopeSymbol W h (-k) = conj (envelopeSymbol W h k) := by
  unfold envelopeSymbol
  rw [← fourier_scaled_wrap, ← fourier_scaled_wrap, ← integral_conj]
  simp only [neg_neg, map_mul, Complex.conj_ofReal, mFourier_neg, starRingEnd_self_apply]

namespace EuclideanEnvelope

theorem nonneg (hw : EuclideanEnvelope W p c R) (z : Vec) : 0 ≤ W z :=
  le_trans (div_nonneg hw.pos.le (by positivity)) (hw.lower z)

theorem support (hw : EuclideanEnvelope W p c R) (h : ℝ)
    (k : Axis → ℤ) (hk : envelopeRadius R < ‖scaledFrequency h k‖) :
    envelopeSymbol W h k = 0 := by
  have he : ‖scaledFrequency h k‖ = 2 * π * ‖h • frequency k‖ := by
    rw [scaledFrequency, ← smul_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]
  rw [he] at hk
  exact hw.band _ ((mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * π)).mp
    ((le_max_right _ _).trans_lt hk))

theorem finite (hw : EuclideanEnvelope W p c R) (hh : 0 < h) :
    FiniteSymbol (envelopeSymbol W h) :=
  FiniteSymbol.of_radius (R := envelopeRadius R) hh
    (fun k hk => le_of_not_gt (fun h' => hk (hw.support _ k h'))) (envelopeSymbol_conj W h)

theorem kernel_nonneg (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x : Torus) :
    0 ≤ kernel (envelopeSymbol W h) x :=
  (hw.finite hh).nonneg_transfer hw.integrable (a := h) (fun _ => rfl) hw.nonneg x

theorem kernel_slow (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x y : Torus) :
    kernel (envelopeSymbol W h) y ≤
      (1 + flatDist x y / h) ^ p * (1 * kernel (envelopeSymbol W h) x) := by
  have hs := (hw.finite hh).slow_transfer hw.integrable hh (fun _ => rfl) hw.slow x (x-y)
  have he : flatDist (x-y) 0 = flatDist x y := by
    simpa only [sub_self] using flatDist_sub x y y
  rw [sub_sub_cancel, he] at hs
  rwa [one_mul]

theorem kernel_mass (hw : EuclideanEnvelope W p c R) (hh : 0 < h) :
    (∫ x, kernel (envelopeSymbol W h) x ∂dx) = ∫ z, W z := by
  simpa only [mul_one] using (hw.finite hh).real_transfer hw.integrable (a := h)
    (fun _ => rfl) (w := fun _ => 1) continuous_const

theorem kernel_comparison (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x : Torus) :
    |kernel (lowSymbol (h/2)) x| ≤ comparisonCost p c * kernel (envelopeSymbol W h) x :=
  low_compare_scaled (hw.finite hh) hh hw.integrable (fun _ => rfl) hw.pos hw.lower x

end EuclideanEnvelope


@[expose] def velocityBand (L r : ℝ) (v : Velocity) (t : ℝ) : Slice :=
  vectorMultiplier (bandSymbol (r / L)) (v t)

@[expose] def physicalEnvelope (W : Vec → ℝ) (L r : ℝ) (v : Velocity) (t : ℝ) : Torus → ℝ :=
  envelope (envelopeSymbol W (r / L)) r (velocityBand L r v t)

variable {v : Velocity} {t : ℝ}

namespace EuclideanEnvelope

theorem mass (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r) (v : Velocity)
    (t : ℝ) :
    (∫ x, physicalEnvelope W L r v t x ∂dx) =
      (∫ z, W z) * (r⁻¹ * ∫ y, ‖velocityBand L r v t y‖ ∂dx) := by
  rw [physicalEnvelope, envelope_mass (hw.finite (div_pos hr hL)), hw.kernel_mass (div_pos hr hL)]

theorem sup_le (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r) {B : ℝ}
    (hb : ∀ᵐ y ∂dx, ‖velocityBand L r v t y‖ ≤ B) (x : Torus) :
    |physicalEnvelope W L r v t x| ≤ (∫ z, W z) * (r⁻¹ * B) := by
  have hh := div_pos hr hL
  have h := envelope_sup_le (hw.finite hh) hr ((finite_bandSymbol hh).smooth_vector _).integrable
    hb x
  simp_rw [abs_of_nonneg (hw.kernel_nonneg hh _), hw.kernel_mass hh] at h
  exact h

theorem band_smooth (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    SpatiallySmooth (fun t => physicalEnvelope W L r v t ∘ wrap) (Icc a b) :=
  smooth_envelope_band (hw.finite (div_pos hr hL)) (div_pos hr hL) r
    (fun k _ i => continuousOn_coeff_vector hv k i)

theorem band_nonneg (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (v : Velocity) (t : ℝ) (x : Torus) : 0 ≤ physicalEnvelope W L r v t x :=
  envelope_nonneg (hw.finite (div_pos hr hL)) (hw.kernel_nonneg (div_pos hr hL)) hr
    ((finite_bandSymbol (div_pos hr hL)).smooth_vector _).integrable x

end EuclideanEnvelope

end CriticalNS.Damped

end Shard_DampedKernel

section Shard_DampedApplication

/-!
# Application of Lemma 3.1 to the Coarse Drift and Convolution Envelopes

A single Euclidean kernel determines all constants. The finite wavelength set may
be empty, and each retained wavelength need only satisfy ρ ≥ d. The old velocity
need only be space-time continuous on the closed time interval with smooth,
divergence-free slices. Weighted derivatives with physical length d use weight
d/L on the unit torus and volume factor L³ in L¹.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory PDE.Analysis.ODE
open scoped ENNReal NNReal

@[expose] def envelopeCosts (p : ℕ) (R : ℝ) : ℕ → ℝ :=
  bernsteinCosts p (envelopeRadius R) 1

@[expose] def velocityCosts (p : ℕ) (c : ℝ) : ℕ → ℝ :=
  bernsteinCosts p 2 (comparisonCost p c)

@[expose] def dampingCoeff (p : ℕ) (c R : ℝ) : ℝ :=
  star (throughSix (envelopeCosts p R)) (throughSix (velocityCosts p c))

theorem envelopeCosts_nonneg (p : ℕ) (R : ℝ) : ∀ j, 0 ≤ envelopeCosts p R j :=
  bernsteinCosts_nonneg p (zero_le_one.trans (one_le_radius R)) zero_le_one

theorem velocityCosts_nonneg (p : ℕ) {c : ℝ} (hc : 0 ≤ c) : ∀ j, 0 ≤ velocityCosts p c j :=
  bernsteinCosts_nonneg p (by norm_num) (comparisonCost_nonneg p hc)

theorem dampingCoeff_ge (p : ℕ) (c R : ℝ) : 1 ≤ dampingCoeff p c R :=
  one_le_star _ _

variable {ι : Type} {L d R c a b s t : ℝ} {p k : ℕ} {W : Vec → ℝ}
  {v : Velocity} {J : Finset ι} {ρ : ι → ℝ}

private theorem dampingCoeff_reserve (p : ℕ) (R : ℝ) (hc : 0 ≤ c) (hk : k ≤ 6) :
    dampingCoeff p c R / 2 ≤ dampingCoeff p c R -
      cost (dampingCoeff p c R) (dampingCoeff p c R)⁻¹
        (envelopeCosts p R) (velocityCosts p c) k :=
  star_reserve hk (throughSix_nonneg (envelopeCosts_nonneg p R))
    (throughSix_nonneg (velocityCosts_nonneg p hc))
    (fun _ hj => le_throughSix _ (hj.trans_le hk))
    (fun _ hj => le_throughSix _ (hj.trans_le hk))

/-! Physical velocity divided by the spatial period to generate unit-torus position trajectories. -/
@[expose] def coarseDrift (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) : ℝ → Vec → Vec :=
  bandDrift L J (fun j => velocityBand L (ρ j) v)

@[expose] def totalEnvelope (W : Vec → ℝ) (L : ℝ) (J : Finset ι) (ρ : ι → ℝ)
    (v : Velocity) : ℝ → Vec → ℝ :=
  bandEnvelope J (fun j => physicalEnvelope W L (ρ j) v)

/-- Characteristic solution with the same parameter set; d enters through the retained wavelength set J. -/
@[expose] def evolve (W : Vec → ℝ) (p : ℕ) (c R L : ℝ) (J : Finset ι) (ρ : ι → ℝ)
    (v : Velocity) (a b t s : ℝ) (f : Slice) : Slice :=
  advect (coarseDrift L J ρ v)
    (fun r x => dampingCoeff p c R * totalEnvelope W L J ρ v r x) a b t s f

namespace EuclideanEnvelope

theorem majorized (hw : EuclideanEnvelope W p c R) (hL : 0 < L)
    (hd : 0 < d) (hρ : ∀ j ∈ J, d ≤ ρ j) (v : Velocity) (k : ℕ) (t : ℝ) (x : Vec) :
    MajorizedAt (d / L) k (envelopeCosts p R) (velocityCosts p c)
      (coarseDrift L J ρ v t) (totalEnvelope W L J ρ v t) x := by
  have hr (j : ι) (hj : j ∈ J) := hd.trans_le (hρ j hj)
  have hh (j : ι) (hj : j ∈ J) := div_pos (hr j hj) hL
  let M (j : ι) := physicalEnvelope W L (ρ j) v
  have h := majorized_of_envelopes (M := M) (v := v) (t := t) (p := p)
    hL hd hρ (one_le_radius R) zero_le_one (comparisonCost_nonneg p hw.pos.le)
    (fun j hj => envelope_smooth (hw.finite (hh j hj)) _ _)
    (fun j hj => hw.band_nonneg hL (hr j hj) v t)
    (fun j hj => envelope_band (hw.finite (hh j hj)) (hw.support _) _ _)
    (fun j hj => envelope_slow (hw.finite (hh j hj)) (hr j hj)
      ((finite_bandSymbol (hh j hj)).smooth_vector _).integrable (hw.kernel_slow (hh j hj)))
    (fun j hj => envelope_dominates (hw.finite (hh j hj)) (hr j hj)
      (hh j hj) (hw.kernel_comparison (hh j hj)) (v t)) x k
  rw [one_mul] at h
  exact h

theorem regular (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (hρ : ∀ j ∈ J, 0 < ρ j)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0) :
    SpatiallySmooth (coarseDrift L J ρ v) (Icc a b) ∧
    SpatiallySmooth (totalEnvelope W L J ρ v) (Icc a b) ∧
    PeriodicOn (coarseDrift L J ρ v) (Icc a b) ∧
    PeriodicOn (totalEnvelope W L J ρ v) (Icc a b) ∧
    ∃ K : ℝ≥0, IsC1FieldOn (coarseDrift L J ρ v)
      (fun r => fderiv ℝ (coarseDrift L J ρ v r)) a b K ∧
      ∀ r ∈ Icc a b, ∀ x,
        LinearMap.trace ℝ Vec (fderiv ℝ (coarseDrift L J ρ v r) x).toLinearMap = 0 := by
  refine regular_bands (v := fun j => velocityBand L (ρ j) v)
    (M := fun j => physicalEnvelope W L (ρ j) v) ?_ ?_ ?_ L
  · exact fun j hj => smooth_multiplier_of_continuous
      (finite_bandSymbol (div_pos (hρ j hj) hL)) hv
  · exact fun j hj => hw.band_smooth hL (hρ j hj) hv
  · intro j hj r hr y
    exact congrFun (divergence_multiplier_zero
      (finite_bandSymbol (div_pos (hρ j hj) hL)) (hvsm r hr) (hdiv r hr)) y


/-- Smooth application preserving pointwise exponential decay and all order-by-order constants. -/
private theorem evolve_decay (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (hd : 0 < d) (hρ : ∀ j ∈ J, d ≤ ρ j)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {f : Slice} (hf : SmoothSlice f) (l : List Axis) (x : Vec) :
    let C := dampingCoeff p c R
    let u := coarseDrift L J ρ v
    let M := totalEnvelope W L J ρ v
    let w := C⁻¹ * (d/L)
    let lossRate := cost C C⁻¹ (envelopeCosts p R) (velocityCosts p c) l.length
    Real.exp ((C - lossRate) * ∫ r in s..t, M r (flowOn u a b r s x)) *
      w ^ l.length *
      ‖partialsSlice l (evolve W p c R L J ρ v a b t s f)
        (Flow.torusFlow u a b t s (wrap x))‖ ≤
    ∑ j ∈ words l.length, w ^ j.length * ‖partialsSlice j f (wrap x)‖ := by
  obtain ⟨hu, hm, hpu, hpm, _, hfield, _⟩ :=
    hw.regular (J := J) (ρ := ρ) hL (fun j hj => hd.trans_le (hρ j hj)) hv hvsm hdiv
  have hc := zero_le_one.trans (dampingCoeff_ge p c R)
  exact advect_decay hfield hu hm hpu hpm hs ht hst hf (div_pos hd hL).le hc
    (inv_nonneg.mpr hc) (envelopeCosts_nonneg p R) (velocityCosts_nonneg p hw.pos.le) x
    (fun r _ => hw.majorized hL hd hρ v l.length r _) le_rfl

end EuclideanEnvelope

end CriticalNS.Damped

end Shard_DampedApplication

section Shard_PositiveKernel

/-! Convolves the squared modulus of the low-pass kernel with the three-dimensional product weight, serving both positive weights and damped transport. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate Convolution SchwartzMap

@[expose] def positiveKernel (x : Vec) := ∫ y, seed y * decayWeight (x-y) 6

@[expose] def lowerMass := ∫ y, seed y / (1+‖y‖)^36

@[expose] def upperMass := ∫ y, seed y * (1+‖y‖)^36

theorem kernel_comparison (x : Vec) :
    Integrable (fun y => seed y / (1+‖y‖)^36) ∧
    Integrable (fun y => seed y * decayWeight (x-y) 6) ∧
    lowerMass * decayWeight x 6 ≤ positiveKernel x ∧
    positiveKernel x ≤ upperMass * decayWeight x 6 :=
  convolution_weight_comparison (w := fun y => decayWeight y 6) (p := 36)
    (fun y => (decayWeight_pos y 6).le) seed_nonneg (fun y z => decayWeight_shift y z 6)
    (integrable_seed_moment 36) (decayWeight_smooth 6).continuous.measurable seed_continuous.measurable x

theorem lowerMass_pos : 0 < lowerMass := by
  have hc : Continuous (fun y => seed y / (1+‖y‖)^36) :=
    seed_continuous.div ((continuous_const.add continuous_norm).pow 36) (fun _ => by positivity)
  refine (integral_pos_iff_support_of_nonneg (fun y => div_nonneg (seed_nonneg _) (by positivity))
    (kernel_comparison 0).1).mpr (hc.isOpen_support.measure_pos _ ⟨0, ?_⟩)
  exact (div_pos seed_zero (by positivity)).ne'

theorem kernel_lower (x : Vec) : lowerMass / (1+‖x‖)^36 ≤ positiveKernel x := by
  rw [← mul_one_div]
  exact (mul_le_mul_of_nonneg_left (decayWeight_lower x 6) lowerMass_pos.le).trans
    (kernel_comparison x).2.2.1

theorem kernel_pos (x : Vec) : 0 < positiveKernel x :=
  (div_pos lowerMass_pos (by positivity)).trans_le (kernel_lower x)

theorem kernel_slow (x z : Vec) :
    positiveKernel (x-z) ≤ (1+‖z‖)^36 * positiveKernel x := by
  rw [positiveKernel, positiveKernel, ← integral_const_mul]
  refine integral_mono (kernel_comparison (x-z)).2.1
    ((kernel_comparison x).2.1.const_mul _) fun y => ?_
  rw [sub_right_comm]
  exact (mul_le_mul_of_nonneg_left (decayWeight_shift (x-y) z 6) (seed_nonneg y)).trans_eq
    (mul_left_comm _ _ _)

theorem kernel_integrable : Integrable positiveKernel :=
  integrable_seed.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (decayWeight_integrable (n := 6) (by decide))

private theorem kernel_band {ξ : Vec} (h : 4 ≤ ‖ξ‖) :
    𝓕 (fun y => (positiveKernel y : ℂ)) ξ = 0 := by
  have he : (fun y => (positiveKernel y : ℂ)) =
      ((fun y => (seed y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y => (decayWeight y 6 : ℂ))) := by
    funext x
    change ↑(∫ y, seed y * decayWeight (x-y) 6) = ∫ y, (seed y : ℂ) * ↑(decayWeight (x-y) 6)
    simp only [← Complex.ofReal_mul, integral_complex_ofReal]
  rw [he, Real.fourier_mul_convolution_eq (f₁ := fun y => (seed y : ℂ))
    (f₂ := fun y => (decayWeight y 6 : ℂ)) (Complex.ofRealCLM.integrable_comp integrable_seed)
    (Complex.ofRealCLM.integrable_comp (decayWeight_integrable (n := 6) (by decide))), seed_band h,
    zero_mul]

theorem actual_kernel : Damped.EuclideanEnvelope positiveKernel 36 lowerMass 4 :=
  ⟨lowerMass_pos, kernel_integrable, kernel_lower, kernel_slow, fun _ h => kernel_band h.le⟩

end CriticalNS.Scheme

end Shard_PositiveKernel

section Shard_DampedPhysical

/-! Public reformulation of Lemma 3.1: the old velocity lives on a torus of physical side length L and is given in unit coordinates. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Scheme CriticalNS.Fourier
open scoped ENNReal NNReal

variable {ι : Type} {L d a b s t : ℝ} {k : ℕ}
  {v : Velocity} {J : Finset ι} {ρ : ι → ℝ}

/-- Here g l is the ordered weak derivative in unit coordinates; physical derivatives carry the corresponding negative power of L and volume factor L³. -/
@[expose] def physicalNorm (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (g : List Axis → Slice) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal d ^ l.length *
    eLpNorm ((L⁻¹)^l.length • g l) q (boxVolume L⁻¹)

theorem physicalNorm_eq (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (q : ℝ≥0∞)
    (g : List Axis → Slice) :
    physicalNorm L d k q g =
      ENNReal.ofReal (L^3) ^ (1 / q).toReal * weightedNorm (d/L) k q g := by
  rw [physicalNorm, weightedNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [boxVolume, inv_pow L 3, inv_inv, eLpNorm_smul_measure_of_ne_zero
    (ENNReal.ofReal_pos.mpr (pow_pos hL 3)).ne', smul_eq_mul, eLpNorm_const_smul,
    ← ofReal_norm, Real.norm_of_nonneg (by positivity),
    div_eq_mul_inv d, ENNReal.ofReal_mul hd, mul_pow,
    ENNReal.ofReal_pow (inv_pos.mpr hL).le]
  ac_rfl

theorem physicalNorm_one (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (g : List Axis → Slice) :
    physicalNorm L d k 1 g = ENNReal.ofReal (L^3) * weightedNorm (d/L) k 1 g := by
  simp [physicalNorm_eq hL hd]

theorem physicalNorm_top (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (g : List Axis → Slice) :
    physicalNorm L d k ∞ g = weightedNorm (d/L) k ∞ g := by
  simp [physicalNorm_eq hL hd]

/-- A single damping coefficient applies across all steps, wavelengths, band counts, spatial periods, and time intervals. -/
@[expose] def fixedDamping : ℝ := dampingCoeff 36 lowerMass 4

theorem fixedDamping_reserve (hk : k ≤ 6) :
    fixedDamping / 2 ≤ fixedDamping -
      cost fixedDamping fixedDamping⁻¹ (envelopeCosts 36 4) (velocityCosts 36 lowerMass) k :=
  dampingCoeff_reserve 36 4 lowerMass_pos.le hk

@[expose] def normCost (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k+1), (3 * ENNReal.ofReal fixedDamping) ^ j

theorem normCost_finite (k : ℕ) : normCost k ≠ ∞ :=
  ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.pow_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))

/-- With the same positive kernel fixed, J may be chosen as all dyadic wavelengths satisfying ρ ≥ R₀, including the empty set. -/
@[expose] def solution (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) :=
  evolve positiveKernel 36 lowerMass 4 L J ρ v a b t s f

private theorem kept_ge_d {B β : ℝ} (hB : 1 ≤ B) (hd : 0 < d) (hβ : 0 ≤ β) (L : ℝ) :
    ∀ i ∈ retained L (B^β * d), d ≤ wavelength L i := by
  have h := le_mul_of_one_le_left hd.le (Real.one_le_rpow hB hβ)
  exact fun i hi => h.trans ((mem_retained (hd.trans_le h)).mp hi)

end CriticalNS.Damped

end Shard_DampedPhysical
