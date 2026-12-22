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

open Set MeasureTheory PDE.Analysis.ODE PDE.Analysis CriticalNS.Fourier UnitAddTorus
open scoped NNReal Real FourierTransform ComplexConjugate

namespace CriticalNS.Flow

/-!
## Volume Preservation on the Torus via Nonautonomous Variational Equations

Here flowOn v a b t s maps from time s to time t. The vector field is assumed
merely continuous in time, with jointly continuous and uniformly bounded
first-order spatial derivatives; both times may lie at the endpoints.
-/

variable {a b s t r : ℝ} {K : ℝ≥0}

section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ → E → E} {Dv : ℝ → E → E →L[ℝ] E}

private theorem flowOn_add_of_periodic (hv : IsLipschitzFieldOn v a b K) {c : E}
    (hc : ∀ r ∈ Icc a b, ∀ x, v r (x + c) = v r x) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    flowOn v a b t s (x + c) = flowOn v a b t s x + c :=
  (hv.eq_flowOn_of_hasDerivWithinAt (γ := fun u => flowOn v a b u s x + c) subset_rfl hs
    (by rw [hv.flowOn_self hs])
    (fun u hu => by rw [hc u hu]; exact (hv.hasDerivWithinAt_flowOn hu hs x).add_const c) t ht).symm
end Euclidean

open Chart

@[expose] def torusFlow (v : ℝ → Vec → Vec) (a b t s : ℝ) (y : Torus) : Torus :=
  wrap (flowOn v a b t s (rep y))

variable {v : ℝ → Vec → Vec} {Dv : ℝ → Vec → Vec →L[ℝ] Vec}

private theorem torusFlow_wrap (hv : IsLipschitzFieldOn v a b K)
    (hp : ∀ r ∈ Icc a b, ∀ x k, v r (x + lattice k) = v r x) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Vec) :
    torusFlow v a b t s (wrap x) = wrap (flowOn v a b t s x) :=
  wrap_map_rep (F := flowOn v a b t s)
    (fun y k => flowOn_add_of_periodic hv (fun u hu z => hp u hu z k) hs ht y) x

theorem measurePreserving_torusFlow (hv : IsC1FieldOn v Dv a b K)
    (hp : ∀ r ∈ Icc a b, ∀ x k, v r (x + lattice k) = v r x)
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Dv r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : MeasurePreserving (torusFlow v a b t s) dx dx :=
  measurePreserving_torus_map (F := flowOn v a b t s)
    (fun y k => flowOn_add_of_periodic hv.isLipschitzFieldOn (fun u hu z => hp u hu z k) hs ht y)
    (measurePreserving_of_variation volume (J := fun x u => variationOn v Dv a b u s x)
      (A := fun x u => Dv u (flowOn v a b u s x)) (convex_Icc a b) hs ht
      ⟨Function.LeftInverse.injective (hv.isLipschitzFieldOn.flowOn_flowOn_self ht hs),
        Function.RightInverse.surjective (hv.isLipschitzFieldOn.flowOn_flowOn_self hs ht)⟩
      (hv.hasFDerivAt_flowOn ht hs) (hv.variationOn_self hs)
      (fun x _ hu => hv.hasDerivWithinAt_variationOn hu hs x) (fun _ u hu => htr u hu _))

end CriticalNS.Flow

namespace CriticalNS.Damped

open Hill Chart Flow Rotations

/-!
## Characteristic Formula and Full-Order Commutation for Damped Transport

Jointly continuous spatial smoothness is first established for the characteristic
formula, and spatial derivatives are then commuted successively along
trajectories. No second-order time derivatives are needed, nor time
differentiability of the drift or damping coefficient.
-/

section

open scoped ContDiff

/-! Every spatial partial derivative is jointly continuous in time and space. -/
@[expose] def SpatiallySmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Vec → E) (I : Set ℝ) : Prop := ∀ n : ℕ, IsSmoothFamilyOn n F I

variable {I : Set ℝ} {a b s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec} {κ Y G : ℝ → Vec → ℝ}

private theorem smooth_finset_sum {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Finset ι} {F : ι → ℝ → Vec → E} (hF : ∀ j ∈ J, SpatiallySmooth (F j) I) :
    SpatiallySmooth (fun r => ∑ j ∈ J, F j r) I := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fun _ => isSmoothFamilyOn_const contDiff_const
  | @insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact fun n => (hF j (Finset.mem_insert_self _ _) n).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) n)

namespace SpatiallySmooth
theorem slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → Vec → E}
    (hF : SpatiallySmooth F I) (ht : t ∈ I) : ContDiff ℝ ∞ (F t) := contDiff_infty.mpr fun n => (hF n).contDiff ht
theorem scaled (hY : SpatiallySmooth Y I) (c : ℝ) : SpatiallySmooth (fun r x => c * Y r x) I := fun n => (hY n).const_smul c
theorem mul (hY : SpatiallySmooth Y I) (hG : SpatiallySmooth G I) : SpatiallySmooth (fun r => Y r * G r) I :=
  fun n => IsSmoothFamilyOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) (hY n) (hG n)
theorem sub (hY : SpatiallySmooth Y I) (hG : SpatiallySmooth G I) : SpatiallySmooth (fun r => Y r - G r) I :=
  fun n => (hY n).sub (hG n)
theorem sum {ι : Type} {S : Finset ι} {Z : ι → ℝ → Vec → ℝ}
    (hZ : ∀ j ∈ S, SpatiallySmooth (Z j) I) : SpatiallySmooth (fun r => ∑ j ∈ S, Z j r) I := smooth_finset_sum hZ
theorem coord (hu : SpatiallySmooth u I) (j : Axis) : SpatiallySmooth (fun r x => u r x j) I :=
  fun n => IsSmoothFamilyOn.clm_comp (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (hu n)
theorem step (hY : SpatiallySmooth Y I) (w : ℝ) (i : Axis) : SpatiallySmooth (fun r => Damped.step w i (Y r)) I :=
  fun n => (IsSmoothFamilyOn.clm_comp (ContinuousLinearMap.apply ℝ ℝ (axis i))
    (isSmoothFamilyOn_succ_iff.mp (hY (n + 1))).2.2).const_smul w
theorem jet (hY : SpatiallySmooth Y I) (w : ℝ) (l : List Axis) : SpatiallySmooth (fun r => Damped.jet w l (Y r)) I := by
  induction l with | nil => exact hY | cons i l ih => exact ih.step w i
theorem remainder (hu : SpatiallySmooth u I) (hκ : SpatiallySmooth κ I) (hY : SpatiallySmooth Y I)
    (w : ℝ) (l : List Axis) : SpatiallySmooth (fun r => Damped.remainder w (u r) (κ r) (Y r) l) I := by
  induction l with
  | nil => exact fun _ => isSmoothFamilyOn_const contDiff_const
  | cons i l ih =>
    exact ((ih.step w i).sub ((hκ.step w i).mul (hY.jet w l))).sub <| sum (S := Finset.univ)
      (Z := fun j r => Damped.step 1 i (fun y => u r y j) * Damped.jet w (j :: l) (Y r))
      fun j _ => ((hu.coord j).step 1 i).mul (hY.jet w (j :: l))
end SpatiallySmooth

/-- Trajectory starting at x at time s with terminal time t. -/
@[expose] def attenuation (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (x : Vec) : ℝ :=
  Real.exp (-(∫ r in s..t, κ r (flowOn u a b r s x)))

/-- Characteristic formula on Euclidean space, using the same time-ordering convention as flowOn. -/
@[expose] def transport (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (f : Vec → ℝ) (x : Vec) : ℝ :=
  let y := flowOn u a b s t x
  attenuation u κ a b t s y * f y

theorem transport_flow (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (f : Vec → ℝ) (x : Vec) :
    transport u κ a b t s f (flowOn u a b t s x) = attenuation u κ a b t s x * f x := by
  simp only [transport, hv.flowOn_flowOn_self ht hs]

theorem transport_self (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ) (hs : s ∈ Icc a b) (f : Vec → ℝ) :
    transport u κ a b s s f = f := funext fun _ => by simp [transport, attenuation, hv.flowOn_self hs]

theorem smooth_attenuation (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hs : s ∈ Icc a b) :
    SpatiallySmooth (fun t => attenuation u κ a b t s) (Icc a b) := fun n =>
  ((isSmoothFamilyOn_const Real.contDiff_exp).comp
    ((smooth_primitive ((hκ n).comp (hv.isSmoothFamilyOn_flowOn (hu n) hs)) hs).const_smul (-1))).congr
    fun _ _ => funext fun _ => by simp only [attenuation, neg_smul, one_smul]

theorem smooth_transport (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) :
    SpatiallySmooth (fun t => transport u κ a b t s f) (Icc a b) := fun n =>
  (((smooth_attenuation hv hu hκ hs).mul fun m => isSmoothFamilyOn_const (contDiff_infty.mp hf m)) n).comp
    (smooth_flow_initial hv (hu n) hs)

theorem transport_deriv (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (hs : s ∈ Icc a b) (f : Vec → ℝ) (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => transport u κ a b r s f (flowOn u a b r s x))
      (-(κ t (flowOn u a b t s x) * transport u κ a b t s f (flowOn u a b t s x))) (Icc a b) t := by
  have h : ContinuousOn (fun r => κ r (flowOn u a b r s x)) (Icc a b) :=
    hκ.comp (continuousOn_id.prodMk (hv.continuousOn_flowOn_time hs x)) fun _ hr => ⟨hr, mem_univ _⟩
  refine ((((primitive_deriv h hs ht).neg.exp).mul_const (f x)).congr_of_mem
    (fun r hr => transport_flow hv κ hr hs f x) ht).congr_deriv ?_
  rw [transport_flow hv κ ht hs, attenuation, Pi.neg_apply]; ring

theorem axes_sum (v : Vec) : (∑ i, v i • axis i) = v := by
  ext i; change (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (∑ j, v j • axis j) = v i
  rw [map_sum]; simp [axis_apply]

theorem coordinate_contraction {v : Vec → Vec} {D : Vec →L[ℝ] Vec} {x : Vec}
    (hv : HasFDerivAt v D x) (g : Vec → ℝ) (w : ℝ) (i : Axis) :
    w * fderiv ℝ g x (D (axis i)) = ∑ j, step 1 i (fun y => v y j) x * step w j g x := by
  have hcoord (j : Axis) : step 1 i (fun y => v y j) x = D (axis i) j := by
    change 1 * fderiv ℝ ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ) ∘ v) x (axis i) = _
    rw [one_mul, ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).hasFDerivAt.comp x hv).fderiv]; rfl
  conv_lhs => rw [← axes_sum (D (axis i)), map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hcoord, map_smul, smul_eq_mul, step]; ring

/-- Weighted local estimate from the explicit characteristic formula: the
right-hand side requires only bounds on spatial derivatives of the initial datum
at the starting time. The original time interval is preserved, allowing
comparisons between any two times within it. -/
theorem transport_estimate {c θ d A : ℝ} {S V : ℕ → ℝ} {k : ℕ} {m : ℝ → Vec → ℝ} {f : Vec → ℝ}
    (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b)) (hm : SpatiallySmooth m (Icc a b))
    (hf : ContDiff ℝ ∞ f) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (x : Vec)
    (hmaj : ∀ r ∈ Icc s t, MajorizedAt d k S V (u r) (m r) (flowOn u a b r s x))
    (hA : ∀ p : List Axis, p.length ≤ k → |jet (θ * d) p f x| ≤ A) {l : List Axis} (hl : l.length ≤ k) :
    Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (flowOn u a b r s x)) *
      |jet (θ * d) l (transport u (fun r y => c * m r y) a b t s f) (flowOn u a b t s x)| ≤ A := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hκ := hm.scaled c
  have hY := smooth_transport hv hu hκ hs hf
  have hjet (p : List Axis) (z : Vec) :
      JetEquation u (fun r y => c * m r y) (fun r => transport u (fun r y => c * m r y) a b r s f)
        (fun r => flowOn u a b r s z) (θ * d) p (Icc a b) := by
    induction p generalizing z with
    | nil =>
      intro r hr; simpa only [remainder, jet_nil, Pi.zero_apply, zero_sub] using
        transport_deriv hv.isLipschitzFieldOn (κ := fun r y => c * m r y) (hκ 0).continuousOn hs f z hr
    | cons i p ih =>
      intro r hr
      let R (q : ℝ) := remainder (θ * d) (u q) (fun y => c * m q y) (transport u (fun r y => c * m r y) a b q s f) p
      let Z (q : ℝ) := jet (θ * d) p (transport u (fun r y => c * m r y) a b q s f)
      have hR : SpatiallySmooth R (Icc a b) := hu.remainder hκ hY (θ * d) p
      have hZ : SpatiallySmooth Z (Icc a b) := hY.jet (θ * d) p
      refine (((material_fderiv hv (hu 1) hs ((hR.sub (hκ.mul hZ)) 1)
        (fun _ hr' => (hZ.slice hr').differentiable (by simp)) ih z hr).clm_apply
        (hasDerivWithinAt_const r (Icc a b) (axis i))).const_mul (θ * d)).congr_deriv ?_
      rw [map_zero, add_zero, sub_apply, ContinuousLinearMap.comp_apply, mul_sub,
        coordinate_contraction (hv.hasFDerivAt _ hr _)]
      have hmul : ContDiff ℝ ∞ ((fun y => c * m r y) * Z r) := (hκ.slice hr).mul (hZ.slice hr)
      change jet (θ * d) [i] (R r - (fun y => c * m r y) * Z r) _ - _ = _
      rw [jet_sub (hR.slice hr) hmul (θ * d) [i], jet_cons, jet_nil, jet_cons, jet_nil,
        step_mul (hκ.slice hr) (hZ.slice hr), remainder]
      simp only [jet_cons, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, R, Z]; ring
  exact characteristic_estimate (u := u) (X := fun r => flowOn u a b r s x)
    (Y := fun r => transport u (fun r y => c * m r y) a b r s f) hst hc hθ hS hV
    (fun _ hr => hu.slice (hsub hr)) (fun _ hr => hm.slice (hsub hr)) (fun _ hr => hY.slice (hsub hr))
    ((continuousOn_slice ((hm 0).comp (hv.isSmoothFamilyOn_flowOn (hu 0) hs)) x).mono hsub) hmaj
    (fun p _ r hr => (hjet p x r (hsub hr)).mono hsub)
    (fun p hp => by rw [transport_self hv.isLipschitzFieldOn _ hs, hv.isLipschitzFieldOn.flowOn_self hs]; exact hA p hp) hl

end

/-!
## Periodic Damped Transport

The operator is defined on velocity slices for all given representatives.
Periodicity of the drift and envelope ensures that the characteristic formula
holds upon lifting to Euclidean space, so the single-trajectory estimate applies
to every toroidal partial derivative.
-/

section

open scoped ContDiff

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec} {κ m : ℝ → Vec → ℝ} {f : Slice}

/-! Periodic under integer translations on the given time set. -/
@[expose] def PeriodicOn {E : Type} (F : ℝ → Vec → E) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, ∀ x j, F r (x + lattice j) = F r x
theorem PeriodicOn.scaled (hm : PeriodicOn m (Icc a b)) (c : ℝ) :
    PeriodicOn (fun r x => c * m r x) (Icc a b) := fun r hr x j => congrArg (c * ·) (hm r hr x j)

/-- Damping multiplier at position at time t, evaluated by tracing back to time s. -/
@[expose] def weight (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (y : Torus) : ℝ :=
  attenuation u κ a b t s (rep (torusFlow u a b s t y))

/-- Forward solution operator defined componentwise. -/
@[expose] def advect (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (f : Slice) : Slice :=
  weight u κ a b t s • (f ∘ torusFlow u a b s t)

theorem advect_apply (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (a b t s : ℝ) (f : Slice) (x : Torus) :
    advect u κ a b t s f x = weight u κ a b t s x • f (torusFlow u a b s t x) := rfl

theorem advect_self (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ) (hs : s ∈ Icc a b) (f : Slice) :
    advect u κ a b s s f = f := funext fun _ => by simp [advect, weight, attenuation, torusFlow, hv.flowOn_self hs, wrap_rep]

theorem advect_wrap (hv : IsLipschitzFieldOn u a b K) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (f : Slice) (i : Axis) (x : Vec) :
    advect u κ a b t s f (wrap x) i = transport u κ a b t s (fun y => f (wrap y) i) x := by
  have hper (y : Vec) (j : Index) : attenuation u κ a b t s (y + lattice j) = attenuation u κ a b t s y := by
    unfold attenuation; congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' := uIcc_subset_Icc hs ht hr
    rw [flowOn_add_of_periodic hv (fun z hz w => hp z hz w j) hs hr', hq r hr']
  simp only [advect_apply, weight, PiLp.smul_apply, smul_eq_mul, torusFlow_wrap hv hp ht hs, periodic_rep hper, transport]

theorem smooth_wrap {f : Torus → ℝ} (hf : SmoothScalar f) : ContDiff ℝ ∞ (f ∘ wrap) :=
  ContDiff.comp (g := fun y => f (project y)) hf PiLp.contDiff_ofLp

/-- Euclidean lift of a smooth slice is smooth on `Vec`. -/
theorem smooth_wrap_slice {v : Slice} (hv : SmoothSlice v) : ContDiff ℝ ∞ (v ∘ wrap) :=
  ContDiff.comp (g := fun y => v (project y)) hv.contDiff PiLp.contDiff_ofLp

theorem smooth_advect (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hf : SmoothSlice f) : SmoothSlice (advect u κ a b t s f) := fun i =>
  contDiff_of_lift (f := fun y => advect u κ a b t s f y i) (advect_wrap hv.isLipschitzFieldOn hp hq hs ht f i)
    ((smooth_transport hv hu hκ hs (smooth_wrap (hf i))).slice ht)

/-- Ordered partial derivatives commute with periodic lifting. -/
theorem jet_wrap {g : Torus → ℝ} {G : Vec → ℝ} (h : ∀ x, g (wrap x) = G x)
    (hG : ContDiff ℝ ∞ G) (w : ℝ) (l : List Axis) (x : Vec) :
    jet w l G x = w ^ l.length * partials l g (wrap x) := by
  have h₁ (p : List Axis) (y : Vec) : partials p g (wrap y) = jet 1 p G y := by
    induction p generalizing y with
    | nil => exact h y
    | cons i p ih => rw [partials_cons, partialX_lift ih ((smooth_jet hG 1 p).differentiable (by simp)), jet_cons, step, one_mul]
  rw [h₁]; simpa only [mul_one] using congrFun (jet_scale hG w 1 l) x

/-- Lifts componentwise triangle bounds to vector bounds without losing dimensional constants. -/
theorem norm_le_sum_of_coords {ι : Type*} {p : Finset ι} {U : ι → Vec} {z : Vec}
    (h : ∀ i, |z i| ≤ ∑ j ∈ p, |U j i|) : ‖z‖ ≤ ∑ j ∈ p, ‖U j‖ := by
  let B (j : ι) : Vec := WithLp.toLp 2 fun i => |U j i|
  calc ‖z‖ ≤ ‖∑ j ∈ p, B j‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        have hs : (∑ j ∈ p, B j) i = ∑ j ∈ p, |U j i| := map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) B p
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_le_sq, hs]
        exact (h i).trans (le_abs_self _)
    _ ≤ ∑ j ∈ p, ‖B j‖ := norm_sum_le _ _
    _ = ∑ j ∈ p, ‖U j‖ := Finset.sum_congr rfl fun _ _ => by simp [EuclideanSpace.norm_eq, B]

theorem MajorizedAt.mono {v : Vec → Vec} {M : Vec → ℝ} {x : Vec}
    (h : MajorizedAt d k S V v M x) {n : ℕ} (hn : n ≤ k) : MajorizedAt d n S V v M x :=
  ⟨h.nonneg, fun i p hp => h.envelope i p (hp.trans_le hn), fun i j p hp => h.drift i j p (hp.trans_le hn)⟩

end

/-!
## Simultaneous Lᵖ Estimates from Pointwise Control

Valid for all 1 ≤ p ≤ ∞, including the endpoint p = ∞. Triangle bounds are
first retained for each individual derivative, followed by an explicit constant
for the sum over all ordered derivatives.
-/

section

open scoped ENNReal

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec} {m : ℝ → Vec → ℝ} {f : Slice} {p : ℝ≥0∞}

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
  have hle : eLpNorm (A • (h ∘ F)) p μ ≤ eLpNorm (B • ∑ i ∈ J, C i • (fun x => ‖g i x‖)) p μ :=
    eLpNorm_mono_ae_real ((hh.comp_measurePreserving hF).const_smul A) <| hb.mono fun _ hx => by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hA,
        Function.comp_apply, smul_eq_mul, Finset.sum_apply] using hx
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg hA, Real.eNorm_of_nonneg hB,
    eLpNorm_comp_measurePreserving hh hF] at hle
  exact hle.trans (mul_le_mul_right ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i hi => by
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (hC i hi), eLpNorm_norm _ (hg i hi)])) _)

/-- Explicit constant when summing over all orders, depending only on θ and k. -/
@[expose] def factor (θ : ℝ) (k : ℕ) : ℝ≥0∞ := ∑ l ∈ words k, ENNReal.ofReal (θ⁻¹) ^ l.length

/-- Norm of each ordered derivative summed with the corresponding power of d. -/
@[expose] def weightedNorm (d : ℝ) (k : ℕ) (p : ℝ≥0∞) (g : List Axis → Slice) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal d ^ l.length * eLpNorm (g l) p dx

theorem weightedNorm_mono {g : List Axis → Slice} {d' : ℝ} {k' : ℕ}
    (hd : d' ≤ d) (hk : k' ≤ k) : weightedNorm d' k' p g ≤ weightedNorm d k p g :=
  (Finset.sum_le_sum fun l _ => mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hd) l.length) _).trans <|
    Finset.sum_le_sum_of_subset fun _ hl => mem_words.mpr ((mem_words.mp hl).trans hk)

/-- Transfers pointwise ordered-derivative bounds under a measure-preserving map to `weightedNorm`. -/
theorem weightedNorm_transfer_le {F : Torus → Torus} {g h : List Axis → Slice}
    (hp : 1 ≤ p) (hF : MeasurePreserving F dx dx)
    (hh : ∀ l ∈ words k, AEStronglyMeasurable (h l) dx) (hg : ∀ l ∈ words k, AEStronglyMeasurable (g l) dx)
    (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb : ∀ l ∈ words k, ∀ᵐ x ∂dx, d ^ l.length * ‖h l (F x)‖ ≤
      θ⁻¹ ^ l.length * ∑ j ∈ words l.length, (θ * d) ^ j.length * ‖g j x‖) :
    weightedNorm d k p h ≤ factor θ k * weightedNorm d k p g := by
  rw [weightedNorm, factor, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hord : ENNReal.ofReal d ^ l.length * eLpNorm (h l) p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g := by
    simpa only [ENNReal.ofReal_pow hd, ENNReal.ofReal_pow (inv_nonneg.mpr hθ),
      ENNReal.ofReal_pow (mul_nonneg hθ hd), weightedNorm] using
      transfer_bound hp hF (hh l hl) (J := words l.length) (g := g) (C := fun j => (θ * d) ^ j.length)
        (fun j hj => hg j (mem_words.mpr ((mem_words.mp hj).trans (mem_words.mp hl))))
        (pow_nonneg hd _) (pow_nonneg (inv_nonneg.mpr hθ) _) (fun _ _ => pow_nonneg (mul_nonneg hθ hd) _) (hb l hl)
  exact hord.trans (mul_le_mul_right (weightedNorm_mono (mul_le_of_le_one_left hd hθ1) (mem_words.mp hl)) _)

/-- Weighted transport bound for smooth data: existence of the backward flow
is used only to define the solution, and quantitative constants are free of
time-window lengths, bandwidths, or global Lipschitz constants. -/
theorem advect_bound (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn m (Icc a b))
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Du r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hf : SmoothSlice f)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hcost : cost c θ S V k ≤ c) (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x) (hp' : 1 ≤ p) :
    weightedNorm d k p (fun l => partialsSlice l (advect u (fun r z => c * m r z) a b t s f)) ≤
      factor θ k * weightedNorm d k p (fun l => partialsSlice l f) := by
  let Z := advect u (fun r z => c * m r z) a b t s f
  refine weightedNorm_transfer_le hp' (measurePreserving_torusFlow hv hp htr hs ht)
    (fun l _ => (smooth_partialsSlice (smooth_advect hv hu (hm.scaled c) hp (hq.scaled c) hs ht hf) l).continuous.aestronglyMeasurable)
    (fun l _ => (smooth_partialsSlice hf l).continuous.aestronglyMeasurable) hd hθ.le hθ1 fun l hl => .of_forall fun y => ?_
  let J := Real.exp ((c - cost c θ S V l.length) * ∫ r in s..t, m r (flowOn u a b r s (rep y)))
  have hJ : 0 < J := Real.exp_pos _
  let U (q : List Axis) := (θ * d) ^ q.length • partialsSlice q f y
  let z := (J * (θ * d) ^ l.length) • partialsSlice l Z (torusFlow u a b t s y)
  have hdec : J * ((θ * d) ^ l.length * ‖partialsSlice l Z (torusFlow u a b t s y)‖) ≤
      ∑ q ∈ words l.length, (θ * d) ^ q.length * ‖partialsSlice q f y‖ := by
    simpa only [U, z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (mul_nonneg hθ.le hd) _),
      abs_of_nonneg (mul_nonneg hJ.le (pow_nonneg (mul_nonneg hθ.le hd) _)), mul_assoc] using
      norm_le_sum_of_coords (U := U) (z := z) fun i => by
        have hF : ContDiff ℝ (⊤ : ℕ∞) (fun w => f (wrap w) i) := smooth_wrap (hf i)
        have hb := transport_estimate hv hu hm hF hs ht hst hc hθ.le hS hV (rep y)
          (fun r hr => (hmaj r hr _).mono (mem_words.mp hl)) (fun q hql => by
            rw [jet_wrap (g := fun w => f w i) (fun _ => rfl) hF, wrap_rep]
            exact le_trans (b := |U q i|) (by simp [U, partialsSlice_apply])
              (Finset.single_le_sum (fun j _ => abs_nonneg (U j i)) (mem_words.mpr hql))) (l := l) le_rfl
        rw [jet_wrap (g := fun w => Z w i) (advect_wrap hv.isLipschitzFieldOn hp (hq.scaled c) hs ht f i)
          ((smooth_transport hv hu (hm.scaled c) hs hF).slice ht)] at hb
        change |((J * (θ * d) ^ l.length) • partialsSlice l Z (wrap (flowOn u a b t s (rep y)))) i| ≤ _
        rwa [PiLp.smul_apply, smul_eq_mul, partialsSlice_apply, mul_assoc, abs_mul, abs_of_pos hJ]
  have h1 : 1 ≤ J := Real.one_le_exp_iff.mpr <| mul_nonneg
    (sub_nonneg.mpr ((cost_mono hc hθ.le hS hV (mem_words.mp hl)).trans hcost))
    (intervalIntegral.integral_nonneg hst fun r hr => (hmaj r hr _).nonneg)
  have h := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (by positivity) h1).trans hdec) (pow_nonneg (inv_pos.mpr hθ).le l.length)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hθ.ne'] at h

end

/-!
## Periodic Drift on the Unit Torus

Denoting the physical spatial period by L, rescaling position by L⁻¹ rescales
the drift by L⁻¹ while leaving time and damping unchanged. Derivatives of a
spatially smooth family are bounded on a period cell, providing the finite
constant needed for flow existence.
-/

section

open scoped ContDiff

variable {a b : ℝ} {I : Set ℝ} {u : ℝ → Vec → Vec}

theorem PeriodicOn.fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → Vec → E}
    (hF : PeriodicOn F I) : PeriodicOn (fun r => _root_.fderiv ℝ (F r)) I := fun r hr x k => by
  change _root_.fderiv ℝ (F r) (x + lattice k) = _
  rw [← fderiv_comp_add_right]; congr 1; exact funext fun y => hF r hr y k

/-! This constant K is used only to generate the flow; the final weighted estimates are independent of K. -/
theorem exists_C1_periodic (hu : SpatiallySmooth u (Icc a b)) (hp : PeriodicOn u (Icc a b)) :
    ∃ K : ℝ≥0, IsC1FieldOn u (fun r => fderiv ℝ (u r)) a b K := by
  obtain ⟨M, hM, hbound⟩ := (hu 1).exists_norm_fderiv_le isCompact_Icc subset_rfl (isCompact_closedBall 0 1)
  refine ⟨⟨M, hM⟩, (hu 1).continuousOn, (isSmoothFamilyOn_succ_iff.mp (hu 1)).2.2.continuousOn,
    fun _ hr x => ((hu.slice hr).differentiable (by simp) x).hasFDerivAt, fun r hr x => ?_⟩
  change ‖fderiv ℝ (u r) x‖ ≤ M
  rw [← periodic_rep (f := fderiv ℝ (u r)) (hp.fderiv r hr) x]
  exact hbound r hr _ (by simpa [Metric.mem_closedBall] using cube_norm_le (rep_mem (wrap x)))

theorem trace_coord (D : Vec →L[ℝ] Vec) : LinearMap.trace ℝ Vec D.toLinearMap = ∑ i, D (axis i) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (PiLp.basisFun 2 ℝ Axis), Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]; rfl

theorem trace_wrap {v : Slice} (hv : SmoothSlice v) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (v ∘ wrap) x).toLinearMap = divergenceX v (wrap x) := by
  rw [trace_coord, divergenceX]
  refine Finset.sum_congr rfl fun i _ => ?_
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [partialX_lift (v := P ∘ (v ∘ wrap)) (fun _ => rfl)
      (P.differentiable.comp ((smooth_wrap_slice hv).differentiable (by simp))),
    (P.hasFDerivAt.comp x ((smooth_wrap_slice hv).differentiable (by simp) x).hasFDerivAt).fderiv]; rfl

/-- Action of the physical drift on unit position coordinates. -/
@[expose] def drift (L : ℝ) (v : Velocity) (r : ℝ) (x : Vec) : Vec := L⁻¹ • v r (wrap x)
theorem periodic_drift (L : ℝ) (v : Velocity) (I : Set ℝ) : PeriodicOn (drift L v) I :=
  fun _ _ _ _ => by rw [drift, drift, wrap_shift]
theorem smooth_drift {v : Velocity} (L : ℝ) (hv : SpatiallySmooth (fun r => v r ∘ wrap) I) :
    SpatiallySmooth (drift L v) I := fun n => (hv n).const_smul L⁻¹

section Sum
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Finset ι} {F : ι → ℝ → Vec → E}

/-- Finite sums allow the empty set, so the same interface covers zero drift when no long wavelengths are present. -/
theorem smooth_family_sum (hF : ∀ j ∈ J, SpatiallySmooth (F j) I) :
    SpatiallySmooth (fun r => ∑ j ∈ J, F j r) I := smooth_finset_sum hF
end Sum

end

/-!
## Damped Transport Bound of Lemma 3.1

For the same family of weak derivatives, sharp order-by-order bounds and
weighted-sum estimates are obtained simultaneously for 1 ≤ p ≤ ∞, using ordered
derivatives of length at most k with weighted-sum constant ∑_{j=0}^k (3/θ)^j.
-/

section

open scoped ENNReal

/-! The number of ordered partial derivatives of order j is 3^j. -/
theorem factor_eq (θ : ℝ) (k : ℕ) :
    factor θ k = ∑ j ∈ Finset.range (k + 1), (3 * ENNReal.ofReal (θ⁻¹)) ^ j := by
  unfold factor words
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_image List.ofFn_injective.injOn]; simp [Axis, mul_pow]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun _ hi hj => ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨_, _, he⟩ := Finset.mem_image.mp hj
    exact hij (by simpa using congrArg List.length he.symm)

/-- Fixes the damping coefficient given uniform constants for the envelope and drift up to order six. -/
@[expose] def star (A D : ℝ) : ℝ := max 1 (126 * (A + 3 * D))

end

/-!
## Envelope Aggregation over Physical Frequency Bands

Positions are normalized to period 1: physical wavelength r corresponds to r/L
on the unit torus with unchanged velocity amplitude, drift v/L in unit
coordinates, and unrescaled envelope and time. Each retained wavelength r ≥ d
contributes (d/r)^j to j-th order envelope derivatives and (d/r)^(j−1) to
j-th order drift derivatives.
-/

section

open scoped ContDiff

variable {L d r : ℝ} {k : ℕ} {S V : ℕ → ℝ} {x : Vec}

/-! Physical estimates for a single wavelength: r and L are physical lengths,
partial derivatives are computed on the unit torus, and the damping has not
yet been multiplied by the global constant. -/
structure BandBoundsAt (L r : ℝ) (k : ℕ) (S V : ℕ → ℝ) (v : Slice) (M : Torus → ℝ) (y : Torus) : Prop where
  nonneg : 0 ≤ M y
  envelope : ∀ l : List Axis, 1 ≤ l.length → l.length ≤ k → (r / L) ^ l.length * |partials l M y| ≤ S (l.length - 1) * M y
  velocity : ∀ j (l : List Axis), 1 ≤ l.length → l.length ≤ k →
    (r / L) ^ l.length * |partials l (fun z => v z j) y| ≤ V (l.length - 1) * (r * M y)

theorem BandBoundsAt.majorized {v : Velocity} {t : ℝ} {M : Torus → ℝ}
    (h : BandBoundsAt L r k S V (v t) M (wrap x)) (hv : SmoothSlice (v t)) (hM : SmoothScalar M)
    (hL : 0 < L) (hr : 0 < r) : MajorizedAt (r / L) k S V (drift L v t) (M ∘ wrap) x := by
  have hscale : 0 < r / L := div_pos hr hL
  refine ⟨h.nonneg, fun i p hp => ?_, fun i j p hp => ?_⟩
  · have hjet := jet_wrap (g := M) (G := M ∘ wrap) (fun _ => rfl) (smooth_wrap hM) (r / L) (p ++ [i]) x
    rw [jet_append, jet_cons, jet_nil] at hjet
    rw [hjet, abs_mul, abs_of_nonneg (pow_nonneg hscale.le _)]
    simpa only [List.length_append, List.length_singleton, Nat.add_sub_cancel, Function.comp_apply] using
      h.envelope (p ++ [i]) (by simp) (by simpa using hp)
  · let f (y : Torus) := v t y j
    have hf : ContDiff ℝ ∞ (f ∘ wrap) := smooth_wrap (hv j)
    have hf' := jet_wrap (g := f) (G := f ∘ wrap) (fun _ => rfl) hf 1 (p ++ [i]) x
    rw [jet_append, jet_cons, jet_nil, one_pow, one_mul] at hf'
    have he := jet_scale (smooth_step hf 1 i) (r / L) 1 p; rw [mul_one] at he
    rw [show step 1 i (fun y => drift L v t y j) = fun y => L⁻¹ * step 1 i (f ∘ wrap) y from jet_const_mul hf 1 [i] L⁻¹,
      jet_const_mul (smooth_step hf 1 i), he]
    dsimp only
    rw [hf', abs_mul, abs_of_nonneg (inv_pos.mpr hL).le, abs_mul, abs_of_nonneg (pow_nonneg hscale.le _)]
    refine le_of_mul_le_mul_left ?_ hr
    calc r * (L⁻¹ * ((r / L) ^ p.length * |partials (p ++ [i]) f (wrap x)|))
        = (r / L) ^ (p.length + 1) * |partials (p ++ [i]) f (wrap x)| := by rw [pow_succ, div_eq_mul_inv]; ring
      _ ≤ V p.length * (r * M (wrap x)) := by
          simpa only [List.length_append, List.length_singleton, Nat.add_sub_cancel] using
            h.velocity j (p ++ [i]) (by simp) (by simpa using hp)
      _ = r * (V p.length * M (wrap x)) := mul_left_comm _ _ _

theorem MajorizedAt.rescale {v : Vec → Vec} {M : Vec → ℝ} (h : MajorizedAt r k S V v M x)
    (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MajorizedAt (ρ * r) k (fun j => ρ ^ (j + 1) * S j) (fun j => ρ ^ j * V j) v M x :=
  ⟨h.nonneg, fun i p hp => by
    rw [step_scale, jet_const_mul (smooth_step hM r i), jet_scale (smooth_step hM r i),
      abs_mul, abs_of_nonneg hρ, abs_mul, abs_of_nonneg (pow_nonneg hρ _)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.envelope i p hp) (pow_nonneg hρ _)) hρ).trans_eq
      (by rw [pow_succ]; ring),
    fun i j p hp => by
      rw [jet_scale (smooth_step (smooth_coord hv j) 1 i), abs_mul, abs_of_nonneg (pow_nonneg hρ _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.drift i j p hp) (pow_nonneg hρ _)⟩

section Aggregate
variable {ι : Type} {J : Finset ι} {v : ι → Vec → Vec} {M : ι → Vec → ℝ}

/-- Aggregation uses only nonnegativity and pointwise bounds per wavelength, incurring no factor for the number of bands. -/
private theorem majorized_sum (hv : ∀ j ∈ J, ContDiff ℝ ∞ (v j)) (hM : ∀ j ∈ J, ContDiff ℝ ∞ (M j))
    (h : ∀ j ∈ J, MajorizedAt d k S V (v j) (M j) x) :
    MajorizedAt d k S V (∑ j ∈ J, v j) (∑ j ∈ J, M j) x := by
  have hjs {N : ι → Vec → ℝ} (hN : ∀ j ∈ J, ContDiff ℝ ∞ (N j)) (w z : ℝ) (p : List Axis) (i : Axis) :
      jet w p (step z i (∑ j ∈ J, N j)) = ∑ j ∈ J, jet w p (step z i (N j)) := by
    rw [show step z i (∑ j ∈ J, N j) = ∑ j ∈ J, step z i (N j) from jet_sum hN z [i]]
    exact jet_sum (fun j hj => smooth_step (hN j hj) z i) w p
  have hcoord (l : Axis) : (fun y => (∑ j ∈ J, v j) y l) = ∑ j ∈ J, (fun y => v j y l) := funext fun y => by
    rw [Finset.sum_apply, Finset.sum_apply]; exact map_sum (EuclideanSpace.proj l : Vec →L[ℝ] ℝ) (fun j => v j y) J
  exact ⟨by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun j hj => (h j hj).nonneg,
    fun i p hp => by
      rw [hjs hM, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => (h j hj).envelope i p hp),
    fun i l p hp => by
      rw [hcoord, hjs (fun j hj => smooth_coord (hv j hj) l), Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => (h j hj).drift i l p hp)⟩
end Aggregate

section Assembly
variable {ι : Type} {J : Finset ι} {v : ι → Velocity} {M : ι → ℝ → Torus → ℝ}

@[expose] def bandDrift (L : ℝ) (J : Finset ι) (v : ι → Velocity) (t : ℝ) : Vec → Vec := ∑ j ∈ J, drift L (v j) t
@[expose] def bandEnvelope (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (t : ℝ) : Vec → ℝ := ∑ j ∈ J, M j t ∘ wrap
theorem bandDrift_eq (L : ℝ) (J : Finset ι) (v : ι → Velocity) : bandDrift L J v = drift L (∑ j ∈ J, v j) := by
  funext t x; simp only [bandDrift, drift, Finset.sum_apply, Finset.smul_sum]
theorem bandEnvelope_apply (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (t : ℝ) (x : Vec) :
    bandEnvelope J M t x = ∑ j ∈ J, M j t (wrap x) := by simp only [bandEnvelope, Finset.sum_apply, Function.comp_apply]
theorem periodic_bandEnvelope (J : Finset ι) (M : ι → ℝ → Torus → ℝ) (I : Set ℝ) :
    PeriodicOn (bandEnvelope J M) I := fun _ _ _ _ => by rw [bandEnvelope_apply, bandEnvelope_apply, wrap_shift]
end Assembly

end

/-!
## Time Regularity for Finite-Spectrum Families

Only continuity in time of each retained Fourier coefficient is required; joint
continuity of spatial derivatives of arbitrary order in time follows from finite
summation. For the drift, finite multipliers are first shown to commute with
divergence, including when the zero frequency is retained.
-/

section

open scoped ContDiff

variable {I : Set ℝ} {a b : ℝ} {m : (Axis → ℤ) → ℂ}

theorem smooth_finite_synthesis {c : ℝ → (Axis → ℤ) → ℂ} (J : Finset (Axis → ℤ))
    (h : ∀ t ∈ I, ∀ k ∉ J, c t k = 0) (hc : ∀ k ∈ J, ContinuousOn (fun t => c t k) I) :
    SpatiallySmooth (fun t => realSynthesis (c t) ∘ wrap) I := by
  have htime {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : ContinuousOn f I) :
      SpatiallySmooth (fun t _ => f t) I := fun n => by
    have hc' : ContinuousOn (fun z : ℝ × Vec => f z.1) (I ×ˢ univ) := hf.comp continuousOn_fst fun _ hz => hz.1
    cases n with
    | zero => exact isSmoothFamilyOn_zero_iff.mpr hc'
    | succ n =>
      rw [isSmoothFamilyOn_succ_iff]
      exact ⟨fun _ _ => differentiable_const _, hc', by simp only [fderiv_fun_const]; exact isSmoothFamilyOn_const contDiff_const⟩
  let Z (k : Axis → ℤ) (t : ℝ) (x : Vec) := c t k * mFourier k (wrap x)
  have hZ (k : Axis → ℤ) (hk : k ∈ J) : SpatiallySmooth (Z k) I := fun n =>
    IsSmoothFamilyOn.bilinear (ContinuousLinearMap.mul ℝ ℂ) (htime (hc k hk) n)
      (isSmoothFamilyOn_const (contDiff_infty.mp ((contDiff_mFourier_project k).comp PiLp.contDiff_ofLp) n))
  intro n
  refine (IsSmoothFamilyOn.clm_comp Complex.reCLM (smooth_family_sum (F := Z) hZ n)).congr fun t ht => funext fun x => ?_
  change Complex.re ((∑ k ∈ J, Z k t) x) = realSynthesis (c t) (wrap x)
  simp only [Finset.sum_apply, realSynthesis, synthesis]
  rw [tsum_eq_sum (s := J) fun k hk => by rw [h t ht k hk, zero_mul]]

private theorem smooth_scalar_multiplier {f : ℝ → Torus → ℝ} (hm : FiniteSymbol m)
    (hf : ∀ k, m k ≠ 0 → ContinuousOn (fun t => mFourierCoeff (fun y => (f t y : ℂ)) k) I) :
    SpatiallySmooth (fun t => scalarMultiplier m (f t) ∘ wrap) I :=
  smooth_finite_synthesis (c := fun t k => m k * mFourierCoeff (fun y => (f t y : ℂ)) k) hm.1.toFinset
    (fun _ _ k hk => by rw [show m k = 0 by simpa [Function.mem_support] using hk, zero_mul])
    (fun k hk => continuousOn_const.mul (hf k (by simpa [Function.mem_support] using hk)))

theorem divergence_multiplier_zero {v : Slice} (hm : FiniteSymbol m) (hv : SmoothSlice v)
    (hdiv : divergenceX v = 0) : divergenceX (vectorMultiplier m v) = 0 := by
  have heq : divergenceX (vectorMultiplier m v) = scalarMultiplier m (divergenceX v) :=
    smooth_ext_of_mFourierCoeff (smooth_divergenceX (hm.smooth_vector _)) (hm.smooth_scalar _) fun k => by
      rw [hm.coeff_scalar]; unfold divergenceX
      rw [mFourierCoeff_divergence (hm.smooth_vector v), mFourierCoeff_divergence hv]
      simp only [vectorMultiplier_apply, hm.coeff_scalar, mul_left_comm _ (m k), ← Finset.mul_sum]
  rw [heq, hdiv]; funext y; rw [hm.scalar_eq_integral (integrable_zero _ _ _)]; simp

/-! On a closed time interval, joint continuity implies continuity of every Fourier coefficient. -/
private theorem continuousOn_coeff {f : ℝ → Torus → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) (k : Axis → ℤ) :
    ContinuousOn (fun t => mFourierCoeff (fun y => (f t y : ℂ)) k) (Icc a b) := by
  let G (t : ℝ) (y : Torus) := (f t y : ℂ) * mFourier (-k) y
  have hc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).mul ((mFourier (-k)).continuous.comp continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  simp_rw [mFourierCoeff_eq_integral_dx]
  exact continuousOn_of_dominated (F := G) (bound := fun _ => C)
    (fun t ht => (hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, mem_univ _⟩).aestronglyMeasurable)
    (fun t ht => .of_forall fun y => hC (t, y) ⟨ht, mem_univ _⟩) (integrable_const _)
    (.of_forall fun y => hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, mem_univ _⟩)

theorem smooth_multiplier_of_continuous {v : Velocity} (hm : FiniteSymbol m)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    SpatiallySmooth (fun t => vectorMultiplier m (v t) ∘ wrap) (Icc a b) := fun n =>
  (smooth_family_sum (F := fun i t x => vectorMultiplier m (v t) (wrap x) i • axis i) (J := Finset.univ)
    (fun i _ m => IsSmoothFamilyOn.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (axis i))
      (smooth_scalar_multiplier (f := fun t y => v t y i) hm
        (fun k _ => continuousOn_coeff (f := fun t y => v t y i)
          ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp_continuousOn hv) k) m)) n).congr
    fun _ _ => funext fun _ => by rw [Finset.sum_apply]; exact axes_sum _

end

/-!
## Order-by-Order Derivative Bounds from Band-Limited Positive Envelopes

For a velocity band of wavelength r, the envelope need only be nonnegative, of
frequency radius Q, slowly varying, and dominating the velocity amplitude.
Constants at each order depend explicitly on Q, the slow-variation constant A,
the degree p, the domination constant C, and moments of the fixed low-pass kernel.
-/

section

/-! Maximum of kernel moments over all directions of a given order. -/
@[expose] def momentMax (p n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun v : Fin n → Axis =>
    kernelMoment (derivsProfile (List.ofFn v) lowProfile) p

theorem momentMax_nonneg (p n : ℕ) : 0 ≤ momentMax p n :=
  (kernelMoment_nonneg _ _).trans (Finset.le_sup' (fun v : Fin n → Axis =>
    kernelMoment (derivsProfile (List.ofFn v) lowProfile) p) (Finset.mem_univ fun _ => (0 : Axis)))

/-- Index j starts at 0 and corresponds to spatial partial derivatives of order j + 1. -/
@[expose] def bernsteinCosts (p : ℕ) (Q A : ℝ) (j : ℕ) : ℝ := Q ^ (j + 1) * momentMax p (j + 1) * A

/-- Common upper bound for the main lemma, maximized only over the fixed six orders. -/
@[expose] def throughSix (P : ℕ → ℝ) := (Finset.range 6).sup' (by simp) P

variable {h L r Q A B C : ℝ} {p k : ℕ} {M : Torus → ℝ} {v : Slice}

theorem uniform_bernstein {f : Torus → ℝ} (hh : 0 < h) (hQ : 1 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : SmoothScalar f) (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0)
    (x : Torus) (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h) ^ p * (A * B)) (l : List Axis) (hl : 1 ≤ l.length) :
    h ^ l.length * |partials l f x| ≤ bernsteinCosts p Q A (l.length - 1) * B := by
  have hm : kernelMoment (derivsProfile l lowProfile) p ≤ momentMax p l.length := by
    rw [momentMax]; simpa only [List.ofFn_get] using Finset.le_sup'
      (fun v : Fin l.length → Axis => kernelMoment (derivsProfile (List.ofFn v) lowProfile) p) (Finset.mem_univ l.get)
  refine (weighted_bernstein_band hh hQ hf hband (mul_nonneg hA hB) x hb l).trans ?_
  rw [bernsteinCosts, Nat.sub_add_cancel hl, ← mul_assoc]; have : 0 ≤ Q := zero_le_one.trans hQ; gcongr

private theorem band_coord_support (hh : 0 < h) (v : Slice) (i : Axis) (k : Axis → ℤ)
    (hk : 2 < ‖scaledFrequency h k‖) :
    mFourierCoeff (fun y => (vectorMultiplier (bandSymbol h) v y i : ℂ)) k = 0 := by
  have he : bandSymbol h k = 0 := by_contra fun hne => (bandSymbol_ne_zero_iff h k |>.mp hne).2.not_ge hk.le
  change mFourierCoeff (fun y => (scalarMultiplier (bandSymbol h) (fun z => v z i) y : ℂ)) k = 0
  rw [(finite_bandSymbol hh).coeff_scalar, he, zero_mul]

/-!
## Single-Band Envelope from a Positive Convolution Kernel

At spatial scale r/L, the slow-variation bound of the positive kernel yields that
of the nonnegative convolution, while pointwise domination by the reproducing
kernel bounds the velocity band. Absolute values enter only the convolution
input, avoiding spatial differentiation of |v|.
-/

variable {L r h A B C Q a b : ℝ} {p : ℕ} {σ : (Axis → ℤ) → ℂ} {v : Slice} {f : Torus → ℝ}

theorem nonneg_convolution (hσ : FiniteSymbol σ) (hn : ∀ x, 0 ≤ kernel σ x)
    (hf : Integrable f dx) (hf' : ∀ x, 0 ≤ f x) (x : Torus) : 0 ≤ scalarMultiplier σ f x := by
  rw [hσ.scalar_eq_integral hf]; exact integral_nonneg fun y => mul_nonneg (hn _) (hf' y)

theorem slow_convolution (hσ : FiniteSymbol σ)
    (hs : ∀ x y, kernel σ y ≤ (1 + flatDist x y / h) ^ p * (A * kernel σ x))
    (hf : Integrable f dx) (hf' : ∀ x, 0 ≤ f x) (x y : Torus) :
    scalarMultiplier σ f y ≤ (1 + flatDist x y / h) ^ p * (A * scalarMultiplier σ f x) := by
  have hi (z : Torus) := integrable_smul_convolution hσ.smooth_kernel.continuous hf z
  rw [hσ.scalar_eq_integral hf, hσ.scalar_eq_integral hf, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hi y) (((hi x).const_mul A).const_mul _) fun z => ?_
  have h' := hs (x - z) (y - z); rw [flatDist_sub] at h'
  exact (mul_le_mul_of_nonneg_right h' (hf' z)).trans_eq (by ring)

/-! Divides the modulus of the raw physical velocity band by the physical wavelength before applying the positive kernel. -/
@[expose] def envelope (σ : (Axis → ℤ) → ℂ) (r : ℝ) (v : Slice) : Torus → ℝ :=
  scalarMultiplier σ (fun y => r⁻¹ * ‖v y‖)
theorem envelope_smooth (hσ : FiniteSymbol σ) (r : ℝ) (v : Slice) : SmoothScalar (envelope σ r v) := hσ.smooth_scalar _

end

/-!
## From Euclidean Positive Kernels to Physical Drift Envelopes

A single real kernel W serves all wavelengths. The frequency radius R follows
Mathlib's Fourier convention, kernel moments use scaledFrequency including the
2π phase, and the slow-variation factor is 1.
-/

section

/-! Properties of the Euclidean positive kernel required in applications; W is not assumed differentiable. -/
structure EuclideanEnvelope (W : Vec → ℝ) (p : ℕ) (c R : ℝ) : Prop where
  pos : 0 < c
  integrable : Integrable W
  lower : ∀ z, c / (1 + ‖z‖) ^ p ≤ W z
  slow : ∀ z w, W (z - w) ≤ (1 + ‖w‖) ^ p * W z
  band : ∀ ξ, R < ‖ξ‖ → 𝓕 (fun y => (W y : ℂ)) ξ = 0

@[expose] def envelopeSymbol (W : Vec → ℝ) (h : ℝ) (k : Axis → ℤ) : ℂ := 𝓕 (fun y => (W y : ℂ)) (h • frequency k)
@[expose] def envelopeRadius (R : ℝ) : ℝ := max 1 (2 * π * R)
theorem one_le_radius (R : ℝ) : 1 ≤ envelopeRadius R := le_max_left _ _

variable {h L r c R a b : ℝ} {p : ℕ} {W : Vec → ℝ}

namespace EuclideanEnvelope

theorem nonneg (hw : EuclideanEnvelope W p c R) (z : Vec) : 0 ≤ W z :=
  le_trans (div_nonneg hw.pos.le (by positivity)) (hw.lower z)

theorem support (hw : EuclideanEnvelope W p c R) (h : ℝ) (k : Axis → ℤ)
    (hk : envelopeRadius R < ‖scaledFrequency h k‖) : envelopeSymbol W h k = 0 := by
  rw [show ‖scaledFrequency h k‖ = 2 * π * ‖h • frequency k‖ by
    rw [scaledFrequency, ← smul_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]] at hk
  exact hw.band _ ((mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * π)).mp ((le_max_right _ _).trans_lt hk))

theorem finite (hw : EuclideanEnvelope W p c R) (hh : 0 < h) : FiniteSymbol (envelopeSymbol W h) :=
  FiniteSymbol.of_radius (R := envelopeRadius R) hh
    (fun k hk => le_of_not_gt fun h' => hk (hw.support _ k h')) fun k => by
      unfold envelopeSymbol; rw [← fourier_scaled_wrap, ← fourier_scaled_wrap, ← integral_conj]
      simp only [neg_neg, map_mul, Complex.conj_ofReal, mFourier_neg, starRingEnd_self_apply]

theorem kernel_nonneg (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x : Torus) : 0 ≤ kernel (envelopeSymbol W h) x :=
  (hw.finite hh).nonneg_transfer hw.integrable (a := h) (fun _ => rfl) hw.nonneg x

theorem kernel_slow (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x y : Torus) :
    kernel (envelopeSymbol W h) y ≤ (1 + flatDist x y / h) ^ p * (1 * kernel (envelopeSymbol W h) x) := by
  have hs := (hw.finite hh).slow_transfer hw.integrable hh (fun _ => rfl) hw.slow x (x - y)
  rw [sub_sub_cancel, show flatDist (x - y) 0 = flatDist x y by simpa only [sub_self] using flatDist_sub x y y] at hs
  rwa [one_mul]

theorem kernel_mass (hw : EuclideanEnvelope W p c R) (hh : 0 < h) : (∫ x, kernel (envelopeSymbol W h) x ∂dx) = ∫ z, W z := by
  simpa only [mul_one] using (hw.finite hh).real_transfer hw.integrable (a := h) (fun _ => rfl) (w := fun _ => 1) continuous_const

theorem kernel_comparison (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x : Torus) :
    |kernel (lowSymbol (h / 2)) x| ≤ comparisonCost p c * kernel (envelopeSymbol W h) x := by
  obtain ⟨hi, hF⟩ := Kernel.inverse_kernel smooth_lowProfile compactSupport_lowProfile
  exact (finite_lowSymbol (half_pos hh)).compare_scaled (hw.finite hh) hi hw.integrable (mul_pos Real.pi_pos hh) hh
    (fun _ => by rw [hF, show π * h = 2 * π * (h / 2) by ring]; rfl) (fun _ => rfl)
    (fun z => by rw [mul_div_cancel_right₀ _ hh.ne']; exact low_dominated hw.pos hw.lower z) x

end EuclideanEnvelope

@[expose] def velocityBand (L r : ℝ) (v : Velocity) (t : ℝ) : Slice := vectorMultiplier (bandSymbol (r / L)) (v t)
@[expose] def physicalEnvelope (W : Vec → ℝ) (L r : ℝ) (v : Velocity) (t : ℝ) : Torus → ℝ :=
  envelope (envelopeSymbol W (r / L)) r (velocityBand L r v t)

variable {v : Velocity} {t : ℝ}

namespace EuclideanEnvelope

theorem mass (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r) (v : Velocity) (t : ℝ) :
    (∫ x, physicalEnvelope W L r v t x ∂dx) = (∫ z, W z) * (r⁻¹ * ∫ y, ‖velocityBand L r v t y‖ ∂dx) := by
  have hh := div_pos hr hL; rw [← hw.kernel_mass hh]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, (hw.finite hh).integral_kernel, ← mFourierCoeff_zero_frequency,
    ← integral_const_mul, ← mFourierCoeff_zero_frequency]
  exact (hw.finite hh).coeff_scalar _ _

theorem sup_le (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r) {B : ℝ}
    (hb : ∀ᵐ y ∂dx, ‖velocityBand L r v t y‖ ≤ B) (x : Torus) :
    |physicalEnvelope W L r v t x| ≤ (∫ z, W z) * (r⁻¹ * B) := by
  have hh := div_pos hr hL
  have h := (hw.finite hh).abs_scalar_le (((finite_bandSymbol hh).smooth_vector _).integrable.norm.const_mul r⁻¹)
    (hb.mono fun _ hy => by rw [abs_mul, abs_of_pos (inv_pos.mpr hr), abs_norm]; exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr hr).le) x
  simp_rw [abs_of_nonneg (hw.kernel_nonneg hh _), hw.kernel_mass hh] at h; exact h

theorem band_smooth (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    SpatiallySmooth (fun t => physicalEnvelope W L r v t ∘ wrap) (Icc a b) := by
  have hh := div_pos hr hL; let J := (finite_bandSymbol hh).1.toFinset
  have hcont_vec : ContinuousOn (fun q : ℝ × Torus => velocityBand L r v q.1 q.2) (Icc a b ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ fun i _ => ((Complex.continuous_re.comp_continuousOn
      (continuousOn_finsetSum J fun k _ => (continuousOn_const.mul ((continuousOn_coeff (f := fun t y => v t y i)
        ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp_continuousOn hv) k).comp
        (continuousOn_fst (s := Icc a b ×ˢ (univ : Set Torus))) fun _ hq => hq.1)).mul
        ((mFourier k).continuous.comp continuous_snd).continuousOn)).congr fun q _ =>
      congrArg Complex.re (tsum_eq_sum (s := J) fun k hk => by
        simp only [Pi.mul_apply, show bandSymbol (r / L) k = 0 by simpa [J, Function.mem_support] using hk, zero_mul])).smul
      continuousOn_const).congr fun _ _ => (axes_sum _).symm
  exact smooth_scalar_multiplier (f := fun t x => r⁻¹ * ‖velocityBand L r v t x‖) (hw.finite hh)
    fun k _ => continuousOn_coeff (f := fun t x => r⁻¹ * ‖velocityBand L r v t x‖)
      (continuousOn_const.mul hcont_vec.norm) k

theorem band_nonneg (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r) (v : Velocity) (t : ℝ) (x : Torus) :
    0 ≤ physicalEnvelope W L r v t x :=
  nonneg_convolution (hw.finite (div_pos hr hL)) (hw.kernel_nonneg (div_pos hr hL))
    (((finite_bandSymbol (div_pos hr hL)).smooth_vector _).integrable.norm.const_mul r⁻¹) (fun _ => by positivity) x

end EuclideanEnvelope

end

/-!
## Application of Lemma 3.1 to the Coarse Drift and Convolution Envelopes

A single Euclidean kernel determines all constants. The finite wavelength set may
be empty, and each retained wavelength need only satisfy ρ ≥ d. The old velocity
need only be space-time continuous on the closed time interval with smooth,
divergence-free slices. Weighted derivatives with physical length d use weight
d/L on the unit torus and volume factor L³ in L¹.
-/

section

open scoped ENNReal

@[expose] def envelopeCosts (p : ℕ) (R : ℝ) : ℕ → ℝ := bernsteinCosts p (envelopeRadius R) 1
@[expose] def velocityCosts (p : ℕ) (c : ℝ) : ℕ → ℝ := bernsteinCosts p 2 (comparisonCost p c)
@[expose] def dampingCoeff (p : ℕ) (c R : ℝ) : ℝ := star (throughSix (envelopeCosts p R)) (throughSix (velocityCosts p c))
theorem envelopeCosts_nonneg (p : ℕ) (R : ℝ) : ∀ j, 0 ≤ envelopeCosts p R j := fun _ =>
  mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_radius R)) _) (momentMax_nonneg p _)) zero_le_one
theorem velocityCosts_nonneg (p : ℕ) {c : ℝ} (hc : 0 ≤ c) : ∀ j, 0 ≤ velocityCosts p c j := fun _ =>
  mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (momentMax_nonneg p _)) (comparisonCost_nonneg p hc)
theorem dampingCoeff_ge (p : ℕ) (c R : ℝ) : 1 ≤ dampingCoeff p c R := le_max_left _ _

variable {ι : Type} {L d R c a b s t : ℝ} {p k : ℕ} {W : Vec → ℝ} {v : Velocity} {J : Finset ι} {ρ : ι → ℝ}

/-! Physical velocity divided by the spatial period to generate unit-torus position trajectories. -/
@[expose] def coarseDrift (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) : ℝ → Vec → Vec :=
  bandDrift L J (fun j => velocityBand L (ρ j) v)
@[expose] def totalEnvelope (W : Vec → ℝ) (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) : ℝ → Vec → ℝ :=
  bandEnvelope J (fun j => physicalEnvelope W L (ρ j) v)
/-- Characteristic solution with the same parameter set; d enters through the retained wavelength set J. -/
@[expose] def evolve (W : Vec → ℝ) (p : ℕ) (c R L : ℝ) (J : Finset ι) (ρ : ι → ℝ)
    (v : Velocity) (a b t s : ℝ) (f : Slice) : Slice :=
  advect (coarseDrift L J ρ v) (fun r x => dampingCoeff p c R * totalEnvelope W L J ρ v r x) a b t s f

namespace EuclideanEnvelope

theorem majorized (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hd : 0 < d) (hρ : ∀ j ∈ J, d ≤ ρ j)
    (v : Velocity) (k : ℕ) (t : ℝ) (x : Vec) :
    MajorizedAt (d / L) k (envelopeCosts p R) (velocityCosts p c)
      (coarseDrift L J ρ v t) (totalEnvelope W L J ρ v t) x := by
  have hr (j : ι) (hj : j ∈ J) : 0 < ρ j := hd.trans_le (hρ j hj)
  have hh (j : ι) (hj : j ∈ J) : 0 < ρ j / L := div_pos (hr j hj) hL
  have hu (j : ι) (hj : j ∈ J) : ContDiff ℝ (⊤ : ℕ∞) (drift L (velocityBand L (ρ j) v) t) :=
    (smooth_wrap_slice ((finite_bandSymbol (hh j hj)).smooth_vector _)).const_smul _
  have hM (j : ι) (hj : j ∈ J) : SmoothScalar (physicalEnvelope W L (ρ j) v t) := envelope_smooth (hw.finite (hh j hj)) _ _
  refine majorized_sum (v := fun j => drift L (velocityBand L (ρ j) v) t)
    (M := fun j => physicalEnvelope W L (ρ j) v t ∘ wrap) hu (fun j hj => smooth_wrap (hM j hj)) fun j hj => ?_
  have hσ := hw.finite (hh j hj)
  have hvel : SmoothSlice (velocityBand L (ρ j) v t) := (finite_bandSymbol (hh j hj)).smooth_vector (v t)
  have hslow (y z : Torus) : physicalEnvelope W L (ρ j) v t z ≤
      (1 + flatDist y z / (ρ j / L)) ^ p * (1 * physicalEnvelope W L (ρ j) v t y) :=
    slow_convolution hσ (hw.kernel_slow (hh j hj)) (hvel.integrable.norm.const_mul (ρ j)⁻¹)
      (fun _ => mul_nonneg (inv_pos.mpr (hr j hj)).le (norm_nonneg _)) y z
  have hdom (y : Torus) : ‖velocityBand L (ρ j) v t y‖ ≤ comparisonCost p c * (ρ j * physicalEnvelope W L (ρ j) v t y) := by
    have hl := finite_lowSymbol (half_pos (hh j hj))
    have hrep : velocityBand L (ρ j) v t y =
        ∫ z, kernel (lowSymbol ((ρ j / L) / 2)) (y - z) • velocityBand L (ρ j) v t z ∂dx :=
      (congrFun (by ext z i; rw [vectorMultiplier_apply]; exact congrFun (reproduced_of_bound (hh j hj)
        (by norm_num : (0 : ℝ) < 2) (hvel i) (band_coord_support (hh j hj) (v t) i)) z) y).symm.trans
        (hl.vector_eq_integral hvel.integrable y)
    rw [physicalEnvelope, envelope, congrFun (hσ.scalar_const_mul _ _) y, mul_inv_cancel_left₀ (hr j hj).ne',
      hσ.scalar_eq_integral hvel.integrable.norm, ← integral_const_mul, hrep]
    exact (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_smul_convolution hl.smooth_kernel.continuous hvel.integrable y).norm
      ((integrable_smul_convolution hσ.smooth_kernel.continuous hvel.integrable.norm y).const_mul _) fun z => by
        simp only [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hw.kernel_comparison (hh j hj) _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
  have hmaj := (⟨hw.band_nonneg hL (hr j hj) v t _, fun l hl _ =>
      uniform_bernstein (hh j hj) (one_le_radius R) zero_le_one (hw.band_nonneg hL (hr j hj) v t _) (hM j hj)
        (fun q hq => by rw [physicalEnvelope, envelope, hσ.coeff_scalar, hw.support _ q hq, zero_mul]) (wrap x)
        (fun z => by rw [abs_of_nonneg (hw.band_nonneg hL (hr j hj) v t z)]; exact hslow _ z) l hl,
    fun i l hl _ => by
      have hC : 0 ≤ comparisonCost p c := comparisonCost_nonneg p hw.pos.le
      simpa only [velocityCosts, one_mul] using uniform_bernstein (hh j hj) (by norm_num : (1 : ℝ) ≤ 2)
        (mul_nonneg zero_le_one hC) (mul_nonneg (hr j hj).le (hw.band_nonneg hL (hr j hj) v t _)) (hvel i)
        (band_coord_support (hh j hj) (v t) i) (wrap x) (fun z => by
          rw [← Real.norm_eq_abs]
          exact ((PiLp.norm_apply_le _ _).trans (hdom z)).trans <|
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hslow _ z) (hr j hj).le) hC).trans_eq (by ring))
        l hl⟩ : BandBoundsAt L (ρ j) k (envelopeCosts p R) (velocityCosts p c)
      (velocityBand L (ρ j) v t) (physicalEnvelope W L (ρ j) v t) (wrap x)).majorized hvel (hM j hj) hL (hr j hj)
  have hratio : 0 ≤ (d / L) / (ρ j / L) := div_nonneg (div_pos hd hL).le (hh j hj).le
  have hratio1 : (d / L) / (ρ j / L) ≤ 1 := (div_le_one (hh j hj)).mpr (div_le_div_of_nonneg_right (hρ j hj) hL.le)
  have hresc := hmaj.rescale (hu j hj) (smooth_wrap (hM j hj)) hratio; rw [div_mul_cancel₀ _ (hh j hj).ne'] at hresc
  exact ⟨hmaj.nonneg,
    fun i p hp => (hresc.envelope i p hp).trans (by rw [mul_assoc]; exact mul_le_of_le_one_left ((abs_nonneg _).trans (hmaj.envelope i p hp)) (pow_le_one₀ hratio hratio1)),
    fun i l p hp => (hresc.drift i l p hp).trans (by rw [mul_assoc]; exact mul_le_of_le_one_left ((abs_nonneg _).trans (hmaj.drift i l p hp)) (pow_le_one₀ hratio hratio1))⟩

theorem regular (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hρ : ∀ j ∈ J, 0 < ρ j)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0) :
    SpatiallySmooth (coarseDrift L J ρ v) (Icc a b) ∧ SpatiallySmooth (totalEnvelope W L J ρ v) (Icc a b) ∧
    PeriodicOn (coarseDrift L J ρ v) (Icc a b) ∧ PeriodicOn (totalEnvelope W L J ρ v) (Icc a b) ∧
    ∃ K : ℝ≥0, IsC1FieldOn (coarseDrift L J ρ v) (fun r => fderiv ℝ (coarseDrift L J ρ v r)) a b K ∧
      ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (fderiv ℝ (coarseDrift L J ρ v r) x).toLinearMap = 0 := by
  have hU (j : ι) (hj : j ∈ J) : SpatiallySmooth (drift L (velocityBand L (ρ j) v)) (Icc a b) :=
    smooth_drift L (smooth_multiplier_of_continuous (finite_bandSymbol (div_pos (hρ j hj) hL)) hv)
  have hsm : SpatiallySmooth (coarseDrift L J ρ v) (Icc a b) := smooth_family_sum hU
  have hp : PeriodicOn (coarseDrift L J ρ v) (Icc a b) := by rw [coarseDrift, bandDrift_eq]; exact periodic_drift _ _ _
  obtain ⟨K, hK⟩ := exists_C1_periodic hsm hp
  refine ⟨hsm, smooth_family_sum fun j hj => hw.band_smooth hL (hρ j hj) hv, hp, periodic_bandEnvelope J _ _, K, hK,
    fun r hr x => ?_⟩
  rw [coarseDrift, bandDrift, fderiv_sum fun j hj => ((hU j hj).slice hr).differentiable (by simp) x,
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hvb : SmoothSlice (velocityBand L (ρ j) v r) := (finite_bandSymbol (div_pos (hρ j hj) hL)).smooth_vector (v r)
  change LinearMap.trace ℝ Vec (fderiv ℝ (L⁻¹ • (velocityBand L (ρ j) v r ∘ wrap)) x).toLinearMap = 0
  rw [fderiv_const_smul ((smooth_wrap_slice hvb).differentiable (by simp) x), ContinuousLinearMap.toLinearMap_smul,
    (LinearMap.trace ℝ Vec).map_smul, trace_wrap hvb, velocityBand,
    divergence_multiplier_zero (finite_bandSymbol (div_pos (hρ j hj) hL)) (hvsm r hr) (hdiv r hr), Pi.zero_apply, smul_zero]

end EuclideanEnvelope

end

end CriticalNS.Damped

namespace CriticalNS.Scheme

/-!
## Positive Kernel

Convolves the squared modulus of the low-pass kernel with the three-dimensional product weight, serving both positive weights and damped transport.
-/

open Filter
open scoped RealInnerProductSpace Topology ContDiff Convolution SchwartzMap

@[expose] def positiveKernel (x : Vec) := ∫ y, seed y * decayWeight (x - y) 6
@[expose] def lowerMass := ∫ y, seed y / (1 + ‖y‖) ^ 36
@[expose] def upperMass := ∫ y, seed y * (1 + ‖y‖) ^ 36

theorem kernel_comparison (x : Vec) :
    Integrable (fun y => seed y / (1 + ‖y‖) ^ 36) ∧ Integrable (fun y => seed y * decayWeight (x - y) 6) ∧
    lowerMass * decayWeight x 6 ≤ positiveKernel x ∧ positiveKernel x ≤ upperMass * decayWeight x 6 :=
  convolution_weight_comparison (w := fun y => decayWeight y 6) (p := 36)
    (fun y => (decayWeight_pos y 6).le) seed_nonneg (fun y z => decayWeight_shift y z 6)
    (integrable_seed_moment 36) (decayWeight_smooth 6).continuous.measurable seed_continuous.measurable x

theorem lowerMass_pos : 0 < lowerMass := by
  have hc : Continuous (fun y => seed y / (1 + ‖y‖) ^ 36) :=
    seed_continuous.div ((continuous_const.add continuous_norm).pow 36) fun _ => by positivity
  exact (integral_pos_iff_support_of_nonneg (fun _ => div_nonneg (seed_nonneg _) (by positivity))
    (kernel_comparison 0).1).mpr (hc.isOpen_support.measure_pos _ ⟨0, (div_pos seed_zero (by positivity)).ne'⟩)

theorem kernel_lower (x : Vec) : lowerMass / (1 + ‖x‖) ^ 36 ≤ positiveKernel x := by
  rw [← mul_one_div]; exact (mul_le_mul_of_nonneg_left (decayWeight_lower x 6) lowerMass_pos.le).trans (kernel_comparison x).2.2.1

theorem kernel_pos (x : Vec) : 0 < positiveKernel x := (div_pos lowerMass_pos (by positivity)).trans_le (kernel_lower x)

theorem kernel_slow (x z : Vec) : positiveKernel (x - z) ≤ (1 + ‖z‖) ^ 36 * positiveKernel x := by
  rw [positiveKernel, positiveKernel, ← integral_const_mul]
  exact integral_mono (kernel_comparison (x - z)).2.1 ((kernel_comparison x).2.1.const_mul _) fun y => by
    rw [sub_right_comm]; exact (mul_le_mul_of_nonneg_left (decayWeight_shift (x - y) z 6) (seed_nonneg y)).trans_eq (mul_left_comm _ _ _)

theorem kernel_integrable : Integrable positiveKernel :=
  integrable_seed.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (decayWeight_integrable (n := 6) (by decide))

theorem actual_kernel : Damped.EuclideanEnvelope positiveKernel 36 lowerMass 4 := by
  refine ⟨lowerMass_pos, kernel_integrable, kernel_lower, kernel_slow, fun ξ h => ?_⟩
  have he : (fun y => (positiveKernel y : ℂ)) =
      ((fun y => (seed y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y => (decayWeight y 6 : ℂ))) := funext fun x => by
    change ↑(∫ y, seed y * decayWeight (x - y) 6) = ∫ y, (seed y : ℂ) * ↑(decayWeight (x - y) 6)
    simp only [← Complex.ofReal_mul, integral_complex_ofReal]
  rw [he, Real.fourier_mul_convolution_eq (f₁ := fun y => (seed y : ℂ)) (f₂ := fun y => (decayWeight y 6 : ℂ))
    (Complex.ofRealCLM.integrable_comp integrable_seed)
    (Complex.ofRealCLM.integrable_comp (decayWeight_integrable (n := 6) (by decide))), seed_band h.le, zero_mul]

end CriticalNS.Scheme

namespace CriticalNS.Damped

/-!
## Damped Physical

Public reformulation of Lemma 3.1: the old velocity lives on a torus of physical side length L and is given in unit coordinates.
-/

open Chart CriticalNS.Scheme
open scoped ENNReal

variable {ι : Type} {L d a b s t : ℝ} {k : ℕ} {v : Velocity} {J : Finset ι} {ρ : ι → ℝ}

/-- Here g l is the ordered weak derivative in unit coordinates; physical derivatives carry the corresponding negative power of L and volume factor L³. -/
@[expose] def physicalNorm (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (g : List Axis → Slice) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal d ^ l.length * eLpNorm ((L⁻¹) ^ l.length • g l) q (boxVolume L⁻¹)

theorem physicalNorm_eq (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (q : ℝ≥0∞) (g : List Axis → Slice) :
    physicalNorm L d k q g = ENNReal.ofReal (L ^ 3) ^ (1 / q).toReal * weightedNorm (d / L) k q g := by
  rw [physicalNorm, weightedNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [boxVolume, inv_pow L 3, inv_inv, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hL 3)).ne',
      smul_eq_mul, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
      div_eq_mul_inv d, ENNReal.ofReal_mul hd, mul_pow, ENNReal.ofReal_pow (inv_pos.mpr hL).le]; ac_rfl

theorem physicalNorm_one (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (g : List Axis → Slice) :
    physicalNorm L d k 1 g = ENNReal.ofReal (L ^ 3) * weightedNorm (d / L) k 1 g := by simp [physicalNorm_eq hL hd]
theorem physicalNorm_top (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (g : List Axis → Slice) :
    physicalNorm L d k ∞ g = weightedNorm (d / L) k ∞ g := by simp [physicalNorm_eq hL hd]

/-- A single damping coefficient applies across all steps, wavelengths, band counts, spatial periods, and time intervals. -/
@[expose] def fixedDamping : ℝ := dampingCoeff 36 lowerMass 4

theorem fixedDamping_reserve (hk : k ≤ 6) :
    fixedDamping / 2 ≤ fixedDamping -
      cost fixedDamping fixedDamping⁻¹ (envelopeCosts 36 4) (velocityCosts 36 lowerMass) k :=
  half_reserve hk (le_max_left _ _) (le_max_right _ _)
    ((envelopeCosts_nonneg 36 4 0).trans (Finset.le_sup' _ (Finset.mem_range.mpr (by decide))))
    ((velocityCosts_nonneg 36 lowerMass_pos.le 0).trans (Finset.le_sup' _ (Finset.mem_range.mpr (by decide))))
    (fun _ hj => Finset.le_sup' _ (Finset.mem_range.mpr (hj.trans_le hk)))
    (fun _ hj => Finset.le_sup' _ (Finset.mem_range.mpr (hj.trans_le hk)))

@[expose] def normCost (k : ℕ) : ℝ≥0∞ := ∑ j ∈ Finset.range (k + 1), (3 * ENNReal.ofReal fixedDamping) ^ j
theorem normCost_finite (k : ℕ) : normCost k ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)

/-- With the same positive kernel fixed, J may be chosen as all dyadic wavelengths satisfying ρ ≥ R₀, including the empty set. -/
@[expose] def solution (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) :=
  evolve positiveKernel 36 lowerMass 4 L J ρ v a b t s f

end CriticalNS.Damped
