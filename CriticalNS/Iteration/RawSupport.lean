module

public import CriticalNS.Correction.RawEquation
public import CriticalNS.Iteration.DampedRotatePDE
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 运动支撑及静止时刻上投影前输入的时间导数。先除去静止集合内至多可数的右孤立点，同一零测集适用于所有空间点。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Radial

theorem ae_unique_epochs (s : Set ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ s → UniqueDiffWithinAt ℝ s t := by
  have hc : {t : ℝ | t ∈ s ∧ 𝓝[s ∩ Ioi t] t = ⊥}.Countable :=
    countable_setOfPred_isolated_right_within
  refine (hc.ae_notMem volume).mono fun t ht hts => ?_
  rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
  have hne : (𝓝[s ∩ Ioi t] t).NeBot :=
    neBot_iff.mpr fun hbot => ht ⟨hts, hbot⟩
  refine hne.mono (nhdsWithin_mono t fun x hx => ⟨hx.1, ?_⟩)
  exact ne_of_gt hx.2

theorem ae_zero_epochs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ s →
      ∀ (f : ℝ → E) (v : E), (∀ r ∈ s, f r = 0) → HasDerivAt f v t → v = 0 := by
  refine (ae_unique_epochs s).mono fun t ht hts f v hfs hdf => ?_
  have h0 : HasDerivWithinAt f 0 s t :=
    (hasDerivWithinAt_const t s (0 : E)).congr hfs (hfs t hts)
  exact (ht hts).eq_deriv s hdf.hasDerivWithinAt h0

variable {F : Residual} {D ν r t : ℝ} {u X : Slice} {W : Velocity}

theorem slope_off {R : ℝ → ℝ} (hc : ContinuousAt R t)
    (hs : ∀ s x, R s < flatDist x 0 → W s x = 0)
    (hd : ∀ x, HasDerivAt (fun s => W s x) (X x) t)
    (x : Torus) (hx : R t < flatDist x 0) : X x = 0 := by
  have he : (fun s => W s x) =ᶠ[𝓝 t] fun _ => (0:Vec) :=
    (hc.eventually (gt_mem_nhds hx)).mono fun s h => hs s x h
  exact (hd x).unique ((hasDerivAt_const t (0:Vec)).congr_of_eventuallyEq he)

theorem slope_equivariant (he : ∀ s, Equivariant (W s))
    (hd : ∀ x, HasDerivAt (fun s => W s x) (X x) t) : Equivariant X := by
  intro g x
  let L : Vec →L[ℝ] Vec := (rotate g).toContinuousLinearEquiv.toContinuousLinearMap
  have hl := L.hasFDerivAt.comp_hasDerivAt t (hd x)
  refine (hd (act g x)).unique (hl.congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun s => he s g x

theorem momentum_equivariant (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (he : Equivariant u) (hx : Equivariant X) (D ν : ℝ) : Equivariant (momentum D ν u X) := by
  apply (equivariant_iff_push _).mpr
  intro g
  have h := (equivariant_iff_push _).mp he g
  rw [momentum,physicalDiv_outer hu hu hd,push_add,push_sub,push_smul,
    ← physicalLaplace_push hu,← physicalAdvection_push hu,h,(equivariant_iff_push _).mp hx g]

theorem StepEquation.equivariant (h : StepEquation D ν u X F)
    (hD : 0 < D) (hu : SmoothSlice u) (hX : SmoothSlice X)
    (hd : divergenceX u = 0) (he : Equivariant u) (hx : Equivariant X) :
    EquivariantResidual F := by
  have hm := momentum_smooth hu hX D ν
  have hf : F = forceAction (boxVolume D⁻¹) _ (smooth_integrable_finite hm) := by
    ext φ
    exact h φ
  intro g
  rw [hf,pushResidual_force_box hD hm]
  ext φ
  change boxPair D φ (push g (momentum D ν u X)) = boxPair D φ (momentum D ν u X)
  rw [(equivariant_iff_push _).mp (momentum_equivariant hu hd he hx D ν) g]


theorem LocalSource.of_input {n : ℕ} {E : ℝ → ℝ} {c b a : ℝ}
    {F : ℝ → Residual} {Y : Velocity}
    (hE : Continuous E) (hD : 0 < D)
    (hw : ∀ t, SmoothSlice (W t)) (he : ∀ t, Equivariant (W t))
    (hs : ∀ t x, beta n * shellRadius E c b a t / D < flatDist x 0 → W t x = 0)
    (hq : ∀ t, energyTime E b a t ≤ 2 → W t = 0)
    (hd : ∀ᵐ t, SmoothSlice (Y t) ∧ ∀ x, HasDerivAt (fun s => W s x) (Y t x) t)
    (hf : ∀ᵐ t, StepEquation D ν (leray (W t)) (leray (Y t)) (F t))
    (hm : ∀ φ, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) + stressNorm D (F t) ≤ ENNReal.ofReal r) :
    LocalSource n E c b a D r F := by
  have hr : Continuous (fun t => beta n * shellRadius E c b a t / D) := by
    unfold shellRadius
    exact (continuous_const.mul (continuous_const.mul
      (hE.comp (continuous_const.mul continuous_id)).sqrt)).div_const _
  refine ⟨hm,hb,?_,?_,?_⟩
  · filter_upwards [hd,hf] with t h ht
    exact ht.equivariant hD (smooth_leray (hw t)) (smooth_leray h.1) (divergenceX_leray (hw t))
      (equivariant_leray (hw t) (he t)) (equivariant_leray h.1 (slope_equivariant he h.2))
  · filter_upwards [hd,hf] with t h ht
    exact ht.localAt hD (hw t) h.1 (hs t) (slope_off (R := fun t => beta n * shellRadius E c b a t / D)
      (t := t) hr.continuousAt hs h.2)
  filter_upwards [hd,hf,ae_zero_epochs (E := Vec) {s | energyTime E b a s ≤ 2}] with t h ht hz
  intro hq'
  apply ht.zero hD (hw t) h.1 (hq t hq')
  funext x
  exact hz hq' (fun s => W s x) (Y t x) (fun s hs => congrFun (hq s hs) x) (h.2 x)


end CriticalNS.Scheme
