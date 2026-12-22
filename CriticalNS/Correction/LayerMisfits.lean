module

public import CriticalNS.Correction.BogovskiiJets
public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Correction.FourDRounding
public import CriticalNS.Correction.OrbitImpulses
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Scales.Exponents
public import CriticalNS.Transport.AnnularHeat
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.GreenTails
public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutoff Leibniz Rules, Compact Layer Stresses, Dual Costs, and Logarithmic Intervals

Monograph chapter `CriticalNS.Correction.LayerMisfits` consolidating 12 topological layer sections.
-/

public section
noncomputable section

section Shard_CutLeibniz

/-! Leibniz rule for partial derivatives shared by cutoff multiplication and gradient cross products,
charging input mass only on the designated closed ball. -/
namespace CriticalNS.Fourier

open Set MeasureTheory Bogovskii Chart

variable {χ : Torus → ℝ} {u : Slice} {r : ℝ}
variable {F : (Torus → ℝ) → Slice → Slice} {G : (Torus → ℝ) → Torus → ℝ}

structure CutRule (F : (Torus → ℝ) → Slice → Slice) (G : (Torus → ℝ) → Torus → ℝ) : Prop where
  smooth : ∀ {f v}, SmoothScalar f → SmoothSlice v → SmoothSlice (F f v)
  deriv : ∀ {f v}, SmoothScalar f → SmoothSlice v → ∀ i, partialSlice i (F f v) =
    F f (partialSlice i v) + F (partialX i f) v
  outside : ∀ {f b}, (∀ x, b < flatDist x 0 → f x = 0) → ∀ v x, b < flatDist x 0 → F f v x = 0
  norm : ∀ f v x, ‖F f v x‖ ≤ G f x * ‖v x‖
  nonneg : ∀ f x, 0 ≤ G f x

@[expose] def cutoffMul (χ : Torus → ℝ) (u : Slice) : Slice := fun x => χ x • u x

private theorem cutoffMul_rule : CutRule cutoffMul (fun f x => |f x|) where
  smooth hχ hu := fun i => ContDiff.mul hχ (hu i)
  deriv := by
    intro f v hf hv j
    ext x i
    change partialX j (fun x => f x * v x i) x =
      f x * partialX j (fun y => v y i) x + partialX j f x * v x i
    rw [partialX_mul hf (hv i),add_comm]
  outside hχ v x hx := by rw [cutoffMul,hχ x hx,zero_smul]
  norm f v x := by rw [cutoffMul,norm_smul,Real.norm_eq_abs]
  nonneg f x := abs_nonneg _

private theorem cutoffCross_rule : CutRule cutoffCross (fun f x => ‖gradientX f x‖) where
  smooth := cutoffCross_smooth
  deriv := by
    intro f v hf hv j
    ext x i
    simp only [partialSlice_apply,cutoffCross_apply,Pi.add_apply,PiLp.add_apply]
    have hm (a b) : SmoothScalar (fun y => v y a * partialX b f y) :=
      ContDiff.mul (hv a) (hf.partialX b)
    simp only [partialX_sub (hm _ _) (hm _ _)]
    rw [partialX_mul (hv _) (hf.partialX _),partialX_mul (hv _) (hf.partialX _),
      partialX_comm hf j (i+1),partialX_comm hf j (i+2)]
    ring
  outside := cutoffCross_outside
  norm f v x := (norm_crossVec_le _ _).trans_eq (mul_comm _ _)
  nonneg f x := norm_nonneg _

private theorem CutRule.leibniz (H : CutRule F G) (M : Slice → ℝ)
    (hplus : ∀ {v w}, SmoothSlice v → SmoothSlice w → M (v+w) ≤ M v + M w)
    (hχ : SmoothScalar χ) (hu : SmoothSlice u) (l : List Axis) (C : ℕ → ℕ → ℝ)
    (hterm : ∀ a b : List Axis, a.length + b.length = l.length →
      M (F (partials a χ) (partialsSlice b u)) ≤ C a.length b.length) :
    M (partialsSlice l (F χ u)) ≤ leibnizSum l.length C := by
  induction l using List.reverseRec generalizing χ u C with
  | nil =>
    rw [List.length_nil,leibnizSum_zero]
    exact hterm [] [] rfl
  | append_singleton l i ih =>
    have hc := hχ.partialX i
    have hv := smooth_partialSlice hu i
    rw [partialsSlice_append,partialsSlice_cons,partialsSlice_nil,H.deriv hχ hu,
      Damped.partialsSlice_add (H.smooth hχ hv) (H.smooth hc hu),
      List.length_append,List.length_singleton,leibnizSum_succ]
    refine le_trans (hplus (smooth_partialsSlice (H.smooth hχ hv) l)
      (smooth_partialsSlice (H.smooth hc hu) l)) (add_le_add ?_ ?_)
    · refine ih hχ hv (fun a b => C a (b+1)) ?_
      intro a b hab
      have h := hterm a (b++[i]) (by simp [← Nat.add_assoc,hab])
      rwa [partialsSlice_append,partialsSlice_cons,partialsSlice_nil,
        List.length_append,List.length_singleton] at h
    · refine ih hc hu (fun a b => C (a+1) b) ?_
      intro a b hab
      have h := hterm (a++[i]) b (by simp only [List.length_append,List.length_singleton]; omega)
      rwa [partials_append,partials_cons,partials_nil,List.length_append,List.length_singleton] at h

theorem CutRule.point (H : CutRule F G) (hχ : SmoothScalar χ) (hu : SmoothSlice u)
    (l : List Axis) (A N : ℕ → ℝ)
    (hA : ∀ a : List Axis, a.length ≤ l.length → ∀ x, G (partials a χ) x ≤ A a.length)
    (hN : ∀ b : List Axis, b.length ≤ l.length → ∀ x, ‖partialsSlice b u x‖ ≤ N b.length)
    (x : Torus) :
    ‖partialsSlice l (F χ u) x‖ ≤ leibnizSum l.length (fun a b => A a * N b) := by
  refine H.leibniz (fun v => ‖v x‖) (fun _ _ => norm_add_le _ _) hχ hu l _ ?_
  intro a b hab
  have ha := hA a (by omega) x
  exact (H.norm _ _ _).trans (mul_le_mul ha (hN b (by omega) x)
    (norm_nonneg _) ((H.nonneg _ _).trans ha))

theorem CutRule.mass (H : CutRule F G) (hχ : SmoothScalar χ)
    (hs : ∀ x, r < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (l : List Axis) (A N : ℕ → ℝ)
    (hA : ∀ a : List Axis, a.length ≤ l.length → ∀ x, G (partials a χ) x ≤ A a.length)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      (∫ x in {x | flatDist x 0 ≤ r}, ‖partialsSlice b u x‖ ∂dx) ≤ N b.length) :
    sliceMass l (F χ u) ≤ leibnizSum l.length (fun a b => A a * N b) := by
  have hplus : ∀ {v w : Slice}, SmoothSlice v → SmoothSlice w →
      (∫ x, ‖(v+w) x‖ ∂dx) ≤ (∫ x, ‖v x‖ ∂dx) + ∫ x, ‖w x‖ ∂dx := by
    intro v w hv hw
    rw [← integral_add hv.integrable.norm hw.integrable.norm]
    exact integral_mono (hv.add hw).integrable.norm (hv.integrable.norm.add hw.integrable.norm)
      (fun _ => norm_add_le _ _)
  refine H.leibniz (fun v => ∫ x, ‖v x‖ ∂dx) hplus hχ hu l _ ?_
  intro a b hab
  have hA₀ := (H.nonneg _ _).trans (hA a (by omega) 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hN b (by omega)) hA₀)
  have he : (∫ x in {x | flatDist x 0 ≤ r}, ‖F (partials a χ) (partialsSlice b u) x‖ ∂dx) =
      ∫ x, ‖F (partials a χ) (partialsSlice b u) x‖ ∂dx := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [H.outside (partials_outside hs a) _ _ (lt_of_not_ge hx),norm_zero]
  rw [← he,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((smooth_partialsSlice hu b).integrable.norm.integrableOn.const_mul _)
    (ae_of_all _ fun x => (H.norm _ _ _).trans
      (mul_le_mul_of_nonneg_right (hA a (by omega) x) (norm_nonneg _)))

end CriticalNS.Fourier

end Shard_CutLeibniz

section Shard_CompactStress

/-!
The finite sum from scale D to D/2^N undergoes group averaging only at the end.
First establish the unprojected divergence identity, then obtain the exact minus sign for the local low-pass filter on the divergence-free mean-zero test space.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations Damped
open scoped Real RealInnerProductSpace ENNReal

variable {χ : Torus → ℝ} {D R b ρ M L T : ℝ} {K K' : ℕ → ℝ} {G : Residual}

@[expose] def compactStress (hD : 0 < D) (hR : 0 < R) (χ : Torus → ℝ) (G : Residual)
    (N : ℕ) : TensorField :=
  tensorAverage (∑ j : Fin (N+1), bandPatch (wavelength_pos hD j.val) hD hR χ G)

theorem smooth_compactStress (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞) (N : ℕ) :
    SmoothTensor (compactStress hD hR χ G N) :=
  smooth_tensorAverage (smoothTensor_sum (fun j : Fin (N+1) =>
    smooth_bandPatch (wavelength_pos hD j.val) hD hR h₀ hb hχ hc hf))

private theorem compactStress_equivariant (hD : 0 < D) (hR : 0 < R) (χ : Torus → ℝ)
    (G : Residual) (N : ℕ) : EquivariantTensor (compactStress hD hR χ G N) :=
  tensorAverage_equivariant _

private theorem compactStress_symmetric (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hf : forceNorm G ≠ ∞)
    (N : ℕ) (x : Torus) (i j : Axis) :
    compactStress hD hR χ G N i j x = compactStress hD hR χ G N j i x := by
  unfold compactStress
  refine tensorAverage_sum_symmetric ?_ x i j
  intro a
  exact bandPatch_symmetric (wavelength_pos hD a.val) hD hR h₀ hb hχ hc hf

private theorem compactStress_outside (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (G : Residual) (N : ℕ) (x : Torus) (hx : b < flatDist x 0) :
    tensorValue (compactStress hD hR χ G N) x = 0 := by
  unfold compactStress
  refine tensorAverage_sum_outside ?_ x hx
  intro a
  exact bandPatch_outside (wavelength_pos hD a.val) hD hR h₀ hb hc G

private theorem compactStress_div (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hf : forceNorm G ≠ ∞) (he : EquivariantResidual G) (N : ℕ) :
    D⁻¹ • tensorDiv (compactStress hD hR χ G N) =
      -unitLocal (div_pos hR hD) χ
        (∑ j : Fin (N+1), residualBand (wavelength_pos hD j.val) hD G) := by
  let V (j : Fin (N+1)) := bandPatch (wavelength_pos hD j.val) hD hR χ G
  let U (j : Fin (N+1)) := residualBand (wavelength_pos hD j.val) hD G
  have hv (j : Fin (N+1)) : SmoothTensor (V j) := smooth_bandPatch _ hD hR h₀ hb hχ hc hf
  have hu (j : Fin (N+1)) : SmoothSlice (U j) := smooth_residualBand _ hD hf
  have hu' : Equivariant (∑ j, U j) := by
    intro g x
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => he.band _ hD g x
  have hr := div_pos hR hD
  have hd : D⁻¹ • tensorDiv (∑ j, V j) = -unitLocal hr χ (∑ j, U j) := by
    rw [tensorDiv_sum hv, Finset.smul_sum, unitLocal_sum hr h₀ hb hχ hc _ (fun j _ => hu j),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => bandPatch_div _ hD hR h₀ hb hχ hc hg hf he
  have ha : Equivariant (tensorDiv (∑ j, V j)) := by
    have hx : tensorDiv (∑ j, V j) = D • -unitLocal hr χ (∑ j, U j) := by
      rw [← hd, smul_inv_smul₀ hD.ne']
    rw [hx]
    intro g x
    simp only [Pi.smul_apply, Pi.neg_apply, unitLocal_equivariant hr hχ hg hu' g x,
      map_smul, map_neg]
  rw [compactStress, tensorDiv_average (smoothTensor_sum hv), ha.average_eq_self]
  exact hd

private theorem integral_unitLocal_box (hD : 0 < D) {r : ℝ} (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    {u φ : Slice} (hu : SmoothSlice u) (hφ : SmoothSlice φ) :
    (∫ x, ⟪φ x, unitLocal hr χ u x⟫ ∂boxVolume D⁻¹) =
      ∫ x, ⟪unitTest hr χ φ x, u x⟫ ∂boxVolume D⁻¹ := by
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp_rw [real_inner_comm (unitLocal _ _ _ _), real_inner_comm _ (unitTest _ _ _ _)]
  rw [integral_unitLocal hr h₀ hb hχ hc hu hφ]

private theorem compactStress_residual (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hf : forceNorm G ≠ ∞) (he : EquivariantResidual G) (N : ℕ) :
    stressResidual D (smooth_compactStress hD hR h₀ hb hχ hc hf N) =
      -localizeResidual (div_pos hR hD) hb hχ hc (lowResidual (div_pos (wavelength_pos hD N) hD) G) := by
  let U (j : Fin (N+1)) := residualBand (wavelength_pos hD j.val) hD G
  have hu : SmoothSlice (∑ j, U j) :=
    smoothSlice_sum _ (fun j _ => smooth_residualBand (wavelength_pos hD j.val) hD hf)
  have hd (x : Torus) : D⁻¹ • tensorDiv (compactStress hD hR χ G N) x =
      -unitLocal (div_pos hR hD) χ (∑ j, U j) x :=
    congrFun (compactStress_div hD hR h₀ hb hχ hc hg hf he N) x
  ext φ
  rw [stressResidual_apply, LinearMap.neg_apply, localizeResidual_apply,
    ← residualBand_sum_action hD hf N, localizeTest_apply]
  simp_rw [hd, inner_neg_right, integral_neg]
  exact congrArg Neg.neg (integral_unitLocal_box hD (div_pos hR hD) h₀ hb hχ hc hu (test_smooth φ))

private theorem compactStress_sum_bound (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R/D) K 4 χ) (hKn : ∀ k, 0 ≤ K k)
    (hM : 0 ≤ M) (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hKn' : ∀ k, 0 ≤ K' k) (N : ℕ) :
    tensorW11 D (compactStress hD (zero_lt_one.trans_le hR) χ G N) ≤
      ∑ j : Fin (N+1), bandPatchCost (wavelength D j.val) R L M K' * ρ := by
  have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hv (j : Fin (N+1)) :=
    smooth_bandPatch (wavelength_pos hD j.val) hD (zero_lt_one.trans_le hR) h₀ hb hχ hc hf'
  unfold compactStress
  refine le_trans (b := ∑ j : Fin (N+1), tensorW11 D
    (bandPatch (wavelength_pos hD j.val) hD (zero_lt_one.trans_le hR) χ G)) ?_ ?_
  · apply tensorAverage_sum_bound hD
    exact hv
  apply Finset.sum_le_sum
  intro j _
  exact bandPatch_bound (wavelength_pos hD j.val) hD hR h₀ hb hbr hχ hc ha hL hρ hf ht
    hK hKn hM hK' hKn'

private theorem patchLog_le (hD : 0 < D) (hR : 0 < R) {i N : ℕ} (hi : i ≤ N) :
    Real.log (R/min (wavelength D i) R) ≤ Real.log (R/min (wavelength D N) R) := by
  apply Real.log_le_log (div_pos hR (lt_min (wavelength_pos hD _) hR))
  exact div_le_div_of_nonneg_left hR.le (lt_min (wavelength_pos hD _) hR)
    (min_le_min ((wavelength_strictAnti hD).antitone hi) le_rfl)

private theorem compactStress_bound (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ L)
    (hρ : 0 ≤ ρ) (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hK : CutoffPartials (R/D) K 4 χ) (hKn : ∀ k, 0 ≤ K k)
    (hM : 0 ≤ M) (hK' : ∀ k ≤ 4, K k ≤ K' k * M) (hKn' : ∀ k, 0 ≤ K' k)
    (N : ℕ) (hT : Real.log (R/min (wavelength D N) R) ≤ T) :
    tensorW11 D (compactStress hD (zero_lt_one.trans_le hR) χ G N) ≤
      ((N:ℝ)+1) * patchCost L M T K' * ρ := by
  have hp := zero_lt_one.trans_le hR
  refine (compactStress_sum_bound hD hR h₀ hb hbr hχ hc ha hL hρ hf ht hK hKn hM hK' hKn' N).trans ?_
  have h (j : Fin (N+1)) := bandPatchCost_le (wavelength_pos hD j.val) hp
    ((norm_nonneg _).trans (hL 0)) hM
    ((patchLog_le hD hp (Nat.le_of_lt_succ j.isLt)).trans hT) hKn'
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_right (h j) hρ)).trans_eq ?_
  simp [mul_assoc]

private theorem patchLog_le_dyadic (hD : 0 < D) (hR : 0 < R) (hRD : R ≤ D) (N : ℕ) :
    Real.log (R/min (wavelength D N) R) ≤ (N:ℝ) * Real.log 2 := by
  have hd := wavelength_pos hD N
  rw [← Real.log_pow]
  apply Real.log_le_log (div_pos hR (lt_min hd hR))
  rw [div_le_iff₀' (lt_min hd hR), min_mul_of_nonneg _ _ (by positivity : 0 ≤ (2:ℝ)^N)]
  refine le_min ?_ (le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num)))
  rw [wavelength, div_mul_cancel₀ _ (by positivity : (2:ℝ)^N ≠ 0)]
  exact hRD

end CriticalNS.Fourier

end Shard_CompactStress

section Shard_DampedWindow

/-!
# Changing the Ambient Transport Window

Selection uses only a single compact interval containing all true lattice points. Thereafter, each subinterval may be transferred to
any window containing its start time and the new transport endpoint, leaving options and constants unchanged.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Chart Flow PDE.Analysis.ODE Set
open scoped NNReal

variable {a b a' b' t s L r₀ d C rate : ℝ} {K K' : ℝ≥0}
  {u : ℝ → Vec → Vec} {v : Velocity}

theorem TransportOn.restrict (hv : TransportOn v a b) (h : Icc a' b' ⊆ Icc a b) :
    TransportOn v a' b' :=
  ⟨hv.continuous.mono (Set.prod_mono_left h), fun _ hr => hv.smooth _ (h hr),
    fun _ hr => hv.div _ (h hr)⟩

theorem transportOn_of_global (hv : Continuous (Function.uncurry v))
    (hs : ∀ t, SmoothSlice (v t)) (hd : ∀ t, divergenceX (v t) = 0) (a b : ℝ) :
    TransportOn v a b :=
  ⟨hv.continuousOn, fun t _ => hs t, fun t _ => hd t⟩

private theorem flowOn_window (hu : IsLipschitzFieldOn u a b K)
    (hu' : IsLipschitzFieldOn u a' b' K')
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hs' : s ∈ Icc a' b') (ht' : t ∈ Icc a' b')
    (x : Vec) :
    flowOn u a b t s x = flowOn u a' b' t s x := by
  have h := uIcc_subset_Icc hs ht
  exact hu'.eq_flowOn_of_hasDerivWithinAt
    (γ := fun r => flowOn u a b r s x) (uIcc_subset_Icc hs' ht') left_mem_uIcc
    (hu.flowOn_self hs x)
    (fun r hr => (hu.hasDerivWithinAt_flowOn (h hr) hs x).mono h) t right_mem_uIcc

private theorem advect_window (hu : IsLipschitzFieldOn u a b K)
    (hu' : IsLipschitzFieldOn u a' b' K')
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hs' : s ∈ Icc a' b') (ht' : t ∈ Icc a' b')
    (κ : ℝ → Vec → ℝ) (f : Slice) :
    advect u κ a b t s f = advect u κ a' b' t s f := by
  have he : torusFlow u a b s t = torusFlow u a' b' s t := by
    funext x
    exact congrArg wrap (flowOn_window hu hu' ht hs ht' hs' (rep x))
  have ha : attenuation u κ a b t s = attenuation u κ a' b' t s := by
    funext x
    unfold attenuation
    refine congrArg (fun r : ℝ => Real.exp (-r)) (intervalIntegral.integral_congr ?_)
    intro r hr
    exact congrArg (κ r) (flowOn_window hu hu' hs (uIcc_subset_Icc hs ht hr)
      hs' (uIcc_subset_Icc hs' ht' hr) x)
  funext x
  simp only [advect_apply, weight, he, ha]

private theorem solution_window (hL : 0 < L) (hr : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hv' : ContinuousOn (Function.uncurry v) (Icc a' b' ×ˢ univ))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hs' : s ∈ Icc a' b') (ht' : t ∈ Icc a' b')
    (f : Slice) :
    solution L (retained L r₀) (wavelength L) v a b t s f =
      solution L (retained L r₀) (wavelength L) v a' b' t s f := by
  obtain ⟨_,_,_,_,_,hu⟩ := dyadic_coefficients hL hr hv
  obtain ⟨_,_,_,_,_,hu'⟩ := dyadic_coefficients hL hr hv'
  exact advect_window hu.isLipschitzFieldOn hu'.isLipschitzFieldOn hs ht hs' ht' _ _

variable {I J : Finset ℤ} {o : ℤ} {h k : ℕ} {times : ℤ → ℝ} {Y : ℤ → ℝ → Slice}

theorem SelectedBlocks.window
    (hsel : SelectedBlocks o h I L d r₀ k v a b times Y C rate)
    (hL : 0 < L) (hr : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hv' : ContinuousOn (Function.uncurry v) (Icc a' b' ×ˢ univ))
    (hJ : J ⊆ I)
    (hs : ∀ j ∈ J, times j ∈ Icc a b) (hs' : ∀ j ∈ J, times j ∈ Icc a' b') :
    SelectedBlocks o h J L d r₀ k v a' b' times Y C rate := by
  intro z hz hsub w hw
  refine (le_of_eq (congrArg (sliceNorm L d k ⊤) (Finset.sum_congr rfl ?_))).trans
    (hsel z hz (hsub.trans hJ) w hw)
  intro j hj
  exact solution_window hL hr hv' hv (hs' j (hsub hj)) (lastTime_mem hs' hsub)
    (hs j (hsub hj)) (lastTime_mem hs hsub) _

theorem SelectedBlocks.mono
    (hsel : SelectedBlocks o h I L d r₀ k v a b times Y C rate)
    {D : ℝ} (hCD : C ≤ D) :
    SelectedBlocks o h I L d r₀ k v a b times Y D rate :=
  fun z hz hsub w hw => (hsel z hz hsub w hw).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le))

end CriticalNS.Damped

end Shard_DampedWindow

section Shard_DampedLog

/-!
# Logarithmic Loss in Joint Selection

The matrix column bound carries six logarithmic factors, corner reconstruction uses four more,
and assembling an arbitrary contiguous interval from dyadic blocks uses one more; all constants and step parameters are separated.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set

variable {L ℓ P A C B p c : ℝ} {h N : ℕ}

@[expose] def gridCoefficient : ℝ := 1920 * 6^6 * 4^2 * 25 + 1

@[expose] def blockCoefficient (p : ℝ) (hc : c < 1/4) : ℝ :=
  40 * √3 * columnConstant 6 p 1 hc * gridCoefficient * (2 / Real.log 2)^10

@[expose] def intervalCoefficient (p : ℝ) (hc : c < 1/4) : ℝ :=
  4 / Real.log 2 * (normCost 3).toReal * blockCoefficient p hc

theorem blockCoefficient_nonneg (hp : 0 < p) (hc : c < 1/4) :
    0 ≤ blockCoefficient p hc := by
  have hC := columnConstant_nonneg 6 hp zero_le_one hc
  unfold blockCoefficient gridCoefficient
  positivity

theorem intervalCoefficient_nonneg (hp : 0 < p) (hc : c < 1/4) :
    0 ≤ intervalCoefficient p hc := by
  have h := blockCoefficient_nonneg hp hc
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold intervalCoefficient
  positivity

private theorem grid_polynomial (h : ℕ) :
    1920 * (h+1 : ℝ) * (↑(6*h+1 : ℕ) + 1 : ℝ)^6 * (↑(4*h : ℕ) + 1 : ℝ)^2 *
        (25 * (h+1 : ℝ)) + 1 ≤
      gridCoefficient * (h+1 : ℝ)^10 := by
  push_cast
  have hx : 6 * (h : ℝ) + 1 + 1 ≤ 6 * (h+1 : ℝ) := by linarith
  have hy : 4 * (h : ℝ) + 1 ≤ 4 * (h+1 : ℝ) := by linarith
  have hz : 1 ≤ (h+1 : ℝ)^10 := one_le_pow₀ (by simp)
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 6)
      (by positivity)) (pow_le_pow_left₀ (by positivity) hy 2)
      (by positivity) (by positivity)) (by positivity)) hz).trans_eq ?_
  unfold gridCoefficient
  ring

/-! Exact expression prior to this step is chosenConstant_eq, without passing to the worst-case band count. -/
private theorem chosenConstant_depth (hL : 0 < L) (hℓ : 0 < ℓ)
    (hD : L/ℓ ≤ P^2) (hP : 4 ≤ P) (hN : (N : ℝ) ≤ P) (hC : 0 ≤ C)
    (w : ↥(retained L ℓ)) :
    chosenConstant (selectionDepth P) (6 * selectionDepth P + 1) (4 * selectionDepth P) N
      L (fun i : ↥(retained L ℓ) => wavelength L i) C w ≤
      40 * √3 * C * (gridCoefficient * ((selectionDepth P : ℝ)+1)^10) := by
  have hP' : 0 < P := by linarith
  have hr : (wavelength L w / L)⁻¹ ≤ P^2 := by
    rw [inv_div]
    exact (div_le_div_of_nonneg_left hL.le hℓ ((mem_retained hℓ).mp w.property)).trans hD
  have he := (mul_le_mul_of_nonneg_right (selection_samplingError hP' hr)
    (Nat.cast_nonneg N)).trans (selection_grid_error_budget hP hN)
  rw [chosenConstant_eq]
  exact mul_le_mul_of_nonneg_left ((add_le_add
    (mul_le_mul_of_nonneg_left (selection_band_weight hL hℓ hD hP) (by positivity)) he).trans
      (grid_polynomial _)) (by positivity)

theorem chosenConstant_log (hL : 0 < L) (hℓ : 0 < ℓ)
    (hD : L/ℓ ≤ P^2) (hP : 4 ≤ P) (hN : (N : ℝ) ≤ P)
    (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4) (w : ↥(retained L ℓ)) :
    chosenConstant (selectionDepth P) (6 * selectionDepth P + 1) (4 * selectionDepth P) N
      L (fun i : ↥(retained L ℓ) => wavelength L i) (columnConstant 6 p A hc) w ≤
      blockCoefficient p hc * A * Real.log P ^ 10 := by
  have hC := columnConstant_nonneg 6 hp hA hc
  have hg : 0 ≤ gridCoefficient := by unfold gridCoefficient; positivity
  refine (chosenConstant_depth hL hℓ hD hP hN hC w).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (selectionDepth_add_one hP) 10) hg) (by positivity)).trans_eq ?_
  unfold blockCoefficient columnConstant
  ring

private theorem intervalCost_log (hP : 4 ≤ P) (o i : ℤ) :
    (intervalCost (selectionDepth P) o i : ℝ) ≤ 4 / Real.log 2 * Real.log P := by
  have h₁ : (intervalCost (selectionDepth P) o i : ℝ) ≤ 2 * (selectionDepth P : ℝ) + 1 := by
    exact_mod_cast intervalCost_le _ o i
  have h₂ := selectionDepth_add_one hP
  rw [show (4:ℝ) / Real.log 2 = 2 * (2 / Real.log 2) by ring, mul_assoc]
  linarith

theorem intervalCoefficient_log (hP : 4 ≤ P) (hA : 0 ≤ A) (hp : 0 < p)
    (hc : c < 1/4) (o i : ℤ) :
    (intervalCost (selectionDepth P) o i : ℝ) *
      ((normCost 3).toReal * (blockCoefficient p hc * A * Real.log P ^ 10)) ≤
        intervalCoefficient p hc * A * Real.log P ^ 11 := by
  have hC := blockCoefficient_nonneg hp hc
  refine (mul_le_mul_of_nonneg_right (intervalCost_log hP o i) (by positivity)).trans_eq ?_
  unfold intervalCoefficient
  ring

private theorem columnBudget_log (hL : 0 < L) (hℓ : 0 < ℓ)
    (hD : L/ℓ ≤ P^2) (hP : 4 ≤ P) (hC : 0 ≤ C) :
    columnBudget (selectionDepth P) (6 * selectionDepth P + 1) (4 * selectionDepth P)
      (width L (fun i : ↥(retained L ℓ) => wavelength L i)) C ≤
      (960 * 6^3 * 4 * 25 * (2 / Real.log 2)^6) * C * Real.log P ^ 6 := by
  let h := selectionDepth P
  have hx : (↑(6*h+1 : ℕ) + 1 : ℝ) ≤ 6 * (h+1 : ℝ) := by push_cast; linarith
  have hy : (↑(4*h : ℕ) + 1 : ℝ) ≤ 4 * (h+1 : ℝ) := by push_cast; linarith
  have hd : ∀ i : ↥(retained L ℓ), 0 < wavelength L i := fun i => wavelength_pos hL i
  rw [columnBudget_eq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 3)
      (by positivity)) hy (by positivity) (by positivity))
    (selection_band_weight hL hℓ hD hP) (bandCountWeight_nonneg hL hd)
    (by positivity)) hC).trans ?_
  calc
    _ = (960 * 6^3 * 4 * 25) * C * ((h:ℝ)+1)^6 := by unfold h; ring
    _ ≤ (960 * 6^3 * 4 * 25) * C * (2 / Real.log 2 * Real.log P)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (selectionDepth_add_one hP) _) (by positivity)
    _ = _ := by ring

end CriticalNS.Damped

end Shard_DampedLog

section Shard_LayerStress

/-!
Apply the compactly supported stress to concentric spherical cutoffs separated by (j−i)ζR;
the cutoff gradient costs one inverse width, while the common error cost is the fourth power of the inverse relative width.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations Damped Radial
open scoped Real ENNReal

variable [CriticalNS.Scale.Exponents] {D R i j ρ : ℝ} {G : Residual}

@[expose] def layerFactor (n : ℕ) (i j : ℝ) : ℝ := ((j-i) * zeta n)⁻¹

theorem layerFactor_pos (n : ℕ) (hij : i < j) : 0 < layerFactor n i j :=
  inv_pos.mpr (mul_pos (sub_pos.mpr hij) (zeta_pos n))

theorem layerFactor_ge_one (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    1 ≤ layerFactor n i j := by
  have h := (layer_width n zero_lt_one hi hij hj).2
  have h' := (layer_range n zero_lt_one hi (hij.le.trans hj)).2
  rw [layerFactor, one_le_inv₀ (mul_pos (sub_pos.mpr hij) (zeta_pos n))]
  linarith

@[expose] def layerCutCost (n : ℕ) (i j : ℝ) (k : ℕ) : ℝ := Radial.cost k * layerFactor n i j ^ k

theorem layerCutCost_nonneg (n : ℕ) (hij : i < j) (k : ℕ) : 0 ≤ layerCutCost n i j k :=
  mul_nonneg (Radial.cost_nonneg k) (pow_nonneg (layerFactor_pos n hij).le k)

private theorem layerCutCost_le (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (k : ℕ) (hk : k ≤ 4) : layerCutCost n i j k ≤ Radial.cost k * layerFactor n i j ^ 4 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (layerFactor_ge_one n hi hij hj) hk)
    (Radial.cost_nonneg k)

private theorem layerCut_partials_scaled (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (m : ℕ) :
    CutoffPartials (R/D) (layerCutCost n i j) m (layerCut n D R i j) := by
  intro ks _ _ x
  refine (layerCut_partials n hR hD hi hij hj ks x).trans_eq ?_
  have hd : 0 < D := by linarith
  have hw := mul_pos (sub_pos.mpr hij) (zeta_pos n)
  rw [layerCutCost, layerFactor, div_pow, mul_pow, inv_pow, div_pow]
  field_simp

theorem layerCut_gradient (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (x : Torus) :
    ‖D⁻¹ • gradientX (layerCut n D R i j) x‖ ≤ layerCutCost n i j 1 / R := by
  obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
  refine (cutoff_gradient (by linarith : 0 < D) (hb.trans_le hba) hb
    (by rw [layer_gap]; exact layer_small n hR hD (hi.trans hij.le) hj) x).trans_eq ?_
  rw [layerCutCost, pow_one, layerFactor, ← div_eq_mul_inv, div_div]

theorem layerCut_outside (n : ℕ) (hR : 0 < R) (hd : 0 < D) (hij : i < j)
    (x : Torus) (hx : layer n R j / D < flatDist x 0) : layerCut n D R i j x = 0 :=
  layerCut_zero n hR hij ((div_lt_iff₀' hd).mp hx).le

theorem layerCut_inside (n : ℕ) (hR : 0 < R) (hd : 0 < D) (hij : i < j)
    (x : Torus) (hx : flatDist x 0 ≤ layer n R i / D) : layerCut n D R i j x = 1 :=
  layerCut_one n hR hij ((le_div_iff₀' hd).mp hx)

theorem layer_bounds (n : ℕ) (hR : 0 < R) (hd : 0 < D) (hj : 0 ≤ j) (hj' : j ≤ 20) :
    R/D/16 ≤ layer n R j / D ∧ layer n R j / D ≤ R/D := by
  obtain ⟨hl,hu⟩ := layer_range n hR hj hj'
  rw [div_right_comm R D 16]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hd.le,
    div_le_div_of_nonneg_right (by linarith) hd.le⟩

@[expose] def layerLocalize (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) : Residual →ₗ[ℝ] Residual :=
  localizeResidual (div_pos hR (by linarith : 0 < D))
    (layer_small n hR hD (hi.trans hij.le) hj)
    (layerCut_smooth n hR hD hi hij hj) (layerCut_outside n hR (by linarith) hij)

theorem layerLocalize_eq_of_agree (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hG : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ layer n R i / D → φ.val x = ψ.val x) →
      G φ = G ψ) :
    layerLocalize n hR hD hi hij hj G = G := by
  have hd : 0 < D := by linarith
  have h := (layer_range n hR hi (hij.le.trans hj)).1
  exact localizeResidual_eq_of_agree (div_pos hR hd)
    (layer_small n hR hD (hi.trans hij.le) hj)
    (layerCut_smooth n hR hD hi hij hj) (layerCut_outside n hR hd hij)
    (div_pos ((half_pos hR).trans_le h) hd) (fun x hx => layerCut_inside n hR hd hij x hx.le) hG

@[expose] def layerPatchCost (n N : ℕ) (R i j : ℝ) : ℝ :=
  ((N:ℝ)+1) * patchCost (layerCutCost n i j 1 / R)
    (layerFactor n i j ^ 4) (N * Real.log 2) Radial.cost

theorem layerPatchCost_nonneg (n N : ℕ) (hR : 0 < R) (hij : i < j) :
    0 ≤ layerPatchCost n N R i j := by
  have hc := layerCutCost_nonneg n hij 1
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  exact mul_nonneg (by positivity) (patchCost_nonneg (by positivity) (by positivity)
    (by positivity) Radial.cost_nonneg)

/-! Setting i = 2 and j = 4 yields the compactly supported stress lemma for a single time cell. -/
private theorem exists_layerStress (n N : ℕ) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    let hd : 0 < D := by linarith
    ∃ F : TensorField, ∃ hF : SmoothTensor F, EquivariantTensor F ∧
      (∀ x k l, F k l x = F l k x) ∧
      (∀ x, layer n R j / D < flatDist x 0 → tensorValue F x = 0) ∧
      stressResidual D hF = -layerLocalize n (zero_lt_one.trans_le hR) hD hi hij hj
        (lowResidual (div_pos (wavelength_pos hd N) hd) G) ∧
      tensorW11 D F ≤ layerPatchCost n N R i j * ρ := by
  have hd : 0 < D := by linarith
  have hr := zero_lt_one.trans_le hR
  have hχ := layerCut_smooth n hr hD hi hij hj
  have hc := layerCut_outside n hr hd hij
  have hb := layer_small n hr hD (hi.trans hij.le) hj
  have ⟨h₀,hbr⟩ := layer_bounds n hr hd (hi.trans hij.le) hj
  have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  refine ⟨compactStress hd hr (layerCut n D R i j) G N,
    smooth_compactStress hd hr h₀ hb hχ hc hf' N, compactStress_equivariant _ _ _ _ _,
    compactStress_symmetric hd hr h₀ hb hχ hc hf' N,
    compactStress_outside hd hr h₀ hb hc G N, ?_, ?_⟩
  · exact compactStress_residual hd hr h₀ hb hχ hc (cutoff_act D _ _) hf' he N
  · exact compactStress_bound hd hR h₀ hb hbr hχ hc (cutoff_abs D _ _)
      (layerCut_gradient n hr hD hi hij hj) hρ hf ht
      (layerCut_partials_scaled n hr hD hi hij hj 4) (layerCutCost_nonneg n hij)
      (by positivity : 0 ≤ layerFactor n i j^4) (layerCutCost_le n hi hij hj) Radial.cost_nonneg
      N (patchLog_le_dyadic hd hr (by linarith) N)

end CriticalNS.Fourier

end Shard_LayerStress

section Shard_LayerBudget

/-!
Let X be the total number of retained bands and z the reciprocal of the relative cutoff width.
The total stress W¹,¹ constant is at most C z⁴ X³, while the rate multiplies further by the number of position bands.
Substituting X ≤ C m⁴ and z ≤ 80m² gives costs m²⁰ and m²⁴, respectively.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Filter Radial CriticalNS.Scheme
open scoped Real Topology

variable {x z L T d g q γ R i j A : ℝ} {N n k l : ℕ}

@[expose] def patchPolynomial : ℝ :=
  (1+Radial.cost 1) * bandStressConstant 0 + 3 * bandStressConstant 1 +
    compactConstant * localErrorMax Radial.cost bandStressConstant

theorem patchPolynomial_nonneg : 0 ≤ patchPolynomial := by
  have h₀ := bandStressConstant_pos 0
  have h₁ := bandStressConstant_pos 1
  have hc := Radial.cost_nonneg 1
  have h := compactConstant_pos
  have hE := localErrorMax_nonneg Radial.cost_nonneg (fun k => (bandStressConstant_pos k).le)
  unfold patchPolynomial
  positivity

private theorem patchCost_polynomial (hx : 1 ≤ x) (hz : 1 ≤ z) (hL : L ≤ Radial.cost 1 * z)
    (hTx : 1+T ≤ x) :
    patchCost L (z^4) T Radial.cost ≤ patchPolynomial * z^4 * x^2 := by
  have hz₄ : (1:ℝ) ≤ z^4 := one_le_pow₀ hz
  have hx₂ : (1:ℝ) ≤ x^2 := one_le_pow₀ hx
  have h₀ := bandStressConstant_pos 0
  have h₁ := bandStressConstant_pos 1
  have hc := Radial.cost_nonneg 1
  have h := compactConstant_pos
  have hE := localErrorMax_nonneg Radial.cost_nonneg (fun k => (bandStressConstant_pos k).le)
  have ht : max 1 T ≤ x := max_le hx ((le_add_of_nonneg_left zero_le_one).trans hTx)
  have hχ : 1 + L ≤ (1+Radial.cost 1) * z^4 := by
    have hzz : z ≤ z^4 := le_self_pow₀ hz (by norm_num)
    rw [add_mul, one_mul]
    exact add_le_add hz₄ (hL.trans (mul_le_mul_of_nonneg_left hzz hc))
  have hv := add_le_add (mul_le_mul_of_nonneg_right hχ h₀.le)
    (le_mul_of_one_le_right (by positivity : 0 ≤ 3 * bandStressConstant 1) hz₄)
  have hv' := hv.trans (le_mul_of_one_le_right (by positivity) hx₂)
  have hw := mul_le_mul (mul_le_mul_of_nonneg_left hTx h.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ z^4)) hE)
    (by positivity) (by positivity)
  refine (add_le_add hv' hw).trans_eq ?_
  unfold patchPolynomial
  ring

theorem layerPatchCost_polynomial (n k : ℕ) (hR : 1 ≤ R)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    layerPatchCost n k R i j ≤ patchPolynomial * layerFactor n i j ^ 4 * ((k:ℝ)+1)^3 := by
  have hf := layerFactor_ge_one n hi hij hj
  have hl : layerCutCost n i j 1 / R ≤ Radial.cost 1 * layerFactor n i j :=
    (div_le_self (layerCutCost_nonneg n hij _) hR).trans_eq (by rw [layerCutCost, pow_one])
  have hu : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : 1 + k * Real.log 2 ≤ (k:ℝ)+1 := by
    rw [add_comm]
    exact add_le_add_left (mul_le_of_le_one_right (by positivity) hu) _
  have hp := patchCost_polynomial (by simp : 1 ≤ (k:ℝ)+1) hf hl ht
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (k:ℝ)+1)).trans_eq (by ring)

theorem layerFactor_cell_sharp (hN : 1 ≤ N) (n : ℕ) :
    layerFactor n 2 4 ≤ Scale.cellLayerScale * Scale.m N n ^ Scale.shellExp := by
  rw [layerFactor, mul_inv, show ((4 : ℝ) - 2)⁻¹ = 1 / 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (Scale.inv_zeta_le_sharp hN n) (by norm_num)).trans_eq ?_
  unfold Scale.zetaInvScale Scale.cellLayerScale
  ring

theorem layerFactor_cell_le (hN : 1 ≤ N) (n : ℕ) :
    layerFactor n 2 4 ≤ Scale.cellLayerScale * Scale.m N n ^ 2 := by
  rw [layerFactor, mul_inv, show ((4 : ℝ) - 2)⁻¹ = 1 / 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (Scale.inv_zeta_le hN n) (by norm_num)).trans_eq ?_
  unfold Scale.zetaInvScale Scale.cellLayerScale
  ring

@[expose] def patchScale (A : ℝ) : ℝ := patchPolynomial * Scale.cellLayerScale^4 * A^3

@[expose] def layerOccupationCost (A γ : ℝ) : ℝ :=
  A * (bandCost 2 γ * (max lowMass bandMoment * patchScale A))

theorem layerPatchCost_scale (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hk : (k:ℝ)+1 ≤ A * Scale.m N n ^ 4) :
    layerPatchCost n k R 2 4 ≤ patchScale A * Scale.m N n ^ 20 := by
  have hp := patchPolynomial_nonneg
  have hz := layerFactor_pos n (by norm_num : (2:ℝ) < 4)
  refine (layerPatchCost_polynomial n k hR (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)).trans ?_
  calc
    _ ≤ patchPolynomial * (Scale.cellLayerScale * Scale.m N n ^ 2)^4 * (A * Scale.m N n ^ 4)^3 := by
      have hf := layerFactor_cell_le hN n
      gcongr
    _ = _ := by unfold patchScale; ring

theorem layerOccupation_scale (hN : 1 ≤ N) (hR : 1 ≤ R) (hγ : 0 < γ)
    (hk : (k:ℝ)+1 ≤ A * Scale.m N n ^ 4) (hl : l ≤ k) :
    positionBudget γ (layerPatchCost n k R 2 4 * Scale.ρ N n) l ≤
      layerOccupationCost A γ * Scale.m N n ^ 24 * Scale.ρ N n := by
  have hb := bandCost_nonneg (by norm_num : (0:ℝ) < 2) hγ
  have hm := lowMass_pos.le.trans (le_max_left lowMass bandMoment)
  have hw := layerPatchCost_nonneg n k (zero_lt_one.trans_le hR) (by norm_num : (2:ℝ) < 4)
  have ht := layerPatchCost_scale hN hR hk
  have hρ := Scale.ρ_pos N n
  have hh : (l:ℝ)+1 ≤ A * Scale.m N n ^ 4 :=
    le_trans (add_le_add_left (Nat.cast_le.mpr hl) 1) hk
  have ha : 0 ≤ A * Scale.m N n ^ 4 := (by positivity : 0 ≤ (l:ℝ)+1).trans hh
  unfold positionBudget
  calc
    _ ≤ (A * Scale.m N n ^ 4) *
        (bandCost 2 γ * (max lowMass bandMoment * (patchScale A * Scale.m N n ^ 20 * Scale.ρ N n))) := by
      exact mul_le_mul hh (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hρ.le) hm) hb)
        (by positivity) ha
    _ = _ := by unfold layerOccupationCost; ring

theorem eventual_layer_budget (A : ℝ) (hγ : 0 < γ)
    {εH εP : ℝ} (hH : 0 < εH) (hP : 0 < εP) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, (k:ℝ)+1 ≤ A * Scale.m N n ^ 4 →
      ∀ R : ℝ, 1 ≤ R → layerPatchCost n k R 2 4 * Scale.ρ N n < εH ∧
        ∀ l ≤ k, positionBudget γ (layerPatchCost n k R 2 4 * Scale.ρ N n) l < εP := by
  filter_upwards [eventually_ge_atTop (1:ℕ), Scale.polynomial_ρ_small (patchScale A) 20 hH,
    Scale.polynomial_ρ_small (layerOccupationCost A γ) 24 hP] with N hN hn hp
  intro n k hk R hR
  exact ⟨(mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk)
    (Scale.ρ_pos N n).le).trans_lt (hn n),
    fun _ hl => (layerOccupation_scale hN hR hγ hk hl).trans_lt (hp n)⟩

private theorem eventual_layer_occupation (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hγ : 0 < γ)
    {εH εP : ℝ} (hH : 0 < εH) (hP : 0 < εP) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      Scale.η (Scale.B N n) q ≤ Damped.wavelength (1/Scale.L d g N n) k →
      ∀ R : ℝ, 1 ≤ R → layerPatchCost n k R 2 4 * Scale.ρ N n < εH ∧
        ∀ l ≤ k, positionBudget γ (layerPatchCost n k R 2 4 * Scale.ρ N n) l < εP := by
  filter_upwards [Scale.eventually_m (eventually_ge_atTop (1:ℝ)),
    eventual_layer_budget (Scale.depthCost d g q) hγ hH hP] with N hm he
  intro n k h
  exact he n k (Scale.depth_le hd hg hq (hm n) h)

end CriticalNS.Fourier

end Shard_LayerBudget

section Shard_LayerCutJet

/-! The full vector gradient of a radial cutoff is bounded by the dual norm of ordered directional derivatives, avoiding a componentwise √3. -/
namespace CriticalNS

open Set Metric MeasureTheory Chart Bogovskii CriticalNS.Fourier
open scoped Real ContDiff

namespace Radial

variable {r a b s D : ℝ} {f : Vec → ℝ}

private theorem norm_gradientX_partials_period (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) (l : List Axis) (x : Torus) :
    ‖gradientX (partials l (period f)) x‖ ≤ ‖iteratedFDeriv ℝ (l.length+1) f (rep x)‖ := by
  rw [partials_period hr hs hf,norm_gradientX_period hr ((tsupport_dirs _ _).trans hs)
    (contDiff_dirs hf _)]
  have he : ((l.map Hill.axis).map norm).prod = 1 := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,List.map_cons,List.prod_cons,Hill.axis_norm,one_mul,ih]
  refine (norm_iterated_dirs hf _ _ _).trans_eq ?_
  rw [he,one_mul,List.length_map,Nat.add_comm]

private theorem cutoff_gradient_partials_scaled (hD : 0 < D) (hs : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2) (l : List Axis) (x : Torus) :
    ‖gradientX (partials l (cutoff D a b)) x‖ ≤
      s/b * (cost (l.length+1) * (D/s)^(l.length+1)) := by
  have hb := hs.trans_le hsb
  have h := div_pos hb hD
  have hf := shell_smooth (div_pos (hs.trans_le hsa) hD) h
  rw [cutoff_period hD hb hr]
  rw [add_div] at hr
  refine (norm_gradientX_partials_period hr (shell_support h) hf l x).trans
    ((shell_bound_scaled (div_pos hs hD) (div_le_div_of_nonneg_right hsa hD.le)
      (div_le_div_of_nonneg_right hsb hD.le) _ (Nat.succ_ne_zero _)).trans_eq ?_)
  rw [div_eq_mul_inv _ ((s/D)^(l.length+1)),← inv_pow,inv_div,
    show s/D / (b/D) = s/b by field_simp]

end Radial

namespace Fourier

open Radial

variable {D R i j : ℝ}

structure CutJet (r : ℝ) (K : ℕ → ℝ) (χ : Torus → ℝ) : Prop where
  smooth : SmoothScalar χ
  outside : ∀ x, r < flatDist x 0 → χ x = 0
  value : ∀ l : List Axis, ∀ x, |partials l χ x| ≤ K l.length / r^l.length
  grad : ∀ l : List Axis, ∀ x, ‖gradientX (partials l χ) x‖ ≤ K (l.length+1) / r^(l.length+1)

theorem layerCut_jet [CriticalNS.Scale.Exponents] (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    CutJet (R/D) (layerCutCost n i j) (layerCut n D R i j) := by
  have hd : 0 < D := by linarith
  have hw := mul_pos (sub_pos.mpr hij) (zeta_pos n)
  have he (k : ℕ) : cost k * (D/((j-i)*zeta n*R))^k = layerCutCost n i j k / (R/D)^k := by
    rw [layerCutCost,layerFactor,div_pow,mul_pow,inv_pow,div_pow]
    field_simp
  refine ⟨layerCut_smooth n hR hD hi hij hj,?_,?_,?_⟩
  · intro x hx
    exact layerCut_outside n hR hd hij x
      (((layer_bounds n hR hd (hi.trans hij.le) hj).2).trans_lt hx)
  · exact fun l x => (layerCut_partials n hR hD hi hij hj l x).trans_eq (he _)
  · intro l x
    obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
    refine le_trans ?_ (he _).le
    simpa only [layerCut,div_self hb.ne',one_mul] using cutoff_gradient_partials_scaled hd hb hba le_rfl
      (by rw [layer_gap]; exact layer_small n hR hD (hi.trans hij.le) hj) l x

end Fourier

end CriticalNS

end Shard_LayerCutJet

section Shard_LayerDual

/-! Test fields and residuals on actual iteration layers: the inner ball allows a smaller closed ball, while the outer ball controls the test field and its gradient. -/
namespace CriticalNS.Fourier
open MeasureTheory Set Rotations Radial
open scoped ENNReal

variable [CriticalNS.Scale.Exponents] {D R i j M N : ℝ} {F : Residual}

@[expose] def layerRatio (n : ℕ) (j : ℝ) := beta n + j*zeta n

theorem layerRatio_mem (n : ℕ) (hj : 0 ≤ j) (hj' : j ≤ 20) :
    layerRatio n j ∈ Ico (1/2:ℝ) (3/4) := by
  simpa only [layer,mul_one,layerRatio] using layer_range n zero_lt_one hj hj'

private theorem layerRatio_ge (n : ℕ) (hj : 0 ≤ j) (hj' : j ≤ 20) :
    1/16 ≤ layerRatio n j := by linarith [(layerRatio_mem n hj hj').1]

@[expose] def layerForceCost (n : ℕ) (i j : ℝ) :=
  localForceCost (layerRatio n j + 1/16) (layerCutCost n i j 1)

@[expose] def layerStressCost (n : ℕ) (i j : ℝ) :=
  localStressCost (layerRatio n j) (layerRatio n j + 1/16) (layerCutCost n i j 1)
    (Real.sqrt 3 * layerCutCost n i j 2)

theorem layerForceCost_pos (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < layerForceCost n i j := by
  have h := layerRatio_ge n (hi.trans hij.le) hj
  exact localForceCost_pos (by linarith) (layerCutCost_nonneg n hij 1)

theorem layerStressCost_pos (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < layerStressCost n i j := by
  have h := layerRatio_ge n (hi.trans hij.le) hj
  exact localStressCost_pos (by linarith) (by linarith) (layerCutCost_nonneg n hij 1)
    (mul_nonneg (Real.sqrt_nonneg _) (layerCutCost_nonneg n hij 2))

private theorem layerCut_hessian (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (layerCut n D R i j)) x‖ ≤
      (Real.sqrt 3 * layerCutCost n i j 2) / R^2 := by
  obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
  refine (cutoff_hessian (by linarith : 0 < D) hb hba
    (by rw [layer_gap]; exact layer_small n hR hD (hi.trans hij.le) hj) x).trans_eq ?_
  rw [layerCutCost,layerFactor,inv_pow,mul_pow,← div_eq_mul_inv,div_mul_eq_div_div,mul_div_assoc]

@[expose] def layerTest (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) : SpatialTest →ₗ[ℝ] SpatialTest :=
  localizeTest (div_pos hR (by linarith : 0 < D))
    (layer_small n hR hD (hi.trans hij.le) hj)
    (layerCut_smooth n hR hD hi hij hj) (layerCut_outside n hR (by linarith) hij)

private theorem layerLocalize_apply (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (F : Residual) (φ : SpatialTest) :
    layerLocalize n hR hD hi hij hj F φ = F (layerTest n hR hD hi hij hj φ) := rfl

private theorem layerTest_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (φ : SpatialTest)
    (x : Torus) (hx : flatDist x 0 ≤ layer n R i / D) :
    (layerTest n hR hD hi hij hj φ).val x = φ.val x := by
  have hd : 0 < D := by linarith
  have ha := (half_pos hR).trans_le (layer_range n hR hi (hij.le.trans hj)).1
  exact unitTest_closed_inside (div_pos hR hd) (div_pos ha hd) (layerCut_smooth n hR hD hi hij hj)
    (fun z hz => layerCut_inside n hR hd hij z hz.le) φ.val x hx

private theorem layerTest_outside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (φ : SpatialTest)
    (x : Torus) (hx : layer n R j / D < flatDist x 0) :
    (layerTest n hR hD hi hij hj φ).val x = 0 :=
  unitTest_outside (div_pos hR (by linarith : 0 < D))
    (layerCut_outside n hR (by linarith) hij) φ.val x hx

theorem layerLocalize_apply_of_agree (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) {s : ℝ} (hs : s ≤ layer n R i / D)
    (hF : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → F φ = F ψ)
    (φ : SpatialTest) : layerLocalize n hR hD hi hij hj F φ = F φ :=
  hF _ _ (fun x hx => layerTest_inside n hR hD hi hij hj φ x (hx.trans hs))

theorem forceNorm_layerLocalize (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (F : Residual) :
    forceNorm (layerLocalize n hR hD hi hij hj F) ≤
      ENNReal.ofReal (layerForceCost n i j) * forceNorm F := by
  have hd : 0 < D := by linarith
  exact forceNorm_scaled hd hR (layerRatio_ge n (hi.trans hij.le) hj)
    (layer_small n hR hD (hi.trans hij.le) hj) (layerCut_smooth n hR hD hi hij hj)
    (layerCut_outside n hR hd hij) (cutoff_abs _ _ _)
    (layerCut_gradient n hR hD hi hij hj) F

theorem stressNorm_layerLocalize (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (he : EquivariantResidual F) :
    stressNorm D (layerLocalize n hR hD hi hij hj F) ≤
      ENNReal.ofReal (layerStressCost n i j) * stressNorm D F := by
  have hd : 0 < D := by linarith
  exact stressNorm_scaled hd hR (layerRatio_ge n (hi.trans hij.le) hj)
    (layer_small n hR hD (hi.trans hij.le) hj) (layerCut_smooth n hR hD hi hij hj)
    (layerCut_outside n hR hd hij) (cutoff_abs _ _ _)
    (layerCut_gradient n hR hD hi hij hj) (layerCut_hessian n hR hD hi hij hj)
    (cutoff_act _ _ _) he

private theorem layerTest_bound (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (φ : SpatialTest)
    (hM : ∀ z, flatDist z 0 ≤ layer n R j / D → ‖φ.val z‖ ≤ M) (x : Torus) :
    ‖(layerTest n hR hD hi hij hj φ).val x‖ ≤ layerForceCost n i j * M := by
  have hd : 0 < D := by linarith
  exact scaledTest_bound hd hR (layerRatio_ge n (hi.trans hij.le) hj)
    (layerCut_outside n hR hd hij) (cutoff_abs _ _ _)
    (layerCut_gradient n hR hD hi hij hj) hM x

private theorem layerTest_gradient (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (φ : SpatialTest)
    (hM : ∀ z, flatDist z 0 ≤ layer n R j / D → ‖φ.val z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ layer n R j / D → ‖spatialGradient D φ.val z‖ ≤ N) (x : Torus) :
    ‖spatialGradient D (layerTest n hR hD hi hij hj φ).val x‖ ≤
      localGradientCost (layerRatio n j + 1/16) (layerCutCost n i j 1) * N +
      localValueCost (layerRatio n j + 1/16) (layerCutCost n i j 1)
        (Real.sqrt 3 * layerCutCost n i j 2) * (M/R) := by
  have hd : 0 < D := by linarith
  exact scaledTest_gradient hd hR (layerRatio_ge n (hi.trans hij.le) hj)
    (layer_small n hR hD (hi.trans hij.le) hj) (layerCut_smooth n hR hD hi hij hj)
    (layerCut_outside n hR hd hij) (cutoff_abs _ _ _)
    (layerCut_gradient n hR hD hi hij hj) (layerCut_hessian n hR hD hi hij hj)
    (test_smooth φ) hM hN x

theorem EquivariantResidual.layer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (hF : EquivariantResidual F) :
    EquivariantResidual (layerLocalize n hR hD hi hij hj F) := by
  have hd : 0 < D := by linarith
  exact EquivariantResidual.localize (div_pos hR hd)
    (layer_small n hR hD (hi.trans hij.le) hj) (layerCut_smooth n hR hD hi hij hj)
    (layerCut_outside n hR hd hij) hF (cutoff_act _ _ _)
end CriticalNS.Fourier

end Shard_LayerDual

section Shard_UnitLocalJet

/-! Endpoint estimates for the localization operator, retaining the respective differentiation scales of the multiplication, cross-product, and segment terms. -/
namespace CriticalNS.Fourier

open Set MeasureTheory Bogovskii Chart

variable {χ : Torus → ℝ} {u : Slice} {r : ℝ} {K : ℕ → ℝ}

/-! Here m = 0 corresponds to cutoff multiplication and m = 1 to gradient cross product. -/
@[expose] def cutJetCost (r : ℝ) (K N : ℕ → ℝ) (m k : ℕ) :=
  leibnizSum k fun a b => K (a+m) / r^(a+m) * N b

@[expose] def unitLocalCost (r : ℝ) (K C N : ℕ → ℝ) (k : ℕ) :=
  cutJetCost r K N 0 k + curlJetCost r C (cutJetCost r K N 1) k

theorem CutJet.smooth_local (H : CutJet r K χ) (hr : 0 < r) (hr' : r < 1/2)
    (hu : SmoothSlice u) : SmoothSlice (unitLocal hr χ u) :=
  unitLocal_smooth hr (by linarith) hr' H.smooth H.outside hu

theorem CutJet.point (H : CutJet r K χ) (hr : 0 < r) (hr' : r < 1/2)
    (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length → ∀ x, ‖partialsSlice b u x‖ ≤ N b.length)
    (x : Torus) :
    ‖partialsSlice l (unitLocal hr χ u) x‖ ≤ unitLocalCost r K curlTopFactor N l.length := by
  have h₀ : r/16 ≤ r := by linarith
  have hv := cutoffCross_smooth H.smooth hu
  have hs := cutoffCross_outside H.outside u
  have hc := unitCurlAdj_smooth hr h₀ hr' hv hs
  change ‖partialsSlice l (cutoffMul χ u + unitCurlAdj hr (cutoffCross χ u)) x‖ ≤ _
  rw [Damped.partialsSlice_add (cutoffMul_rule.smooth H.smooth hu) hc, Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact cutoffMul_rule.point H.smooth hu l (fun a => K a / r^a) N
      (fun a _ => H.value a) hN x
  · refine unitCurlAdj_jet_point hr h₀ hr' le_rfl hv hs l (cutJetCost r K N 1) ?_ x
    intro b hb y
    exact cutoffCross_rule.point H.smooth hu b (fun a => K (a+1) / r^(a+1)) N
      (fun a _ => H.grad a) (fun c hc => hN c (hc.trans hb)) y

theorem CutJet.mass (H : CutJet r K χ) (hr : 0 < r) (hr' : r < 1/2)
    (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      (∫ x in {x | flatDist x 0 ≤ r}, ‖partialsSlice b u x‖ ∂dx) ≤ N b.length) :
    sliceMass l (unitLocal hr χ u) ≤ unitLocalCost r K curlMassFactor N l.length := by
  have h₀ : r/16 ≤ r := by linarith
  have hv := cutoffCross_smooth H.smooth hu
  have hs := cutoffCross_outside H.outside u
  have hc := unitCurlAdj_smooth hr h₀ hr' hv hs
  have hm := cutoffMul_rule.smooth H.smooth hu
  have hmi := (smooth_partialsSlice hm l).integrable
  have hci := (smooth_partialsSlice hc l).integrable
  have ha : sliceMass l (unitLocal hr χ u) ≤
      sliceMass l (cutoffMul χ u) + sliceMass l (unitCurlAdj hr (cutoffCross χ u)) := by
    change sliceMass l (cutoffMul χ u + unitCurlAdj hr (cutoffCross χ u)) ≤ _
    simp only [sliceMass,Damped.partialsSlice_add hm hc,Pi.add_apply]
    rw [← integral_add hmi.norm hci.norm]
    exact integral_mono (hmi.add hci).norm (hmi.norm.add hci.norm) (fun _ => norm_add_le _ _)
  refine ha.trans (add_le_add ?_ ?_)
  · exact cutoffMul_rule.mass H.smooth H.outside hu l (fun a => K a / r^a) N
      (fun a _ => H.value a) hN
  · refine unitCurlAdj_jet_mass hr h₀ hr' le_rfl hv hs l (cutJetCost r K N 1) ?_
    intro b hb
    exact cutoffCross_rule.mass H.smooth H.outside hu b (fun a => K (a+1) / r^(a+1)) N
      (fun a _ => H.grad a) (fun c hc => hN c (hc.trans hb))

end CriticalNS.Fourier

end Shard_UnitLocalJet

section Shard_LayerCost

/-! Layer-width factor q = ((j−i)ζ)⁻¹: at most linear in the force constant and at most quadratic in the stress constant. -/
namespace CriticalNS.Fourier
open Radial

variable {i j : ℝ}

private theorem layerForceCost_split [CriticalNS.Scale.Exponents] (n : ℕ) (i j : ℝ) :
    layerForceCost n i j =
      1 + ((layerRatio n j+1/16)/2 * Radial.cost 1) * layerFactor n i j := by
  unfold layerForceCost localForceCost layerCutCost
  ring

private theorem layerStressCost_split [CriticalNS.Scale.Exponents] (n : ℕ) (i j : ℝ) :
    layerStressCost n i j =
      1 + ((layerRatio n j + Real.sqrt 3 * (layerRatio n j/2 + (layerRatio n j+1/16)/3)) *
        Radial.cost 1) * layerFactor n i j +
      (layerRatio n j*(layerRatio n j+1/16)/2 * Real.sqrt 3 * Radial.cost 2) *
        layerFactor n i j ^ 2 := by
  unfold layerStressCost localStressCost layerCutCost
  ring

@[expose] def layerForceConstant := 1 + (13/32) * Radial.cost 1

@[expose] def layerStressConstant :=
  1 + (3/4 + Real.sqrt 3 * (31/48)) * Radial.cost 1 +
    (39/128) * Real.sqrt 3 * Radial.cost 2

theorem layerForceCost_le [CriticalNS.Scale.Exponents] (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    layerForceCost n i j ≤ layerForceConstant * layerFactor n i j := by
  have hu := (layerRatio_mem n (hi.trans hij.le) hj).2
  have h := layerFactor_ge_one n hi hij hj
  have hp := layerFactor_pos n hij
  have hc := Radial.cost_nonneg 1
  rw [layerForceCost_split,layerForceConstant,add_mul,one_mul]
  exact add_le_add h (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hc) hp.le)

theorem layerStressCost_le [CriticalNS.Scale.Exponents] (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    layerStressCost n i j ≤ layerStressConstant * layerFactor n i j ^ 2 := by
  obtain ⟨hl,hu⟩ := layerRatio_mem n (hi.trans hij.le) hj
  have h := layerFactor_ge_one n hi hij hj
  have hp := layerFactor_pos n hij
  have hc := Radial.cost_nonneg 1
  have hd := Radial.cost_nonneg 2
  have hv : 0 ≤ layerRatio n j := by linarith
  have h₁ : layerRatio n j + Real.sqrt 3 * (layerRatio n j/2 + (layerRatio n j+1/16)/3) ≤
      3/4 + Real.sqrt 3 * (31/48) :=
    add_le_add hu.le (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
  have h₂ : layerRatio n j * (layerRatio n j + 1/16)/2 ≤ 39/128 := by
    refine le_trans (b := (3/4:ℝ)*(3/4 + 1/16)/2) ?_ (by norm_num)
    gcongr
  rw [layerStressCost_split]
  conv_rhs => rw [layerStressConstant,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add (one_le_pow₀ h)
    (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hc) (le_self_pow₀ h (by decide)) hp.le
      (by positivity))) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)) hd)
        (sq_nonneg _))
end CriticalNS.Fourier

end Shard_LayerCost

section Shard_LayerMisfit

/-!
The difference before and after compact-support patching is precisely the local high-pass filter; the test action requires only that values in the inner ball determine the residual.
Both error terms use the raw force norm, with the stress norm gaining an extra physical wavelength.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Damped Radial
open scoped Real ENNReal

variable [CriticalNS.Scale.Exponents] {D R d i j s ρ : ℝ} {G J : Residual}

@[expose] def layerForceLoss (n : ℕ) (i j : ℝ) : ℝ := layerForceCost n i j * (1+lowMass)
@[expose] def layerStressLoss (n : ℕ) (i j : ℝ) : ℝ := layerStressCost n i j * lowMoment

theorem layerForceLoss_pos (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < layerForceLoss n i j :=
  mul_pos (layerForceCost_pos n hi hij hj) (add_pos zero_lt_one lowMass_pos)

theorem layerStressLoss_pos (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < layerStressLoss n i j :=
  mul_pos (layerStressCost_pos n hi hij hj) lowMoment_pos

private theorem layer_misfit_eq (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hs : s ≤ layer n R i / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (hd : 0 < d)
    (hJ : J = -layerLocalize n hR hD hi hij hj
      (lowResidual (div_pos hd (by linarith : 0 < D)) G)) :
    G + J = layerLocalize n hR hD hi hij hj
      (highResidual (div_pos hd (by linarith : 0 < D)) G) := by
  have h : layerLocalize n hR hD hi hij hj G = G := by
    ext φ
    exact layerLocalize_apply_of_agree n hR hD hi hij hj hs ha φ
  rw [hJ, highResidual_eq, map_sub, h]
  exact (sub_eq_add_neg _ _).symm

private theorem layer_high_bounds (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hd : 0 < d) (he : EquivariantResidual G) (hf : forceNorm G ≤ ENNReal.ofReal ρ) :
    let U := layerLocalize n hR hD hi hij hj
      (highResidual (div_pos hd (by linarith : 0 < D)) G)
    forceNorm U ≤ ENNReal.ofReal (layerForceLoss n i j * ρ) ∧
      stressNorm D U ≤ ENNReal.ofReal (layerStressLoss n i j * d * ρ) := by
  have hD' : 0 < D := by linarith
  have hr := div_pos hd hD'
  have h₀ := layerForceCost_pos n hi hij hj
  have h₁ := layerStressCost_pos n hi hij hj
  have hm := lowMass_pos
  have hv := lowMoment_pos
  dsimp only
  constructor
  · refine ((forceNorm_layerLocalize n hR hD hi hij hj _).trans
      (mul_le_mul_of_nonneg_left ((highResidual_force hr G).trans
        (mul_le_mul_of_nonneg_left hf (by positivity))) (by positivity))).trans_eq ?_
    rw [layerForceLoss, mul_assoc, ENNReal.ofReal_mul h₀.le, ENNReal.ofReal_mul (by positivity)]
  · refine ((stressNorm_layerLocalize n hR hD hi hij hj (he.high hr)).trans
      (mul_le_mul_of_nonneg_left ((highResidual_stress_physical hd hD' G).trans
        (mul_le_mul_of_nonneg_left hf (by positivity))) (by positivity))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hv.le hd.le), ← ENNReal.ofReal_mul h₁.le,
      layerStressLoss]
    simp only [mul_assoc]

private theorem layer_misfit_bounds (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hs : s ≤ layer n R i / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (hd : 0 < d) (he : EquivariantResidual G) (hf : forceNorm G ≤ ENNReal.ofReal ρ)
    (hJ : J = -layerLocalize n hR hD hi hij hj
      (lowResidual (div_pos hd (by linarith : 0 < D)) G)) :
    forceNorm (G + J) ≤ ENNReal.ofReal (layerForceLoss n i j * ρ) ∧
      stressNorm D (G + J) ≤ ENNReal.ofReal (layerStressLoss n i j * d * ρ) := by
  rw [layer_misfit_eq n hR hD hi hij hj hs ha hd hJ]
  exact layer_high_bounds n hR hD hi hij hj hd he hf

theorem exists_cellStress (n N : ℕ) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    ∃ F : TensorField, ∃ hF : SmoothTensor F, EquivariantTensor F ∧
      (∀ x k l, F k l x = F l k x) ∧
      (∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0) ∧
      tensorW11 D F ≤ layerPatchCost n N R 2 4 * ρ ∧
      (G = 0 → tensorMass (boxVolume D⁻¹) F = 0) ∧
      forceNorm (G + stressResidual D hF) ≤ ENNReal.ofReal (layerForceLoss n 2 4 * ρ) ∧
      stressNorm D (G + stressResidual D hF) ≤
        ENNReal.ofReal (layerStressLoss n 2 4 * wavelength D N * ρ) := by
  have hd : 0 < D := by linarith
  have hi : (0:ℝ) ≤ 2 := by norm_num
  have hij : (2:ℝ) < 4 := by norm_num
  have hj : (4:ℝ) ≤ 20 := by norm_num
  have hsmall : ∃ r : ℝ, 0 ≤ r ∧ r ≤ ρ ∧ (G = 0 → r = 0) ∧
      forceNorm G ≤ ENNReal.ofReal r ∧ stressNorm D G ≤ ENNReal.ofReal r := by
    by_cases hz : G = 0
    · exact ⟨0,le_rfl,hρ,fun _ => rfl,by simp [hz,forceNorm,dualSize],by simp [hz,stressNorm,dualSize]⟩
    · exact ⟨ρ,hρ,le_rfl,fun h => (hz h).elim,hf,ht⟩
  obtain ⟨r,hr,hrρ,hz,hf',ht'⟩ := hsmall
  obtain ⟨F,hF,heF,hsym,hout,hJ,hm⟩ := exists_layerStress n N hR hD hi hij hj he hr hf' ht'
  have hp := zero_lt_one.trans_le hR
  refine ⟨F,hF,heF,hsym,hout,hm.trans (mul_le_mul_of_nonneg_left hrρ
    (layerPatchCost_nonneg n N hp hij)),?_,?_⟩
  · intro h
    rw [hz h,mul_zero] at hm
    exact le_antisymm ((le_add_of_nonneg_right (tensorGradientMass_nonneg D F)).trans hm)
      (tensorMass_nonneg _ _)
  · exact layer_misfit_bounds n hp hD hi hij hj hs ha (wavelength_pos hd N) he hf hJ

end CriticalNS.Fourier

end Shard_LayerMisfit

section Shard_RawJetFactor

/-! Termwise scaling and second-order uniform constant: z = h/R counts each cutoff or segment-density derivative,
and y = h/d counts each input derivative, so the total exponent in each term equals the actual derivative order. -/
namespace CriticalNS.Fourier

open Bogovskii

variable {h R d z y M : ℝ} {K K' C : ℕ → ℝ}

@[expose] def rawJetFactor (z y : ℝ) (K C : ℕ → ℝ) (n : ℕ) :=
  cutoffCost z K (fun b => y^b) 0 n + cutoffCost z C (cutoffCost z K (fun b => y^b) 1) 0 n

private theorem cutJetCost_factor (hh : 0 < h) (hR : 0 < R) (hd : 0 < d) (K : ℕ → ℝ)
    (t : ℝ) (m n : ℕ) :
    cutJetCost R K (fun b => t / d^b) m n =
      cutoffCost (h/R) K (fun b => (h/d)^b) m n * (t / R^m / h^n) := by
  rw [cutJetCost,cutoffCost,← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [← e,div_pow,div_pow,pow_add,pow_add]
  field_simp

private theorem unitLocalCost_factor (hh : 0 < h) (hR : 0 < R) (hd : 0 < d) (K C : ℕ → ℝ)
    (t : ℝ) (n : ℕ) :
    unitLocalCost R K C (fun b => t / d^b) n =
      rawJetFactor (h/R) (h/d) K C n * (t / h^n) := by
  rw [unitLocalCost,rawJetFactor,add_mul,cutJetCost_factor hh hR hd,pow_zero,div_one]
  congr 1
  rw [curlJetCost,cutoffCost,← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [cutJetCost_factor hh hR hd,Nat.add_zero,pow_one,← e,pow_add,div_pow]
  field_simp

private theorem rawJetFactor_nonneg (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) (n : ℕ) :
    0 ≤ rawJetFactor z y K C n :=
  add_nonneg (cutoffCost_nonneg hz hK (pow_nonneg hy) _ _)
    (cutoffCost_nonneg hz hC (cutoffCost_nonneg hz hK (pow_nonneg hy) _) _ _)

private theorem rawJetFactor_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) (n : ℕ)
    (hK' : ∀ k ≤ n+1, K k ≤ K' k * M) :
    rawJetFactor z y K C n ≤ rawJetFactor 1 1 K' C n * M := by
  have he (m k : ℕ) (hm : k+m ≤ n+1) :
      cutoffCost z K (fun b => y^b) m k ≤ cutoffCost 1 K' (fun b => (1:ℝ)^b) m k * M :=
    cutoffCost_compare hz hz₁ hK (pow_nonneg hy) m k
      (fun j hj => hK' j (hj.trans hm)) (fun j _ => pow_le_pow_left₀ hy hy₁ j)
  rw [rawJetFactor,rawJetFactor,add_mul]
  refine add_le_add (he 0 n (by omega)) ?_
  rw [cutoffCost,cutoffCost,← leibnizSum_mul]
  refine leibnizSum_mono fun a b e => ?_
  refine (mul_le_mul (pow_le_pow_left₀ hz hz₁ a)
    (mul_le_mul_of_nonneg_left (he 1 b (by omega)) (hC _))
    (mul_nonneg (hC _) (cutoffCost_nonneg hz hK (pow_nonneg hy) _ _)) (by positivity)).trans_eq ?_
  ring

@[expose] def rawJetMax (K C : ℕ → ℝ) :=
  max (rawJetFactor 1 1 K C 0) (max (rawJetFactor 1 1 K C 1) (rawJetFactor 1 1 K C 2))

theorem rawJetMax_nonneg (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) :
    0 ≤ rawJetMax K C :=
  (rawJetFactor_nonneg zero_le_one zero_le_one hK hC 0).trans (le_max_left _ _)

private theorem rawJetFactor_le_max (K C : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2) :
    rawJetFactor 1 1 K C n ≤ rawJetMax K C := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem unitLocalCost_uniform (hh : 0 < h) (hhR : h ≤ R) (hhd : h ≤ d)
    (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : n ≤ 2) :
    unitLocalCost R K C (fun b => t / d^b) n ≤ rawJetMax K C * t / h^n := by
  have hR := hh.trans_le hhR
  have hd := hh.trans_le hhd
  have he := rawJetFactor_compare (div_pos hh hR).le ((div_le_one hR).mpr hhR)
    (div_pos hh hd).le ((div_le_one hd).mpr hhd) hK hC n
    (K' := K) (M := 1) (fun k _ => (mul_one _).ge)
  rw [mul_one] at he
  rw [unitLocalCost_factor hh hR hd,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (he.trans (rawJetFactor_le_max _ _ hn)) (by positivity)

private theorem rawJetMax_compare (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) (hM : 0 ≤ M)
    (hK' : ∀ k ≤ 3, K k ≤ K' k * M) : rawJetMax K C ≤ rawJetMax K' C * M := by
  have he (n : ℕ) (hn : n ≤ 2) : rawJetFactor 1 1 K C n ≤ rawJetMax K' C * M :=
    (rawJetFactor_compare zero_le_one le_rfl zero_le_one le_rfl hK hC n
      (fun j hj => hK' j (by omega))).trans
        (mul_le_mul_of_nonneg_right (rawJetFactor_le_max _ _ hn) hM)
  exact max_le (he 0 (by decide)) (max_le (he 1 (by decide)) (he 2 le_rfl))

theorem rawJetMax_layer [CriticalNS.Scale.Exponents] (n : ℕ) {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hC : ∀ k, 0 ≤ C k) :
    rawJetMax (layerCutCost n i j) C ≤ rawJetMax Radial.cost C * layerFactor n i j ^ 3 := by
  refine rawJetMax_compare (layerCutCost_nonneg n hij) hC
    (pow_nonneg (layerFactor_pos n hij).le _) ?_
  exact fun k hk => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (layerFactor_ge_one n hi hij hj) hk) (Radial.cost_nonneg _)

end CriticalNS.Fourier

end Shard_RawJetFactor
