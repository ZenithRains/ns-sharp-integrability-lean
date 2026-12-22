module

public import CriticalNS.Correction.DampedPrefixes
public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Correction.OrbitImpulses
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell Positions, Spatial Misfits, Position Gains, and Damped Cancellation

Monograph chapter `CriticalNS.Correction.CellMisfits` consolidating 9 topological layer sections.
-/

public section
noncomputable section

section Shard_CellPosition

/-! Primary law selection on actual spherical shells in §5. Layers 4 to 6 accommodate two tail bounds,
and every nonempty starting point in the probability support lies in the closed 7th layer. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Radial ChoiceSpace Directions
open scoped ENNReal
variable {D d₀ γ R M : ℝ} {n k : ℕ} {F : TensorField}

private theorem cell_position_law [CriticalNS.Scale.Exponents] (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hg : 0 < γ) (hF : SmoothTensor F)
    (hsym : ∀ x i j, F i j x = F j i x) (hm : tensorW11 D F ≤ M)
    (hout : ∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0)
    (hsmall : positionBudget γ M k ≤ 1) :
    ∃ m : Fin (k+1) → Dir → Torus → ℝ,
      let d := gridBand d₀ k
      let μ := primaryLaw D γ 2 d m
      let B := lossRate d₀ (zeta n*R) * tensorMass (boxVolume D⁻¹) F
      IsProbabilityMeasure μ ∧ (∀ b e, Continuous (m b e)) ∧ (∀ b e x, 0 ≤ m b e x) ∧
      (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
      (tensorMass (boxVolume D⁻¹) F = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ → ∃ E : Residual,
        forceNorm E ≤ ENNReal.ofReal (variationRate 2 * B) ∧
        stressNorm D E ≤ ENNReal.ofReal B ∧
        ∀ φ : SpatialTest, τ⁻¹ * (∫ o, primarySource D γ 2 τ d o φ ∂μ) =
          (lowResidual (div_pos (wavelength_pos (zero_lt_one.trans_le h₀) k) (by linarith : 0 < D))
            (stressResidual D hF) - E) φ := by
  have h : 0 < D := by linarith
  have hM := (le_add_of_nonneg_right (a := tensorMass (boxVolume D⁻¹) F)
    (tensorGradientMass_nonneg D F)).trans hm
  have hG := (le_add_of_nonneg_left (a := tensorGradientMass D F)
    (tensorMass_nonneg (boxVolume D⁻¹) F)).trans hm
  let s := {x : Torus | layer n R 6 ≤ D * flatDist x 0}
  have hs : MeasurableSet s := (isClosed_le continuous_const
    (continuous_const.mul (continuous_flatDist 0))).measurableSet
  have hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*(zeta n*R) ≤ D*flatDist x y := by
    intro x hx y hy
    have hy' : D * flatDist y 0 ≤ layer n R 4 := by
      rw [mul_comm, ← le_div_iff₀ h]
      exact le_of_not_gt fun hgt => hy (hout _ hgt)
    convert layer_distance (i := 4) (j := 6) n h hx hy' using 1
    ring
  have hχ := (layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 6)
    (by norm_num : (6:ℝ) < 7) (by norm_num)).continuous
  obtain ⟨m,hμ,hw,hp,hz,hempty,he⟩ :=
    position_law h h₀ h₂ (mul_pos (zeta_pos n) hR) hg hF hsym hM hG hsmall hχ
      (cutoff_mem _ _ _) hs (fun _ hx => layerCut_one n hR (by norm_num : (6:ℝ) < 7)
        (le_of_not_ge hx)) hsep
  refine ⟨m,hμ,hw,hp,?_,hempty,he⟩
  let S := {x : Torus | D * flatDist x 0 ≤ layer n R 7}
  have hS : IsClosed S := isClosed_le (continuous_const.mul (continuous_flatDist 0)) continuous_const
  have h0 : (0:Torus) ∈ S := by
    change D * flatDist 0 0 ≤ _
    rw [flatDist_self,mul_zero]
    exact (half_pos hR).le.trans (layer_range n hR (by norm_num) (by norm_num)).1
  intro o ho
  exact option_support D γ 2 (gridBand d₀ k) hS h0 hw (fun b e y hy =>
    hz b e y (layerCut_zero n hR (by norm_num : (6:ℝ) < 7) (le_of_not_ge hy))) ho


end CriticalNS.Scheme

end Shard_CellPosition

section Shard_Misfit

/-! Mean error of full options in §5. The three sources are separated: the local patch is not assumed zero,
frequency cutoffs retain the wavelength, and truncated position mass is additionally multiplied by the rate in the force norm. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open ChoiceSpace Directions
open scoped ENNReal

variable {a b D γ τ r d₀ : ℝ} {k : ℕ} {F : TensorField} {G H J E : Residual}

private theorem averaged_misfit (hG : EquivariantResidual G)
    (hJ : τ⁻¹ • J = H - E) (K : Residual) :
    G + τ⁻¹ • residualAverage J =
      residualAverage ((G + K) + ((H - K) - E)) := by
  rw [← map_smul, hJ, map_add, map_add, hG.average_eq_self, map_sub, map_sub, map_sub]
  abel

theorem option_mean_residual {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [Fintype ι] [BorelSpace ι] {A : Unit ⊕ ι → ℝ → ℝ}
    (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)
    (μ : Measure (Primary ι)) [IsProbabilityMeasure μ]
    (D γ Q τ r : ℝ) (d : ι → ℝ) :
    meanResidual (optionLaw μ) (orbitOption hab hA hac D γ Q τ r d)
      (option_continuous hab hA hac ha hb D γ Q τ r d) =
      residualAverage (meanResidual μ (primarySource D γ Q τ d)
        (primarySource_continuous D γ Q τ d)) := by
  ext φ
  exact option_mean hab hA hac ha hb μ D γ Q τ r d φ


private theorem misfit_bounds (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F)
    (hG : EquivariantResidual G)
    {P S L : ℝ} (hp : 0 ≤ P) (hs : 0 ≤ S) (hl : 0 ≤ L)
    (hpf : forceNorm (G + stressResidual D hF) ≤ ENNReal.ofReal P)
    (hps : stressNorm D (G + stressResidual D hF) ≤ ENNReal.ofReal S)
    (hef : forceNorm E ≤ ENNReal.ofReal (variationRate 2 * L))
    (hes : stressNorm D E ≤ ENNReal.ofReal L)
    (hJ : τ⁻¹ • J =
      lowResidual (div_pos (wavelength_pos h₀ k) hD) (stressResidual D hF) - E) :
    let A := G + τ⁻¹ • residualAverage J
    forceNorm A ≤ ENNReal.ofReal
      (P + (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F + variationRate 2 * L)) ∧
    stressNorm D A ≤ ENNReal.ofReal
      (S + (lowMoment * wavelength d₀ k * tensorGradientMass D F + L)) := by
  have h := positionBand_residual_bounds hD h₀ hF k
  dsimp only at h ⊢
  rw [positionBand_residual_sum hD h₀ hF] at h
  have hm := lowMass_pos
  have ht := lowMoment_pos
  have hd := wavelength_pos h₀ k
  have hv := variationRate_nonneg 2
  have hw := tensorGradientMass_nonneg D F
  rw [averaged_misfit hG hJ (stressResidual D hF)]
  exact ⟨(forceNorm_average_le _).trans
      (dual_add hp (by positivity) hpf (dual_sub (by positivity) (by positivity) h.1 hef)),
    (stressNorm_average_le _ _).trans
      (dual_add hs (by positivity) hps (dual_sub (by positivity) hl h.2 hes))⟩


variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {A : Unit ⊕ ι → ℝ → ℝ}

private theorem blank_mean (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)
    (D γ Q τ r : ℝ) (d : ι → ℝ) :
    meanResidual (optionLaw (Measure.dirac blank)) (orbitOption hab hA hac D γ Q τ r d)
      (option_continuous hab hA hac ha hb D γ Q τ r d) = 0 := by
  rw [option_mean_residual hab hA hac ha hb]
  suffices meanResidual (Measure.dirac blank) (primarySource D γ Q τ d)
      (primarySource_continuous D γ Q τ d) = 0 by rw [this, map_zero]
  ext φ
  rw [mean_apply, integral_dirac' _ _ (primarySource_continuous D γ Q τ d φ).stronglyMeasurable]
  rfl

private theorem misfit_equivariant (hG : EquivariantResidual G) (τ : ℝ) (J : Residual) :
    EquivariantResidual (G + τ⁻¹ • residualAverage J) := by
  intro g
  rw [map_add, map_smul, hG g, residualAverage_equivariant J g]

private theorem lossRate_nonneg {ρ : ℝ} (h₀ : 0 ≤ d₀) (hρ : 0 < ρ) :
    0 ≤ lossRate d₀ ρ := by
  have hc := positionCost_nonneg h₀ hρ
  have ht := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  unfold lossRate
  positivity


open Radial
/-! Primary probability law for full options constructed from the fourth-layer stress; the two budgets P, S enter only the local patch term. -/
private theorem cell_misfit [CriticalNS.Scale.Exponents] (n : ℕ) {R M P S : ℝ} (hR : 0 < R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hg : 0 < γ) (hF : SmoothTensor F)
    (hsym : ∀ x i j, F i j x = F j i x) (hm : tensorW11 D F ≤ M)
    (hout : ∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0)
    (hsmall : positionBudget γ M k ≤ 1)
    (hG : EquivariantResidual G) (hp : 0 ≤ P) (hs : 0 ≤ S)
    (hpf : forceNorm (G + stressResidual D hF) ≤ ENNReal.ofReal P)
    (hps : stressNorm D (G + stressResidual D hF) ≤ ENNReal.ofReal S) :
    ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
      (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
      (tensorMass (boxVolume D⁻¹) F = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ →
        let d := gridBand d₀ k
        let J := residualAverage (meanResidual μ (primarySource D γ 2 τ d)
          (primarySource_continuous D γ 2 τ d))
        let A := G + τ⁻¹ • J
        let L := lossRate d₀ (zeta n*R) * tensorMass (boxVolume D⁻¹) F
        EquivariantResidual A ∧
        forceNorm A ≤ ENNReal.ofReal
          (P + (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F + variationRate 2 * L)) ∧
        stressNorm D A ≤ ENNReal.ofReal
          (S + (lowMoment * wavelength d₀ k * tensorGradientMass D F + L)) := by
  obtain ⟨m,hμ,_,_,hsupp,hzero,hmean⟩ :=
    cell_position_law n hR hD h₀ h₂ hg hF hsym hm hout hsmall
  have h := zero_lt_one.trans_le h₀
  have hρ := mul_pos (zeta_pos n) hR
  have hL := mul_nonneg (lossRate_nonneg h.le hρ) (tensorMass_nonneg (boxVolume D⁻¹) F)
  refine ⟨_, hμ, hsupp, hzero, ?_⟩
  intro τ ht
  obtain ⟨E,hef,hes,hJ⟩ := hmean τ ht
  refine ⟨misfit_equivariant hG _ _, misfit_bounds (k := k) (τ := τ)
    (by linarith) h hF hG hp hs hL hpf hps hef hes ?_⟩
  ext φ
  exact hJ φ


end CriticalNS.Scheme

end Shard_Misfit

section Shard_DampedRaw

/-!
# Timewise Impulses Prior to Projection

Retain the atomic action and its total variation bound on all vector fields. Upon restriction to smooth mean-zero divergence-free fields,
the integral equals the residual passed to selection; superposition and full-orbit transforms may be performed before restriction.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme CriticalNS.Rotations Pulse Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Real NNReal

abbrev RawForce := Slice →ₗ[ℝ] ℝ

@[expose] def projectForce (U : RawForce) : Residual := U.comp projectedTests.subtype

@[expose] def rawPush (g : Gamma) (U : RawForce) : RawForce where
  toFun f := U (push g⁻¹ f)
  map_add' f h := by
    rw [show push g⁻¹ (f+h) = push g⁻¹ f + push g⁻¹ h by
      funext x; simp [push,map_add],map_add]
  map_smul' c f := by
    rw [show push g⁻¹ (c • f) = c • push g⁻¹ f by
      funext x; simp [push,map_smul],map_smul]
    rfl

@[expose] def rawOrbit (U : RawForce) : RawForce := ∑ g, rawPush g U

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

@[expose] def forceAt (z : Torus) (c : Vec) : RawForce where
  toFun f := ⟪c,f z⟫
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := real_inner_smul_right _ _ _

@[expose] def pointImpulse (a b D r : ℝ) (y : Torus) (ξ : Vec) (X : ℝ → Vec) (A : ℝ → ℝ)
    (t : ℝ) : RawForce :=
  if t ∈ Ioc a b then
    (2*π*r^3*deriv A t) • forceAt (y + scaledWrap D⁻¹ (X t)) ξ
  else 0

variable {D r : ℝ} {ξ : Vec} {X : ℝ → Vec} {A : ℝ → ℝ}

private theorem pointImpulse_apply (a b D r : ℝ) (y : Torus) (ξ : Vec)
    (X : ℝ → Vec) (A : ℝ → ℝ) (φ : SpatialTest) :
    (fun t => pointImpulse a b D r y ξ X A t φ.val) =
      (Ioc a b).indicator (fun t => 2*π*r^3 * (deriv A t * probe D y ξ φ (X t))) := by
  funext t
  by_cases ht : t ∈ Ioc a b <;>
    simp [pointImpulse,ht,probe,forceAt,mul_assoc]

private theorem pointImpulse_mass (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) (y : Torus)
    (ht : t ∈ Ioc a b) (f : Slice) (hf : ∀ x, ‖f x‖ ≤ 1) :
    |pointImpulse a b D r y ξ X A t f| ≤ 2*π * (r^3 * |deriv A t|) := by
  rw [pointImpulse,ite_eq_left ht,LinearMap.smul_apply,smul_eq_mul,abs_mul,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π*r^3)]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans_eq (by ring)
  change |⟪ξ,f _⟫| ≤ 1
  exact (abs_real_inner_le_norm _ _).trans (by rw [hξ,one_mul]; exact hf _)

private theorem pointImpulse_moment (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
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

end Shard_DampedRaw

section Shard_DampedShort

/-!
# Short Time Primitives of Temporal Atoms

Take minus the integrated part before the onset time, and plus the unintegrated part after it;
their difference is the total integral of the source. When actual supports overlap, controlling the total variation by the sum of the two remaining times
retains the half-window length as a uniform factor.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme MeasureTheory Set
open scoped ENNReal

variable {S : Finset Freq} {a b t s ρ τ α β A L d ℓ : ℝ} {F : ℝ → Residual}

@[expose] def remainderLength (ρ t s : ℝ) := max (ρ - |t-s|) 0

private theorem remainderLength_nonneg (ρ t s : ℝ) : 0 ≤ remainderLength ρ t s :=
  le_max_right _ _

private theorem remainderLength_le (hρ : 0 ≤ ρ) (t s : ℝ) : remainderLength ρ t s ≤ ρ :=
  max_le (sub_le_self _ (abs_nonneg _)) hρ

namespace BandSource

@[expose] def short (h : BandSource S α β A F) (hd : 0 < d) (hL : 0 < L) (a b s t : ℝ) : Slice :=
  if s ≤ t then bandPotential hd hL (h.integral t b)
  else -bandPotential hd hL (h.integral a t)

private theorem short_smooth (h : BandSource S α β A F) (hd : 0 < d) (hL : 0 < L) (a b s t : ℝ) :
    SmoothSlice (h.short hd hL a b s t) := by
  unfold short
  split
  · exact smooth_bandPotential hd hL (h.integral_finite _ _)
  · exact smooth_negative (smooth_bandPotential hd hL (h.integral_finite _ _))

private theorem short_bound (h : BandSource S α β A F) (hd : 0 < d) (hL : 0 < L)
    (hα : s-ρ ≤ α) (hβ : β ≤ s+ρ) (a b t : ℝ) (k : ℕ) :
    let C := bandPotentialConstant k
    let R := A * remainderLength ρ t s
    sliceNorm L d k 1 (h.short hd hL a b s t) ≤ ENNReal.ofReal (C * (R*d)) ∧
    sliceNorm L d k ∞ (h.short hd hL a b s t) ≤ ENNReal.ofReal (C * (R*(d^2)⁻¹)) := by
  have hR := mul_nonneg h.nonneg (remainderLength_nonneg ρ t s)
  unfold short
  split
  · next hs =>
    apply bandPotential_bound _ _ _ hR
    refine (h.integral_bound t b).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ h.nonneg))
    have hsub : Ioc t b ∩ Ioc α β ⊆ Ioc t (s+ρ) := fun r hr => ⟨hr.1.1, hr.2.2.trans hβ⟩
    apply (measureReal_mono hsub (by simp)).trans_eq
    rw [Real.volume_real_Ioc, remainderLength, abs_of_nonneg (sub_nonneg.mpr hs)]
    congr 1
    ring
  · next hs =>
    have he := smooth_bandPotential hd hL (h.integral_finite a t)
    dsimp only
    rw [sliceNorm_neg _ _ _ _ he, sliceNorm_neg _ _ _ _ he]
    apply bandPotential_bound _ _ _ hR
    refine (h.integral_bound a t).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ h.nonneg))
    have hsub : Ioc a t ∩ Ioc α β ⊆ Ioc (s-ρ) t := fun r hr => ⟨hα.trans_lt hr.2.1, hr.1.2⟩
    apply (measureReal_mono hsub (by simp)).trans_eq
    rw [Real.volume_real_Ioc, remainderLength, abs_of_neg (sub_neg.mpr (lt_of_not_ge hs))]
    congr 1
    ring

private theorem short_primitive (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (ht : t ∈ Icc a b) (s : ℝ) (l : List Axis) (x : Torus) :
    partialsSlice l (h.short hd hL a b s t) x =
      (if s ≤ t then partialsSlice l (bandPotential hd hL (h.integral a b)) x else 0) -
      ∫ r in Ioc a t, partialsSlice l (bandPotential hd hL (F r)) x := by
  unfold short
  split
  · rw [h.integral_bandPotential hd hL hℓ hle, h.integral_bandPotential hd hL hℓ hle,
      ← intervalIntegral.integral_of_le ht.2, ← intervalIntegral.integral_of_le (ht.1.trans ht.2),
      ← intervalIntegral.integral_of_le ht.1]
    refine eq_sub_of_add_eq ?_
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (h.integrable_bandPotential hd hL hℓ hle l x a t))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
        (h.integrable_bandPotential hd hL hℓ hle l x t b))
  · rw [← neg_one_smul ℝ, partialsSlice_smul (smooth_bandPotential hd hL
      (h.integral_finite _ _)), neg_one_smul, Pi.neg_apply, zero_sub,
      h.integral_bandPotential hd hL hℓ hle]

private theorem short_zero (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (hs : s ∈ Icc α β) (ht : t ∉ Ico α β) (a b : ℝ) :
    h.short hd hL a b s t = 0 := by
  unfold short
  split
  · next hst =>
    have hbt : β ≤ t := le_of_not_gt fun h' => ht ⟨hs.1.trans hst, h'⟩
    exact h.potential_disjoint hd hL hℓ hle (Set.disjoint_left.mpr
      fun r hr hr' => (not_lt_of_ge (hr'.2.trans hbt)) hr.1)
  · next hst =>
    have hta : t < α := lt_of_not_ge fun h' => ht ⟨h', (lt_of_not_ge hst).trans_le hs.2⟩
    rw [h.potential_disjoint hd hL hℓ hle (Set.disjoint_left.mpr
      fun r hr hr' => (not_lt_of_ge (hr.2.trans hta.le)) hr'.1), neg_zero]

end BandSource


section Sum
variable {ι : Type*} {I : Finset ι} {u : ι → ℝ}

private theorem remainderLength_pair (hρ : 0 ≤ ρ) (h : ρ ≤ |a-b|) (t : ℝ) :
    remainderLength ρ t a + remainderLength ρ t b ≤ ρ := by
  have hp := h.trans (abs_sub_le a t b)
  rw [abs_sub_comm a t] at hp
  unfold remainderLength
  rcases le_total (ρ - |t-a|) 0 with ha | ha
  · rw [max_eq_right ha, zero_add]
    exact remainderLength_le hρ _ _
  rw [max_eq_left ha]
  rcases le_total (ρ - |t-b|) 0 with hb | hb
  · rw [max_eq_right hb, add_zero]
    exact sub_le_self _ (abs_nonneg _)
  rw [max_eq_left hb]
  linarith

/-! On each side only the term nearest to t can be nonzero; when ρ ≤ τ their sum is at most one half-window. -/
private theorem Spaced.remainderLength_sum (h : Spaced I u τ) (hρ : 0 ≤ ρ)
    (hle : ρ ≤ τ) (t : ℝ) :
    (∑ j ∈ I, remainderLength ρ t (u j)) ≤ ρ := by
  let J := I.filter (fun j => u j ≤ t)
  let K := I.filter (fun j => ¬u j ≤ t)
  let f (j : ι) := remainderLength ρ t (u j)
  have left (hJ : J.Nonempty) : ∃ i ∈ J, (∑ j ∈ J, f j) = f i := by
    obtain ⟨i,hi,hm⟩ := J.exists_max_image u hJ
    refine ⟨i,hi,Finset.sum_eq_single_of_mem i hi ?_⟩
    intro j hj hji
    obtain ⟨hi',hit⟩ := Finset.mem_filter.mp hi
    have hji' := hm j hj
    have hs := h i hi' j (Finset.mem_filter.mp hj).1 hji.symm
    rw [abs_of_nonneg (sub_nonneg.mpr hji')] at hs
    exact max_eq_right (by linarith [le_abs_self (t-u j)] : ρ - |t-u j| ≤ 0)
  have right (hK : K.Nonempty) : ∃ i ∈ K, (∑ j ∈ K, f j) = f i := by
    obtain ⟨i,hi,hm⟩ := K.exists_min_image u hK
    refine ⟨i,hi,Finset.sum_eq_single_of_mem i hi ?_⟩
    intro j hj hji
    obtain ⟨hi',hit⟩ := Finset.mem_filter.mp hi
    have hji' := hm j hj
    have hs := h j (Finset.mem_filter.mp hj).1 i hi' hji
    rw [abs_of_nonneg (sub_nonneg.mpr hji')] at hs
    exact max_eq_right (by linarith [neg_le_abs (t-u j)] : ρ - |t-u j| ≤ 0)
  rw [← Finset.sum_filter_add_sum_filter_not I (fun j => u j ≤ t) f]
  change (∑ j ∈ J, f j) + (∑ j ∈ K, f j) ≤ ρ
  rcases J.eq_empty_or_nonempty with he | hj
  · rw [he,Finset.sum_empty,zero_add]
    rcases K.eq_empty_or_nonempty with he | hk
    · simpa [he] using hρ
    obtain ⟨j,_,hj⟩ := right hk
    rw [hj]
    exact remainderLength_le hρ _ _
  obtain ⟨i,hi,he⟩ := left hj
  rw [he]
  rcases K.eq_empty_or_nonempty with he | hk
  · rw [he, Finset.sum_empty, add_zero]
    exact remainderLength_le hρ _ _
  obtain ⟨j,hj,he⟩ := right hk
  rw [he]
  obtain ⟨hi',hit⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',hjt⟩ := Finset.mem_filter.mp hj
  have hij : i ≠ j := by rintro rfl; contradiction
  exact remainderLength_pair hρ (hle.trans (h i hi' j hj' hij)) t

end Sum


section Family

variable {ι : Type} {I : Finset ι} {u : ι → ℝ} {lo hi : ↥I → ℝ}
  {Z : ↥I → ℝ → Residual}

@[expose] def shortSum (hd : 0 < d) (hL : 0 < L) (a b : ℝ) (u : ι → ℝ)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (t : ℝ) : Slice :=
  ∑ j : ↥I, (h j).short hd hL a b (u j) t

theorem shortSum_smooth (hd : 0 < d) (hL : 0 < L) (a b : ℝ) (u : ι → ℝ)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (t : ℝ) :
    SmoothSlice (shortSum hd hL a b u h t) :=
  smoothSlice_sum _ fun j _ => (h j).short_smooth hd hL a b (u j) t

theorem shortSum_bounds (hd : 0 < d) (hL : 0 < L)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j))
    (hA : 0 ≤ A) (hsp : Spaced I u τ) (hρ : 0 ≤ ρ) (hle : ρ ≤ τ)
    (hlo : ∀ j : ↥I, u j - ρ ≤ lo j) (hhi : ∀ j : ↥I, hi j ≤ u j + ρ)
    (a b t : ℝ) (k : ℕ) :
    let C := bandPotentialConstant k
    let f := shortSum hd hL a b u h t
    sliceNorm L d k 1 f ≤ ENNReal.ofReal (C * (A*ρ*d)) ∧
    sliceNorm L d k ∞ f ≤ ENNReal.ofReal (C * (A*ρ*(d^2)⁻¹)) := by
  let C := bandPotentialConstant k
  have hC := bandPotentialConstant_pos k
  have hh (j : ↥I) := (h j).short_bound hd hL (hlo j) (hhi j) a b t k
  have he {q : ℝ≥0∞} (hq : 1 ≤ q) {r : ℝ} (hr : 0 ≤ r)
      (hb : ∀ j : ↥I, sliceNorm L d k q ((h j).short hd hL a b (u j) t) ≤
        ENNReal.ofReal (C * (A*remainderLength ρ t (u j)*r))) :
      sliceNorm L d k q (shortSum hd hL a b u h t) ≤ ENNReal.ofReal (C * (A*ρ*r)) := by
    refine (sliceNorm_sum_le L d k hq (J := Finset.univ)
      (fun (j : ↥I) _ => (h j).short_smooth hd hL a b (u j) t)).trans
      ((Finset.sum_le_sum (fun j _ => hb j)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (by
      intro j _
      exact mul_nonneg hC.le (mul_nonneg (mul_nonneg hA (remainderLength_nonneg _ _ _)) hr)),
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort I (fun j => remainderLength ρ t (u j))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hsp.remainderLength_sum hρ hle t) hA) hr) hC.le)
  exact ⟨he le_rfl hd.le (fun j => (hh j).1),
    he le_top (by positivity) (fun j => (hh j).2)⟩

end Family
end CriticalNS.Damped

end Shard_DampedShort

section Shard_CellMisfit

/-!
Sample the primary option law once per time cell, yielding mean error bounds simultaneously for all positive cell widths.
When sharing the overall W¹,¹ budget, it suffices to take the maximum of the mass and derivative coefficients.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Damped Radial ChoiceSpace CriticalNS.Scheme
open scoped Real ENNReal

variable {D d d₀ R γ ρ s M : ℝ} {k : ℕ} {G : Residual} {F : TensorField}

@[expose] def cellMisfit (D γ d₀ τ : ℝ) (G : Residual)
    (μ : Measure (Primary (Fin (k+1)))) [IsFiniteMeasure μ] : Residual :=
  G + τ⁻¹ • residualAverage (meanResidual μ (primarySource D γ 2 τ (gridBand d₀ k))
    (primarySource_continuous D γ 2 τ (gridBand d₀ k)))

@[expose] def cellForceBound [CriticalNS.Scale.Exponents] (n : ℕ) (R d₀ ρ M : ℝ) : ℝ :=
  layerForceLoss n 2 4 * ρ +
    max (Real.sqrt 3 * (1 + lowMass)) (variationRate 2 * lossRate d₀ (zeta n*R)) * M

@[expose] def cellStressBound [CriticalNS.Scale.Exponents] (n : ℕ) (R d₀ d ρ M : ℝ) : ℝ :=
  layerStressLoss n 2 4 * d * ρ +
    max (lowMoment * d) (lossRate d₀ (zeta n*R)) * M

private theorem tensorW11_weighted {a b : ℝ} (ha : 0 ≤ a) (hm : tensorW11 D F ≤ M) :
    a * tensorGradientMass D F + b * tensorMass (boxVolume D⁻¹) F ≤ max a b * M := by
  refine (add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b)
    (tensorGradientMass_nonneg _ _)) (mul_le_mul_of_nonneg_right (le_max_right a b)
      (tensorMass_nonneg _ _))).trans ?_
  rw [← mul_add, add_comm (tensorGradientMass D F)]
  exact mul_le_mul_of_nonneg_left hm (ha.trans (le_max_left _ _))

section
variable [CriticalNS.Scale.Exponents]

private theorem layer_cell_misfit (n N : ℕ) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hg : 0 < γ)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hM : layerPatchCost n N R 2 4 * ρ ≤ M) (hsmall : positionBudget γ M k ≤ 1) :
    ∃ F : TensorField, SmoothTensor F ∧ EquivariantTensor F ∧
      (∀ x i j, F i j x = F j i x) ∧
      (∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0) ∧ tensorW11 D F ≤ M ∧
    ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
      (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
      (G = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ →
        let A := cellMisfit D γ d₀ τ G μ
        let B := lossRate d₀ (zeta n*R) * tensorMass (boxVolume D⁻¹) F
        EquivariantResidual A ∧
        forceNorm A ≤ ENNReal.ofReal
          (layerForceLoss n 2 4 * ρ +
            (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F + variationRate 2 * B)) ∧
        stressNorm D A ≤ ENNReal.ofReal
          (layerStressLoss n 2 4 * wavelength D N * ρ +
            (lowMoment * wavelength d₀ k * tensorGradientMass D F + B)) := by
  obtain ⟨F,hF,heF,hsym,hout,hm,hz,hpf,hps⟩ :=
    exists_cellStress n N hR hD hs ha he hρ hf ht
  have hp := layerForceLoss_pos n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)
  have hq := layerStressLoss_pos n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)
  have hd := wavelength_pos (by linarith : 0 < D) N
  obtain ⟨μ,hμ,hx,hzero,hmean⟩ := cell_misfit n (zero_lt_one.trans_le hR) hD h₀ h₂ hg
    hF hsym (hm.trans hM) hout hsmall he (by positivity) (by positivity) hpf hps
  exact ⟨F,hF,heF,hsym,hout,hm.trans hM,μ,hμ,hx,hzero ∘ hz,hmean⟩

theorem cell_misfit_budget (n N : ℕ) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hscale : wavelength d₀ k = wavelength D N) (hg : 0 < γ)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ)
    (hM : layerPatchCost n N R 2 4 * ρ ≤ M) (hsmall : positionBudget γ M k ≤ 1) :
    ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
      (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
      (G = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ →
        let A := cellMisfit D γ d₀ τ G μ
        EquivariantResidual A ∧
        forceNorm A ≤ ENNReal.ofReal (cellForceBound n R d₀ ρ M) ∧
        stressNorm D A ≤ ENNReal.ofReal (cellStressBound n R d₀ (wavelength D N) ρ M) := by
  obtain ⟨F,_,_,_,_,hm,μ,hμ,hx,hzero,hmean⟩ :=
    layer_cell_misfit n N hR hD h₀ h₂ hg hs ha he hρ hf ht hM hsmall
  refine ⟨μ,hμ,hx,hzero,?_⟩
  intro τ hτ
  obtain ⟨he',hp,hq⟩ := hmean τ hτ
  have hm₀ := lowMass_pos
  have hm₁ := lowMoment_pos
  have hd := wavelength_pos (by linarith : 0 < D) N
  refine ⟨he',hp.trans (ENNReal.ofReal_le_ofReal ?_),hq.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · unfold cellForceBound
    rw [← mul_assoc (variationRate 2)]
    exact add_le_add_right (tensorW11_weighted (by positivity) hm) _
  · unfold cellStressBound
    rw [hscale]
    exact add_le_add_right (tensorW11_weighted (by positivity) hm) _

private theorem cellForceBound_nonneg (n : ℕ) (R d₀ : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) :
    0 ≤ cellForceBound n R d₀ ρ M := by
  have hp := layerForceLoss_pos n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)
  have hm := lowMass_pos
  unfold cellForceBound
  positivity

private theorem cellStressBound_nonneg (n : ℕ) (R d₀ : ℝ) (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) :
    0 ≤ cellStressBound n R d₀ d ρ M := by
  have hp := layerStressLoss_pos n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)
  have hm := lowMoment_pos
  unfold cellStressBound
  positivity

end

end CriticalNS.Fourier

end Shard_CellMisfit

section Shard_PositionGain

/-! Ratio of position tail terms to the target scale. The 11th and 12th powers arise from two distinct tail truncations,
retaining the respective powers of the shell spacing ζ without paying an extra factor of the minimum wavelength. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Radial
variable {b d R c p q ℓ : ℝ} {N n : ℕ}

private theorem position_gain {b Z c R d p q ℓ : ℝ} (hb : 0 < b) (hc : 0 < c) (hz : 0 < Z)
    (hd : 0 ≤ d) (hr : c * b ^ p ≤ R) (hl : b ^ (-q) ≤ ℓ) (k : ℕ) :
    (d / (Z * R))^k / ℓ ≤ (d / (Z*c))^k * b ^ (-(p*k-q)) := by
  have hcbp : 0 < c * b ^ p := by positivity
  have hR : 0 < R := by linarith
  have hbq : 0 < b ^ (-q) := by positivity
  have h1 : d / (Z * R) ≤ d / (Z * (c * b ^ p)) :=
    div_le_div_of_nonneg_left hd (by positivity) (mul_le_mul_of_nonneg_left hr hz.le)
  have h2 : (d / (Z * R)) ^ k ≤ (d / (Z * (c * b ^ p))) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (d / (Z * R)) ^ k / ℓ ≤ (d / (Z * (c * b ^ p))) ^ k / b ^ (-q) :=
    div_le_div₀ (by positivity) h2 hbq hl
  refine h3.trans_eq ?_
  have hpow : (b ^ p) ^ k = b ^ (p * (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  have h4 : d / (Z * (c * b ^ p)) = (d / (Z * c)) / b ^ p := by
    rw [← mul_assoc, div_div]
  rw [h4, div_pow, hpow, div_div, ← Real.rpow_add hb, div_eq_mul_inv, ← Real.rpow_neg hb.le,
    ← sub_eq_add_neg]

@[expose] def tailEleven := 54 * lowCost (2*π/2) * (1024/1023) *
  (upperMass * tailCost * positionMoment 0 [])
@[expose] def tailTwelve := 54 * lowCost (2*π/2) * (1024/1023) *
  ((∫ z, positiveKernel z) * positionMoment 12 [])

theorem tailEleven_nonneg : 0 ≤ tailEleven := by
  have h := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have ha := upperMass_nonneg
  have hb := tailCost_nonneg
  have hc := positionMoment_nonneg 0 []
  unfold tailEleven
  positivity

theorem tailTwelve_nonneg : 0 ≤ tailTwelve := by
  have h := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have he := positionMoment_nonneg 12 []
  have hk : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  unfold tailTwelve
  positivity

private theorem lossRate_eq (d R : ℝ) :
    lossRate d R = tailEleven * (d/R)^11 + tailTwelve * (d/R)^12 := by
  unfold lossRate positionCost tailEleven tailTwelve
  ring

private theorem tail_power (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hr : c * b ^ p ≤ R) (hl : b ^ (-q) ≤ ℓ) (hN : 1 ≤ N) (n k : ℕ) :
    (d / (zeta n * R))^k / ℓ ≤ (2 * zetaInvScale / c)^k * m N n ^ (2*k) * b ^ (-(p*k-q)) := by
  have hz := zeta_pos n
  have hzi := zetaInvScale_pos
  have hs := Real.rpow_pos_of_pos hb (-(p*k-q))
  refine (position_gain hb hc hz hd hr hl k).trans ?_
  rw [pow_mul,← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hs.le
  rw [← div_div, div_eq_mul_inv d]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hd' (inv_zeta_le hN n) (by positivity) (by norm_num)) hc.le).trans_eq ?_
  ring

theorem lossRate_scale (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hr : c * b ^ p ≤ R) (hl : b ^ (-q) ≤ ℓ) (hN : 1 ≤ N) (n : ℕ) :
    lossRate d (zeta n * R) / ℓ ≤
      tailEleven * (2 * zetaInvScale / c)^11 * m N n ^ 22 * b ^ (-(11*p-q)) +
      tailTwelve * (2 * zetaInvScale / c)^12 * m N n ^ 24 * b ^ (-(12*p-q)) := by
  rw [lossRate_eq,add_div,mul_div_assoc,mul_div_assoc tailTwelve]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (tail_power hb hc hd hd' hr hl hN n 11) tailEleven_nonneg)
    (mul_le_mul_of_nonneg_left (tail_power hb hc hd hd' hr hl hN n 12)
      tailTwelve_nonneg)).trans_eq ?_
  push_cast
  rw [mul_comm p 11,mul_comm p 12]
  simp only [mul_assoc]


theorem eventual_lossRate (hc : 0 < c) (h₁ : q < 11*p) (h₂ : q < 12*p) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ d R : ℝ, 0 ≤ d → d ≤ 2 → c * B N n ^ p ≤ R →
      lossRate d (zeta n * R) ≤ B N n ^ (-q) := by
  have he := tailEleven_nonneg
  have ht := tailTwelve_nonneg
  have hzi := zetaInvScale_pos
  filter_upwards [eventually_ge_atTop 1,
    Pulse.polynomial_rpow_lt (sub_pos.mpr h₁)
      (show 0 ≤ tailEleven*(2 * zetaInvScale / c)^11 by positivity) 22 (by norm_num : (0:ℝ) < 1/2),
    Pulse.polynomial_rpow_lt (sub_pos.mpr h₂)
      (show 0 ≤ tailTwelve*(2 * zetaInvScale / c)^12 by positivity) 24 (by norm_num : (0:ℝ) < 1/2)]
    with N hN hA hB
  intro n d R hd hd' hr
  have hb := B_pos N n
  have hA' := hA n
  have hB' := hB n
  rw [show (22:ℝ) = (↑(22:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hA'
  rw [show (24:ℝ) = (↑(24:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hB'
  apply (div_le_one (Real.rpow_pos_of_pos hb (-q))).mp
  exact (lossRate_scale hb hc hd hd' hr (le_refl _) hN n).trans
    (by linarith only [hA',hB'])

private theorem eventual_lossRate_cell :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ d R : ℝ, 0 ≤ d → d ≤ 2 → B N n ^ driftVelExp ≤ R →
      lossRate d (zeta n * R) ≤ η (B N n) γ₂ := by
  simpa only [one_mul, η] using eventual_lossRate zero_lt_one
    γ₂_lt_eleven_mul_driftVelExp γ₂_lt_twelve_mul_driftVelExp


end CriticalNS.Scheme

end Shard_PositionGain

section Shard_DampedCancel

/-!
# Atomic Cancellation Between Two-Time Heat Potentials and Short Primitives

The same option family is used across every band. One only verifies that the integrated cell source equals the chosen heat initial datum,
without requiring equality outside the finite test subspace; this immediately yields the zero-initial-data time primitive for each partial derivative, including exact values at all onset times.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {lo hi : ↥I → ℝ} {Z : ↥I → ℝ → Residual} {R : ι → ℝ}
  {A L r₀ d ν ℓ a b t : ℝ} {v : Velocity} {S : Finset Freq}

@[expose] def bandSourceSum (hd : 0 < d) (hL : 0 < L) (Z : ↥I → ℝ → Residual) (t : ℝ) : Slice :=
  ∑ j : ↥I, bandPotential hd hL (Z j t)

@[expose] def correctedPotential (hd : 0 < d) (hL : 0 < L) (r₀ : ℝ) (v : Velocity)
    (a b : ℝ) (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (t : ℝ) : Slice :=
  prefixSolution L r₀ v a b I s ω Y t t + shortSum hd hL a b s h t

@[expose] def correctedSlope (hd : 0 < d) (hL : 0 < L) (ν r₀ : ℝ) (v : Velocity)
    (a b : ℝ) (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice)
    (Z : ↥I → ℝ → Residual) (t : ℝ) : Slice :=
  prefixSlope ν L r₀ v a b I s ω Y t - bandSourceSum hd hL Z t

theorem smooth_correctedPotential (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) :
    SmoothSlice (correctedPotential hd hL r₀ v a b s ω Y h t) :=
  (smooth_prefixSolution hL h₀ hv ht hs hY ω).add (shortSum_smooth hd hL a b s h t)

theorem smooth_prefixSlope (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) : SmoothSlice (prefixSlope ν L r₀ v a b I s ω Y t) := by
  rw [prefixSlope,commutator_sub_transport hL h₀ hv ht hs hY]
  refine SmoothSlice.add (smoothSlice_sum _ fun j hj => ?_)
    (smooth_prefixSolution hL h₀ hv ht hs hY _)
  have hi := (Finset.mem_filter.mp hj).1
  exact (smooth_solutionSlope hL h₀ hv ht (hs j hi) (hY j hi) ν).smul _

private theorem partialsSlice_shortSum (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (h : ∀ j : ↥I, BandSource (freqBall (ℓ/L) 2) (lo j) (hi j) A (Z j))
    (hjump : ∀ j : ↥I, bandPotential hd hL ((h j).integral a b) = Y j (s j))
    (ht : t ∈ Icc a b) (l : List Axis) (x : Torus) :
    partialsSlice l (shortSum hd hL a b s h t) x =
      (∑ j ∈ I.filter (fun j => s j ≤ t), partialsSlice l (Y j (s j)) x) -
      ∫ r in Ioc a t, ∑ j : ↥I, partialsSlice l (bandPotential hd hL (Z j r)) x := by
  rw [shortSum,partialsSlice_sum (fun j => (h j).short_smooth hd hL a b (s j) t),
    Finset.sum_apply,Finset.sum_filter,← Finset.sum_coe_sort I,
    integral_finsetSum _ (fun j _ => (h j).integrable_bandPotential hd hL hℓ hle l x a t),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h j).short_primitive hd hL hℓ hle ht, hjump j]

theorem finite_sources_ae (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) :
    ∀ᵐ t, ∀ j : ↥I, forceNorm (Z j t) ≠ ∞ :=
  ae_all_iff.mpr fun j => (h j).finite_ae

private theorem correctedSlope_ae (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (ω : ι → ℝ → ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j))
    (l : List Axis) (x : Torus) :
    (fun t => partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y t) x -
      ∑ j : ↥I, partialsSlice l (bandPotential hd hL (Z j t)) x)
      =ᵐ[volume.restrict (Icc a b)]
    (fun t => partialsSlice l (correctedSlope hd hL ν r₀ v a b s ω Y Z t) x) := by
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [finite_sources_ae h] with t hF ht
  have hf (j : ↥I) := smooth_bandPotential hd hL (hF j)
  have hp := smooth_prefixSlope hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t) ω ν
  simp only [correctedSlope, bandSourceSum,
    partialsSlice_sub hp (smoothSlice_sum _ (fun j _ => hf j)), Pi.sub_apply,
    partialsSlice_sum hf, Finset.sum_apply]


private theorem corrected_primitive (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (h₀ : 0 < r₀) (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1)
    (h : ∀ j : ↥I, BandSource (freqBall (ℓ/L) 2) (lo j) (hi j) A (Z j))
    (hjump : ∀ j : ↥I, bandPotential hd hL ((h j).integral a b) = Y j (s j))
    (l : List Axis) (x : Torus) :
    TimePrimitive (fun t => partialsSlice l (correctedPotential hd hL r₀ v a b s ω Y h t) x)
      (fun t => partialsSlice l (correctedSlope hd hL ν r₀ v a b s ω Y Z t) x) a b := by
  let H (r : ℝ) := partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x
  let K (r : ℝ) := ∑ j : ↥I, partialsSlice l (bandPotential hd hL (Z j r)) x
  have hH : IntegrableOn H (Icc a b) :=
    (prefix_distribution hd hL h₀ hv hs hY hw hw₀ l x).2.1
  have hK : IntegrableOn K (Icc a b) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact integrable_finsetSum _ fun j _ =>
      (h j).integrable_bandPotential hd hL hℓ hle l x a b
  have he := correctedSlope_ae hd hL h₀ hv hs hY ω h l x
  refine ⟨(hH.sub hK).congr he,fun t ht => ?_⟩
  have sub : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  have hP := smooth_prefixSolution hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t) ω
  rw [← integral_congr_ae (ae_mono (Measure.restrict_mono sub le_rfl) he),
    integral_sub (hH.mono_set sub) (hK.mono_set sub), correctedPotential,
    partialsSlice_add hP (shortSum_smooth hd hL a b s h t),Pi.add_apply,
    partialsSlice_shortSum hd hL hℓ hle h hjump ht,
    prefix_primitive hd hL h₀ hv hs hY hw hw₀ ht]
  abel

section Joint

variable {o q : ℤ} {B p c U : ℝ} {hc : c < 1/4} {w : Bands L ℓ} {s : ℤ → ℝ}
  {lo hi : ↥(Finset.Ico o q) → ℝ} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
  {Y : ℤ → ℝ → Slice}

theorem JointBound.primitive (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (h : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2) (lo j) (hi j) U (Z j))
    (hjump : ∀ j : ↥(Finset.Ico o q),
      bandPotential (wavelength_pos hL w) hL ((h j).integral a b) = Y j (s j))
    (T : Option ℝ) (l : List Axis) (x : Torus) :
    let hd := wavelength_pos hL w
    let r₀ := coarseRadius B (wavelength L w)
    TimePrimitive (fun t => partialsSlice l
      (correctedPotential hd hL r₀ v a b s (timeWeights T s) Y h t) x)
      (fun t => partialsSlice l
        (correctedSlope hd hL (√B)⁻¹ r₀ v a b s (timeWeights T s) Y Z t) x) a b := by
  have hd := wavelength_pos hL w
  exact corrected_primitive hd hL hℓ ((mem_retained hℓ).mp w.property)
    (hd.trans_le (coarseRadius_ge hB hd)) hv.continuous hs (R := fun _ => A * Scale.τ B)
    hy.1 (fun j _ => timeWeights_smooth T s j) (fun j _ => timeWeights_self T s j)
    h hjump l x

theorem selectedInput_jump {X : ↥(Finset.Ico o q) → Type} {G : ∀ j, X j → Residual}
    (hL : 0 < L) (hℓ : 0 < ℓ) (B : ℝ) (s : ℤ → ℝ) (k : ∀ j, X j)
    (h : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2) (lo j) (hi j) U (Z j))
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ) (w : Bands L ℓ)
    (j : ↥(Finset.Ico o q)) :
    bandPotential (wavelength_pos hL w) hL ((h j).integral a b) =
      selectedInput (dyadicInput hL ℓ B s G) k w j (s j) := by
  rw [selectedInput_apply,dyadicInput,residualInput_self]
  refine bandPotential_eq _ _ hℓ ((mem_retained hℓ).mp w.property) fun φ hφ => ?_
  exact ((h j).integral_apply a b hφ).trans (he j φ hφ)

end Joint
end CriticalNS.Damped

end Shard_DampedCancel

section Shard_CellMisfitScale

/-!
Retain the m² and m⁴ factors from the local high-pass before combining with m²⁰ from W¹,¹.
Mass truncation requires only lossRate ≤ ℓ; the stress is bounded by the common force scale times ℓ.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Radial CriticalNS.Scheme
open scoped Real ENNReal

variable {N n : ℕ} {R d d₀ A ρ M : ℝ}

@[expose] def layerForceScale : ℝ := layerForceConstant * Scale.cellLayerScale * (1+lowMass)
@[expose] def layerStressScale : ℝ := layerStressConstant * Scale.cellLayerScale^2 * lowMoment

@[expose] def cellForceScale (A : ℝ) : ℝ :=
  layerForceScale + max (Real.sqrt 3 * (1+lowMass)) (variationRate 2) * patchScale A

@[expose] def cellStressScale (A : ℝ) : ℝ :=
  layerStressScale + max lowMoment 1 * patchScale A

@[expose] def cellScale (A : ℝ) : ℝ := max (cellForceScale A) (cellStressScale A)

private theorem layerForceConstant_pos : 0 < layerForceConstant := by
  have h := Radial.cost_nonneg 1
  unfold layerForceConstant
  positivity

private theorem layerStressConstant_pos : 0 < layerStressConstant := by
  have h₁ := Radial.cost_nonneg 1
  have h₂ := Radial.cost_nonneg 2
  unfold layerStressConstant
  positivity

theorem layerForceScale_pos : 0 < layerForceScale :=
  mul_pos (mul_pos layerForceConstant_pos Scale.cellLayerScale_pos) (add_pos zero_lt_one lowMass_pos)

theorem layerStressScale_pos : 0 < layerStressScale :=
  mul_pos (mul_pos layerStressConstant_pos (sq_pos_of_pos Scale.cellLayerScale_pos)) lowMoment_pos

theorem cellScale_pos (hA : 0 ≤ A) : 0 < cellScale A := by
  have hp := patchPolynomial_nonneg
  have hf := layerForceScale_pos
  have hl := lowMass_pos
  have hcs := Scale.cellLayerScale_pos
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  unfold cellForceScale patchScale
  positivity

private theorem layerForceLoss_scale (hN : 1 ≤ N) (n : ℕ) :
    layerForceLoss n 2 4 ≤ layerForceScale * Scale.m N n ^ 2 := by
  have h := (layerForceCost_le n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (layerFactor_cell_le hN n) layerForceConstant_pos.le)
  refine (mul_le_mul_of_nonneg_right h (add_nonneg zero_le_one lowMass_pos.le)).trans_eq ?_
  unfold layerForceScale
  ring

private theorem layerStressLoss_scale (hN : 1 ≤ N) (n : ℕ) :
    layerStressLoss n 2 4 ≤ layerStressScale * Scale.m N n ^ 4 := by
  have h := (layerStressCost_le n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (layerFactor_pos n (by norm_num : (2:ℝ) < 4)).le (layerFactor_cell_le hN n) 2)
        layerStressConstant_pos.le)
  refine (mul_le_mul_of_nonneg_right h lowMoment_pos.le).trans_eq ?_
  unfold layerStressScale
  ring

theorem cellForceBound_scale (hN : 1 ≤ N) (hρ : 0 ≤ ρ) (hm : 0 ≤ M)
    (hl : lossRate d₀ (zeta n*R) ≤ 1) :
    cellForceBound n R d₀ ρ M ≤ layerForceScale * Scale.m N n ^ 2 * ρ +
      max (Real.sqrt 3 * (1+lowMass)) (variationRate 2) * M :=
  add_le_add (mul_le_mul_of_nonneg_right (layerForceLoss_scale hN n) hρ)
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (mul_le_of_le_one_right (variationRate_nonneg 2) hl)) hm)

theorem cellStressBound_scale (hN : 1 ≤ N) (hρ : 0 ≤ ρ) (hm : 0 ≤ M)
    (hd : 0 ≤ d) (hl : lossRate d₀ (zeta n*R) ≤ d) :
    cellStressBound n R d₀ d ρ M ≤ (layerStressScale * Scale.m N n ^ 4 * ρ +
      max lowMoment 1 * M) * d := by
  have hmax : max (lowMoment*d) (lossRate d₀ (zeta n*R)) ≤ max lowMoment 1 * d := by
    rw [max_mul_of_nonneg _ _ hd, one_mul]
    exact max_le_max le_rfl hl
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (layerStressLoss_scale hN n) hd) hρ)
      (mul_le_mul_of_nonneg_right hmax hm)).trans_eq ?_
  ring

theorem cellBounds_polynomial (hN : 1 ≤ N) (hρ : 0 ≤ ρ) (hm : 0 ≤ M)
    (hM : M ≤ patchScale A * Scale.m N n ^ 20 * ρ)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hl : lossRate d₀ (zeta n*R) ≤ d) :
    cellForceBound n R d₀ ρ M ≤ cellScale A * Scale.m N n ^ 20 * ρ ∧
    cellStressBound n R d₀ d ρ M ≤ cellScale A * Scale.m N n ^ 20 * ρ * d := by
  have hx : 1 ≤ Scale.m N n :=
    le_add_of_le_of_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ)) (Nat.cast_nonneg n)
  have hf := layerForceScale_pos
  have hs := layerStressScale_pos
  have hc := lowMass_pos
  have h₀ := pow_le_pow_right₀ hx (by decide : 2 ≤ 20)
  have h₁ := pow_le_pow_right₀ hx (by decide : 4 ≤ 20)
  constructor
  · refine (cellForceBound_scale hN hρ hm (hl.trans hd₁)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left (cellForceScale A) (cellStressScale A)) (by positivity : 0 ≤ Scale.m N n ^ 20)) hρ)
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hf.le) hρ)
      (mul_le_mul_of_nonneg_left hM
        (by positivity : 0 ≤ max (Real.sqrt 3 * (1+lowMass)) (variationRate 2)))).trans_eq ?_
    unfold cellForceScale
    ring
  · refine (cellStressBound_scale hN hρ hm hd hl).trans (mul_le_mul_of_nonneg_right ?_ hd)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right (cellForceScale A) (cellStressScale A)) (by positivity : 0 ≤ Scale.m N n ^ 20)) hρ)
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hs.le) hρ)
      (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ max lowMoment 1))).trans_eq ?_
    unfold cellStressScale
    ring

theorem cellBounds_depth (hN : 1 ≤ N) (hR : 1 ≤ R) (hρ : 0 ≤ ρ) {k : ℕ}
    (hk : (k:ℝ)+1 ≤ A * Scale.m N n ^ 4)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hl : lossRate d₀ (zeta n*R) ≤ d) :
    let M := layerPatchCost n k R 2 4 * ρ
    let C := cellScale A * Scale.m N n ^ 20 * ρ
    cellForceBound n R d₀ ρ M ≤ C ∧ cellStressBound n R d₀ d ρ M ≤ C * d :=
  cellBounds_polynomial hN hρ (mul_nonneg (layerPatchCost_nonneg n k
    (zero_lt_one.trans_le hR) (by norm_num : (2:ℝ) < 4)) hρ)
    (mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk) hρ) hd hd₁ hl

end CriticalNS.Fourier

end Shard_CellMisfitScale

section Shard_EventualCellMisfit

/-!
The total-wavelength cutoff and the first band for starting points can be fixed before selecting any time cell.
The same primary law applies to all pulse durations; when the original force vanishes, the empty option is taken.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Radial ChoiceSpace CriticalNS.Scheme Filter
open scoped Real ENNReal Topology

variable {d g γ p q D d₀ s R ρ P S ε : ℝ} {N n k j : ℕ} {G : Residual}

/-- A probability law satisfying the error budget simultaneously for all positive cell widths. -/
@[expose] def CellLaw (n k : ℕ) (D γ d₀ R : ℝ) (G : Residual) (P S : ℝ) : Prop :=
  ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
    (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
    (G = 0 → μ = Measure.dirac blank) ∧
    ∀ τ : ℝ, 0 < τ →
      let A := cellMisfit D γ d₀ τ G μ
      EquivariantResidual A ∧ forceNorm A ≤ ENNReal.ofReal P ∧ stressNorm D A ≤ ENNReal.ofReal S

theorem CellLaw.mono {P' S' : ℝ} (h : CellLaw n k D γ d₀ R G P S) (hp : P ≤ P') (hs : S ≤ S') :
    CellLaw n k D γ d₀ R G P' S' := by
  obtain ⟨μ,hμ,hx,hz,hm⟩ := h
  refine ⟨μ,hμ,hx,hz,?_⟩
  intro τ hτ
  obtain ⟨he,hf,ht⟩ := hm τ hτ
  exact ⟨he,hf.trans (ENNReal.ofReal_le_ofReal hp),ht.trans (ENNReal.ofReal_le_ofReal hs)⟩

theorem cell_misfit_polynomial {A : ℝ} {l : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hscale : wavelength d₀ l = wavelength D k)
    (hsmall : wavelength D k ≤ 1) (hloss : lossRate d₀ (zeta n*R) ≤ wavelength D k)
    (hg : 0 < γ) (hk : (k:ℝ)+1 ≤ A * Scale.m N n ^ 4)
    (hocc : positionBudget γ (layerPatchCost n k R 2 4 * ρ) l ≤ 1)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    let C := cellScale A * Scale.m N n ^ 20 * ρ
    CellLaw n l D γ d₀ R G C (C * wavelength D k) := by
  have h := cell_misfit_budget n k hR hD h₀ h₂ hscale hg hs ha he hρ hf ht le_rfl hocc
  obtain ⟨hp,hq⟩ := cellBounds_depth hN hR hρ hk
    (wavelength_pos (by linarith : 0 < D) k).le hsmall hloss
  exact CellLaw.mono h hp hq

/-- Any depth meeting the base-wavelength constraint can be reused across all time cells.
Here p gives the lower radius exponent and q the lower wavelength exponent; the 11th-order tail requires q < 11p. -/
theorem eventual_cell_misfit_uniform (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ)
    (hq : 0 < q) (hp : q < 11*p) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let D := 1 / Scale.L d g N n
      let r := Scale.ρ N n
      let C := cellScale (Scale.depthCost d g q) * Scale.m N n ^ 20 * r
      Scale.η (Scale.B N n) q ≤ wavelength D k → wavelength D k ≤ 1 →
      ∀ d₀ : ℝ, 1 ≤ d₀ → d₀ < 2 → ∀ l ≤ k, wavelength d₀ l = wavelength D k →
      ∀ R : ℝ, Scale.B N n ^ p ≤ R → R ≤ D/40 →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
        stressNorm D G ≤ ENNReal.ofReal r →
      ∀ s ≤ layer n R 2 / D,
        (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
        CellLaw n l D γ d₀ R G C (C * wavelength D k) := by
  have hp₀ : 0 < p := by linarith
  filter_upwards [eventually_ge_atTop (1:ℕ), Scale.eventually_m (eventually_ge_atTop (1:ℝ)),
    eventual_layer_budget (Scale.depthCost d g q) hγ zero_lt_one zero_lt_one,
    eventual_lossRate zero_lt_one hp (by linarith : q < 12*p)] with N hN hm he htail
  intro n k
  dsimp only
  intro hscale hsmall d₀ h₀ h₂ l hl heq R hr hD G hG hf ht s hs ha
  have hR := (Real.one_le_rpow (Scale.B_ge_one N n) hp₀.le).trans hr
  have hk := Scale.depth_le hd hg hq.le (hm n) hscale
  have hloss := (htail n d₀ R (zero_le_one.trans h₀) h₂.le (by simpa only [one_mul] using hr)).trans hscale
  exact cell_misfit_polynomial hN hR hD h₀ h₂ heq hsmall hloss hγ hk
    ((he n k hk R hR).2 l hl).le hs ha hG (Scale.ρ_pos N n).le hf ht

theorem eventual_cell_misfit (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / Scale.L d g N n
      let r := Scale.ρ N n
      let a := Scale.η (Scale.B N n) Scale.γ₂
      let A := Scale.depthCost d g Scale.γ₂
      let C := cellScale A * Scale.m N n ^ 20 * r
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ A * Scale.m N n ^ 4 ∧
        a ≤ wavelength D k ∧ wavelength D k < 2*a ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ R : ℝ, Scale.B N n ^ Scale.driftVelExp ≤ R → R ≤ D/40 →
        ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
          stressNorm D G ≤ ENNReal.ofReal r →
        ∀ s ≤ layer n R 2 / D,
          (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
          CellLaw n (k-j) D γ (wavelength D j) R G C (C * wavelength D k) := by
  have hq := Scale.γ₁_pos.trans Scale.γ₁_lt_γ₂
  filter_upwards [eventual_cell_misfit_uniform hd hg hγ hq
    Scale.γ₂_lt_eleven_mul_driftVelExp,
    Scale.eventual_depth hd hg hq.le, Scale.eventually_η_small hq,
    Scale.eventually_B (eventually_ge_atTop d)] with N he hdepth hη hB
  intro n
  let D := 1 / Scale.L d g N n
  have hD : 1 ≤ D := (one_le_div (Scale.L_pos hd g N n)).mpr
    ((div_le_one (Scale.B_pos N n)).mpr ((Scale.δ_le_start hd hg N n).trans (hB n)))
  obtain ⟨k,hl,hu,hk⟩ := hdepth n
  have ht : wavelength D k ≤ 1 := hu.le.trans (by linarith [hη n])
  obtain ⟨j,hj,h₀,h₂,heq,_⟩ := position_depth hD ht
  exact ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,
    he n k hl ht _ h₀ h₂ (k-j) (Nat.sub_le k j) heq⟩

private theorem eventual_cell_misfit_small (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / Scale.L d g N n
      let r := Scale.ρ N n
      let a := Scale.η (Scale.B N n) Scale.γ₂
      let A := Scale.depthCost d g Scale.γ₂
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ A * Scale.m N n ^ 4 ∧
        a ≤ wavelength D k ∧ wavelength D k < 2*a ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ R : ℝ, Scale.B N n ^ Scale.driftVelExp ≤ R → R ≤ D/40 →
        ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
          stressNorm D G ≤ ENNReal.ofReal r →
        ∀ s ≤ layer n R 2 / D,
          (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
          CellLaw n (k-j) D γ (wavelength D j) R G ε (ε * wavelength D k) := by
  filter_upwards [eventual_cell_misfit hd hg hγ,
    Scale.polynomial_ρ_small (cellScale (Scale.depthCost d g Scale.γ₂)) 20 hε] with N he hsmall
  intro n
  obtain ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,hm⟩ := he n
  refine ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,?_⟩
  intro R hr hD G hG hf ht s hs ha
  have h := (hsmall n).le
  exact (hm R hr hD G hG hf ht s hs ha).mono h
    (mul_le_mul_of_nonneg_right h (wavelength_pos (one_div_pos.mpr (Scale.L_pos hd g N n)) k).le)

end CriticalNS.Fourier

end Shard_EventualCellMisfit
