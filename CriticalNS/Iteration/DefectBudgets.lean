module

public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Correction.OrbitImpulses
public import CriticalNS.Iteration.AdvectionBands
public import CriticalNS.Iteration.AdvectionPrices
public import CriticalNS.Iteration.DampedBudgets
public import CriticalNS.Iteration.DampedTime
public import CriticalNS.Iteration.EnergySwitches
public import CriticalNS.Iteration.GlobalTraces
public import CriticalNS.Iteration.MovingLayers
public import CriticalNS.Iteration.PulseFamilies
public import CriticalNS.Iteration.WaveEquations
public import CriticalNS.Scales.Regimes
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Damped Residuals, Gate Prices, Defect Margins, and Remainder Grids

Monograph chapter `CriticalNS.Iteration.DefectBudgets` consolidating 13 topological layer sections.
-/

public section
noncomputable section

section Shard_DampedLocalResidual

/-!
# Momentum Equation After Localization

The prior residual and ideal pulses are each low-pass filtered before localization, whereas the correction error is only localized.
The advection term enters bilinearly, and the quadratic term uses the tensor square of the total field.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations CriticalNS.Scheme MeasureTheory Set
open scoped Real

variable {D R ℓ ν g : ℝ} {u v z w X Z W y : Slice} {A F G T : Residual}

namespace Fourier

@[expose] def localResidual (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hℓ : 0 < ℓ)
    (g : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hy : SmoothSlice y) (F G T : Residual) : Residual :=
  let C := gatedLayer n hR hD g
  (-C (lowResidual hℓ F)) - C (lowResidual hℓ G) + C T +
    sliceResidual D hy + advectionCommutator n hR hD hv hz hw +
    stressResidual D (smooth_outerTensor hw hw) -
    C (stressResidual D (smooth_outerTensor hz hz))

private theorem rawMomentum_box (D ν : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hZ : SmoothSlice Z) (φ : SpatialTest) :
    boxPair D φ (rawMomentum D ν v z Z) =
      boxPair D φ (Z - ν • physicalLaplace D z) +
        stressResidual D (smooth_advectiveStress hv hz) φ +
        stressResidual D (smooth_outerTensor hz hz) φ := by
  have ha := smooth_advectiveStress hv hz
  have hb := smooth_outerTensor hz hz
  have ha' : SmoothSlice (physicalDiv D (advectiveStress v z)) := ha.div.smul D⁻¹
  have hb' : SmoothSlice (physicalDiv D (outerTensor z z)) := hb.div.smul D⁻¹
  rw [rawMomentum,physicalDiv_add ha hb,
    boxPair_add D φ (hZ.sub ((smooth_physicalLaplace hz D).smul ν))
      (ha'.add hb'),boxPair_add D φ ha' hb',
    boxPair_Div D φ ha,boxPair_Div D φ hb,add_assoc]

private theorem rawMomentum_residual (D ν : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hZ : SmoothSlice Z) (hℓ : 0 < ℓ)
    (h : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v z Z) =
      -lowResidual hℓ F φ - lowResidual hℓ G φ + T φ) :
    sliceResidual D (hZ.sub ((smooth_physicalLaplace hz D).smul ν)) =
      -lowResidual hℓ F - lowResidual hℓ G + T -
        stressResidual D (smooth_advectiveStress hv hz) -
        stressResidual D (smooth_outerTensor hz hz) := by
  ext φ
  simp only [sliceResidual_apply,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.add_apply]
  rw [← h φ,rawMomentum_box D ν hv hz hZ]
  abel

private theorem linear_projected_residual (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (g : ℝ)
    (hu : SmoothSlice u) (hy : SmoothSlice y)
    (hl : X = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (fun x => g * layerCut n D R 13 17 x) u) + leray y) (φ : SpatialTest) :
    boxPair D φ X = gatedLayer n hR hD g (sliceResidual D hu) φ + sliceResidual D hy φ := by
  have hd : 0 < D := by linarith
  have ha := layerCut_smooth n hR hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num)
  have hw := unitLocal_smooth (div_pos hR hd)
    (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
    (layer_small n hR hD (by norm_num) (by norm_num)) ha
    (layerCut_outside n hR hd (by norm_num)) hu
  have hW : SmoothSlice (unitLocal (div_pos hR hd) (fun x => g * layerCut n D R 13 17 x) u) := by
    rw [unitLocal_const_mul _ ha]
    exact hw.smul g
  rw [hl,boxPair_add D φ (smooth_leray hW) (smooth_leray hy),gatedLayer_projected n hR hD g hu,
    boxPair_leray hd φ hy,sliceResidual_apply]

private theorem raw_localres (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hℓ : 0 < ℓ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hZ : SmoothSlice Z) (hW : SmoothSlice W) (hy : SmoothSlice y)
    (hg : g = 1 ∨ v = 0)
    (h : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v z Z) =
      -lowResidual hℓ F φ - lowResidual hℓ G φ + T φ)
    (hl : W - ν • physicalLaplace D w =
      leray (unitLocal (div_pos hR (by linarith : 0 < D))
        (fun x => g * layerCut n D R 13 17 x) (Z - ν • physicalLaplace D z)) + leray y)
    (φ : SpatialTest) :
    boxPair D φ (rawMomentum D ν v w W) = localResidual n hR hD hℓ g hv hz hw hy F G T φ := by
  have ht := hZ.sub ((smooth_physicalLaplace hz D).smul ν)
  rw [rawMomentum_box D ν hv hw hW,linear_projected_residual n hR hD g ht hy hl φ,
    rawMomentum_residual D ν hv hz hZ hℓ h,advection_gated n hR hD hv hz hw hg]
  simp only [localResidual,map_sub,map_add,map_neg,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearMap.add_apply]
  abel

private theorem sliceResidual_sum_of_eq {ι : Type} [Fintype ι] {Y : ι → Slice}
    (D : ℝ) (hY : ∀ i, SmoothSlice (Y i)) (hy : SmoothSlice y) (he : ∑ i, Y i = y) :
    (∑ i, sliceResidual D (hY i)) = sliceResidual D hy := by
  ext φ
  rw [LinearMap.sum_apply,sliceResidual_apply,← he,boxPair_finset D φ (fun i _ => hY i)]
  rfl

private theorem localResidual_sum {ι : Type} [Fintype ι] {Z W Y : ι → Slice}
    (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hℓ : 0 < ℓ) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (hZ : ∀ i, SmoothSlice (Z i)) (hW : ∀ i, SmoothSlice (W i)) (hY : ∀ i, SmoothSlice (Y i))
    (ez : ∑ i, Z i = z) (ew : ∑ i, W i = w) (ey : ∑ i, Y i = y) (F G T : Residual) :
    let C := gatedLayer n hR hD g
    localResidual n hR hD hℓ g hv hz hw hy F G T =
      -C (lowResidual hℓ F) - C (lowResidual hℓ G) + C T +
        (∑ i, sliceResidual D (hY i)) +
        (∑ i, advectionCommutator n hR hD hv (hZ i) (hW i)) +
        stressResidual D (smooth_outerTensor hw hw) -
        C (stressResidual D (smooth_outerTensor hz hz)) := by
  subst z w y
  rw [sliceResidual_sum_of_eq D hY hy rfl,← advectionCommutator_sum n hR hD hv hZ hW]
  rfl

end Fourier

namespace Scheme

theorem momentum_update (D ν : ℝ) (hv : SmoothSlice v) (hw : SmoothSlice w)
    (X W : Slice) :
    momentum D ν (v+w) (X+W) = momentum D ν v X + rawMomentum D ν v w W := by
  have he : outerTensor (v+w) (v+w) =
      outerTensor v v + (advectiveStress v w + outerTensor w w) := by
    ext i j x
    simp only [outerTensor,advectiveStress,Pi.add_apply,PiLp.add_apply]
    ring
  rw [momentum,momentum,rawMomentum,physicalLaplace_add hv hw,he,
    physicalDiv_add (smooth_outerTensor hv hv)
      (smoothTensor_add (smooth_advectiveStress hv hw) (smooth_outerTensor hw hw)),smul_add]
  abel

private theorem StepEquation.add_raw (h : StepEquation D ν v X A)
    (hv : SmoothSlice v) (hw : SmoothSlice w) (hX : SmoothSlice X) (hW : SmoothSlice W)
    (hr : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v w W) = T φ) :
    StepEquation D ν (v+w) (X+W) (A+T) := by
  intro φ
  rw [LinearMap.add_apply,momentum_update D ν hv hw,
    boxPair_add D φ (momentum_smooth hv hX D ν) (smooth_rawMomentum hv hw hW D ν),h φ,hr]

theorem StepEquation.localres (hold : StepEquation D ν v X A)
    (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hℓ : 0 < ℓ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w)
    (hX : SmoothSlice X) (hZ : SmoothSlice Z) (hW : SmoothSlice W) (hy : SmoothSlice y)
    (hg : g = 1 ∨ v = 0)
    (h : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v z Z) =
      -lowResidual hℓ F φ - lowResidual hℓ G φ + T φ)
    (hl : W - ν • physicalLaplace D w =
      leray (unitLocal (div_pos hR (by linarith : 0 < D))
        (fun x => g * layerCut n D R 13 17 x) (Z - ν • physicalLaplace D z)) + leray y) :
    StepEquation D ν (v+w) (X+W) (A + localResidual n hR hD hℓ g hv hz hw hy F G T) :=
  hold.add_raw hv hw hX hW (raw_localres n hR hD hℓ hv hz hw hZ hW hy hg h hl)

end Scheme
end CriticalNS

end Shard_DampedLocalResidual

section Shard_DampedGatePrice

/-!
# Two Dual Norms for the Gate Function and Projected Quadratic Term

Record force and stress separately. The absolute value of the gate function enters only linearly, with no case split needed when it vanishes.
The quadratic term requires only the square integrals of velocity and physical gradient.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Rotations CriticalNS.Scheme
open scoped ENNReal Real

variable {D R A S A' S' b ℓ P Q g : ℝ} {F G : Residual} {T : TensorField} {z : Slice}

structure DualPrice (D : ℝ) (F : Residual) (A S : ℝ) : Prop where
  force : forceNorm F ≤ ENNReal.ofReal A
  stress : stressNorm D F ≤ ENNReal.ofReal S
  force_nonneg : 0 ≤ A
  stress_nonneg : 0 ≤ S

private theorem stressNorm_smul (D c : ℝ) (G : Residual) :
    stressNorm D (c • G) = ENNReal.ofReal |c| * stressNorm D G := by
  simpa [stressNorm] using dualSize_scaled (stressTest D) G zero_lt_one c

private theorem equivariant_square (he : Equivariant z) : EquivariantTensor (outerTensor z z) := by
  intro γ
  rw [outerTensor_push,(equivariant_iff_push _).mp he γ]

namespace DualPrice

theorem of_stress (hD : 0 < D) (h : StressPrice D T S A) :
    DualPrice D (stressResidual D h.smooth) A S :=
  ⟨(h.project hD).2,(h.project hD).1,(physicalL1_nonneg hD _).trans h.div,
    (tensorMass_nonneg _ _).trans h.mass⟩

theorem add (h : DualPrice D F A S) (k : DualPrice D G A' S') :
    DualPrice D (F+G) (A+A') (S+S') :=
  ⟨dual_add h.force_nonneg k.force_nonneg h.force k.force,
    dual_add h.stress_nonneg k.stress_nonneg h.stress k.stress,
    add_nonneg h.force_nonneg k.force_nonneg,add_nonneg h.stress_nonneg k.stress_nonneg⟩

theorem sub (h : DualPrice D F A S) (k : DualPrice D G A' S') :
    DualPrice D (F-G) (A+A') (S+S') :=
  ⟨dual_sub h.force_nonneg k.force_nonneg h.force k.force,
    dual_sub h.stress_nonneg k.stress_nonneg h.stress k.stress,
    add_nonneg h.force_nonneg k.force_nonneg,add_nonneg h.stress_nonneg k.stress_nonneg⟩

theorem mono (h : DualPrice D F A S) (ha : A ≤ A') (hs : S ≤ S') :
    DualPrice D F A' S' :=
  ⟨h.force.trans (ENNReal.ofReal_le_ofReal ha),h.stress.trans (ENNReal.ofReal_le_ofReal hs),
    h.force_nonneg.trans ha,h.stress_nonneg.trans hs⟩

theorem budget (h : DualPrice D F A S) :
    forceNorm F + stressNorm D F ≤ ENNReal.ofReal (A+S) := by
  rw [ENNReal.ofReal_add h.force_nonneg h.stress_nonneg]
  exact add_le_add h.force h.stress

theorem smul (h : DualPrice D F A S) (g : ℝ) :
    DualPrice D (g • F) (|g| * A) (|g| * S) := by
  refine ⟨?_,?_,mul_nonneg (abs_nonneg g) h.force_nonneg,
    mul_nonneg (abs_nonneg g) h.stress_nonneg⟩
  · rw [forceNorm_smul,ENNReal.ofReal_mul (abs_nonneg g)]
    exact mul_le_mul_of_nonneg_left h.force (by positivity)
  rw [stressNorm_smul,ENNReal.ofReal_mul (abs_nonneg g)]
  exact mul_le_mul_of_nonneg_left h.stress (by positivity)

theorem gated (h : DualPrice D F A S) (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40)
    (he : EquivariantResidual F) (g : ℝ) :
    DualPrice D (gatedLayer n hR hr g F)
      (|g| * (layerForceCost n 13 17 * A)) (|g| * (layerStressCost n 13 17 * S)) := by
  have ha : DualPrice D (activeLayer n hR hr F)
      (layerForceCost n 13 17 * A) (layerStressCost n 13 17 * S) :=
    ⟨forceNorm_activeLayer n hR hr h.force,stressNorm_activeLayer n hR hr he h.stress,
      mul_nonneg (activeForce_pos n).le h.force_nonneg,
      mul_nonneg (activeStress_pos n).le h.stress_nonneg⟩
  exact ha.smul g

theorem gated_le (h : DualPrice D F A S) (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40)
    (he : EquivariantResidual F) (hg : |g| ≤ 1) :
    DualPrice D (gatedLayer n hR hr g F)
      (layerForceCost n 13 17 * A) (layerStressCost n 13 17 * S) :=
  (h.gated n hR hr he g).mono
    (mul_le_of_le_one_left (mul_nonneg (activeForce_pos n).le h.force_nonneg) hg)
    (mul_le_of_le_one_left (mul_nonneg (activeStress_pos n).le h.stress_nonneg) hg)

theorem square (hD : 0 < D) (hb : 0 < b) (hℓ : 0 < ℓ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hz : SmoothSlice z) (hd : divergenceX z = 0)
    (he : physicalEnergy D z ≤ squareMass b ℓ P Q)
    (hg : physicalEnergy D (spatialGradient D z) ≤ P*Q*(sqrtBandFactor 1)^2*(1/(b*ℓ^3))) :
    DualPrice D (stressResidual D (smooth_outerTensor hz hz))
      (squareForce b ℓ P Q) (squareMass b ℓ P Q) := by
  have ht : StressPrice D (outerTensor z z) (squareMass b ℓ P Q) (squareForce b ℓ P Q) := by
    refine ⟨smooth_outerTensor hz hz,(physicalEnergy_square D z).trans_le he,
      (physicalEnergy_div hD hz hd).trans ?_⟩
    have h₀ := sqrtBandFactor_pos 0
    have h₁ := sqrtBandFactor_pos 1
    unfold squareMass at he
    unfold squareForce
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (physicalEnergy_nonneg _ _),Real.sq_sqrt (physicalEnergy_nonneg _ _)]
    exact (mul_le_mul he hg (physicalEnergy_nonneg _ _) (by positivity)).trans_eq (by field_simp)
  exact of_stress hD ht

end DualPrice
end CriticalNS.Fourier

end Shard_DampedGatePrice

section Shard_DampedLocalStep

/-!
# Localized Equation for One Step

Low-frequency truncation always precedes moving localization, keeping the two cancelling sources separate.
Both the total-field identity and the bandwise commutator identity use the same time representative.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations CriticalNS.Scheme Scale MeasureTheory Set Filter
open scoped Real ENNReal NNReal

variable {D b a c q α β P Q : ℝ} {k n : ℕ} {E : ℝ → ℝ} {K : ℝ≥0}
  {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual}
  {hD : 0 < D} {U X Y : Bands D (wavelength D k) → Velocity}

private theorem Scale.gate_or_quiet {t : ℝ} (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (hv : energyTime E b a t ≤ 2 → v t = 0) :
    gateTime E b a q t = 1 ∨ v t = 0 := by
  rcases le_total (5*q) (energyTime E b a t) with ht | ht
  · exact Or.inl (switch_one hq ht)
  exact Or.inr (hv (ht.trans h₀))

namespace Damped.TimeCorrection

theorem localres (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (hX : ∀ w, BoundedPartialsOn (X w) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ w, Equivariant (physicalCurl D (U w t)))
    (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (heq : D = b/a)
    (hv : ∀ t ∈ Icc α β, SmoothSlice (v t))
    (hg : ∀ᵐ t ∂volume.restrict (Icc α β), gateTime E b a q t = 1 ∨ v t = 0) :
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    let ν := (√b)⁻¹
    let Z := totalVelocity D U
    let H := totalVelocity D X
    let W := m.projected Z
    let W' := m.projectedSlope Z H
    let hℓ := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      ∃ (hR : 0 < R t) (hL : R t ≤ D/40) (hv₀ : SmoothSlice (v t))
        (hz : SmoothSlice (Z t)) (hw : SmoothSlice (W t)) (_ : SmoothSlice (W' t))
        (hy : LinearBounds D (layer n (R t) 17 / D)
          (linearForceFactor n c K P Q * linearForceSeries b (R t) k)
          (linearStressFactor n c K P Q * linearStressSeries b (R t))
          (m.linear D ν Z t)),
        let S := localResidual n hR hL hℓ (gateTime E b a q t) hv₀ hz hw hy.smooth
          (F t) (G t) (h.residual t)
        (∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν (v t) (W t) (W' t)) = S φ) ∧
        (∀ A X₀, SmoothSlice X₀ → StepEquation D ν (v t) X₀ A →
          StepEquation D ν (v t+W t) (X₀+W' t) (A+S)) ∧
        (∀ x, HasDerivAt (fun s => W s x) (W' t x) t) := by
  subst D
  intro R m ν Z H W W' hℓ
  have hz := h.trace_total hX
  have hw := hz.projected hab m
  filter_upwards [h.linear_step hX hab he n hE hK hc hsmall hb ha hq hδ hP hQ rfl,
    h.zeq,ae_restrict_mem measurableSet_Icc,hz.slope,hw.slope,hg] with t ht h₀ hm hH hW hg'
  have h₁ := extendedRadius_floor hc hb ha hq E t
  have h₂ := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hR : 0 < R t := h₁.1.trans_le h₁.2
  have hL : R t ≤ b/a/40 := h₂.1.trans h₂.2.le
  refine ⟨hR,hL,hv t hm,hz.smooth t hm,hw.smooth t hm,hW,ht.1,?_⟩
  intro S
  have hr : ∀ φ : SpatialTest, boxPair (b/a) φ (rawMomentum (b/a) ν (v t) (W t) (W' t)) = S φ :=
    raw_localres n hR hL hℓ (hv t hm) (hz.smooth t hm) (hw.smooth t hm) hH hW ht.1.smooth
      hg' h₀ ht.2.2.1
  exact ⟨hr,fun _ _ hX hA => hA.add_raw (hv t hm) (hw.smooth t hm) hX hW hr,ht.2.2.2.2⟩

private theorem localres_sum {σ : ℝ} {R G₀ : ℝ → ℝ} {ψ : ℝ → Torus → ℝ}
    (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (hX : ∀ w, BoundedPartialsOn (X w) α β) (hab : α ≤ β)
    (m : MovingCut α β σ (relativeRadius D R) (deriv (relativeRadius D R))
      (layerGate n D 13 17 R G₀) ψ) (ν : ℝ) :
    let Z := fun w t => physicalCurl D (U w t)
    let W := fun w => m.projected (Z w)
    let A := fun w => m.linear D ν (Z w)
    let z := totalVelocity D U
    let hℓ := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      ∃ (hZ : ∀ w, SmoothSlice (Z w t)) (hW : ∀ w, SmoothSlice (W w t))
        (hA : ∀ w, SmoothSlice (A w t)),
        ∀ (hR : 0 < R t) (hL : R t ≤ D/40) (hv₀ : SmoothSlice (v t))
          (hz : SmoothSlice (z t)) (hw : SmoothSlice (m.projected z t))
          (hy : SmoothSlice (m.linear D ν z t)),
          let C := gatedLayer n hR hL (G₀ t)
          localResidual n hR hL hℓ (G₀ t) hv₀ hz hw hy (F t) (G t) (h.residual t) =
            -C (lowResidual hℓ (F t)) - C (lowResidual hℓ (G t)) + C (h.residual t) +
            (∑ w, sliceResidual D (hA w)) +
            (∑ w, advectionCommutator n hR hL hv₀ (hZ w) (hW w)) +
            stressResidual D (smooth_outerTensor hw hw) -
            C (stressResidual D (smooth_outerTensor hz hz)) := by
  intro Z W A z hℓ
  filter_upwards [h.linear_sum hX hab m ν,m.slope_outside,
    ae_restrict_mem measurableSet_Icc] with t ha hd ht
  have hZ (w) : SmoothSlice (Z w t) := (h.trace_band hX w).smooth t ht
  have hW (w) : SmoothSlice (W w t) := smooth_leray (m.smooth_input ht (hZ w))
  have hA (w) : SmoothSlice (A w t) :=
    linearInput_smooth D ν (m.pos t) (m.radius t ht) m.small (m.smooth t ht)
      hd.1 (m.support t ht) hd.2 (hZ w) _
  refine ⟨hZ,hW,hA,?_⟩
  intro hr hL hv hz hw hy
  exact localResidual_sum n hr hL hℓ _ hv hz hw hy hZ hW hA rfl
    ((h.moving_sum hX hab m).2.1 t ht).symm ha.symm _ _ _

end Damped.TimeCorrection
end CriticalNS

end Shard_DampedLocalStep

section Shard_DampedLocalPrice

/-!
# Projection Error and Two Tensor Squares in the Localized Equation

After truncation, all bands are summed before taking the tensor square, avoiding band orthogonality after localization.
The time switch enters quadratically in the new square and linearly in the old square and projection error.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Rotations Set Pulse
open scoped Real

variable {D R b ℓ g P Q : ℝ} {w z : Slice}

namespace Fourier

theorem projected_active_sum {ι : Type} [Fintype ι] {Z : ι → Slice}
    (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hr : R ≤ D/40)
    (hZ : ∀ i, SmoothSlice (Z i)) (g : ℝ) :
    g • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (∑ i, Z i)) =
      ∑ i, g • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (Z i)) := by
  have h₀ := (layer_bounds n hR hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hr (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have hχ := layerCut_smooth n hR hr (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num)
  have hc := layerCut_outside n hR hD (by norm_num : (13:ℝ) < 17)
  have hi (i) := unitLocal_smooth (div_pos hR hD) h₀ hb hχ hc (hZ i)
  rw [unitLocal_sum _ h₀ hb hχ hc _ (fun i _ => hZ i),leray_sum _ (fun i _ => hi i),
    Finset.smul_sum]

private theorem DualPrice.localized_square {W : Bands D ℓ → Slice}
    (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 1 ≤ b) (hR : 1 ≤ R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) P Q (W i))
    (hw : SmoothSlice w) (he : w = ∑ i, W i) :
    DualPrice D (stressResidual D (smooth_outerTensor hw hw))
      (squareForce b ℓ P Q) (squareMass b ℓ P Q) := by
  subst w
  obtain ⟨he,hg⟩ := local_energy_sum hD hℓ hb hR hp hq h
  have hd : divergenceX (∑ i, W i) = 0 := by
    rw [divergenceX_sum (fun i => (h i).smooth)]
    exact Finset.sum_eq_zero fun i _ => (h i).solenoidal
  exact DualPrice.square hD (zero_lt_one.trans_le hb) hℓ hp hq hw hd he hg

private theorem DualPrice.projected_square {Z : Bands D ℓ → Slice}
    (n : ℕ) (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 1 ≤ b) (hR : 1 ≤ R)
    (hr : R ≤ D/40) (hℓR : ℓ ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hw : SmoothSlice w)
    (he : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (∑ i, Z i))) :
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    DualPrice D (stressResidual D (smooth_outerTensor hw hw))
      (g^2 * squareForce b ℓ p q) (g^2 * squareMass b ℓ p q) := by
  intro p q
  have hR₀ := zero_lt_one.trans_le hR
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hp' : 0 ≤ p := loczPeakCost_nonneg hℓ (by linarith) hp h₀
  have hq' : 0 ≤ q := loczMassCost_nonneg D ℓ P hq h₀
  let W i := leray (unitLocal (div_pos hR₀ hD) (layerCut n D R 13 17) (Z i))
  have hu (i : Bands D ℓ) : LocalizedBand D R b (wavelength D i) p q (W i) := by
    simpa only [one_smul] using loczd_bands n (by norm_num : (0:ℝ) ≤ 13)
      (by norm_num : (13:ℝ) < 17) (by norm_num) hR₀ hr hℓ hℓR (zero_lt_one.trans_le hb)
      hp hq h (by norm_num : |(1:ℝ)| ≤ 1) i
  have hv (i : Bands D ℓ) :
      LocalizedBand D R b (wavelength D i) (|g| * p) (|g| * q) (g • W i) := by
    simpa only [LocalizedBand,mul_assoc] using (hu i).smul_scaled g
  rw [projected_active_sum n hD hR₀ hr (fun i => (h i).smooth)] at he
  have hc := DualPrice.localized_square hD hℓ hb hR
    (mul_nonneg (abs_nonneg g) hp') (mul_nonneg (abs_nonneg g) hq') hv hw he
  have hf : squareForce b ℓ (|g| * p) (|g| * q) = g^2 * squareForce b ℓ p q := by
    unfold squareForce
    rw [← sq_abs g]
    ring
  have hm : squareMass b ℓ (|g| * p) (|g| * q) = g^2 * squareMass b ℓ p q := by
    unfold squareMass
    rw [← sq_abs g]
    ring
  rwa [hf,hm] at hc

variable {v y : Slice} {F G T : Residual}

@[expose] def localDefect (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (g : ℝ)
    (T : Residual) (hz : SmoothSlice z) (hw : SmoothSlice w) : Residual :=
  let C := gatedLayer n hR hr g
  C T + stressResidual D (smooth_outerTensor hw hw) -
    C (stressResidual D (smooth_outerTensor hz hz))

private theorem localResidual_defect (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (F G T : Residual) :
    let C := gatedLayer n hR hr g
    localResidual n hR hr hℓ g hv hz hw hy F G T =
      -C (lowResidual hℓ F) - C (lowResidual hℓ G) +
        sliceResidual D hy + advectionCommutator n hR hr hv hz hw +
          localDefect n hR hr g T hz hw := by
  simp only [localResidual,localDefect]
  abel

end Fourier
namespace Damped.TimeCorrection

variable {α β ρ J t : ℝ} {k : ℕ} {hD : 0 < D} {v : Velocity} {F G : ℝ → Residual}
  {U X Y : Bands D (wavelength D k) → Velocity}

private theorem residual_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) :
    DualPrice D (h.residual t) (totalForcePrice D (wavelength D k) b ρ P Q J)
      (totalMassPrice D (wavelength D k) b ρ P Q J) := by
  rw [h.residual_eq ht]
  exact DualPrice.of_stress hD (h.total t ht).stress

private theorem local_prices (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hR : 1 ≤ R) (hr : R ≤ D/40)
    (hℓR : wavelength D k ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : EquivariantResidual (h.residual t)) (hz : Equivariant (totalVelocity D U t))
    (hw : SmoothSlice w)
    (hw' : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (totalVelocity D U t))) :
    let C := gatedLayer n (zero_lt_one.trans_le hR) hr g
    let ℓ := wavelength D k
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let f := layerForceCost n 13 17
    let s := layerStressCost n 13 17
    let hZ := (h.total t ht).smooth
    DualPrice D (C (h.residual t)) (|g| * (f * totalForcePrice D ℓ b ρ P Q J))
      (|g| * (s * totalMassPrice D ℓ b ρ P Q J)) ∧
    DualPrice D (C (stressResidual D (smooth_outerTensor hZ hZ)))
      (|g| * (f * squareForce b ℓ P Q)) (|g| * (s * squareMass b ℓ P Q)) ∧
    DualPrice D (stressResidual D (smooth_outerTensor hw hw))
      (g^2 * squareForce b ℓ p q) (g^2 * squareMass b ℓ p q) := by
  intro C ℓ p q f s hZ
  have hR₀ := zero_lt_one.trans_le hR
  have hB := zero_lt_one.trans_le hb
  have hℓ := wavelength_pos hD k
  have ht' := h.total t ht
  have hs := DualPrice.square hD hB hℓ hp hq hZ ht'.solenoidal ht'.energy ht'.gradient
  exact ⟨(h.residual_price ht).gated n hR₀ hr he g,
    hs.gated n hR₀ hr ((equivariant_square hz).residual hD _) g,
    DualPrice.projected_square n hD hℓ hb hR hr hℓR hp hq
      (fun i => (h.zall i ht).2) hw hw'⟩

private theorem local_defect_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hR : 1 ≤ R) (hr : R ≤ D/40)
    (hℓR : wavelength D k ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : EquivariantResidual (h.residual t)) (hz : Equivariant (totalVelocity D U t))
    (hw : SmoothSlice w)
    (hw' : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (totalVelocity D U t))) :
    let ℓ := wavelength D k
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let f := layerForceCost n 13 17
    let s := layerStressCost n 13 17
    DualPrice D (localDefect n (zero_lt_one.trans_le hR) hr g (h.residual t) (h.total t ht).smooth hw)
      (|g| * (f * totalForcePrice D ℓ b ρ P Q J) + g^2 * squareForce b ℓ p q +
        |g| * (f * squareForce b ℓ P Q))
      (|g| * (s * totalMassPrice D ℓ b ρ P Q J) + g^2 * squareMass b ℓ p q +
        |g| * (s * squareMass b ℓ P Q)) := by
  obtain ⟨hT,hz',hw₂⟩ := h.local_prices ht n hb hR hr hℓR hp hq he hz hw hw'
  exact (hT.add hw₂).sub hz'

end Damped.TimeCorrection
end CriticalNS

end Shard_DampedLocalPrice

section Shard_LayerSources

/-! Identities for the two source types under moving localization. First use the raw support and zeros of the amplitude, then decompose the filtered residual. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Radial Directions ChoiceSpace
open scoped ENNReal
variable {n : ℕ} {E : ℝ → ℝ} {D b a q c R r t g s : ℝ} {F : ℝ → Residual}

theorem LocalResidualAt.fixed {G : Residual} (h : LocalResidualAt s G)
    (hR : 0 < R) (hD : R ≤ D/40) (hs : s ≤ layer n R 13 / D) :
    gatedLayer n hR hD 1 G = G := by
  rw [gatedLayer,one_smul,activeLayer]
  exact layerLocalize_eq_of_agree n hR hD _ _ _ (h.mono hs)

theorem LocalSource.fixed (h : LocalSource n E c b a D r F)
    (ha : 0 < a) (hq : 0 < q) (hsmall : 5*q ≤ 2) :
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a q t)
      (hD : extendedRadius E c b a q t ≤ D/40),
      gatedLayer n hR hD (gateTime E b a q t) (F t) = F t := by
  filter_upwards [h.quiet,h.localAt] with t ht hl
  intro hR hD
  rcases le_or_gt (energyTime E b a t) 2 with he|he
  · rw [ht he,map_zero]
  have hg : gateTime E b a q t = 1 := switch_one hq (hsmall.trans he.le)
  have hr := extendedRadius_eq ha (by linarith : q ≤ energyTime E b a t) c
  rw [hg]
  refine hl.fixed hR hD (div_le_div_of_nonneg_right ?_ (by linarith))
  rw [← hr,← layer_zero]
  exact (layer_strict n hR (by norm_num : (0:ℝ) < 13)).le

theorem filtered_sources {F F₀ G : Residual} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (C : Residual →ₗ[ℝ] Residual) (hf : C F = F) (hg : C G = G) :
    F - C (lowResidual hℓ F₀) = C (F - lowResidual hℓ F₀) ∧
    lowResidual hℓ G - C (lowResidual hℓ G) =
      C (highResidual hℓ G) - highResidual hℓ G := by
  rw [map_sub,hf,highResidual_eq,map_sub,hg]
  exact ⟨rfl,by abel⟩

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q m l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

private theorem gridPointSource_zero {p : GridCopy J} (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (h : gridAmplitude Q d b m e G z p.1 t = 0) :
    gridPointSource D Q d b m e G z t p = 0 := by
  rw [gridPointSource,gridAmplitude_deriv_zero hb hd h,mul_zero,zero_smul]

private theorem gridPointSource_local {p : GridCopy J} :
    LocalResidualAt (flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z p.1 t)) 0)
      (projectForce (gridPointSource D Q d b m e G z t p)) := by
  intro φ ψ h
  have he : flatDist (gridCopyPos D⁻¹ (gridCenter D Q d b m e G z) t p) 0 =
      flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z p.1 t)) 0 := by
    unfold gridCopyPos
    rw [← act_zero p.2,flatDist_act,act_zero]
  rw [projectForce_apply,projectForce_apply,gridPointSource_apply,gridPointSource_apply,h _ he.le]

theorem impulseSum_fixed (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hR : 0 < R) (hD : R ≤ D/40)
    (h : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t ≠ 0 →
      g = 1 ∧ flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t)) 0 ≤ layer n R 10 / D) :
    let μ := impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t
    gatedLayer n hR hD g μ = μ := by
  have hD₀ : 0 < D := by linarith
  dsimp only
  rw [impulseSum_copies hD₀ hb hd,map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hz : gridAmplitude Q d b m e G z p.1 t = 0
  · rw [gridPointSource_zero (p := p) hb hd hz]
    have : projectForce 0 = 0 := by ext; rfl
    rw [this,map_zero]
  obtain ⟨hg,hp⟩ := h _ (copies_mem.mp hp) hz
  rw [hg]
  exact gridPointSource_local.fixed hR hD (hp.trans (div_le_div_of_nonneg_right
    ((layer_strict n hR) (by norm_num : (10:ℝ) < 13)).le hD₀.le))


end CriticalNS.Scheme

end Shard_LayerSources

section Shard_DampedDefect

/-!
# Cancellation of the Old Total-Field Square During Localization

The old square inside the projection error cancels identically against the old square subtracted in the localization formula.
The remaining stress is estimated separately on each retained band; only these terms pay the band count.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Rotations Set MeasureTheory
open scoped Real

variable {D R b ℓ g P Q ρ J t : ℝ} {w z : Slice} {v : Velocity}

namespace Fourier

theorem EquivariantResidual.sub {F G : Residual}
    (hf : EquivariantResidual F) (hg : EquivariantResidual G) :
    EquivariantResidual (F-G) := by
  intro γ
  rw [map_sub,hf γ,hg γ]

private theorem localDefect_sub (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (g : ℝ)
    (T : Residual) (hz : SmoothSlice z) (hw : SmoothSlice w) :
    localDefect n hR hr g T hz hw =
      gatedLayer n hR hr g (T - stressResidual D (smooth_outerTensor hz hz)) +
        stressResidual D (smooth_outerTensor hw hw) := by
  simp only [localDefect,map_sub]
  abel

end Fourier

namespace Damped

private theorem BandPrices.correction_sum {U Y : Bands D ℓ → Velocity}
    (h : BandPrices D ℓ b P Q J U Y t)
    (hD : 0 < D) (hb : 1 ≤ b) (hℓ : b^(-Scale.γ₂) ≤ ℓ)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b) :
    StressPrice D (∑ i, correctionStress D (radii D ℓ b i) (v t) (U i t) (Y i t))
      (Fintype.card (Bands D ℓ) * bandStressPrice b ρ P Q J)
      (Fintype.card (Bands D ℓ) * bandForcePrice b ρ P Q J) := by
  have h₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _).trans_le hℓ
  exact StressPrice.sum hD fun i => (h.potential i).stress hD hb
    (hℓ.trans ((mem_retained h₀).mp i.property)) hρ hp hq hj hv hm hd hΔ
    (h.smooth i) (h.error i).1 (h.error i).2

namespace TimeCorrection

variable {α β : ℝ} {k : ℕ} {hD : 0 < D} {F G : ℝ → Residual}
  {U X Y : Bands D (wavelength D k) → Velocity}

private theorem residual_sub_square (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β)
    (hc : SmoothTensor (∑ i, correctionStress D (radii D (wavelength D k) b i)
      (v t) (U i t) (Y i t))) :
    let hz := (h.total t ht).smooth
    h.residual t - stressResidual D (smooth_outerTensor hz hz) = stressResidual D hc := by
  intro hz
  rw [h.residual_eq ht]
  exact sub_eq_of_eq_add'
    (stressResidual_add D (smooth_outerTensor hz hz) hc)

private theorem residual_sub_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (hb : 1 ≤ b) (hℓ : b^(-Scale.γ₂) ≤ wavelength D k)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b) :
    let hz := (h.total t ht).smooth
    let N := (Fintype.card (Bands D (wavelength D k)) : ℝ)
    DualPrice D (h.residual t - stressResidual D (smooth_outerTensor hz hz))
      (N * bandForcePrice b ρ P Q J) (N * bandStressPrice b ρ P Q J) := by
  intro hz N
  have hc := (h.bands t ht).correction_sum hD hb hℓ hρ hp hq hj hv hm hd hΔ
  rw [h.residual_sub_square ht hc.smooth]
  exact DualPrice.of_stress hD hc

private theorem local_defect_cancel (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hℓ : b^(-Scale.γ₂) ≤ wavelength D k)
    (hR : 1 ≤ R) (hr : R ≤ D/40) (hℓR : wavelength D k ≤ R)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (he : EquivariantResidual (h.residual t)) (hz : Equivariant (totalVelocity D U t))
    (hw : SmoothSlice w)
    (hw' : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (totalVelocity D U t))) :
    let ℓ := wavelength D k
    let N := (Fintype.card (Bands D ℓ) : ℝ)
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let f := layerForceCost n 13 17
    let s := layerStressCost n 13 17
    DualPrice D (localDefect n (zero_lt_one.trans_le hR) hr g (h.residual t) (h.total t ht).smooth hw)
      (|g| * (f * (N * bandForcePrice b ρ P Q J)) + g^2 * squareForce b ℓ p q)
      (|g| * (s * (N * bandStressPrice b ρ P Q J)) + g^2 * squareMass b ℓ p q) := by
  intro ℓ N p q f s
  have ha := h.residual_sub_price ht hb hℓ hρ hp hq hj hv hm hd hΔ
  have hZ := (h.total t ht).smooth
  have he' := he.sub ((equivariant_square hz).residual hD (smooth_outerTensor hZ hZ))
  rw [localDefect_sub]
  exact (ha.gated n (zero_lt_one.trans_le hR) hr he' g).add
    (DualPrice.projected_square n hD (wavelength_pos hD k) hb hR hr hℓR hp hq
      (fun i => (h.zall i ht).2) hw hw')

end TimeCorrection
end Damped
end CriticalNS

end Shard_DampedDefect

section Shard_DampedDefectMargin

/-!
# Independent Margins for the Two Projection Errors

After cancelling the old square, the unlocalized part consists solely of bandwise stresses.
The worst force exponent −2/25 comes from complementary drift against the correction gradient; the stress avoids this derivative and retains −9/100.
Bands above the final wavelength contribute a single logarithm to the linear price.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart Radial Rotations Set MeasureTheory
open scoped Real

variable {D R b ℓ g ρ P Q J : ℝ}

private theorem squarePrices_nonneg (hb : 0 < b) (hℓ : 0 < ℓ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ squareForce b ℓ P Q ∧ 0 ≤ squareMass b ℓ P Q := by
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  unfold squareForce squareMass
  constructor <;> positivity

private theorem bandPrices_nonneg (hb : 0 < b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    0 ≤ bandForcePrice b ρ P Q J ∧ 0 ≤ bandStressPrice b ρ P Q J ∧ 0 ≤ bandPairPrice b ρ P Q := by
  have hc := curlPrice_nonneg hρ hp hq
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  unfold bandForcePrice bandStressPrice bandPairPrice fineDivPrice fineMassPrice
  exact ⟨by positivity,by positivity,by positivity⟩

private theorem bandForce_margin (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    bandForcePrice b ρ P Q J ≤ publicBandConstant ρ P Q J * b ^ (-Scale.forceDecay) := by
  obtain ⟨_, hs, ha⟩ := bandPrices_nonneg (zero_lt_one.trans_le hb) hρ hp hq hj
  exact (le_add_of_nonneg_right hs).trans ((le_add_of_nonneg_right ha).trans
    (bandPrice_public hb hρ hp hq hj))

private theorem bandStress_margin (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    bandStressPrice b ρ P Q J ≤ publicBandConstant ρ P Q J * b ^ (-Scale.stressDecay) := by
  have h₀ := zero_lt_one.trans_le hb
  have hc := curlPrice_nonneg hρ hp hq
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  have he : b ^ (-Scale.commutatorDecay) ≤ b ^ (-Scale.stressDecay) :=
    Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg Scale.stressDecay_le_commutatorDecay)
  have h : √2 * J + 2 * curlPrice ρ P Q + 2 * fineValue * P ≤ publicBandConstant ρ P Q J := by
    have heq : publicBandConstant ρ P Q J = (√2 * J + 2 * curlPrice ρ P Q + 2 * fineValue * P) +
        (J + (2+√2) * curlPrice ρ P Q + (2 * fineValue + fineSlope)*P) := by
      unfold publicBandConstant
      ring
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  unfold bandStressPrice fineMassPrice
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (by positivity))

@[expose] def defectForce (D ℓ b ρ P Q J : ℝ) (n : ℕ) :=
  layerForceCost n 13 17 * (Fintype.card (Bands D ℓ) * bandForcePrice b ρ P Q J) +
    squareForce b ℓ (loczPeakCost D ℓ P (layerCutCost n 13 17))
      (loczMassCost D ℓ P Q (layerCutCost n 13 17))

@[expose] def defectStress (D ℓ b ρ P Q J : ℝ) (n : ℕ) :=
  layerStressCost n 13 17 * (Fintype.card (Bands D ℓ) * bandStressPrice b ρ P Q J) +
    squareMass b ℓ (loczPeakCost D ℓ P (layerCutCost n 13 17))
      (loczMassCost D ℓ P Q (layerCutCost n 13 17))

private theorem TimeCorrection.local_defect_bound {v : Velocity} {w : Slice}
    {α β t : ℝ} {k : ℕ} {hD : 0 < D} {F G : ℝ → Residual}
    {U X Y : Bands D (wavelength D k) → Velocity}
    (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hℓ : b^(-Scale.γ₂) ≤ wavelength D k)
    (hR : 1 ≤ R) (hr : R ≤ D/40) (hℓR : wavelength D k ≤ R)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (he : EquivariantResidual (h.residual t)) (hz : Equivariant (totalVelocity D U t))
    (hw : SmoothSlice w)
    (hw' : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (totalVelocity D U t))) (hg : |g| ≤ 1) :
    DualPrice D (localDefect n (zero_lt_one.trans_le hR) hr g (h.residual t) (h.total t ht).smooth hw)
      (defectForce D (wavelength D k) b ρ P Q J n)
      (defectStress D (wavelength D k) b ρ P Q J n) := by
  have ha := h.local_defect_cancel ht n hb hℓ hR hr hℓR hρ hp hq hj hv hm hd hΔ he hz hw hw'
  have hb₀ := zero_lt_one.trans_le hb
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have h₁ := wavelength_pos hD k
  obtain ⟨hf,hs,_⟩ := bandPrices_nonneg hb₀ hρ.le hp hq hj
  obtain ⟨hwf,hws⟩ := squarePrices_nonneg hb₀ h₁
    (loczPeakCost_nonneg h₁ (wavelength_le hD.le k) hp h₀)
    (loczMassCost_nonneg D _ P hq h₀)
  have hg' : g^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hF := activeForce_pos n
  have hS := activeStress_pos n
  exact ha.mono
    (add_le_add (mul_le_of_le_one_left (by positivity) hg) (mul_le_of_le_one_left hwf hg'))
    (add_le_add (mul_le_of_le_one_left (by positivity) hg) (mul_le_of_le_one_left hws hg'))

variable {S A U W H K M N x p c : ℝ} {k r : ℕ}

theorem band_count_polynomial {L : ℝ} (hℓ : 0 < ℓ) (hr : L / ℓ ≤ D^2) (hD : 4 ≤ D)
    (hx : 1 ≤ x) (hb : 1 ≤ b) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hlog : Real.log D ≤ S * x^4) (hWU : A+U ≤ W * x^k)
    (hM : M ≤ H*A) (hN : N ≤ K * x^r * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U
    let Q := potentialOne b Scale.γ₂ A hc U
    let J := errorConstant U M N (longConstant b D A p hc T ρ)
    Fintype.card (Bands L ℓ) * publicBandConstant ρ P Q J ≤
      linearFactor S W p hc ρ H K * x^(r+k+48) := by
  have hx₀ := zero_le_one.trans hx
  have hl := zero_le_one.trans (log_ge_one hD)
  have he := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hf := bandFactor_nonneg hp hc₀ hc hρ hH K
  have hf' := bandFactor_nonneg hp hc₀ hc hρ hH (K*x^r)
  have h₀ := publicBandConstant_log hD hb hρ hA hU hp hc₀ hc hH
    (by positivity : 0 ≤ K*x^r) hM hN T
  have h₁ := mul_le_mul_of_nonneg_right (log_band_count hℓ hr hD)
    (by positivity : 0 ≤ bandFactor p hc ρ H (K*x^r) * (A+U) * Real.log D ^ 11)
  have h₂ := bandFactor_grow hp hc₀ hc hρ hH (one_le_pow₀ (n := r) hx) (le_refl (K*x^r))
  refine ((mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)).trans h₁).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4/Real.log 2)) hWU
    (by positivity) (by positivity)) (pow_le_pow_left₀ hl hlog 12)
    (by positivity) (by positivity)).trans_eq ?_)
  · ring
  unfold linearFactor
  rw [mul_pow,← pow_mul]
  ring

end CriticalNS.Damped

end Shard_DampedDefectMargin

section Shard_DampedDefectScale

/-!
# Polynomial Losses for the Localization Error

Each truncation and projection adds degree 10 in both peak and total mass.
When the gate acts on the test, the force increases by degree 2 and the stress by degree 4.
The old square, bandwise remainder, and new square are recorded separately.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Damped CriticalNS.Fourier Radial
open scoped Real

variable {N n i j r : ℕ} {D ℓ b ρ P Q J A X Y C : ℝ}

private theorem square_polynomial {x : ℝ} (hb : 0 < b) (hℓ : b^(-γ₂) ≤ ℓ)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hc : P*Q ≤ C * x^j) :
    squareForce b ℓ P Q ≤ C * sqrtBandFactor 0 * sqrtBandFactor 1 * x ^ j * b ^ (-squareForceDecay) ∧
    squareMass b ℓ P Q ≤ C * (sqrtBandFactor 0) ^ 2 * x ^ j * b ^ (-squareMassDecay) := by
  have hf := sqrtBandFactor_pos 0
  have hs := sqrtBandFactor_pos 1
  constructor
  · refine (squareForce_margin hb hℓ hp hq).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hf.le) hs.le) (by positivity)).trans_eq (by ring)
  refine (squareMass_margin hb hℓ hp hq).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    (by positivity)).trans_eq (by ring)

private theorem gated_polynomial {F S B₀ B₁ θ η₀ : ℝ} (hN : 2 ≤ N)
    (hf : 0 ≤ F) (hs : 0 ≤ S)
    (hF : F ≤ B₀ * m N n ^ j * b^θ) (hS : S ≤ B₁ * m N n ^ j * b^η₀) :
    layerForceCost n 13 17 * F ≤ activeForceBase * B₀ * m N n ^ (j+2) * b^θ ∧
    layerStressCost n 13 17 * S ≤ activeStressBase * B₁ * m N n ^ (j+4) * b^η₀ := by
  have h₀ := activeForceBase_nonneg
  have h₁ := activeStressBase_nonneg
  constructor
  · refine (mul_le_mul (activeForce_scale hN n) hF hf (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  refine (mul_le_mul (activeStress_scale hN n) hS hs (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

private theorem gated_square_polynomial (hN : 2 ≤ N)
    (hb : 0 < b) (hℓ : b^(-γ₂) ≤ ℓ) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hc : P*Q ≤ C * m N n ^ j) :
    layerForceCost n 13 17 * squareForce b ℓ P Q ≤
      activeForceBase * (C * sqrtBandFactor 0 * sqrtBandFactor 1) * m N n ^ (j + 2) * b ^ (-squareForceDecay) ∧
    layerStressCost n 13 17 * squareMass b ℓ P Q ≤
      activeStressBase * (C * (sqrtBandFactor 0) ^ 2) * m N n ^ (j + 4) * b ^ (-squareMassDecay) := by
  obtain ⟨hf,hs⟩ := squarePrices_nonneg hb ((Real.rpow_pos_of_pos hb _).trans_le hℓ) hp hq
  obtain ⟨hF,hS⟩ := square_polynomial hb hℓ hp hq hc
  exact gated_polynomial hN hf hs hF hS

private theorem gated_band_polynomial (hN : 2 ≤ N)
    (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hc : Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J ≤ C * m N n ^ j) :
    let I := (Fintype.card (Bands D ℓ) : ℝ)
    layerForceCost n 13 17 * (I * bandForcePrice b ρ P Q J) ≤
      activeForceBase * C * m N n ^ (j + 2) * b ^ (-forceDecay) ∧
    layerStressCost n 13 17 * (I * bandStressPrice b ρ P Q J) ≤
      activeStressBase * C * m N n ^ (j + 4) * b ^ (-stressDecay) := by
  intro I
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨hf,hs,_⟩ := bandPrices_nonneg hb' hρ hp hq hj
  have hI : 0 ≤ I := Nat.cast_nonneg _
  apply gated_polynomial hN (mul_nonneg hI hf) (mul_nonneg hI hs)
  · refine (mul_le_mul_of_nonneg_left (bandForce_margin hb hρ hp hq hj) hI).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (mul_le_mul_of_nonneg_left (bandStress_margin hb hρ hp hq hj) hI).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem gated_total_polynomial (hN : 2 ≤ N)
    (hb : 1 ≤ b) (hℓ : b^(-γ₂) ≤ ℓ) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (ha : P*Q ≤ A * m N n ^ i)
    (hc : Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J ≤ C * m N n ^ j) :
    layerForceCost n 13 17 * totalForcePrice D ℓ b ρ P Q J ≤
      activeForceBase * (A * sqrtBandFactor 0 * sqrtBandFactor 1) * m N n ^ (i + 2) * b ^ (-squareForceDecay) +
      activeForceBase * C * m N n ^ (j + 2) * b ^ (-forceDecay) ∧
    layerStressCost n 13 17 * totalMassPrice D ℓ b ρ P Q J ≤
      activeStressBase * (A * (sqrtBandFactor 0) ^ 2) * m N n ^ (i + 4) * b ^ (-squareMassDecay) +
      activeStressBase * C * m N n ^ (j + 4) * b ^ (-stressDecay) := by
  obtain ⟨hf,hs⟩ := gated_square_polynomial hN (zero_lt_one.trans_le hb) hℓ hp hq ha
  obtain ⟨hF,hS⟩ := gated_band_polynomial hN hb hρ hp hq hj hc
  simp only [totalForcePrice,totalMassPrice,mul_add]
  exact ⟨add_le_add hf hF,add_le_add hs hS⟩

@[expose] def projectedProduct (A X Y : ℝ) :=
  (loczPeakBase * A * Scale.refLayerScale^3 * X) * (loczMassBase * A * Scale.refLayerScale^3 * Y)

private theorem projectedProduct_nonneg (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ projectedProduct A X Y := by
  have ht := loczPeakBase_nonneg
  have hm := loczMassBase_nonneg
  have hrs := Scale.refLayerScale_pos
  unfold projectedProduct
  positivity

private theorem projected_product_polynomial (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : 0 ≤ A) (hdepth : lerayDepth D ℓ ≤ A * m N n ^ 4)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : 0 ≤ X)
    (hP : P ≤ X * m N n ^ i) (hQ : max Q (π*4/3*P) ≤ Y * m N n ^ j) :
    loczPeakCost D ℓ P (layerCutCost n 13 17) * loczMassCost D ℓ P Q (layerCutCost n 13 17) ≤
      projectedProduct A X Y * m N n ^ (i+j+20) := by
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have ht := loczPeakBase_nonneg
  have hm := loczMassBase_nonneg
  have hrs := Scale.refLayerScale_pos
  have hx := m_nonneg N n
  have hh := (loczPeakCost_scale hN hℓ hℓD hdepth hp).trans
    (mul_le_mul_of_nonneg_left hP (by positivity))
  have hi := (loczMassCost_scale hN hℓ hℓD hdepth P hq).trans
    (mul_le_mul_of_nonneg_left hQ (by positivity))
  refine (mul_le_mul hh hi (loczMassCost_nonneg D ℓ P hq h₀) (by positivity)).trans_eq ?_
  rw [projectedProduct,pow_add,pow_add]
  ring

private theorem projected_square_polynomial (hN : 2 ≤ N) (hb : 0 < b)
    (hℓ : b^(-γ₂) ≤ ℓ) (hℓD : ℓ ≤ D)
    (hA : 0 ≤ A) (hdepth : lerayDepth D ℓ ≤ A * m N n ^ 4)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : 0 ≤ X)
    (hP : P ≤ X * m N n ^ i) (hQ : max Q (π*4/3*P) ≤ Y * m N n ^ j) :
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let Z := projectedProduct A X Y
    squareForce b ℓ p q ≤ Z * sqrtBandFactor 0 * sqrtBandFactor 1 * m N n ^ (i + j + 20) * b ^ (-squareForceDecay) ∧
    squareMass b ℓ p q ≤ Z * (sqrtBandFactor 0) ^ 2 * m N n ^ (i + j + 20) * b ^ (-squareMassDecay) := by
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hl := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  exact square_polynomial hb hℓ (loczPeakCost_nonneg hl hℓD hp h₀)
    (loczMassCost_nonneg D ℓ P hq h₀)
    (projected_product_polynomial hN hl hℓD hA hdepth hp hq hX hP hQ)
private theorem defect_polynomial (hN : 2 ≤ N) (hb : 1 ≤ b)
    (hℓ : b^(-γ₂) ≤ ℓ) (hℓD : ℓ ≤ D)
    (hA : 0 ≤ A) (hdepth : lerayDepth D ℓ ≤ A * m N n ^ 4)
    (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) (hX : 0 ≤ X)
    (hP : P ≤ X * m N n ^ (j+44)) (hQ : Q ≤ Y * m N n ^ j)
    (hc : Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J ≤ C * m N n ^ (r+j+48)) :
    let Z := projectedProduct A X (max Y (π*4/3*X))
    defectForce D ℓ b ρ P Q J n ≤
      activeForceBase * C * m N n ^ (r + j + 50) * b ^ (-forceDecay) +
      Z * sqrtBandFactor 0 * sqrtBandFactor 1 * m N n ^ (2 * j + 108) * b ^ (-squareForceDecay) ∧
    defectStress D ℓ b ρ P Q J n ≤
      activeStressBase * C * m N n ^ (r + j + 52) * b ^ (-stressDecay) +
      Z * (sqrtBandFactor 0) ^ 2 * m N n ^ (2 * j + 108) * b ^ (-squareMassDecay) := by
  have hm := adv_m_ge_one hN n
  have hx := zero_le_one.trans hm
  obtain ⟨h₀,h₁⟩ := gated_band_polynomial hN hb hρ hp hq hj hc
  have hq' : max Q (π*4/3*P) ≤ max Y (π*4/3*X) * m N n ^ (j+44) := by
    have h₃ : 0 ≤ max Y (π*4/3*X) := le_max_of_le_right (by positivity)
    refine max_le (hQ.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hm
      (Nat.le_add_right _ _)) (by positivity) h₃)) ?_
    exact (mul_le_mul_of_nonneg_left hP (by positivity : (0:ℝ) ≤ π*4/3)).trans
      ((mul_assoc _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  obtain ⟨h₂,h₃⟩ := projected_square_polynomial hN (zero_lt_one.trans_le hb)
    hℓ hℓD hA hdepth hp hq hX hP hq'
  rw [show j+44+(j+44)+20 = 2*j+108 by omega] at h₂ h₃
  exact ⟨add_le_add h₀ h₂,add_le_add h₁ h₃⟩

end CriticalNS.Scale

end Shard_DampedDefectScale

section Shard_DampedLocalSource

/-!
# Separating the Two Main Sources of the Localized Equation

Low-pass filtering always remains inside the gate. The full prior source A may differ from the F actually used for correction.
The advection commutator is summed over bands first and vanishes in quiet regions without taking an advection price at small radii.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set
open scoped Real ENNReal

variable {D R b ℓ C g P Q : ℝ} {z w y : Slice}

namespace Fourier

variable {v : Slice}

@[expose] def localRemainder (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (T : Residual) : Residual :=
  sliceResidual D hy + advectionCommutator n hR hr hv hz hw + localDefect n hR hr g T hz hw

theorem localResidual_source (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (A F G T : Residual) :
    let C := gatedLayer n hR hr g
    A + localResidual n hR hr hℓ g hv hz hw hy F G T + lowResidual hℓ G =
      (A - C (lowResidual hℓ F)) + (lowResidual hℓ G - C (lowResidual hℓ G)) +
        localRemainder n hR hr g hv hz hw hy T := by
  intro C
  rw [localResidual_defect]
  unfold localRemainder C
  abel

theorem DualPrice.zero (D : ℝ) : DualPrice D 0 0 0 := by
  refine ⟨?_,?_,le_rfl,le_rfl⟩ <;> simp [forceNorm,stressNorm,dualSize]

theorem LinearBounds.dual {s A T : ℝ} (h : LinearBounds D s A T y)
    (hD : 0 < D) (ht : 0 ≤ T) : DualPrice D (sliceResidual D h.smooth) A T :=
  ⟨h.force hD,h.stress,(physicalL1_nonneg hD _).trans h.mass,ht⟩

private theorem advectionCommutator_quiet (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (h : v = 0) :
    advectionCommutator n hR hr hv hz hw = 0 := by
  have hD : 0 < D := by linarith
  rw [advectionCommutator,advectiveResidual_zero hD hv hw h,advectiveResidual_zero hD hv hz h,
    map_zero,sub_zero]

@[expose] def activeAdvPrice (n : ℕ) (D ℓ b R C P Q : ℝ) :=
  let K := layerCutCost n 13 17
  let p := loczPeakCost D ℓ P K
  let q := loczMassCost D ℓ P Q K
  advCost b R (advInnerCost n C Q) (advOuterCost n C Q q) (advLargeCost n D R P p)

private theorem activeAdvPrice_nonneg (n : ℕ) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hb : 0 < b) (hR : 0 < R) (hr : R ≤ D) (C : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ activeAdvPrice n D ℓ b R C P Q := by
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hf := advFactor_nonneg hb hR (advInnerCost_nonneg n C hq)
    (advOuterCost_nonneg n C hq (loczMassCost_nonneg D ℓ P hq h₀))
    (advLargeCost_nonneg n hR hr hp (loczPeakCost_nonneg hℓ hℓD hp h₀))
  exact mul_nonneg hf (by positivity)

theorem AdvectionBase.total {Z : Bands D ℓ → Slice} {n : ℕ} (V : AdvectionBase n D R b C v)
    (hb : 1 ≤ b) (hx : 2*√b ≤ R) (hR : 0 < R) (hr : R ≤ D/40)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hev : Equivariant v) (hez : ∀ i, Equivariant (Z i))
    (hz : SmoothSlice (∑ i, Z i)) (hw : SmoothSlice w)
    (hw' : w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (∑ i, Z i))) :
    let A := activeAdvPrice n D ℓ b R C P Q
    DualPrice D (advectionCommutator n hR hr V.smooth hz hw) A A := by
  intro A
  have hD : 0 < D := by linarith
  have hb₀ := zero_lt_one.trans_le hb
  have hRD : R ≤ D := by linarith
  have hℓD := hℓR.trans hRD
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  let W i := leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (Z i))
  have hu (i : Bands D ℓ) : LocalizedBand D R b (wavelength D i)
      (loczPeakCost D ℓ P (layerCutCost n 13 17)) (loczMassCost D ℓ P Q (layerCutCost n 13 17))
      (W i) := by
    simpa only [one_smul] using loczd_bands n (by norm_num : (0:ℝ) ≤ 13)
      (by norm_num : (13:ℝ) < 17) (by norm_num) hR hr hℓ hℓR hb₀ hp hq h
      (by norm_num : |(1:ℝ)| ≤ 1) i
  have he : w = ∑ i, W i := hw'.trans (by
    simpa only [one_smul] using projected_active_sum n hD hR hr (fun i => (h i).smooth) 1)
  have ha := V.sum hb hx hR hr hp hq (loczPeakCost_nonneg hℓ hℓD hp h₀)
    (loczMassCost_nonneg D ℓ P hq h₀) h hu hev hez (fun _ => rfl)
  have hn := activeAdvPrice_nonneg n hℓ hℓD hb₀ hR hRD C hp hq
  clear hw'
  subst w
  rw [advectionCommutator_sum n hR hr V.smooth (fun i => (h i).smooth) (fun i => (hu i).smooth)]
  exact ⟨ha.1,ha.2,hn,hn⟩

end Fourier
end CriticalNS

end Shard_DampedLocalSource

section Shard_DampedDefectGrid

/-!
# Local Error on the Realized Time Grid

Two strict exponent margins and an arbitrarily small prefactor may be specified freely.
There is no extra degree without time truncation, while time truncation incurs an additional log B in the bandwise sum.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open CriticalNS.Fourier Damped CriticalNS.Scheme Set Filter
open scoped Real

variable {A X Y C θ η₀ ε : ℝ}

private theorem eventually_defect_bound (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε) (j r : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ D ℓ ρ P₀ Q₀ J : ℝ,
      let b := pace.B N n
      η b γ₂ ≤ ℓ → ℓ ≤ D → lerayDepth D ℓ ≤ A * m N n ^ 4 →
      0 ≤ ρ → 0 ≤ P₀ → 0 ≤ Q₀ → 0 ≤ J →
      P₀ ≤ X * m N n ^ (j+44) → Q₀ ≤ Y * m N n ^ j →
      Fintype.card (Bands D ℓ) * publicBandConstant ρ P₀ Q₀ J ≤ C * m N n ^ (r+j+48) →
      defectForce D ℓ b ρ P₀ Q₀ J n < ε * b^(-θ) ∧
      defectStress D ℓ b ρ P₀ Q₀ J n < ε * b^(-η₀) := by
  let Z := projectedProduct A X (max Y (π*4/3*X))
  have hZ : 0 ≤ Z := projectedProduct_nonneg hA hX (le_max_of_le_left hY)
  have hf := mul_nonneg activeForceBase_nonneg hC
  have hs := mul_nonneg activeStressBase_nonneg hC
  have hw := mul_nonneg (mul_nonneg hZ (sqrtBandFactor_pos 0).le) (sqrtBandFactor_pos 1).le
  have hm := mul_nonneg hZ (sq_nonneg (sqrtBandFactor 0))
  have hθ' : θ < squareForceDecay := hθ.trans forceDecay_lt_squareForceDecay
  have hη' : η₀ < squareMassDecay := hη.trans stressDecay_lt_squareMassDecay
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_polynomial_decay (pace := pace) hθ hf (half_pos hε) (r+j+50),
    eventually_polynomial_decay (pace := pace) hη hs (half_pos hε) (r+j+52),
    eventually_polynomial_decay (pace := pace) hθ' hw (half_pos hε) (2*j+108),
    eventually_polynomial_decay (pace := pace) hη' hm (half_pos hε) (2*j+108)] with N hN h₀ h₁ h₂ h₃
  intro n D ℓ ρ P₀ Q₀ J b hℓ hℓD hdepth hρ hp hq hj hP hQ hc
  obtain ⟨hF,hS⟩ := defect_polynomial hN (pace.B_ge_one N n) hℓ hℓD hA hdepth hρ hp hq hj hX hP hQ hc
  have h₄ := add_lt_add (h₀ n) (h₂ n)
  have h₅ := add_lt_add (h₁ n) (h₃ n)
  rw [← add_mul,add_halves] at h₄ h₅
  exact ⟨hF.trans_lt h₄,hS.trans_lt h₅⟩

variable {T d g W p c ρ H K : ℝ}

private theorem eventual_defect (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε)
    (hρ : 0 < ρ) (hW : 0 ≤ W) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (j r : ℕ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ A U M V : ℝ, ∀ T₀ : Option ℝ,
      let b := pace.B N n
      let D := 1/pace.L d g N n
      let ℓ := D/2^k
      let S := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop S A p hc T₀ U
      let Q₀ := potentialOne b γ₂ A hc U
      let J := errorConstant U M V (longConstant b S A p hc T₀ ρ)
      η b γ₂ ≤ ℓ → 0 ≤ A → 0 ≤ U → A+U ≤ W * m N n ^ j →
      0 ≤ M → M ≤ H*A → V ≤ K * m N n ^ r * A * Real.log S ^ 11 →
      defectForce D ℓ b ρ P₀ Q₀ J n < ε * b^(-θ) ∧
      defectStress D ℓ b ρ P₀ Q₀ J n < ε * b^(-η₀) := by
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have ha := (depthCost_pos d hg hγ).le
  have hx : 0 ≤ topScale T d g W p hc := mul_nonneg (mul_nonneg (topFactor_nonneg p hc) hW)
    (pow_nonneg (selectionScale_pos T d hg).le _)
  have hy : 0 ≤ oneScale W hc := mul_nonneg (oneFactor_nonneg hc) hW
  have hz := linearFactor_nonneg (selectionScale T d g) hW hp hc₀ hc hρ.le hH K
  filter_upwards [eventually_defect_bound (pace := pace) ha hx hy hz hθ hη hε j r,
    eventual_time_coefficients (pace := pace) hT hd hg hW hp hc₀ hc j,
    eventually_log_selection (pace := pace) hT hd hg,eventually_ge_atTop (2:ℕ)] with N h hu hl hN
  intro n k A U M V T₀ b D ℓ S P₀ Q₀ J hℓ hA hU hWU hm hM hV
  have hb := pace.B_pos N n
  have hm₁ := adv_m_ge_one hN n
  have hD : 0 < D := one_div_pos.mpr (pace.L_pos hd _ _ _)
  have hℓ' := (η_pos hb γ₂).trans_le hℓ
  have hS : 4 ≤ S ∧ _ := selectionP_bounds hb.le hD hℓ'
    (timeCells (T/spacing b (pace.δ d g N n))).card
  have hB := pace.B_ge_one N n
  have hj : 0 ≤ J := errorConstant_nonneg hU hm (longConstant_nonneg hB hA hp hc₀ hc hρ S T₀) V
  have hpq := hu n ℓ A U T₀ hℓ hA hU hWU
  exact h n D ℓ ρ P₀ Q₀ J hℓ (wavelength_le hD.le k)
    (lerayDepth_step (pace := pace) hd hg hγ hm₁ hℓ) hρ.le (potentialTop_nonneg S hA hp hc T₀ hU)
    (potentialOne_nonneg hb γ₂ hA hc₀ hc hU) hj hpq.1 hpq.2.1
    (band_count_polynomial hℓ' hS.2.2 hS.1 hm₁ hB hρ.le hA hU hW hp hc₀ hc hH hK
      (hl n ℓ hℓ) hWU hM hV T₀)

end CriticalNS.Scale
namespace CriticalNS.Scheme

open CriticalNS.Fourier Damped Scale Set Filter
open scoped Real

variable {T d g U₀ M₀ p c ρ C θ η₀ ε : ℝ}

private theorem eventual_defect_uncut (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε)
    (hρ : 0 < ρ) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M : ℝ,
      let b := pace.B N n
      let D := 1/pace.L d g N n
      let ℓ := D/2^k
      let S := gridSelection pace T d g N n ℓ
      let A := 2*orbitBudget U
      let Z := M+rawBudget U
      let P₀ := potentialTop S A p hc none Z
      let Q₀ := potentialOne b γ₂ A hc Z
      let J := errorConstant Z 0 0 (longConstant b S A p hc none ρ)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      defectForce D ℓ b ρ P₀ Q₀ J n < ε * b^(-θ) ∧
      defectStress D ℓ b ρ P₀ Q₀ J n < ε * b^(-η₀) := by
  filter_upwards [eventual_defect (pace := pace) hT hd hg hθ hη hε hρ (timeInputCost_nonneg hu hm)
    hp hc₀ hc le_rfl le_rfl (max i j) 0,eventually_ge_atTop (2:ℕ)] with N h hN
  intro n k U M b D ℓ S A Z P₀ Q₀ J hℓ hU hM h₁ h₂
  exact h n k A Z 0 0 none hℓ (mul_nonneg zero_le_two (orbitBudget_nonneg hU))
    (add_nonneg hM (rawBudget_nonneg hU))
    (timeInput_polynomial (adv_m_ge_one hN n) hU hu hm h₁ h₂) le_rfl (by simp) (by simp)

end CriticalNS.Scheme

end Shard_DampedDefectGrid

section Shard_DampedRemainder

/-!
# Pointwise-in-Time Bounds for Remainders of the Localized Equation

A nonzero prior velocity can occur only when the normalized energy exceeds 2, where the gate equals 1
and the extended radius equals the actual radius. At all other times the advection term vanishes identically,
while the linear term retains derivatives of the gate.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Rotations Scale MeasureTheory Set
open scoped Real

variable {D b a c q P Q K ρ J α β t : ℝ} {E : ℝ → ℝ} {n k : ℕ}

namespace Scale

@[expose] def localAdvPrice (n : ℕ) (E : ℝ → ℝ) (c b a D ℓ P Q t : ℝ) :=
  if 2 < energyTime E b a t then
    activeAdvPrice n D ℓ b (shellRadius E c b a t) (√(supEnergy E)/c) P Q
  else 0

@[expose] def remainderForce (n k : ℕ) (E : ℝ → ℝ) (c b a D q K ρ P Q J t : ℝ) :=
  let R := extendedRadius E c b a q t
  let ℓ := wavelength D k
  linearForceFactor n c K P Q * linearForceSeries b R k +
    localAdvPrice n E c b a D ℓ P Q t + defectForce D ℓ b ρ P Q J n

@[expose] def remainderStress (n k : ℕ) (E : ℝ → ℝ) (c b a D q K ρ P Q J t : ℝ) :=
  let R := extendedRadius E c b a q t
  let ℓ := wavelength D k
  linearStressFactor n c K P Q * linearStressSeries b R +
    localAdvPrice n E c b a D ℓ P Q t + defectStress D ℓ b ρ P Q J n

theorem active_gate_radius (ha : 0 < a) (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (ht : 2 ≤ energyTime E b a t) (c : ℝ) :
    gateTime E b a q t = 1 ∧ extendedRadius E c b a q t = shellRadius E c b a t := by
  have hg : gateTime E b a q t = 1 := switch_one hq (h₀.trans ht)
  exact ⟨hg,(gateTime_on ha hq (hg.trans_ne one_ne_zero) c).2⟩

end Scale

namespace Damped.TimeCorrection

variable {v : Velocity} {w y : Slice}
  {hD : 0 < D} {F G : ℝ → Residual} {U X Y : Bands D (wavelength D k) → Velocity}

private theorem advection_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hb : 1 ≤ b) (ha : 0 < a) (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (hR : 0 < extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D/40)
    (hℓR : wavelength D k ≤ extendedRadius E c b a q t)
    (hx : 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hω : ∀ x, beta n * shellRadius E c b a t / D < flatDist x 0 → curlX (v t) x = 0)
    (he : physicalEnergy D (v t) ≤ energyTime E b a t)
    (hquiet : energyTime E b a t ≤ 2 → v t = 0)
    (hev : Equivariant (v t)) (hez : ∀ i, Equivariant (physicalCurl D (U i t)))
    (hw : SmoothSlice w)
    (hw' : w = gateTime E b a q t • leray (unitLocal (div_pos hR hD)
      (layerCut n D (extendedRadius E c b a q t) 13 17) (totalVelocity D U t))) :
    let A := localAdvPrice n E c b a D (wavelength D k) P Q t
    DualPrice D (advectionCommutator n hR hr hv (h.total t ht).smooth hw) A A := by
  dsimp only [localAdvPrice]
  by_cases ht' : 2 < energyTime E b a t
  · obtain ⟨hg,hs⟩ := active_gate_radius ha hq h₀ ht'.le c
    have V := advectionBase_of_shell n hR hr (zero_lt_one.trans_le hb) hE hc hv hm hd
      (by rw [hs]; exact hω) ((physicalL1_laplace hD _).trans_le hΔ) he hs
    rw [hg,one_smul] at hw'
    rw [ite_eq_left ht',← hs]
    exact V.total hb ((hx ht'.le).trans_eq hs.symm) hR hr (wavelength_pos hD k)
      hℓR hP hQ (fun i => (h.zall i ht).2) hev hez (h.total t ht).smooth hw hw'
  rw [ite_eq_right ht',advectionCommutator_quiet n hR hr hv _ hw (hquiet (le_of_not_gt ht'))]
  exact DualPrice.zero D

private theorem local_remainder_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hb : 1 ≤ b) (ha : 0 < a) (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (hℓ : η b γ₂ ≤ wavelength D k)
    (hR : 1 ≤ extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D/40)
    (hℓR : wavelength D k ≤ extendedRadius E c b a q t)
    (hx : 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hω : ∀ x, beta n * shellRadius E c b a t / D < flatDist x 0 → curlX (v t) x = 0)
    (he : physicalEnergy D (v t) ≤ energyTime E b a t)
    (hquiet : energyTime E b a t ≤ 2 → v t = 0)
    (hev : Equivariant (v t)) (hez : ∀ i, Equivariant (physicalCurl D (U i t)))
    (heT : EquivariantResidual (h.residual t))
    (hw : SmoothSlice w)
    (hw' : w = gateTime E b a q t • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D (extendedRadius E c b a q t) 13 17) (totalVelocity D U t)))
    {s : ℝ} (hy : LinearBounds D s
      (linearForceFactor n c K P Q * linearForceSeries b (extendedRadius E c b a q t) k)
      (linearStressFactor n c K P Q * linearStressSeries b (extendedRadius E c b a q t)) y) :
    DualPrice D (localRemainder n (zero_lt_one.trans_le hR) hr (gateTime E b a q t)
      hv (h.total t ht).smooth hw hy.smooth (h.residual t))
      (remainderForce n k E c b a D q K ρ P Q J t)
      (remainderStress n k E c b a D q K ρ P Q J t) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hc₀ := h.advection_price ht n hE hc hb ha hq h₀ hR₀ hr hℓR hx hP hQ
    hv hm hd hΔ hω he hquiet hev hez hw hw'
  have hc₁ := h.local_defect_bound ht n hb hℓ hR hr hℓR hρ hP hQ hJ hv hm hd hΔ heT
    (equivariant_sum hez) hw hw' (gateTime_abs E b a q t)
  have hc₂ := hy.dual hD (mul_nonneg (linearStressFactor_nonneg n c P hK hQ)
    (linearStressSeries_nonneg (zero_lt_one.trans_le hb) hR₀))
  exact (hc₂.add hc₀).add hc₁

end Damped.TimeCorrection
end CriticalNS

end Shard_DampedRemainder

section Shard_DampedInputResidual

/-!
# Deriving the Localized Equation from Physical Induction Hypotheses

The prior velocity is Leray-projected before rescaling units. Quiet region, vorticity support, and energy hold at all times.
The time derivative, localized equation, and both error bounds share a single full-measure set.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set Filter
open scoped Real NNReal

variable {D l b a c q α β t : ℝ} {n k : ℕ} {E : ℝ → ℝ}

theorem Scale.moving_projected_at (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (α β : ℝ) {Z : Velocity}
    (hz : SmoothSlice (Z t)) (hR : 0 < extendedRadius E c b a q t)
    (hD : 0 < D) (heq : D = b/a) :
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    m.projected Z t = gateTime E b a q t •
      leray (unitLocal (div_pos hR hD) (layerCut n D (R t) 13 17) (Z t)) := by
  subst D
  exact moving_projected n hE hc hsmall hb ha hq hδ α β hz

namespace Scheme

variable {W H : Velocity} {r : ℝ} {A : ℝ → Residual}

theorem LocatedInput.rescaled_quiet (h : LocatedInput n E c a W H)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) (ht : energyTime E b a t ≤ 2) :
    rescaledVelocity b l (projectVelocity W) t = 0 := by
  subst a
  rw [rescaledVelocity,projectVelocity,h.quiet _ ((quiet_physical hb hl _ _ _).mp ht),
    leray_null,smul_zero]

theorem LocatedInput.rescaled_curl (h : LocatedInput n E c a W H)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) (x : Torus)
    (hx : beta n * shellRadius E c b a t / (1/l) < flatDist x 0) :
    curlX (rescaledVelocity b l (projectVelocity W) t) x = 0 := by
  subst a
  rw [rescale_project h.trace.smooth,projectVelocity,curlX_leray ((h.trace.rescale hb hl).smooth t)]
  rw [radius_physical hb hl] at hx
  exact curlX_outside (fun x hx => by
    rw [rescaledVelocity,Pi.smul_apply,h.outside _ x hx,smul_zero]) x hx

theorem PhysicalBounds.rescaled_energy {V Y : Velocity}
    (h : PhysicalBounds E b a r V Y A) (hE : ∀ s, 0 ≤ E s)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) :
    physicalEnergy (1/l) (rescaledVelocity b l V t) ≤ energyTime E b a t := by
  subst a
  rw [rescaledVelocity_energy hb hl,energyTime,mul_div_cancel_left₀ _ hb.ne']
  have ha := mul_pos hb hl
  have he := (h.energy_gap (timeUnit b l * t)).2.1
  exact div_le_div_of_nonneg_right (sub_nonneg.mp ((le_min (hE _) ha.le).trans he)) ha.le

variable {K : ℝ≥0} {ρ P Q J : ℝ} {F G : ℝ → Residual}
  {U X Y : Bands (1/l) (wavelength (1/l) k) → Velocity}

theorem LocatedInput.localres (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b*l = a) (ha : 0 < a)
    (hq : 0 < q) (h₀ : 5*q ≤ 2) (hδ : a*q ≤ 1+supEnergy E)
    (hℓ : η b γ₂ ≤ wavelength (1/l) k)
    (hR : ∀ t, 1 ≤ extendedRadius E c b a q t)
    (hℓR : ∀ t, wavelength (1/l) k ≤ extendedRadius E c b a q t)
    (hx : ∀ t, 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (z : TimeCorrection (one_div_pos.mpr hl) k b ρ P Q J α β
      (rescaledVelocity b l (projectVelocity W)) F G U X Y)
    (hX : ∀ i, BoundedPartialsOn (X i) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl (1/l) (U i t)))
    (heT : ∀ t, EquivariantResidual (z.residual t)) :
    let D := 1/l
    let ν := (√b)⁻¹
    let v := rescaledVelocity b l (projectVelocity W)
    let v' := rescaledSlope b l (projectVelocity H)
    let A₀ := rescaledResidual b l A
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall (zero_lt_one.trans_le hb) ha hq hδ α β
    let Z := totalVelocity D U
    let T := totalVelocity D X
    let u := m.projected Z
    let u' := m.projectedSlope Z T
    let hD := one_div_pos.mpr hl
    let hlp := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      ∃ (hR₀ : 0 < R t) (hr : R t ≤ D/40) (hv : SmoothSlice (v t))
        (hz : SmoothSlice (Z t)) (hu : SmoothSlice (u t)) (_ : SmoothSlice (u' t))
        (hy : LinearBounds D (layer n (R t) 17 / D)
          (linearForceFactor n c K P Q * linearForceSeries b (R t) k)
          (linearStressFactor n c K P Q * linearStressSeries b (R t))
          (m.linear D ν Z t)),
        let χ := gateTime E b a q t
        let C := gatedLayer n hR₀ hr χ
        let S := localResidual n hR₀ hr hlp χ hv hz hu hy.smooth (F t) (G t) (z.residual t)
        let M := localRemainder n hR₀ hr χ hv hz hu hy.smooth (z.residual t)
        StepEquation D ν (v t + u t) (v' t + u' t) (A₀ t + S) ∧
        A₀ t + S + lowResidual hlp (G t) =
          (A₀ t - C (lowResidual hlp (F t))) + (lowResidual hlp (G t) - C (lowResidual hlp (G t))) + M ∧
        DualPrice D M (remainderForce n k E c b a D q K ρ P Q J t)
          (remainderStress n k E c b a D q K ρ P Q J t) ∧
        (∀ x, HasDerivAt (fun s => u s x) (u' t x) t) := by
  intro D ν v v' A₀ R m Z T u u' hD hlp
  have hb₀ := zero_lt_one.trans_le hb
  have hD' : D = b/a := by rw [← heq]; unfold D; field_simp
  have hv : GlobalTrace v v' := h.trace.leray.rescale hb₀ hl
  have hw := h.trace.rescale hb₀ hl
  have hq₀ := h.rescaled_quiet hb₀ hl heq
  have ht := z.localres hX hab he n hE hK hc hsmall hb₀ ha hq hδ hP hQ hD'
    (fun t _ => hv.smooth t) (.of_forall fun t => gate_or_quiet hq h₀ (hq₀ t))
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (h.project_eqn hb₀ hl g),ae_restrict_of_ae hv.slope] with t hi hm hA hv'
  obtain ⟨hR₀,hr,hv₀,hz,hu,hu',hy,_,heq',hd⟩ := hi
  refine ⟨hR₀,hr,hv₀,hz,hu,hu',hy,?_⟩
  intro χ C S M
  refine ⟨heq' (A₀ t) (v' t) hv' hA,localResidual_source n hR₀ hr hlp χ hv₀ hz hu hy.smooth _ _ _ _,
    ?_,hd⟩
  have hμ : (∫ x, v t x ∂dx) = 0 := by
    unfold v
    rw [rescale_project h.trace.smooth]
    exact integral_leray (hw.smooth _)
  have hdiv : divergenceX (v t) = 0 := by
    unfold v
    rw [rescale_project h.trace.smooth]
    exact divergenceX_leray (hw.smooth _)
  have hev : Equivariant (v t) := by
    unfold v
    rw [rescale_project h.trace.smooth]
    exact equivariant_leray (hw.smooth _) (equivariant_scale (h.equiv _) _)
  exact z.local_remainder_price hm n hE hc hb ha hq h₀ hℓ (hR t) hr (hℓR t) (hx t)
    K.coe_nonneg hρ hP hQ hJ hv₀ hμ hdiv
    (rescaledVelocity_laplace hb₀ hl (h.trace.leray.smooth _) (g.laplace _))
    (h.rescaled_curl hb₀ hl heq t) (g.rescaled_energy hE.nonneg hb₀ hl heq t)
    (hq₀ t) hev (he t hm) (heT t) hu
    (moving_projected_at n hE hc hsmall hb₀ ha hq hδ α β hz hR₀ hD hD') hy

end Scheme
end CriticalNS

end Shard_DampedInputResidual

section Shard_DampedRemainderGrid

/-!
# Joint Estimate of Localization Remainders Across All Grids

Ensure the extended radius covers the final wavelength, including in quiet regions.
The sum of the two commutators attains any exponent below 1/2. Combined with the bandwise projection error and local square,
the force and stress attain any exponents below 2/25 and 9/100, respectively.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Scale Filter
open scoped Real

variable {E : ℝ → ℝ} {c K T U₀ M₀ p κ ρ θ η₀ ε : ℝ}

namespace Scale

theorem eventual_remainder_geometry (hE : LipEnergy E) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let q := η b γ₁
      let R := extendedRadius E c b a q
      5*q ≤ 2 ∧ a*q ≤ d ∧ (∀ t, 1 ≤ R t) ∧
        (∀ ℓ, ℓ ≤ 2*η b γ₂ → ∀ t, ℓ ≤ R t) ∧
        (∀ t, 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t) := by
  let d := 1+supEnergy E
  have hd : 0 < d := start_pos hE
  have h₀ : 0 < c / √d := by positivity
  have h₁ := tendsto_rpow_atTop radiusExp_pos
  filter_upwards [pace.eventually_η_small γ₁_pos,eventual_active_radius (pace := pace) hE hc,
    pace.eventually_B (h₁.eventually (eventually_ge_atTop (2/(c/√d))))] with N hq hr hw
  intro n _ b a q R
  have hR (t) : 2 ≤ R t := ((div_le_iff₀' h₀).mp (hw n)).trans
    (extended_power_step (pace := pace) hE hc N n t)
  refine ⟨by linarith [show q ≤ 1/16 from hq n],?_,fun t => one_le_two.trans (hR t),?_,
    fun t ht => (hr n t ht).2.1⟩
  · exact (pace.δ_succ d γ₁ N n).symm.trans_le (pace.δ_le_start hd γ₁_pos.le N (n+1))
  intro ℓ hℓ t
  exact hℓ.trans ((mul_le_of_le_one_right zero_le_two
    (η_le_one (pace.B_ge_one N n) (γ₁_pos.trans γ₁_lt_γ₂).le)).trans (hR t))

private theorem eventual_commutator_grid (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (i j : ℕ)
    (hθ : θ < 1/2) (hη : η₀ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ, ∀ H : Option ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := D/2^k
      let R := extendedRadius E c b a (η b γ₁) t
      let S := gridSelection pace T d γ₁ N n ℓ
      let P₀ := potentialTop S (2*orbitBudget U) p hκ H (M+rawBudget U)
      let Q₀ := potentialOne b γ₂ (2*orbitBudget U) hκ (M+rawBudget U)
      let V := localAdvPrice n E c b a D ℓ P₀ Q₀ t
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      linearForceFactor n c K P₀ Q₀ * linearForceSeries b R k + V < ε * b^(-θ) ∧
      linearStressFactor n c K P₀ Q₀ * linearStressSeries b R + V < ε * b^(-η₀) := by
  have hL := eventual_linear_grid (pace := pace) hE hc hK hT hu hm hp hκ₀ hκ i j
    (hθ.trans half_lt_radiusExp) (hη.trans half_lt_linearStressDecay) (half_pos hε)
  have hV := eventual_advection_grid (pace := pace) hE hc hT hu hm hp hκ₀ hκ i j
    (max_lt hθ hη) (half_pos hε)
  filter_upwards [hL,hV] with N hl hv
  intro n k U M t H d b a D ℓ R S P₀ Q₀ V hℓ hU hM h₁ h₂
  have hb : 0 < b := pace.B_pos N n
  have hb₁ : 1 ≤ b := pace.B_ge_one N n
  have hV' : V < ε/2 * b^(-max θ η₀) := by
    unfold V localAdvPrice
    split
    next h => exact hv n k U M t H h.le hℓ hU hM h₁ h₂
    next => positivity
  have hj {x : ℝ} (hx : x ≤ max θ η₀) : V < ε/2 * b^(-x) :=
    hV'.trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb₁
      (neg_le_neg hx)) (half_pos hε).le)
  obtain ⟨hF,hS⟩ := hl n k U M t H hℓ hU hM h₁ h₂
  have h₃ := add_lt_add hF (hj (le_max_left _ _))
  have h₄ := add_lt_add hS (hj (le_max_right _ _))
  rw [← add_mul,add_halves] at h₃ h₄
  exact ⟨h₃,h₄⟩

end Scale
namespace Scheme

theorem eventual_remainder_uncut (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ) (i j : ℕ)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := D/2^k
      let S := gridSelection pace T d γ₁ N n ℓ
      let A := 2*orbitBudget U
      let Z := M+rawBudget U
      let P₀ := potentialTop S A p hκ none Z
      let Q₀ := potentialOne b γ₂ A hκ Z
      let J := errorConstant Z 0 0 (longConstant b S A p hκ none ρ)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      remainderForce n k E c b a D (η b γ₁) K ρ P₀ Q₀ J t < ε * b^(-θ) ∧
      remainderStress n k E c b a D (η b γ₁) K ρ P₀ Q₀ J t < ε * b^(-η₀) := by
  filter_upwards [eventual_commutator_grid (pace := pace) hE hc hK hT hu hm hp hκ₀ hκ i j
      (hθ.trans (lt_trans forceDecay_lt_stressDecay stressDecay_lt_half))
      (hη.trans stressDecay_lt_half) (half_pos hε),
    eventual_defect_uncut (pace := pace) hT (start_pos hE) γ₁_pos.le hθ hη (half_pos hε) hρ hu hm
      hp hκ₀ hκ i j] with N h₀ h₁
  intro n k U M t d b a D ℓ S A Z P₀ Q₀ J hℓ hU hM h₂ h₃
  obtain ⟨hF,hS⟩ := h₀ n k U M t none hℓ hU hM h₂ h₃
  obtain ⟨hf,hs⟩ := h₁ n k U M hℓ hU hM h₂ h₃
  have h₄ := add_lt_add hF hf
  have h₅ := add_lt_add hS hs
  rw [← add_mul,add_halves] at h₄ h₅
  exact ⟨h₄,h₅⟩

end Scheme
end CriticalNS

end Shard_DampedRemainderGrid
