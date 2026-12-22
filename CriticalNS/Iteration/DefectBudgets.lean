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

open CriticalNS.Fourier CriticalNS.Scheme MeasureTheory Set Filter
open scoped Real NNReal

namespace CriticalNS

/-!
## Momentum Equation After Localization

The prior residual and ideal pulses are each low-pass filtered before localization, whereas the correction error is only localized.
The advection term enters bilinearly, and the quadratic term uses the tensor square of the total field.
-/

variable [CriticalNS.Scale.Exponents]
open Damped Chart Radial Pulse Rotations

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

omit [CriticalNS.Scale.Exponents] in
private theorem rawMomentum_box (D ν : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hZ : SmoothSlice Z) (φ : SpatialTest) :
    boxPair D φ (rawMomentum D ν v z Z) =
      boxPair D φ (Z - ν • physicalLaplace D z) +
        stressResidual D (smooth_advectiveStress hv hz) φ +
        stressResidual D (smooth_outerTensor hz hz) φ := by
  have ha := smooth_advectiveStress hv hz; have hb := smooth_outerTensor hz hz
  have ha' : SmoothSlice (physicalDiv D (advectiveStress v z)) := ha.div.smul D⁻¹
  have hb' : SmoothSlice (physicalDiv D (outerTensor z z)) := hb.div.smul D⁻¹
  rw [rawMomentum, physicalDiv_add ha hb,
    boxPair_add D φ (hZ.sub ((smooth_physicalLaplace hz D).smul ν)) (ha'.add hb'),
    boxPair_add D φ ha' hb', boxPair_Div D φ ha, boxPair_Div D φ hb, add_assoc]

private theorem raw_localres (n : ℕ) (hR : 0 < R) (hD : R ≤ D / 40) (hℓ : 0 < ℓ)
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
  have hd : 0 < D := by linarith
  have ht := hZ.sub ((smooth_physicalLaplace hz D).smul ν)
  have ha := layerCut_smooth n hR hD (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num)
  have hW' : SmoothSlice (unitLocal (div_pos hR hd) (fun x => g * layerCut n D R 13 17 x) (Z - ν • physicalLaplace D z)) := by
    rw [unitLocal_const_mul _ ha]
    exact (unitLocal_smooth (div_pos hR hd)
      (layer_bounds n hR hd (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)).1
      (layer_small n hR hD (by norm_num) (by norm_num)) ha
      (layerCut_outside n hR hd (by norm_num)) ht).smul g
  have hres : sliceResidual D ht = -lowResidual hℓ F - lowResidual hℓ G + T -
      stressResidual D (smooth_advectiveStress hv hz) - stressResidual D (smooth_outerTensor hz hz) := by
    ext ψ; simp only [sliceResidual_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply]
    rw [← h ψ, rawMomentum_box D ν hv hz hZ]; abel
  rw [rawMomentum_box D ν hv hw hW, hl, boxPair_add D φ (smooth_leray hW') (smooth_leray hy),
    gatedLayer_projected n hR hD g ht, boxPair_leray hd φ hy, ← sliceResidual_apply D hy,
    hres, advection_gated n hR hD hv hz hw hg]
  simp only [localResidual, map_sub, map_add, map_neg, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.add_apply]
  abel

end Fourier

namespace Scheme

omit [CriticalNS.Scale.Exponents] in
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

omit [CriticalNS.Scale.Exponents] in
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

namespace CriticalNS.Fourier

/-!
## Two Dual Norms for the Gate Function and Projected Quadratic Term

Record force and stress separately. The absolute value of the gate function enters only linearly, with no case split needed when it vanishes.
The quadratic term requires only the square integrals of velocity and physical gradient.
-/

open Damped Rotations
open scoped ENNReal

variable {D R A S A' S' b ℓ P Q g : ℝ} {F G : Residual} {T : TensorField} {z : Slice}

structure DualPrice (D : ℝ) (F : Residual) (A S : ℝ) : Prop where
  force : forceNorm F ≤ ENNReal.ofReal A
  stress : stressNorm D F ≤ ENNReal.ofReal S
  force_nonneg : 0 ≤ A
  stress_nonneg : 0 ≤ S

private theorem equivariant_square (he : Equivariant z) : EquivariantTensor (outerTensor z z) :=
  fun γ => by rw [outerTensor_push, (equivariant_iff_push _).mp he γ]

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
  refine ⟨?_, ?_, mul_nonneg (abs_nonneg g) h.force_nonneg, mul_nonneg (abs_nonneg g) h.stress_nonneg⟩
  · rw [forceNorm_smul, ENNReal.ofReal_mul (abs_nonneg g)]; gcongr; exact h.force
  · rw [show stressNorm D (g • F) = ENNReal.ofReal |g| * stressNorm D F by
      simpa [stressNorm] using dualSize_scaled (stressTest D) F zero_lt_one g,
      ENNReal.ofReal_mul (abs_nonneg g)]; gcongr; exact h.stress

section
variable [CriticalNS.Scale.Exponents]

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

end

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
    rw [mul_pow, Real.sq_sqrt (physicalEnergy_nonneg _ _), Real.sq_sqrt (physicalEnergy_nonneg _ _)]
    calc
      physicalEnergy D z * physicalEnergy D (spatialGradient D z)
        ≤ (P * Q * (sqrtBandFactor 0) ^ 2 * (1 / (b * ℓ))) *
            (P * Q * (sqrtBandFactor 1) ^ 2 * (1 / (b * ℓ ^ 3))) := by
          have := physicalEnergy_nonneg D z; have := physicalEnergy_nonneg D (spatialGradient D z); gcongr
      _ = (P * Q * sqrtBandFactor 0 * sqrtBandFactor 1 * (1 / (b * ℓ ^ 2))) ^ 2 := by field_simp
  exact of_stress hD ht

end DualPrice

end CriticalNS.Fourier

namespace CriticalNS

open Damped Chart Radial Pulse Rotations

/-!
## Localized Equation for One Step

Low-frequency truncation always precedes moving localization, keeping the two cancelling sources separate.
Both the total-field identity and the bandwise commutator identity use the same time representative.
-/

section

open Scale
open scoped ENNReal

variable {D b a c q α β P Q : ℝ} {k n : ℕ} {E : ℝ → ℝ} {K : ℝ≥0}
  {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual}
  {hD : 0 < D} {U X Y : Bands D (wavelength D k) → Velocity}

private theorem Scale.gate_or_quiet {t : ℝ} (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (hv : energyTime E b a t ≤ 2 → v t = 0) :
    gateTime E b a q t = 1 ∨ v t = 0 := by
  rcases le_total (5*q) (energyTime E b a t) with ht | ht
  · exact Or.inl (switch_one hq ht)
  exact Or.inr (hv (ht.trans h₀))

variable [CriticalNS.Scale.Exponents]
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

end Damped.TimeCorrection

end

/-!
## Projection Error and Two Tensor Squares in the Localized Equation

After truncation, all bands are summed before taking the tensor square, avoiding band orthogonality after localization.
The time switch enters quadratically in the new square and linearly in the old square and projection error.
-/

section

variable {D R b ℓ g P Q : ℝ} {w z : Slice}

namespace Fourier

variable [CriticalNS.Scale.Exponents]

theorem projected_active_sum {ι : Type} [Fintype ι] {Z : ι → Slice}
    (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hr : R ≤ D / 40)
    (hZ : ∀ i, SmoothSlice (Z i)) (g : ℝ) :
    g • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (∑ i, Z i)) =
      ∑ i, g • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (Z i)) := by
  have h₀ := (layer_bounds n hR hD (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hr (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)
  have hχ := layerCut_smooth n hR hr (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num)
  have hc := layerCut_outside n hR hD (by norm_num : (13 : ℝ) < 17)
  have hi (i) := unitLocal_smooth (div_pos hR hD) h₀ hb hχ hc (hZ i)
  rw [unitLocal_sum _ h₀ hb hχ hc _ (fun i _ => hZ i), leray_sum _ (fun i _ => hi i), Finset.smul_sum]

private theorem DualPrice.projected_square {Z : Bands D ℓ → Slice}
    (n : ℕ) (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 1 ≤ b) (hR : 1 ≤ R)
    (hr : R ≤ D / 40) (hℓR : ℓ ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hw : SmoothSlice w)
    (he : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (∑ i, Z i))) :
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    DualPrice D (stressResidual D (smooth_outerTensor hw hw))
      (g ^ 2 * squareForce b ℓ p q) (g ^ 2 * squareMass b ℓ p q) := by
  intro p q
  have hR₀ := zero_lt_one.trans_le hR
  have h₀ := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)
  have hp' : 0 ≤ p := loczPeakCost_nonneg hℓ (by linarith) hp h₀
  have hq' : 0 ≤ q := loczMassCost_nonneg D ℓ P hq h₀
  let W i := leray (unitLocal (div_pos hR₀ hD) (layerCut n D R 13 17) (Z i))
  have hv (i : Bands D ℓ) : LocalizedBand D R b (wavelength D i) (|g| * p) (|g| * q) (g • W i) := by
    have hu : LocalizedBand D R b (wavelength D i) p q (W i) := by
      simpa only [one_smul] using loczd_bands n (by norm_num : (0 : ℝ) ≤ 13)
        (by norm_num : (13 : ℝ) < 17) (by norm_num) hR₀ hr hℓ hℓR (zero_lt_one.trans_le hb)
        hp hq h (by norm_num : |(1 : ℝ)| ≤ 1) i
    simpa only [LocalizedBand, mul_assoc] using hu.smul_scaled g
  rw [projected_active_sum n hD hR₀ hr (fun i => (h i).smooth)] at he
  subst w
  obtain ⟨he', hg'⟩ := local_energy_sum hD hℓ hb hR (mul_nonneg (abs_nonneg g) hp')
    (mul_nonneg (abs_nonneg g) hq') hv
  have hdiv : divergenceX (∑ i, g • W i) = 0 := by
    rw [divergenceX_sum fun i => (hv i).smooth]; exact Finset.sum_eq_zero fun i _ => (hv i).solenoidal
  have hc := DualPrice.square hD (zero_lt_one.trans_le hb) hℓ
    (mul_nonneg (abs_nonneg g) hp') (mul_nonneg (abs_nonneg g) hq') hw hdiv he' hg'
  have hf : squareForce b ℓ (|g| * p) (|g| * q) = g ^ 2 * squareForce b ℓ p q := by
    unfold squareForce; rw [← sq_abs g]; ring
  have hm : squareMass b ℓ (|g| * p) (|g| * q) = g ^ 2 * squareMass b ℓ p q := by
    unfold squareMass; rw [← sq_abs g]; ring
  rwa [hf, hm] at hc

variable {v y : Slice} {F G T : Residual}

@[expose] def localDefect (n : ℕ) (hR : 0 < R) (hr : R ≤ D / 40) (g : ℝ)
    (T : Residual) (hz : SmoothSlice z) (hw : SmoothSlice w) : Residual :=
  let C := gatedLayer n hR hr g
  C T + stressResidual D (smooth_outerTensor hw hw) -
    C (stressResidual D (smooth_outerTensor hz hz))

end Fourier

end

end CriticalNS

namespace CriticalNS.Scheme

open Pulse Scale Directions ChoiceSpace

/-!
## Layer Sources

Identities for the two source types under moving localization. First use the raw support and zeros of the amplitude, then decompose the filtered residual.
-/

open Chart Rotations Damped
open scoped FourierTransform Topology ContDiff

open Radial
open scoped ENNReal
variable {n : ℕ} {E : ℝ → ℝ} {D b a q c R r t g s : ℝ} {F : ℝ → Residual}

section
variable [CriticalNS.Scale.Exponents]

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

end

theorem filtered_sources {F F₀ G : Residual} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (C : Residual →ₗ[ℝ] Residual) (hf : C F = F) (hg : C G = G) :
    F - C (lowResidual hℓ F₀) = C (F - lowResidual hℓ F₀) ∧
    lowResidual hℓ G - C (lowResidual hℓ G) =
      C (highResidual hℓ G) - highResidual hℓ G := by
  rw [map_sub,hf,highResidual_eq,map_sub,hg]
  exact ⟨rfl,by abel⟩

open Hill
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q m l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

variable [CriticalNS.Scale.Exponents]

theorem impulseSum_fixed (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hR : 0 < R) (hD : R ≤ D / 40)
    (h : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t ≠ 0 →
      g = 1 ∧ flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t)) 0 ≤ layer n R 10 / D) :
    let μ := impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t
    gatedLayer n hR hD g μ = μ := by
  have hD₀ : 0 < D := by linarith
  dsimp only
  rw [impulseSum_copies hD₀ hb hd, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hz : gridAmplitude Q d b m e G z p.1 t = 0
  · rw [gridPointSource, gridAmplitude_deriv_zero hb hd hz, mul_zero, zero_smul,
      show projectForce 0 = 0 from by ext; rfl, map_zero]
  obtain ⟨hg, hp'⟩ := h _ (copies_mem.mp hp) hz
  rw [hg]
  have hloc : LocalResidualAt (flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z p.1 t)) 0)
      (projectForce (gridPointSource D Q d b m e G z t p)) := fun φ ψ hφ => by
    have he : flatDist (gridCopyPos D⁻¹ (gridCenter D Q d b m e G z) t p) 0 =
        flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z p.1 t)) 0 := by
      unfold gridCopyPos; rw [← act_zero p.2, flatDist_act, act_zero]
    rw [projectForce_apply, projectForce_apply, gridPointSource_apply, gridPointSource_apply, hφ _ he.le]
  exact hloc.fixed hR hD (hp'.trans (div_le_div_of_nonneg_right
    ((layer_strict n hR) (by norm_num : (10 : ℝ) < 13)).le hD₀.le))

end CriticalNS.Scheme

namespace CriticalNS

/-!
## Cancellation of the Old Total-Field Square During Localization

The old square inside the projection error cancels identically against the old square subtracted in the localization formula.
The remaining stress is estimated separately on each retained band; only these terms pay the band count.
-/

open Damped Chart Radial Rotations

variable {D R b ℓ g P Q ρ J t : ℝ} {w z : Slice} {v : Velocity}

namespace Fourier

theorem EquivariantResidual.sub {F G : Residual}
    (hf : EquivariantResidual F) (hg : EquivariantResidual G) :
    EquivariantResidual (F - G) := fun γ => by rw [map_sub, hf γ, hg γ]

end Fourier

variable [CriticalNS.Scale.Exponents]

namespace Damped.TimeCorrection

variable {α β : ℝ} {k : ℕ} {hD : 0 < D} {F G : ℝ → Residual}
  {U X Y : Bands D (wavelength D k) → Velocity}

private theorem residual_sub_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (hb : 1 ≤ b) (hℓ : b ^ (-Scale.γ₂) ≤ wavelength D k)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b) :
    let hz := (h.total t ht).smooth
    let N := (Fintype.card (Bands D (wavelength D k)) : ℝ)
    DualPrice D (h.residual t - stressResidual D (smooth_outerTensor hz hz))
      (N * bandForcePrice b ρ P Q J) (N * bandStressPrice b ρ P Q J) := by
  intro hz N
  have h₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _).trans_le hℓ
  have hc := StressPrice.sum hD fun i => ((h.bands t ht).potential i).stress hD hb
    (hℓ.trans ((mem_retained h₀).mp i.property)) hρ hp hq hj hv hm hd hΔ
    ((h.bands t ht).smooth i) ((h.bands t ht).error i).1 ((h.bands t ht).error i).2
  have hsub : h.residual t - stressResidual D (smooth_outerTensor hz hz) = stressResidual D hc.smooth := by
    rw [h.residual_eq ht]; exact sub_eq_of_eq_add' (stressResidual_add D (smooth_outerTensor hz hz) hc.smooth)
  rw [hsub]; exact DualPrice.of_stress hD hc

end Damped.TimeCorrection

end CriticalNS

namespace CriticalNS.Damped

/-!
## Independent Margins for the Two Projection Errors

After cancelling the old square, the unlocalized part consists solely of bandwise stresses.
The worst force exponent −2/25 comes from complementary drift against the correction gradient; the stress avoids this derivative and retains −9/100.
Bands above the final wavelength contribute a single logarithm to the linear price.
-/

open Chart Radial Rotations

variable {D R b ℓ g ρ P Q J : ℝ}

variable [CriticalNS.Scale.Exponents]

private theorem bandPrices_nonneg (hb : 0 < b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    0 ≤ bandForcePrice b ρ P Q J ∧ 0 ≤ bandStressPrice b ρ P Q J ∧ 0 ≤ bandPairPrice b ρ P Q := by
  have hc := curlPrice_nonneg hρ hp hq; have hv := fineValue_nonneg; have hs := fineSlope_nonneg
  unfold bandForcePrice bandStressPrice bandPairPrice fineDivPrice fineMassPrice
  exact ⟨by positivity, by positivity, by positivity⟩

private theorem bandStress_margin (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    bandStressPrice b ρ P Q J ≤ publicBandConstant ρ P Q J * b ^ (-Scale.stressDecay) := by
  have h₀ := zero_lt_one.trans_le hb
  have hc := curlPrice_nonneg hρ hp hq; have hv := fineValue_nonneg; have hs := fineSlope_nonneg
  have he : b ^ (-Scale.commutatorDecay) ≤ b ^ (-Scale.stressDecay) := by scale_rpow_le hb
  have h : √2 * J + 2 * curlPrice ρ P Q + 2 * fineValue * P ≤ publicBandConstant ρ P Q J := by
    have heq : publicBandConstant ρ P Q J = (√2 * J + 2 * curlPrice ρ P Q + 2 * fineValue * P) +
        (J + (2 + √2) * curlPrice ρ P Q + (2 * fineValue + fineSlope) * P) := by
      unfold publicBandConstant; ring
    rw [heq]; exact le_add_of_nonneg_right (by positivity)
  unfold bandStressPrice fineMassPrice
  calc
    _ ≤ (√2 * J + 2 * curlPrice ρ P Q) * b ^ (-Scale.stressDecay) +
          2 * (fineValue * P * b ^ (-Scale.stressDecay)) := by gcongr
    _ = (√2 * J + 2 * curlPrice ρ P Q + 2 * fineValue * P) * b ^ (-Scale.stressDecay) := by ring
    _ ≤ publicBandConstant ρ P Q J * b ^ (-Scale.stressDecay) := by gcongr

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
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hℓ : b ^ (-Scale.γ₂) ≤ wavelength D k)
    (hR : 1 ≤ R) (hr : R ≤ D / 40) (hℓR : wavelength D k ≤ R)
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
  have hb₀ := zero_lt_one.trans_le hb; have hR₀ := zero_lt_one.trans_le hR
  have h₀ := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17); have h₁ := wavelength_pos hD k
  have hZ := (h.total t ht).smooth
  have he' := he.sub ((equivariant_square hz).residual hD (smooth_outerTensor hZ hZ))
  have ha := ((h.residual_sub_price ht hb hℓ hρ hp hq hj hv hm hd hΔ).gated n hR₀ hr he' g).add
    (DualPrice.projected_square n hD h₁ hb hR hr hℓR hp hq (fun i => (h.zall i ht).2) hw hw')
  have hdef : localDefect n hR₀ hr g (h.residual t) hZ hw =
      gatedLayer n hR₀ hr g (h.residual t - stressResidual D (smooth_outerTensor hZ hZ)) +
        stressResidual D (smooth_outerTensor hw hw) := by simp only [localDefect, map_sub]; abel
  obtain ⟨hf, hs, _⟩ := bandPrices_nonneg hb₀ hρ.le hp hq hj
  have hP' := loczPeakCost_nonneg h₁ (wavelength_le hD.le k) hp h₀
  have hQ' := loczMassCost_nonneg D (wavelength D k) P hq h₀
  have hsb0 := sqrtBandFactor_pos 0; have hsb1 := sqrtBandFactor_pos 1
  have hwf : 0 ≤ squareForce b (wavelength D k) (loczPeakCost D (wavelength D k) P (layerCutCost n 13 17))
      (loczMassCost D (wavelength D k) P Q (layerCutCost n 13 17)) := by unfold squareForce; positivity
  have hws : 0 ≤ squareMass b (wavelength D k) (loczPeakCost D (wavelength D k) P (layerCutCost n 13 17))
      (loczMassCost D (wavelength D k) P Q (layerCutCost n 13 17)) := by unfold squareMass; positivity
  have hg' : g ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hF := activeForce_pos n; have hS := activeStress_pos n
  rw [hdef]
  exact ha.mono
    (add_le_add (mul_le_of_le_one_left (by positivity) hg) (mul_le_of_le_one_left hwf hg'))
    (add_le_add (mul_le_of_le_one_left (by positivity) hg) (mul_le_of_le_one_left hws hg'))

variable {S A U W H K M N x p c : ℝ} {k r : ℕ}

theorem band_count_polynomial {L : ℝ} (hℓ : 0 < ℓ) (hr : L / ℓ ≤ D ^ 2) (hD : 4 ≤ D)
    (hx : 1 ≤ x) (hb : 1 ≤ b) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1 / 4) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hlog : Real.log D ≤ S * x ^ 4) (hWU : A + U ≤ W * x ^ k)
    (hM : M ≤ H * A) (hN : N ≤ K * x ^ r * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U
    let Q := potentialOne b Scale.γ₂ A hc U
    let J := errorConstant U M N (longConstant b D A p hc T ρ)
    Fintype.card (Bands L ℓ) * publicBandConstant ρ P Q J ≤
      linearFactor S W p hc ρ H K * x ^ (r + k + 48) := by
  have hx₀ := zero_le_one.trans hx
  have hl := zero_le_one.trans (log_ge_one hD)
  have he := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hf := bandFactor_nonneg hp hc₀ hc hρ hH K
  have hf' := bandFactor_nonneg hp hc₀ hc hρ hH (K * x ^ r)
  have h₀ := publicBandConstant_log hD hb hρ hA hU hp hc₀ hc hH (by positivity : 0 ≤ K * x ^ r) hM hN T
  have hcnt := log_band_count hℓ hr hD
  have h₂ := bandFactor_grow hp hc₀ hc hρ hH (one_le_pow₀ (n := r) hx) (le_refl (K * x ^ r))
  calc
    (Fintype.card (Bands L ℓ) : ℝ) * publicBandConstant ρ (potentialTop D A p hc T U)
        (potentialOne b Scale.γ₂ A hc U) (errorConstant U M N (longConstant b D A p hc T ρ))
      ≤ (Fintype.card (Bands L ℓ) : ℝ) * (bandFactor p hc ρ H (K * x ^ r) * (A + U) * Real.log D ^ 11) :=
        mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)
    _ ≤ (4 / Real.log 2 * Real.log D) * (bandFactor p hc ρ H (K * x ^ r) * (A + U) * Real.log D ^ 11) := by
        gcongr
    _ = (4 / Real.log 2 * bandFactor p hc ρ H (K * x ^ r)) * (A + U) * Real.log D ^ 12 := by ring
    _ ≤ (4 / Real.log 2 * (bandFactor p hc ρ H K * x ^ r)) * (W * x ^ k) * (S * x ^ 4) ^ 12 := by
        gcongr
    _ = linearFactor S W p hc ρ H K * x ^ (r + k + 48) := by
        unfold linearFactor; rw [mul_pow, ← pow_mul]; ring

end CriticalNS.Damped

namespace CriticalNS.Scale

/-!
## Polynomial Losses for the Localization Error

Each truncation and projection adds degree 10 in both peak and total mass.
When the gate acts on the test, the force increases by degree 2 and the stress by degree 4.
The old square, bandwise remainder, and new square are recorded separately.
-/

variable [CriticalNS.Scale.Exponents]
open Damped Radial

variable {N n i j r : ℕ} {D ℓ b ρ P Q J A X Y C : ℝ}

def projectedProduct (A X Y : ℝ) :=
  (loczPeakBase * A * Scale.refLayerScale ^ 3 * X) * (loczMassBase * A * Scale.refLayerScale ^ 3 * Y)

private theorem defect_polynomial (hN : 2 ≤ N) (hb : 1 ≤ b)
    (hℓ : b ^ (-γ₂) ≤ ℓ) (hℓD : ℓ ≤ D)
    (hA : 0 ≤ A) (hdepth : lerayDepth D ℓ ≤ A * m N n ^ 4)
    (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) (hX : 0 ≤ X)
    (hP : P ≤ X * m N n ^ (j + 44)) (hQ : Q ≤ Y * m N n ^ j)
    (hc : Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J ≤ C * m N n ^ (r + j + 48)) :
    let Z := projectedProduct A X (max Y (π * 4 / 3 * X))
    defectForce D ℓ b ρ P Q J n ≤
      activeForceBase * C * m N n ^ (r + j + 50) * b ^ (-forceDecay) +
      Z * sqrtBandFactor 0 * sqrtBandFactor 1 * m N n ^ (2 * j + 108) * b ^ (-squareForceDecay) ∧
    defectStress D ℓ b ρ P Q J n ≤
      activeStressBase * C * m N n ^ (r + j + 52) * b ^ (-stressDecay) +
      Z * (sqrtBandFactor 0) ^ 2 * m N n ^ (2 * j + 108) * b ^ (-squareMassDecay) := by
  intro Z
  have hm := adv_m_ge_one hN n; have hx := zero_le_one.trans hm
  have hb' := zero_lt_one.trans_le hb; have hl := (Real.rpow_pos_of_pos hb' _).trans_le hℓ
  obtain ⟨hbf, hbs, hba⟩ := bandPrices_nonneg hb' hρ hp hq hj
  have hbfm : bandForcePrice b ρ P Q J ≤ publicBandConstant ρ P Q J * b ^ (-forceDecay) :=
    (le_add_of_nonneg_right hbs).trans ((le_add_of_nonneg_right hba).trans (bandPrice_public hb hρ hp hq hj))
  have hbsm := bandStress_margin hb hρ hp hq hj
  have hI : 0 ≤ (Fintype.card (Bands D ℓ) : ℝ) := Nat.cast_nonneg _
  have hafb := activeForceBase_nonneg; have hasb := activeStressBase_nonneg
  have hF0 : layerForceCost n 13 17 * (Fintype.card (Bands D ℓ) * bandForcePrice b ρ P Q J) ≤
      activeForceBase * C * m N n ^ (r + j + 50) * b ^ (-forceDecay) := by
    have hact := activeForce_scale hN n
    calc
      layerForceCost n 13 17 * (Fintype.card (Bands D ℓ) * bandForcePrice b ρ P Q J)
        ≤ (activeForceBase * m N n ^ 2) * (Fintype.card (Bands D ℓ) * (publicBandConstant ρ P Q J * b ^ (-forceDecay))) := by
          gcongr
      _ = (activeForceBase * m N n ^ 2) * ((Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J) * b ^ (-forceDecay)) := by
          ring
      _ ≤ (activeForceBase * m N n ^ 2) * ((C * m N n ^ (r + j + 48)) * b ^ (-forceDecay)) := by gcongr
      _ = activeForceBase * C * m N n ^ (r + j + 50) * b ^ (-forceDecay) := by ring
  have hS0 : layerStressCost n 13 17 * (Fintype.card (Bands D ℓ) * bandStressPrice b ρ P Q J) ≤
      activeStressBase * C * m N n ^ (r + j + 52) * b ^ (-stressDecay) := by
    have hact := activeStress_scale hN n
    calc
      layerStressCost n 13 17 * (Fintype.card (Bands D ℓ) * bandStressPrice b ρ P Q J)
        ≤ (activeStressBase * m N n ^ 4) * (Fintype.card (Bands D ℓ) * (publicBandConstant ρ P Q J * b ^ (-stressDecay))) := by
          gcongr
      _ = (activeStressBase * m N n ^ 4) * ((Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J) * b ^ (-stressDecay)) := by
          ring
      _ ≤ (activeStressBase * m N n ^ 4) * ((C * m N n ^ (r + j + 48)) * b ^ (-stressDecay)) := by gcongr
      _ = activeStressBase * C * m N n ^ (r + j + 52) * b ^ (-stressDecay) := by ring
  have hM0 : 0 ≤ max Y (π * 4 / 3 * X) := le_max_of_le_right (by positivity)
  have hq' : max Q (π * 4 / 3 * P) ≤ max Y (π * 4 / 3 * X) * m N n ^ (j + 44) :=
    max_le (by have := le_max_left Y (π * 4 / 3 * X); have := pow_le_pow_right₀ hm (Nat.le_add_right j 44); exact hQ.trans (by gcongr))
      (calc
        π * 4 / 3 * P ≤ π * 4 / 3 * (X * m N n ^ (j + 44)) := by gcongr
        _ = (π * 4 / 3 * X) * m N n ^ (j + 44) := by ring
        _ ≤ max Y (π * 4 / 3 * X) * m N n ^ (j + 44) := by have := le_max_right Y (π * 4 / 3 * X); gcongr)
  have h₀ := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)
  have hP' := loczPeakCost_nonneg hl hℓD hp h₀
  have hQ' := loczMassCost_nonneg D ℓ P hq h₀
  have hPQ : loczPeakCost D ℓ P (layerCutCost n 13 17) * loczMassCost D ℓ P Q (layerCutCost n 13 17) ≤
      Z * m N n ^ (2 * j + 108) := by
    have hp1 : loczPeakCost D ℓ P (layerCutCost n 13 17) ≤
        loczPeakBase * A * Scale.refLayerScale ^ 3 * m N n ^ 10 * (X * m N n ^ (j + 44)) :=
      (loczPeakCost_scale hN hl hℓD hdepth hp).trans (by gcongr)
    have hq1 : loczMassCost D ℓ P Q (layerCutCost n 13 17) ≤
        loczMassBase * A * Scale.refLayerScale ^ 3 * m N n ^ 10 * (max Y (π * 4 / 3 * X) * m N n ^ (j + 44)) :=
      (loczMassCost_scale hN hl hℓD hdepth P hq).trans (by gcongr)
    calc
      loczPeakCost D ℓ P (layerCutCost n 13 17) * loczMassCost D ℓ P Q (layerCutCost n 13 17)
        ≤ (loczPeakBase * A * Scale.refLayerScale ^ 3 * m N n ^ 10 * (X * m N n ^ (j + 44))) *
            (loczMassBase * A * Scale.refLayerScale ^ 3 * m N n ^ 10 * (max Y (π * 4 / 3 * X) * m N n ^ (j + 44))) := by
          gcongr
      _ = Z * m N n ^ (2 * j + 108) := by unfold Z projectedProduct; ring
  have hsb0 := sqrtBandFactor_pos 0; have hsb1 := sqrtBandFactor_pos 1
  have hF1 : squareForce b ℓ (loczPeakCost D ℓ P (layerCutCost n 13 17))
        (loczMassCost D ℓ P Q (layerCutCost n 13 17)) ≤
      Z * sqrtBandFactor 0 * sqrtBandFactor 1 * m N n ^ (2 * j + 108) * b ^ (-squareForceDecay) := by
    calc
      _ ≤ loczPeakCost D ℓ P (layerCutCost n 13 17) * loczMassCost D ℓ P Q (layerCutCost n 13 17) *
            sqrtBandFactor 0 * sqrtBandFactor 1 * b ^ (-squareForceDecay) :=
          squareForce_margin hb' hℓ hP' hQ'
      _ ≤ (Z * m N n ^ (2 * j + 108)) * sqrtBandFactor 0 * sqrtBandFactor 1 * b ^ (-squareForceDecay) := by
          gcongr
      _ = _ := by ring
  have hS1 : squareMass b ℓ (loczPeakCost D ℓ P (layerCutCost n 13 17))
        (loczMassCost D ℓ P Q (layerCutCost n 13 17)) ≤
      Z * (sqrtBandFactor 0) ^ 2 * m N n ^ (2 * j + 108) * b ^ (-squareMassDecay) := by
    calc
      _ ≤ loczPeakCost D ℓ P (layerCutCost n 13 17) * loczMassCost D ℓ P Q (layerCutCost n 13 17) *
            (sqrtBandFactor 0) ^ 2 * b ^ (-squareMassDecay) :=
          squareMass_margin hb' hℓ hP' hQ'
      _ ≤ (Z * m N n ^ (2 * j + 108)) * (sqrtBandFactor 0) ^ 2 * b ^ (-squareMassDecay) := by gcongr
      _ = _ := by ring
  exact ⟨add_le_add hF0 hF1, add_le_add hS0 hS1⟩

end CriticalNS.Scale

namespace CriticalNS

/-!
## Separating the Two Main Sources of the Localized Equation

Low-pass filtering always remains inside the gate. The full prior source A may differ from the F actually used for correction.
The advection commutator is summed over bands first and vanishes in quiet regions without taking an advection price at small radii.
-/

open Damped Chart Radial Pulse Rotations Scale
open scoped ENNReal

variable {D R b ℓ C g P Q : ℝ} {z w y : Slice}

namespace Fourier

variable {v : Slice}

theorem DualPrice.zero (D : ℝ) : DualPrice D 0 0 0 := by
  refine ⟨?_,?_,le_rfl,le_rfl⟩ <;> simp [forceNorm,stressNorm,dualSize]

theorem LinearBounds.dual {s A T : ℝ} (h : LinearBounds D s A T y)
    (hD : 0 < D) (ht : 0 ≤ T) : DualPrice D (sliceResidual D h.smooth) A T :=
  ⟨h.force hD,h.stress,(physicalL1_nonneg hD _).trans h.mass,ht⟩

variable [CriticalNS.Scale.Exponents]

@[expose] def localRemainder (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (T : Residual) : Residual :=
  sliceResidual D hy + advectionCommutator n hR hr hv hz hw + localDefect n hR hr g T hz hw

theorem localResidual_source (n : ℕ) (hR : 0 < R) (hr : R ≤ D / 40) (hℓ : 0 < ℓ) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (A F G T : Residual) :
    let C := gatedLayer n hR hr g
    A + localResidual n hR hr hℓ g hv hz hw hy F G T + lowResidual hℓ G =
      (A - C (lowResidual hℓ F)) + (lowResidual hℓ G - C (lowResidual hℓ G)) +
        localRemainder n hR hr g hv hz hw hy T := by
  simp only [localResidual, localRemainder, localDefect]; abel

@[expose] def activeAdvPrice (n : ℕ) (D ℓ b R C P Q : ℝ) :=
  let K := layerCutCost n 13 17
  let p := loczPeakCost D ℓ P K
  let q := loczMassCost D ℓ P Q K
  advCost b R (advInnerCost n C Q) (advOuterCost n C Q q) (advLargeCost n D R P p)

theorem AdvectionBase.total {Z : Bands D ℓ → Slice} {n : ℕ} (V : AdvectionBase n D R b C v)
    (hb : 1 ≤ b) (hx : 2 * √b ≤ R) (hR : 0 < R) (hr : R ≤ D / 40)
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
  have h₀ := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17)
  let W i := leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (Z i))
  have hu (i : Bands D ℓ) : LocalizedBand D R b (wavelength D i)
      (loczPeakCost D ℓ P (layerCutCost n 13 17)) (loczMassCost D ℓ P Q (layerCutCost n 13 17)) (W i) := by
    simpa only [one_smul] using loczd_bands n (by norm_num : (0 : ℝ) ≤ 13)
      (by norm_num : (13 : ℝ) < 17) (by norm_num) hR hr hℓ hℓR hb₀ hp hq h
      (by norm_num : |(1 : ℝ)| ≤ 1) i
  have he : w = ∑ i, W i := hw'.trans (by
    simpa only [one_smul] using projected_active_sum n hD hR hr (fun i => (h i).smooth) 1)
  have ha := V.sum hb hx hR hr hp hq (loczPeakCost_nonneg hℓ hℓD hp h₀)
    (loczMassCost_nonneg D ℓ P hq h₀) h hu hev hez (fun _ => rfl)
  have hn : 0 ≤ A := mul_nonneg (advFactor_nonneg hb₀ hR (advInnerCost_nonneg n C hq)
    (advOuterCost_nonneg n C hq (loczMassCost_nonneg D ℓ P hq h₀))
    (advLargeCost_nonneg n hR hRD hp (loczPeakCost_nonneg hℓ hℓD hp h₀))) (by positivity)
  clear hw'; subst w
  rw [advectionCommutator_sum n hR hr V.smooth (fun i => (h i).smooth) (fun i => (hu i).smooth)]
  exact ⟨ha.1, ha.2, hn, hn⟩

end Fourier

end CriticalNS

/-!
## Local Error on the Realized Time Grid

Two strict exponent margins and an arbitrarily small prefactor may be specified freely.
There is no extra degree without time truncation, while time truncation incurs an additional log B in the bandwise sum.
-/

section

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open Damped Scale

variable (pace : Pace) {T d g U₀ M₀ p c ρ θ η₀ ε : ℝ}

private theorem eventual_defect_uncut (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε)
    (hρ : 0 < ρ) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1 / 4) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M : ℝ,
      let b := pace.B N n
      let D := 1 / pace.L d g N n
      let ℓ := D / 2 ^ k
      let S := gridSelection pace T d g N n ℓ
      let A := 2 * orbitBudget U
      let Z := M + rawBudget U
      let P₀ := potentialTop S A p hc none Z
      let Q₀ := potentialOne b γ₂ A hc Z
      let J := errorConstant Z 0 0 (longConstant b S A p hc none ρ)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      defectForce D ℓ b ρ P₀ Q₀ J n < ε * b ^ (-θ) ∧
      defectStress D ℓ b ρ P₀ Q₀ J n < ε * b ^ (-η₀) := by
  let W := timeInputCost U₀ M₀
  have hW : 0 ≤ W := timeInputCost_nonneg hu hm
  have hA := (depthCost_pos d hg γ₂_nonneg).le
  have hX : 0 ≤ topScale T d g W p hc := mul_nonneg (mul_nonneg (topFactor_nonneg p hc) hW)
    (pow_nonneg (selectionScale_pos T d hg).le _)
  have hY : 0 ≤ oneScale W hc := mul_nonneg (oneFactor_nonneg hc) hW
  have hC := linearFactor_nonneg (selectionScale T d g) hW hp hc₀ hc hρ.le le_rfl 0
  let Zp := projectedProduct (depthCost d g γ₂) (topScale T d g W p hc)
    (max (oneScale W hc) (π * 4 / 3 * topScale T d g W p hc))
  have hZp : 0 ≤ Zp := by
    have := hY.trans (le_max_left _ (π * 4 / 3 * topScale T d g W p hc))
    unfold Zp projectedProduct; positivity
  let r := max i j
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventual_time_coefficients (pace := pace) hT hd hg hW hp hc₀ hc r,
    eventually_log_selection (pace := pace) hT hd hg,
    eventually_polynomial_decay (pace := pace) hθ (mul_nonneg activeForceBase_nonneg hC) (half_pos hε) (0 + r + 50),
    eventually_polynomial_decay (pace := pace) hη (mul_nonneg activeStressBase_nonneg hC) (half_pos hε) (0 + r + 52),
    eventually_polynomial_decay (pace := pace) (hθ.trans forceDecay_lt_squareForceDecay)
      (mul_nonneg (mul_nonneg hZp (sqrtBandFactor_pos 0).le) (sqrtBandFactor_pos 1).le) (half_pos hε) (2 * r + 108),
    eventually_polynomial_decay (pace := pace) (hη.trans stressDecay_lt_squareMassDecay)
      (mul_nonneg hZp (sq_nonneg (sqrtBandFactor 0))) (half_pos hε) (2 * r + 108)]
    with N hN htc hlog h₀ h₁ h₂ h₃
  intro n k U M b D ℓ S A Z P₀ Q₀ J hℓ hU hM hU' hM'
  have hb := pace.B_pos N n; have hB := pace.B_ge_one N n; have hm₁ := adv_m_ge_one hN n
  have hD : 0 < D := one_div_pos.mpr (pace.L_pos hd _ _ _); have hℓ' := (η_pos hb γ₂).trans_le hℓ
  have hA0 := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  have hZ0 := add_nonneg hM (rawBudget_nonneg hU)
  have hWU := timeInput_polynomial hm₁ hU hu hm hU' hM'
  have hS : 4 ≤ S ∧ _ := selectionP_bounds hb.le hD hℓ' (timeCells (T / spacing b (pace.δ d g N n))).card
  have hJ0 : 0 ≤ J := errorConstant_nonneg hZ0 le_rfl (longConstant_nonneg hB hA0 hp hc₀ hc hρ S none) 0
  have hpq := htc n ℓ A Z none hℓ hA0 hZ0 hWU
  obtain ⟨hF, hSt⟩ := defect_polynomial hN hB hℓ (wavelength_le hD.le k) hA
    (lerayDepth_step (pace := pace) hd hg γ₂_nonneg hm₁ hℓ) hρ.le
    (potentialTop_nonneg S hA0 hp hc none hZ0) (potentialOne_nonneg hb γ₂ hA0 hc₀ hc hZ0) hJ0
    hX hpq.1 hpq.2.1 (band_count_polynomial hℓ' hS.2.2 hS.1 hm₁ hB hρ.le hA0 hZ0 hW hp hc₀ hc
      le_rfl le_rfl (hlog n ℓ hℓ) hWU (by simp) (by simp) none)
  exact ⟨(hF.trans_lt (add_lt_add (h₀ n) (h₂ n))).trans_eq (by ring),
    (hSt.trans_lt (add_lt_add (h₁ n) (h₃ n))).trans_eq (by ring)⟩

end CriticalNS.Scheme

end

namespace CriticalNS

open Damped Chart Radial Rotations Scale

/-!
## Pointwise-in-Time Bounds for Remainders of the Localized Equation

A nonzero prior velocity can occur only when the normalized energy exceeds 2, where the gate equals 1
and the extended radius equals the actual radius. At all other times the advection term vanishes identically,
while the linear term retains derivatives of the gate.
-/

section

variable {D b a c q P Q K ρ J α β t : ℝ} {E : ℝ → ℝ} {n k : ℕ}

theorem Scale.active_gate_radius (ha : 0 < a) (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (ht : 2 ≤ energyTime E b a t) (c : ℝ) :
    gateTime E b a q t = 1 ∧ extendedRadius E c b a q t = shellRadius E c b a t := by
  have hg : gateTime E b a q t = 1 := switch_one hq (h₀.trans ht)
  exact ⟨hg,(gateTime_on ha hq (hg.trans_ne one_ne_zero) c).2⟩

variable [CriticalNS.Scale.Exponents]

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

end Scale

end

/-!
## Deriving the Localized Equation from Physical Induction Hypotheses

The prior velocity is Leray-projected before rescaling units. Quiet region, vorticity support, and energy hold at all times.
The time derivative, localized equation, and both error bounds share a single full-measure set.
-/

section

open Pulse

variable {D l b a c q α β t : ℝ} {n k : ℕ} {E : ℝ → ℝ}

theorem Scheme.PhysicalBounds.rescaled_energy {V Y : Velocity} {r : ℝ} {A : ℝ → Residual}
    (h : Scheme.PhysicalBounds E b a r V Y A) (hE : ∀ s, 0 ≤ E s)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) :
    physicalEnergy (1/l) (rescaledVelocity b l V t) ≤ energyTime E b a t := by
  subst a
  rw [rescaledVelocity_energy hb hl,energyTime,mul_div_cancel_left₀ _ hb.ne']
  have ha := mul_pos hb hl
  have he := (h.energy_gap (timeUnit b l * t)).2.1
  exact div_le_div_of_nonneg_right (sub_nonneg.mp ((le_min (hE _) ha.le).trans he)) ha.le

variable [CriticalNS.Scale.Exponents]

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

variable {K : ℝ≥0} {ρ P Q J : ℝ} {F G : ℝ → Residual}
  {U X Y : Bands (1 / l) (wavelength (1 / l) k) → Velocity}

theorem LocatedInput.localres (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b * l = a) (ha : 0 < a) (hq : 0 < q) (h₀ : 5 * q ≤ 2)
    (hδ : a * q ≤ 1 + supEnergy E) (hℓ : η b γ₂ ≤ wavelength (1 / l) k)
    (hR : ∀ t, 1 ≤ extendedRadius E c b a q t)
    (hℓR : ∀ t, wavelength (1 / l) k ≤ extendedRadius E c b a q t)
    (hx : ∀ t, 2 ≤ energyTime E b a t → 2 * √b ≤ shellRadius E c b a t)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (z : TimeCorrection (one_div_pos.mpr hl) k b ρ P Q J α β
      (rescaledVelocity b l (projectVelocity W)) F G U X Y)
    (hX : ∀ i, BoundedPartialsOn (X i) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl (1 / l) (U i t)))
    (heT : ∀ t, EquivariantResidual (z.residual t)) :
    let D := 1 / l; let ν := (√b)⁻¹
    let v := rescaledVelocity b l (projectVelocity W); let v' := rescaledSlope b l (projectVelocity H)
    let A₀ := rescaledResidual b l A; let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall (zero_lt_one.trans_le hb) ha hq hδ α β
    let Z := totalVelocity D U; let T := totalVelocity D X
    let u := m.projected Z; let u' := m.projectedSlope Z T
    let hD := one_div_pos.mpr hl; let hlp := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      ∃ (hR₀ : 0 < R t) (hr : R t ≤ D / 40) (hv : SmoothSlice (v t))
        (hz : SmoothSlice (Z t)) (hu : SmoothSlice (u t)) (_ : SmoothSlice (u' t))
        (hy : LinearBounds D (layer n (R t) 17 / D)
          (linearForceFactor n c K P Q * linearForceSeries b (R t) k)
          (linearStressFactor n c K P Q * linearStressSeries b (R t)) (m.linear D ν Z t)),
        let χ := gateTime E b a q t; let C := gatedLayer n hR₀ hr χ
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
  have hD' : D = b / a := by rw [← heq]; unfold D; field_simp
  have hv : GlobalTrace v v' := h.trace.leray.rescale hb₀ hl
  have hw := h.trace.rescale hb₀ hl
  have ht := z.localres hX hab he n hE hK hc hsmall hb₀ ha hq hδ hP hQ hD'
    (fun t _ => hv.smooth t) (.of_forall fun t => gate_or_quiet hq h₀ (h.rescaled_quiet hb₀ hl heq t))
  filter_upwards [ht, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (h.project_eqn hb₀ hl g), ae_restrict_of_ae hv.slope] with t hi hm hA hv'
  obtain ⟨hR₀, hr, hv₀, hz, hu, hu', hy, _, heq', hd⟩ := hi
  refine ⟨hR₀, hr, hv₀, hz, hu, hu', hy, ?_⟩
  intro χ C S M
  have hμ : (∫ x, v t x ∂dx) = 0 := by unfold v; rw [rescale_project h.trace.smooth]; exact integral_leray (hw.smooth _)
  have hdiv : divergenceX (v t) = 0 := by unfold v; rw [rescale_project h.trace.smooth]; exact divergenceX_leray (hw.smooth _)
  have hev : Equivariant (v t) := by
    unfold v; rw [rescale_project h.trace.smooth]; exact equivariant_leray (hw.smooth _) (equivariant_scale (h.equiv _) _)
  have hΔ := rescaledVelocity_laplace (t := t) hb₀ hl (h.trace.leray.smooth _) (g.laplace _)
  have hu'eq := moving_projected_at n hE hc hsmall hb₀ ha hq hδ α β hz hR₀ hD hD'
  dsimp only at hu'eq
  have hc₀ : DualPrice D (advectionCommutator n hR₀ hr hv₀ hz hu)
      (localAdvPrice n E c b a D (wavelength D k) P Q t)
      (localAdvPrice n E c b a D (wavelength D k) P Q t) := by
    dsimp only [localAdvPrice]
    by_cases ht' : 2 < energyTime E b a t
    · obtain ⟨hg', hs⟩ := active_gate_radius ha hq h₀ ht'.le c
      have V := advectionBase_of_shell n hR₀ hr hb₀ hE hc hv₀ hμ hdiv
        (by rw [hs]; exact h.rescaled_curl hb₀ hl heq t) ((physicalL1_laplace hD _).trans_le hΔ)
        (g.rescaled_energy hE.nonneg hb₀ hl heq t) hs
      rw [hg', one_smul] at hu'eq; rw [ite_eq_left ht', ← hs]
      exact V.total hb ((hx t ht'.le).trans_eq hs.symm) hR₀ hr (wavelength_pos hD k)
        (hℓR t) hP hQ (fun i => (z.zall i hm).2) hev (he t hm) hz hu hu'eq
    · have hq0 := h.rescaled_quiet hb₀ hl heq t (le_of_not_gt ht')
      rw [ite_eq_right ht', advectionCommutator, advectiveResidual_zero hD hv₀ hu hq0,
        advectiveResidual_zero hD hv₀ hz hq0, map_zero, sub_zero]
      exact DualPrice.zero D
  have hc₁ := z.local_defect_bound hm n hb hℓ (hR t) hr (hℓR t) hρ hP hQ hJ hv₀ hμ hdiv hΔ
    (heT t) (equivariant_sum (he t hm)) hu hu'eq (gateTime_abs E b a q t)
  have hc₂ := hy.dual hD (mul_nonneg (linearStressFactor_nonneg n c P K.coe_nonneg hQ)
    (linearStressSeries_nonneg hb₀ hR₀))
  exact ⟨heq' (A₀ t) (v' t) hv' hA,
    localResidual_source n hR₀ hr hlp χ hv₀ hz hu hy.smooth _ _ _ _,
    (hc₂.add hc₀).add hc₁, hd⟩

end Scheme

end

/-!
## Joint Estimate of Localization Remainders Across All Grids

Ensure the extended radius covers the final wavelength, including in quiet regions.
The sum of the two commutators attains any exponent below 1/2. Combined with the bandwise projection error and local square,
the force and stress attain any exponents below 2/25 and 9/100, respectively.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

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

end Scale
namespace Scheme

theorem eventual_remainder_uncut (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (hρ : 0 < ρ) (i j : ℕ)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ,
      let d := 1 + supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1 / pace.L d γ₁ N n
      let ℓ := D / 2 ^ k
      let S := gridSelection pace T d γ₁ N n ℓ
      let A := 2 * orbitBudget U
      let Z := M + rawBudget U
      let P₀ := potentialTop S A p hκ none Z
      let Q₀ := potentialOne b γ₂ A hκ Z
      let J := errorConstant Z 0 0 (longConstant b S A p hκ none ρ)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      remainderForce n k E c b a D (η b γ₁) K ρ P₀ Q₀ J t < ε * b ^ (-θ) ∧
      remainderStress n k E c b a D (η b γ₁) K ρ P₀ Q₀ J t < ε * b ^ (-η₀) := by
  have hθ2 : θ < 1 / 2 := hθ.trans (forceDecay_lt_stressDecay.trans stressDecay_lt_half)
  have hη2 : η₀ < 1 / 2 := hη.trans stressDecay_lt_half
  filter_upwards [eventual_linear_grid (pace := pace) hE hc hK hT hu hm hp hκ₀ hκ i j
      (hθ2.trans half_lt_radiusExp) (hη2.trans half_lt_linearStressDecay) (half_pos (half_pos hε)),
    eventual_advection_grid (pace := pace) hE hc hT hu hm hp hκ₀ hκ i j (max_lt hθ2 hη2) (half_pos (half_pos hε)),
    eventual_defect_uncut (pace := pace) hT (start_pos hE) γ₁_pos.le hθ hη (half_pos hε) hρ hu hm
      hp hκ₀ hκ i j] with N hl hv hd
  intro n k U M t d b a D ℓ S A Z P₀ Q₀ J hℓ hU hM h₂ h₃
  have hb : 0 < b := pace.B_pos N n; have hb₁ : 1 ≤ b := pace.B_ge_one N n
  have hV : localAdvPrice n E c b a D ℓ P₀ Q₀ t < ε / 2 / 2 * b ^ (-max θ η₀) := by
    unfold localAdvPrice; split
    next h => exact hv n k U M t none h.le hℓ hU hM h₂ h₃
    next => positivity
  have hj {x : ℝ} (hx : x ≤ max θ η₀) : localAdvPrice n E c b a D ℓ P₀ Q₀ t < ε / 2 / 2 * b ^ (-x) :=
    hV.trans_le (by gcongr)
  obtain ⟨hF, hS⟩ := hl n k U M t none hℓ hU hM h₂ h₃
  obtain ⟨hf, hs⟩ := hd n k U M hℓ hU hM h₂ h₃
  exact ⟨((add_lt_add (add_lt_add hF (hj (le_max_left θ η₀))) hf).trans_eq (by ring)),
    ((add_lt_add (add_lt_add hS (hj (le_max_right θ η₀))) hs).trans_eq (by ring))⟩

end Scheme

end

end CriticalNS
