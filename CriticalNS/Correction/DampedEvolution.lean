module

public import CriticalNS.Correction.CellCorrections
public import CriticalNS.Correction.DampedAdvection
public import CriticalNS.Vortex.PrimaryWindows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Vortex.ResidualRotation

/-!
# Damped Velocity Evolution, Frobenius Pairings, Pointwise Equations, and Leray Jets

Monograph chapter `CriticalNS.Correction.DampedEvolution` consolidating 12 topological layer sections.
-/

public section
noncomputable section

section Shard_DampedVelocity

/-!
# Lifting from the Potential Equation to the Velocity Equation

Retain the pre-projection identity first. Coarse drift, fine drift, and quadratic terms each form tensors,
with the potential error written directly as a skew-symmetric matrix. Every physical divergence carries only a single L⁻¹.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory

variable {u v f g H E G : Slice} {L r₀ ν : ℝ}

theorem divergenceX_sum {ι : Type} [Fintype ι] {V : ι → Slice} (hV : ∀ i, SmoothSlice (V i)) :
    divergenceX (∑ i, V i) = ∑ i, divergenceX (V i) := by
  funext x
  simp only [divergenceX,Finset.sum_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (y : Torus) : (∑ i, V i y) j = ∑ i, V i y j :=
    map_sum (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (fun i => V i y) Finset.univ
  simp only [he,partialX_sum _ (g := fun i y => V i y j) (fun i _ => hV i j)]

private theorem divergenceX_coarse (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0) (r₀ : ℝ) :
    divergenceX (coarseVelocity L r₀ v) = 0 := by
  rw [coarseVelocity, ← Finset.sum_coe_sort (retained L r₀),
    divergenceX_sum (fun i : ↥(retained L r₀) => smooth_oldBand hL i v)]
  exact Finset.sum_eq_zero fun i _ => divergence_multiplier_zero
    (finite_bandSymbol (div_pos (wavelength_pos hL i) hL)) hv hz

private theorem divergenceX_fine (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0) (r₀ : ℝ) :
    divergenceX (fineVelocity L r₀ v) = 0 := by
  rw [fineVelocity,divergenceX_sub hv (smooth_coarse hL _ _),
    divergenceX_coarse hL hv hz,hz]
  funext x
  simp

@[expose] def skewMatrix (f : Slice) : TensorField := fun i j =>
  (if j = i+1 then (fun x => f x (i+2)) else 0) -
  (if j = i+2 then (fun x => f x (i+1)) else 0)

private theorem smooth_skewMatrix (hf : SmoothSlice f) : SmoothTensor (skewMatrix f) := by
  intro i j
  have he (p : Prop) [Decidable p] (k : Axis) :
      SmoothScalar (if p then (fun x => f x k) else 0) := by
    split
    · exact hf _
    · exact contDiff_const
  exact ContDiff.sub (he _ _) (he _ _)

private theorem physicalDiv_skewMatrix (hf : SmoothSlice f) (L : ℝ) :
    physicalDiv L (skewMatrix f) = physicalCurl L f := by
  have he (p : Prop) [Decidable p] (k j : Axis) (x : Torus) :
      partialX j (if p then (fun y => f y k) else 0) x =
        if p then partialX j (fun y => f y k) x else 0 := by
    split <;> simp [partialX]
  have hs (p : Prop) [Decidable p] (k : Axis) :
      SmoothScalar (if p then (fun y => f y k) else 0) := by
    split
    · exact hf _
    · exact contDiff_const
  have ha (i j : Axis) (x : Torus) :
      partialX j (skewMatrix f i j) x =
        (if j=i+1 then partialX j (fun y => f y (i+2)) x else 0) -
        (if j=i+2 then partialX j (fun y => f y (i+1)) x else 0) := by
    rw [← he,← he]
    exact congrFun (partialX_sub (hs _ _) (hs _ _) j) x
  ext x i
  simp only [physicalDiv,physicalCurl,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,
    tensorDiv_apply,ha,Finset.sum_sub_distrib,curlX_apply]
  simp

@[expose] def advectiveStress (u f : Slice) : TensorField := outerTensor u f + outerTensor f u

theorem smooth_advectiveStress (hu : SmoothSlice u) (hf : SmoothSlice f) :
    SmoothTensor (advectiveStress u f) :=
  smoothTensor_add (smooth_outerTensor hu hf) (smooth_outerTensor hf hu)

theorem physicalDiv_advectiveStress (hu : SmoothSlice u) (hf : SmoothSlice f)
    (hu₀ : divergenceX u = 0) (hf₀ : divergenceX f = 0) (L : ℝ) :
    physicalDiv L (advectiveStress u f) = physicalAdvection L u f + physicalAdvection L f u := by
  rw [advectiveStress,physicalDiv_add (smooth_outerTensor hu hf) (smooth_outerTensor hf hu),
    physicalDiv_outer hu hf hf₀,physicalDiv_outer hf hu hu₀,add_comm]

theorem advectiveStress_add (u v f : Slice) :
    advectiveStress (u+v) f = advectiveStress u f + advectiveStress v f := by
  ext i j x
  simp only [advectiveStress,outerTensor,Pi.add_apply,PiLp.add_apply,mul_add,add_mul]
  abel

theorem advectiveStress_sum {ι : Type} [Fintype ι] (u : Slice) (V : ι → Slice) :
    advectiveStress u (∑ i, V i) = ∑ i, advectiveStress u (V i) := by
  ext i j x
  have he (k : Axis) : (∑ a, V a x) k = ∑ a, V a x k :=
    map_sum (EuclideanSpace.proj k : Vec →L[ℝ] ℝ) (fun a => V a x) Finset.univ
  simp only [advectiveStress,outerTensor,Pi.add_apply,Finset.sum_apply,he,Finset.mul_sum,
    Finset.sum_mul,Finset.sum_add_distrib]

@[expose] def correctionStress (L r₀ : ℝ) (v f E : Slice) : TensorField :=
  skewMatrix E + curlStress L (coarseVelocity L r₀ v) f +
    advectiveStress (fineVelocity L r₀ v) (physicalCurl L f)

theorem smooth_correctionStress (hL : 0 < L) (hv : SmoothSlice v) (hf : SmoothSlice f)
    (hE : SmoothSlice E) (r₀ : ℝ) : SmoothTensor (correctionStress L r₀ v f E) :=
  smoothTensor_add (smoothTensor_add (smooth_skewMatrix hE)
    (smooth_curlStress (smooth_coarse hL r₀ v) hf L))
    (smooth_advectiveStress (smooth_fine hL r₀ hv) (smooth_physicalCurl hf L))

theorem velocity_equation (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hH : SmoothSlice H) (hE : SmoothSlice E) (hG : SmoothSlice G)
    (he : H + transportPart L ν (coarseVelocity L r₀ v) f = E - G) :
    let z := physicalCurl L f
    physicalCurl L H - ν • physicalLaplace L z + physicalDiv L (advectiveStress v z) =
      physicalDiv L (correctionStress L r₀ v f E) - physicalCurl L G := by
  let u := coarseVelocity L r₀ v
  let g := fineVelocity L r₀ v
  let z := physicalCurl L f
  have hu := smooth_coarse hL r₀ v
  have hg := smooth_fine hL r₀ hv
  have h₀ := divergenceX_coarse hL hv hz r₀
  have hZ := smooth_physicalCurl hf L
  have h₁ := congrArg (physicalCurl L) he
  rw [physicalCurl_add hH (smooth_transportPart hu hf _ _),transportPart,
    physicalCurl_sub (smooth_physicalAdvection hu hf _) ((smooth_physicalLaplace hf L).smul _),
    physicalCurl_smul (smooth_physicalLaplace hf L),physicalCurl_laplace hf,
    physicalCurl_sub hE hG] at h₁
  have h₂ : advectiveStress v z = advectiveStress u z + advectiveStress g z := by
    rw [← advectiveStress_add,show u+g = v from add_sub_cancel _ _]
  dsimp only
  rw [h₂,physicalDiv_add (smooth_advectiveStress hu hZ) (smooth_advectiveStress hg hZ),
    physicalDiv_advectiveStress hu hZ h₀ (physicalCurl_divergence hf L),correctionStress,
    physicalDiv_add (smoothTensor_add (smooth_skewMatrix hE) (smooth_curlStress hu hf L))
      (smooth_advectiveStress hg hZ),
    physicalDiv_add (smooth_skewMatrix hE) (smooth_curlStress hu hf L),
    physicalDiv_skewMatrix hE,div_curlStress hu hf h₀,curlDefect_eq hu hf,
    eq_sub_iff_add_eq.mp h₁ |>.symm]
  abel

theorem physicalLaplace_sum {ι : Type} [Fintype ι] {Z : ι → Slice} (hZ : ∀ i, SmoothSlice (Z i))
    (L : ℝ) : physicalLaplace L (∑ i, Z i) = ∑ i, physicalLaplace L (Z i) := by
  simp only [physicalLaplace,laplacianSlice,partialSlice_sum hZ,
    partialSlice_sum (fun i => smooth_partialSlice (hZ i) _),Finset.smul_sum]
  rw [Finset.sum_comm]

private theorem velocity_equation_sum {ι : Type} [Fintype ι] {Z X J : ι → Slice} {R : ι → TensorField}
    (hv : SmoothSlice v) (hZ : ∀ i, SmoothSlice (Z i)) (hR : ∀ i, SmoothTensor (R i))
    (he : ∀ i, X i - ν • physicalLaplace L (Z i) + physicalDiv L (advectiveStress v (Z i)) =
      physicalDiv L (R i) - J i) :
    let z := ∑ i, Z i
    (∑ i, X i) - ν • physicalLaplace L z +
      physicalDiv L (advectiveStress v z + outerTensor z z) =
    physicalDiv L (outerTensor z z + ∑ i, R i) - ∑ i, J i := by
  let z := ∑ i, Z i
  have hz : SmoothSlice z := smoothSlice_sum _ fun i _ => hZ i
  have hh := smooth_outerTensor hz hz
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ)
    (fun i _ => he i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum,← physicalLaplace_sum hZ,← physicalDiv_sum
      (fun i => smooth_advectiveStress hv (hZ i)),← advectiveStress_sum,
      ← physicalDiv_sum hR] at hs
  dsimp only
  rw [physicalDiv_add (smooth_advectiveStress hv hz) hh,
    physicalDiv_add hh (smoothTensor_sum hR),← add_assoc,hs]
  abel

end CriticalNS.Damped

end Shard_DampedVelocity

section Shard_DampedEvolution

/-!
# Time Primitives for the Velocity Equation and Sum Over Retained Bands

Apply the curl to the pointwise ordered-derivative primitive first, then sum over finitely many bands.
Time-derivative representatives may vary only on a null set, while the velocity takes its continuous version on the whole window.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter Chart
open scoped ENNReal RealInnerProductSpace

variable {a b t L d B r₀ ℓ A c p U ν : ℝ} {v P H : Velocity}

theorem TimePrimitive.of_components {X Y : ℝ → Vec}
    (h : ∀ i, TimePrimitive (fun t => X t i) (fun t => Y t i) a b) :
    TimePrimitive X Y a b := by
  have hi : IntegrableOn Y (Icc a b) := integrable_of_components (fun i => (h i).integrable)
  refine ⟨hi, fun r hr => ?_⟩
  ext i
  let L := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  have hj : IntegrableOn Y (Ioc a r) :=
    hi.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr.2))
  exact ((h i).value r hr).trans (L.integral_comp_comm hj)

theorem TimePrimitive.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X Y : ℝ → E} (h : TimePrimitive X Y a b) (c : ℝ) :
    TimePrimitive (fun t => c • X t) (fun t => c • Y t) a b :=
  h.map (c • ContinuousLinearMap.id ℝ E)

theorem physicalCurl_primitive (L : ℝ) (x : Torus)
    (h : ∀ i, TimePrimitive (fun t => partialSlice i (P t) x)
      (fun t => partialSlice i (H t) x) a b) :
    TimePrimitive (fun t => physicalCurl L (P t) x) (fun t => physicalCurl L (H t) x) a b := by
  apply TimePrimitive.of_components
  intro i
  simp only [physicalCurl_apply]
  have hc (j k : Axis) := ((h j).smul L⁻¹).map (EuclideanSpace.proj k : Vec →L[ℝ] ℝ)
  exact (hc (i+1) (i+2)).sub (hc (i+2) (i+1))

theorem physicalCurl_primitive_partials (L : ℝ) (x : Torus)
    (hP : ∀ t ∈ Icc a b, SmoothSlice (P t))
    (hH : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (h : ∀ l, TimePrimitive (fun t => partialsSlice l (P t) x)
      (fun t => partialsSlice l (H t) x) a b) (l : List Axis) :
    TimePrimitive (fun t => partialsSlice l (physicalCurl L (P t)) x)
      (fun t => partialsSlice l (physicalCurl L (H t)) x) a b := by
  have he {f : Slice} (hf : SmoothSlice f) :
      physicalCurl L (partialsSlice l f) x = partialsSlice l (physicalCurl L f) x := by
    rw [physicalCurl,physicalCurl,partialsSlice_smul (smooth_curlX hf),partialsSlice_curlX hf]
  exact (physicalCurl_primitive L x (P := fun t => partialsSlice l (P t))
    (H := fun t => partialsSlice l (H t)) (fun i => h (i::l))).congr
      (fun t ht => he (hP t ht)) (hH.mono fun _ ht => he ht)

section Band
variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ}
    {Y : ι → ℝ → Slice} {Z : ↥I → ℝ → Residual}

private theorem smooth_correctedSlope (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ)
    (hZ : ∀ j : ↥I, forceNorm (Z j t) ≠ ∞) :
    SmoothSlice (correctedSlope hd hL ν r₀ v a b s ω Y Z t) :=
  (smooth_prefixSlope hL h₀ hv ht hs hY ω ν).sub
    (smoothSlice_sum _ fun j _ => smooth_bandPotential hd hL (hZ j))

private theorem band_velocity_equation (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : TransportOn v a b) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) {S : Finset Freq} {lo hi : ↥I → ℝ}
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) U (Z j))
    (hZ : ∀ j : ↥I, forceNorm (Z j t) ≠ ∞) :
    let f := correctedPotential hd hL r₀ v a b s ω Y h t
    let z := physicalCurl L f
    let E := potentialError hd hL ν r₀ v a b s ω Y h t
    physicalCurl L (correctedSlope hd hL ν r₀ v a b s ω Y Z t) - ν • physicalLaplace L z +
      physicalDiv L (advectiveStress (v t) z) =
    physicalDiv L (correctionStress L r₀ (v t) f E) - physicalCurl L (bandSourceSum hd hL Z t) :=
  velocity_equation hL (hv.smooth t ht) (hv.div t ht)
    (smooth_correctedPotential hd hL h₀ hv.continuous ht hs hY ω h)
    (smooth_correctedSlope hd hL h₀ hv.continuous ht hs hY ω ν hZ)
    (smooth_potentialError hd hL h₀ hv.continuous ht hs hY ω ν h)
    (smoothSlice_sum _ fun j _ => smooth_bandPotential hd hL (hZ j))
    (potential_equation hd hL h₀ hv.continuous ht hs hY ω ν h)

end Band


section Sum

variable {ι : Type} [Fintype ι] {F G : ι → Velocity}

private theorem timePrimitive_sum_partials
    (hF : ∀ j, ∀ t ∈ Icc a b, SmoothSlice (F j t))
    (hG : ∀ j, ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (G j t))
    (h : ∀ j l x, TimePrimitive (fun t => partialsSlice l (F j t) x)
      (fun t => partialsSlice l (G j t) x) a b) (l : List Axis) (x : Torus) :
    TimePrimitive (fun t => partialsSlice l (∑ j, F j t) x)
      (fun t => partialsSlice l (∑ j, G j t) x) a b := by
  refine (TimePrimitive.sum (I := Finset.univ) (fun j _ => h j l x)).congr ?_ ?_
  · intro r hr
    dsimp only
    rw [partialsSlice_sum (fun j => hF j r hr),Finset.sum_apply]
  filter_upwards [ae_all_iff.mpr hG] with r hr
  rw [partialsSlice_sum (fun j => hr j),Finset.sum_apply]

@[expose] def totalVelocity (L : ℝ) (F : ι → Velocity) (t : ℝ) : Slice :=
  ∑ j, physicalCurl L (F j t)

@[expose] def totalStress (L : ℝ) (r : ι → ℝ) (v : Velocity) (F E : ι → Velocity) (t : ℝ) : TensorField :=
  outerTensor (totalVelocity L F t) (totalVelocity L F t) +
    ∑ j, correctionStress L (r j) (v t) (F j t) (E j t)

theorem smooth_totalVelocity (L : ℝ) (h : ∀ j, SmoothSlice (F j t)) :
    SmoothSlice (totalVelocity L F t) :=
  smoothSlice_sum _ fun j _ => smooth_physicalCurl (h j) L

theorem totalVelocity_mean (L : ℝ) (h : ∀ j, SmoothSlice (F j t)) :
    (∫ x,totalVelocity L F t x ∂dx) = 0 := by
  simp only [totalVelocity,Finset.sum_apply]
  rw [integral_finsetSum _ (fun j _ => (smooth_physicalCurl (h j) L).integrable)]
  exact Finset.sum_eq_zero fun j _ => physicalCurl_zero_mean (h j) _

theorem totalVelocity_solenoidal (L : ℝ) (h : ∀ j, SmoothSlice (F j t)) :
    divergenceX (totalVelocity L F t) = 0 := by
  rw [totalVelocity,divergenceX_sum (fun j => smooth_physicalCurl (h j) L)]
  exact Finset.sum_eq_zero fun j _ => physicalCurl_divergence (h j) _

private theorem smooth_totalStress {E : ι → Velocity} (hL : 0 < L) (r : ι → ℝ)
    (hv : SmoothSlice (v t)) (hF : ∀ j, SmoothSlice (F j t)) (hE : ∀ j, SmoothSlice (E j t)) :
    SmoothTensor (totalStress L r v F E t) :=
  smoothTensor_add (smooth_outerTensor (smooth_totalVelocity L hF) (smooth_totalVelocity L hF))
    (smoothTensor_sum fun j => smooth_correctionStress hL hv (hF j) (hE j) _)

theorem totalVelocity_primitive
    (hF : ∀ j, ∀ t ∈ Icc a b, SmoothSlice (F j t))
    (hG : ∀ j, ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (G j t))
    (h : ∀ j l x, TimePrimitive (fun t => partialsSlice l (F j t) x)
      (fun t => partialsSlice l (G j t) x) a b) (L : ℝ) (l : List Axis) (x : Torus) :
    TimePrimitive (fun t => partialsSlice l (totalVelocity L F t) x)
      (fun t => partialsSlice l (totalVelocity L G t) x) a b :=
  timePrimitive_sum_partials (F := fun j t => physicalCurl L (F j t))
    (G := fun j t => physicalCurl L (G j t))
    (fun j t ht => smooth_physicalCurl (hF j t ht) L)
    (fun j => (hG j).mono fun _ hj => smooth_physicalCurl hj L)
    (fun j l x => physicalCurl_primitive_partials L x (hF j) (hG j) (fun m => h j m x) l) l x

end Sum

/-! Single-band time identity and spatial regularity. Here P, H, E denote the potential, time-derivative representative, and potential error,
and G is the projected source to be cancelled on the right-hand side of the velocity equation. -/
structure BandEvolution (L ν r₀ a b : ℝ) (v P H E G : Velocity) : Prop where
  smooth : ∀ t ∈ Icc a b, SmoothSlice (P t)
  slope : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)
  error : ∀ t ∈ Icc a b, SmoothSlice (E t)
  primitive : ∀ l x, TimePrimitive (fun t => partialsSlice l (P t) x)
    (fun t => partialsSlice l (H t) x) a b
  equation : ∀ᵐ t ∂volume.restrict (Icc a b),
    let z := physicalCurl L (P t)
    physicalCurl L (H t) - ν • physicalLaplace L z + physicalDiv L (advectiveStress (v t) z) =
      physicalDiv L (correctionStress L r₀ (v t) (P t) (E t)) - G t

theorem BandEvolution.sum {ι : Type} [Fintype ι] {F G E J : ι → Velocity} {r : ι → ℝ}
    (hL : 0 < L) (hv : ∀ t ∈ Icc a b, SmoothSlice (v t))
    (h : ∀ i, BandEvolution L ν (r i) a b v (F i) (G i) (E i) (J i)) :
    let z := totalVelocity L F
    let X := totalVelocity L G
    let R := totalStress L r v F E
    (∀ t ∈ Icc a b, SmoothSlice (z t) ∧ (∫ x,z t x ∂dx) = 0 ∧
      divergenceX (z t) = 0 ∧ SmoothTensor (R t)) ∧
    (∀ l x, TimePrimitive (fun t => partialsSlice l (z t) x)
      (fun t => partialsSlice l (X t) x) a b) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      X t - ν • physicalLaplace L (z t) +
        physicalDiv L (advectiveStress (v t) (z t) + outerTensor (z t) (z t)) =
          physicalDiv L (R t) - ∑ i, J i t) := by
  refine ⟨fun t ht => ?_,totalVelocity_primitive (fun i => (h i).smooth)
    (fun i => (h i).slope) (fun i => (h i).primitive) L,?_⟩
  · have hf (i : ι) := (h i).smooth t ht
    exact ⟨smooth_totalVelocity L hf,totalVelocity_mean L hf,totalVelocity_solenoidal L hf,
      smooth_totalStress hL r (hv t ht) hf (fun i => (h i).error t ht)⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_all_iff.mpr (fun i => (h i).equation)]
    with t ht he
  exact velocity_equation_sum (hv t ht) (fun i => smooth_physicalCurl ((h i).smooth t ht) L)
    (fun i => smooth_correctionStress hL (hv t ht) ((h i).smooth t ht)
      ((h i).error t ht) (r i)) he

section Joint

variable {o q : ℤ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
    {hc : c < 1/4} {w : Bands L ℓ}

theorem JointBound.evolution (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    {J : Velocity} (hJ : ∀ᵐ t, physicalCurl L (bandSourceSum (wavelength_pos hL w) hL Z t) = J t)
    (T : Option ℝ)
    (hprimitive : ∀ l x,
      let hd := wavelength_pos hL w
      let r₀ := coarseRadius B (wavelength L w)
      TimePrimitive (fun t => partialsSlice l
        (correctedPotential hd hL r₀ v a b s (timeWeights T s) Y h t) x)
        (fun t => partialsSlice l
          (correctedSlope hd hL (√B)⁻¹ r₀ v a b s (timeWeights T s) Y Z t) x) a b) :
    let hd := wavelength_pos hL w
    let r₀ := coarseRadius B (wavelength L w)
    BandEvolution L (√B)⁻¹ r₀ a b v
      (correctedPotential hd hL r₀ v a b s (timeWeights T s) Y h)
      (correctedSlope hd hL (√B)⁻¹ r₀ v a b s (timeWeights T s) Y Z)
      (potentialError hd hL (√B)⁻¹ r₀ v a b s (timeWeights T s) Y h) J := by
  have hd := wavelength_pos hL w
  have h₀ := hd.trans_le (coarseRadius_ge hB hd)
  have hf (t : ℝ) (j : ℤ) (hj : j ∈ Finset.Ico o q) := (hy.1 j hj).smooth hd hL t
  refine ⟨fun t ht => smooth_correctedPotential hd hL h₀ hv.continuous ht hs (hf t) _ h,
    ?_,fun t ht => smooth_potentialError hd hL h₀ hv.continuous ht hs (hf t) _ _ h,
    hprimitive,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (finite_sources_ae h)]
      with t ht ht'
    exact smooth_correctedSlope hd hL h₀ hv.continuous ht hs (hf t) _ _ ht'
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (finite_sources_ae h),
    ae_restrict_of_ae hJ] with t ht ht' he
  have hh := band_velocity_equation hd hL h₀ hv ht hs (hf t) (timeWeights T s) (√B)⁻¹ h ht'
  exact hh.trans (congrArg (fun x => _ - x) he)

end Joint
end CriticalNS.Damped

end Shard_DampedEvolution

section Shard_DampedFrobenius

/-!
# Pointwise Frobenius Bounds for the Curl Commutator

Apply the three-dimensional cross product row by row and sum the squares over rows. Potential derivatives and derivative words share the same mass,
and the skew-symmetric matrix of the potential error carries an exact norm factor of √2.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory
open scoped RealInnerProductSpace

variable {L d : ℝ} {u f : Slice} {x : Torus}

@[expose] def gradRow (L : ℝ) (u : Slice) (x : Torus) (i : Axis) : Vec :=
  WithLp.toLp 2 fun j => physicalDiff L j u x i

private theorem gradRow_apply (L : ℝ) (u : Slice) (x : Torus) (i j : Axis) :
    gradRow L u x i j = physicalDiff L j u x i := rfl

private theorem gradient_norm_sq (L : ℝ) (u : Slice) (x : Torus) :
    ‖spatialGradient L u x‖^2 = ∑ i, ‖gradRow L u x i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [EuclideanSpace.norm_sq_eq,gradRow_apply]
  rw [Finset.sum_comm]
  rfl

private theorem norm_gradRow_le (L : ℝ) (u : Slice) (x : Torus) (i : Axis) :
    ‖gradRow L u x i‖ ≤ ‖spatialGradient L u x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [gradient_norm_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖gradRow L u x j‖) (Finset.mem_univ i)

theorem norm_diff_le_gradient (L : ℝ) (u : Slice) (x : Torus) (i : Axis) :
    ‖physicalDiff L i u x‖ ≤ ‖spatialGradient L u x‖ := PiLp.norm_apply_le (spatialGradient L u x) i

theorem norm_gradient_le_sum (L : ℝ) (u : Slice) (x : Torus) :
    ‖spatialGradient L u x‖ ≤ ∑ i, ‖physicalDiff L i u x‖ := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg (physicalDiff L j u x)

private theorem advect_inner (L : ℝ) (u f : Slice) (x : Torus) (i : Axis) :
    physicalAdvection L u f x i = ⟪u x,gradRow L f x i⟫ := by
  rw [physicalAdvection_coord,Hill.inner_sum]
  rfl

theorem norm_advection (L : ℝ) (u f : Slice) (x : Torus) :
    ‖physicalAdvection L u f x‖ ≤ ‖u x‖ * ‖spatialGradient L f x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,gradient_norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [advect_inner,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

private theorem skewMatrix_norm (f : Slice) (x : Torus) :
    ‖tensorValue (skewMatrix f) x‖ = √2 * ‖f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [tensorValue_norm_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
  norm_num [skewMatrix]
  simp only [show (0:Axis)+1=1 from rfl, show (0:Axis)+2=2 from rfl,
    show (1:Axis)+1=2 from rfl, show (1:Axis)+2=0 from rfl,
    show (2:Axis)+1=0 from rfl, show (2:Axis)+2=1 from rfl]
  ring

private theorem skewMatrix_gradient (L : ℝ) (u f : Slice) (x : Torus) :
    ⟪-spatialGradient L u x,tensorValue (skewMatrix f) x⟫ =
      ⟪physicalCurl L u x,f x⟫ := by
  rw [inner_neg_left,PiLp.inner_apply]
  have he (i j : Axis) : tensorValue (skewMatrix f) x j i = skewMatrix f i j x := rfl
  have hg (i j : Axis) : spatialGradient L u x j i = physicalDiff L j u x i := rfl
  simp only [Hill.inner_sum,physicalCurl_apply,hg,he,Fin.sum_univ_three]
  norm_num [skewMatrix]
  simp only [show (0:Axis)+1=1 from rfl, show (0:Axis)+2=2 from rfl,
    show (1:Axis)+1=2 from rfl, show (1:Axis)+2=0 from rfl,
    show (2:Axis)+1=0 from rfl, show (2:Axis)+2=1 from rfl]
  ring

private theorem curl_inner_le (L : ℝ) (u f : Slice) (x : Torus) :
    |⟪physicalCurl L u x, f x⟫| ≤ √2 * ‖spatialGradient L u x‖ * ‖f x‖ := by
  rw [← skewMatrix_gradient]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_neg,skewMatrix_norm]
  ring

private theorem norm_curlRow_le (L : ℝ) (u f : Slice) (x : Torus) :
    ‖tensorValue (curlRow L u f) x‖ ≤ ‖f x‖ * ‖spatialGradient L u x‖ := by
  let B := curlRow L u f
  have he (i : Axis) : column (fun j k => B k j) i x = crossVec (f x) (gradRow L u x i) := by
    ext j
    exact (cross_apply_cyclic (f x).ofLp (gradRow L u x i).ofLp j).symm
  rw [← norm_tensorValue_transpose B]
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,gradient_norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖column (fun j k => B k j) i x‖^2 ≤ _
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_crossVec_le _ _) _

private theorem norm_symmetric_sum (B : TensorField) (x : Torus) :
    ‖tensorValue (B + (fun i j => B j i)) x‖ ≤ 2 * ‖tensorValue B x‖ := by
  have he : tensorValue (B + (fun i j => B j i)) x =
      tensorValue B x + tensorValue (fun i j => B j i) x := rfl
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_tensorValue_transpose B x, two_mul]

private theorem norm_curlStress_le (L : ℝ) (u f : Slice) (x : Torus) :
    ‖tensorValue (curlStress L u f) x‖ ≤ 2 * ‖spatialGradient L u x‖ * ‖f x‖ := by
  rw [curlStress,mul_assoc,mul_comm ‖spatialGradient L u x‖]
  exact (norm_symmetric_sum (curlRow L u f) x).trans
    (mul_le_mul_of_nonneg_left (norm_curlRow_le L u f x) zero_le_two)

private theorem curlDefect_cross (L : ℝ) (u f : Slice) (x : Torus) :
    curlDefect L u f x =
      physicalAdvection L (physicalCurl L f) u x -
        ∑ j, crossVec (gradRow L u x j) (physicalDiff L j f x) := by
  ext i
  let P := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  have hs : (∑ j, crossVec (gradRow L u x j) (physicalDiff L j f x)) i =
      ∑ j, crossVec (gradRow L u x j) (physicalDiff L j f x) i :=
    map_sum P (fun j => crossVec (gradRow L u x j) (physicalDiff L j f x)) Finset.univ
  rw [PiLp.sub_apply,hs,physicalAdvection_coord,← Finset.sum_sub_distrib]
  unfold curlDefect
  simp only
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : crossVec (gradRow L u x j) (physicalDiff L j f x) i =
      physicalDiff L (i+1) u x j * physicalDiff L j f x (i+2) -
      physicalDiff L (i+2) u x j * physicalDiff L j f x (i+1) :=
    cross_apply_cyclic (gradRow L u x j).ofLp (physicalDiff L j f x).ofLp i
  rw [he,← physicalDiff_apply L j u]
  ring

private theorem norm_curlDefect_le (L : ℝ) (u f : Slice) (x : Torus) :
    ‖curlDefect L u f x‖ ≤
      2 * ‖spatialGradient L u x‖ * ∑ j, ‖physicalDiff L j f x‖ := by
  rw [curlDefect_cross,two_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_advection L _ _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_physicalCurl_le _ _ _) (norm_nonneg _)
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_gradRow_le _ _ _ _) (norm_nonneg _)))

theorem jetMass_physical (L : ℝ) (hd : 0 ≤ d) (f : Slice) (x : Torus) :
    jetMass (d/L) 1 (fun j => partialsSlice j f) x =
      ‖f x‖ + d * ∑ j, ‖physicalDiff L j f x‖ := by
  rw [jetMass_one,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [physicalDiff,Pi.smul_apply,div_eq_mul_inv,mul_smul,norm_smul d,Real.norm_of_nonneg hd]

private theorem norm_curlStress_defect (hd : 0 ≤ d) (L : ℝ) (u f : Slice) (x : Torus) :
    ‖tensorValue (curlStress L u f) x‖ + d * ‖curlDefect L u f x‖ ≤
      2 * ‖spatialGradient L u x‖ * jetMass (d/L) 1 (fun j => partialsSlice j f) x := by
  rw [jetMass_physical _ hd,mul_add,mul_left_comm (2*_) d]
  exact add_le_add (norm_curlStress_le _ _ _ _)
    (mul_le_mul_of_nonneg_left (norm_curlDefect_le _ _ _ _) hd)

theorem norm_outerTensor (u f : Slice) (x : Torus) :
    ‖tensorValue (outerTensor u f) x‖ = ‖u x‖ * ‖f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [tensorValue_norm_sq,outerTensor,mul_pow,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,sq_abs,← Finset.sum_mul,← Finset.mul_sum]

theorem norm_advectiveStress (u f : Slice) (x : Torus) :
    ‖tensorValue (advectiveStress u f) x‖ ≤ 2 * ‖u x‖ * ‖f x‖ := by
  have he : outerTensor f u = fun i j => outerTensor u f j i := by
    ext i j y
    exact mul_comm _ _
  rw [advectiveStress,he,mul_assoc,← norm_outerTensor]
  exact norm_symmetric_sum (outerTensor u f) x

end CriticalNS.Damped

end Shard_DampedFrobenius

section Shard_DampedLowEquation

/-!
# Doubly Low-Pass Filtered Source in the Velocity Equation

When the last band has wavelength ℓ = L/2ⁿ, the projected test action of all n+1 bands on physical volume gives one
low-pass filter. Even if F_* is already low-pass filtered, a second filter is applied here; source terms do not commute with the pressure projection.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {L ℓ ν a b : ℝ} {u f : Slice} {F G : Residual}

@[expose] def bandsEquiv (hL : 0 < L) (n : ℕ) : Fin (n+1) ≃ Bands L (wavelength L n) where
  toFun j := ⟨j.val,(mem_retained (wavelength_pos hL n)).mpr
    ((wavelength_strictAnti hL).antitone (Nat.le_of_lt_succ j.isLt))⟩
  invFun j := ⟨j.val,Nat.lt_succ_of_le ((wavelength_strictAnti hL).le_iff_ge.mp
    ((mem_retained (wavelength_pos hL n)).mp j.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem bands_card (hL : 0 < L) (n : ℕ) : Fintype.card (Bands L (wavelength L n)) = n+1 :=
  (Fintype.card_congr (bandsEquiv hL n)).symm.trans (Fintype.card_fin _)

@[expose] def boxPair (L : ℝ) (φ : SpatialTest) (f : Slice) :=
  ∫ x, ⟪φ.val x,f x⟫ ∂boxVolume L⁻¹

theorem boxPair_sub (L : ℝ) (φ : SpatialTest) (hu : SmoothSlice u) (hf : SmoothSlice f) :
    boxPair L φ (u-f) = boxPair L φ u - boxPair L φ f := by
  simp only [boxPair,Pi.sub_apply,inner_sub_right]
  exact integral_sub
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite hu))
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite hf))

theorem boxPair_add (L : ℝ) (φ : SpatialTest) (hu : SmoothSlice u) (hf : SmoothSlice f) :
    boxPair L φ (u+f) = boxPair L φ u + boxPair L φ f := by
  simp only [boxPair,Pi.add_apply,inner_add_right]
  exact integral_add
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite hu))
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite hf))

theorem boxPair_Div (L : ℝ) (φ : SpatialTest) {R : TensorField} (hR : SmoothTensor R) :
    boxPair L φ (physicalDiv L R) = stressResidual L hR φ := rfl

private theorem boxPair_band_sum (hL : 0 < L) (n : ℕ) (h : forceNorm F ≠ ∞) (φ : SpatialTest) :
    boxPair L φ (∑ w : Bands L (wavelength L n), residualBand (wavelength_pos hL w) hL F) =
      lowResidual (div_pos (wavelength_pos hL n) hL) F φ := by
  rw [← Equiv.sum_comp (bandsEquiv hL n) (fun w => residualBand (wavelength_pos hL w) hL F)]
  exact residualBand_sum_action hL h n φ

private theorem boxPair_sources (hL : 0 < L) (n : ℕ)
    (hF : forceNorm F ≠ ∞) (hG : forceNorm G ≠ ∞) (φ : SpatialTest) :
    boxPair L φ (∑ w : Bands L (wavelength L n),
      (residualBand (wavelength_pos hL w) hL F + residualBand (wavelength_pos hL w) hL G)) =
    lowResidual (div_pos (wavelength_pos hL n) hL) F φ +
      lowResidual (div_pos (wavelength_pos hL n) hL) G φ := by
  rw [Finset.sum_add_distrib,
    boxPair_add _ _ (smoothSlice_sum Finset.univ (fun i : Bands L (wavelength L n) => fun _ => smooth_residualBand (wavelength_pos hL i) hL hF))
      (smoothSlice_sum Finset.univ (fun i : Bands L (wavelength L n) => fun _ => smooth_residualBand (wavelength_pos hL i) hL hG)),
    boxPair_band_sum hL n hF,boxPair_band_sum hL n hG]

theorem forceNorm_sum_finite {ι : Type} [Fintype ι] {U : ι → Residual}
    (hU : ∀ i, forceNorm (U i) ≠ ∞) : forceNorm (∑ i, U i) ≠ ∞ := by
  have hA : 0 ≤ ∑ i, (forceNorm (U i)).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((forceNorm_le_iff hA).mpr ?_)
  intro φ hφ
  rw [LinearMap.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (forceNorm_le_iff ENNReal.toReal_nonneg).mp
    (by rw [ENNReal.ofReal_toReal (hU i)]) φ hφ

@[expose] def rawMomentum (L ν : ℝ) (v z X : Slice) :=
  X - ν • physicalLaplace L z + physicalDiv L (advectiveStress v z + outerTensor z z)

private theorem projected_equation (hL : 0 < L) {R : TensorField} (hR : SmoothTensor R)
    (hF : forceNorm F ≠ ∞) (hG : forceNorm G ≠ ∞) (n : ℕ)
    {z v X : Slice} (he : rawMomentum L ν v z X = physicalDiv L R -
      ∑ w : Bands L (wavelength L n),
        (residualBand (wavelength_pos hL w) hL F + residualBand (wavelength_pos hL w) hL G))
    (φ : SpatialTest) :
    boxPair L φ (rawMomentum L ν v z X) =
      -lowResidual (div_pos (wavelength_pos hL n) hL) F φ -
        lowResidual (div_pos (wavelength_pos hL n) hL) G φ + stressResidual L hR φ := by
  have hi (w : Bands L (wavelength L n)) :=
    (smooth_residualBand (wavelength_pos hL w) hL hF).add
      (smooth_residualBand (wavelength_pos hL w) hL hG)
  rw [he,boxPair_sub L φ (show SmoothSlice (physicalDiv L R) from hR.div.smul L⁻¹)
    (smoothSlice_sum Finset.univ (fun i _ => hi i)),
    boxPair_Div L φ hR,boxPair_sources hL n hF hG]
  abel

@[expose] def velocitySource (hL : 0 < L) (F G : ℝ → Residual) (ℓ : ℝ)
    (w : Bands L ℓ) (t : ℝ) : Slice :=
  residualBand (wavelength_pos hL w) hL (F t) + residualBand (wavelength_pos hL w) hL (G t)

theorem BandEvolution.projected {v : Velocity} {F G : ℝ → Residual}
    {P H E : Bands L (wavelength L n) → Velocity} {r : Bands L (wavelength L n) → ℝ}
    (hL : 0 < L) (hv : ∀ t ∈ Icc a b, SmoothSlice (v t))
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (h : ∀ w, BandEvolution L ν (r w) a b v (P w) (H w) (E w)
      (velocitySource hL F G (wavelength L n) w)) :
    let z := totalVelocity L P
    let X := totalVelocity L H
    let R := totalStress L r v P E
    let hℓ := div_pos (wavelength_pos hL n) hL
    (∀ t ∈ Icc a b, SmoothSlice (z t) ∧ (∫ x,z t x ∂dx) = 0 ∧
      divergenceX (z t) = 0 ∧ SmoothTensor (R t)) ∧
    (∀ l x, TimePrimitive (fun t => partialsSlice l (z t) x)
      (fun t => partialsSlice l (X t) x) a b) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ hR : SmoothTensor (R t), ∀ φ : SpatialTest,
        boxPair L φ (rawMomentum L ν (v t) (z t) (X t)) =
          -lowResidual hℓ (F t) φ - lowResidual hℓ (G t) φ + stressResidual L hR φ) := by
  obtain ⟨hs,hp,he⟩ := BandEvolution.sum hL hv h
  refine ⟨hs,hp,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,he,ae_restrict_of_ae hF,ae_restrict_of_ae hG]
    with t ht he' hf hg
  have hr := (hs t ht).2.2.2
  exact ⟨hr,projected_equation hL hr hf hg n he'⟩

end CriticalNS.Damped

end Shard_DampedLowEquation

section Shard_DampedCurlPair

/-!
# Pairing Local Strain with the Potential

Each physical partial derivative is controlled directly by the same band envelope. The estimate uses only one spatial pairing,
avoiding the total kinetic energy of the old velocity, and the splitting parameter z may be chosen at the end.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

variable {L r₀ d t B P Q z : ℝ} {v : Velocity} {f u : Slice}

@[expose] def driftCost := velocityCosts 36 lowerMass 0

theorem driftCost_nonneg : 0 ≤ driftCost := velocityCosts_nonneg _ lowerMass_pos.le _

private theorem coarseDiff_bound (hL : 0 < L) (h₀ : 0 < r₀)
    (v : Velocity) (t : ℝ) (i j : Axis) (x : Torus) :
    |physicalDiff L i (coarseVelocity L r₀ (v t)) x j| ≤
      driftCost * majorant L r₀ v t x := by
  let u := coarseVelocity L r₀ (v t)
  let m (x : Torus) := L⁻¹ * u x j
  have hm : SmoothScalar m := ContDiff.mul contDiff_const (smooth_coarse hL r₀ (v t) j)
  have h := actual_kernel.majorized hL h₀ (J := retained L r₀) (ρ := wavelength L)
    (fun k hk => (mem_retained h₀).mp hk) v 1 t (rep x)
  have hb := h.drift i j [] (by simp)
  have he : (fun y => coarseDrift L (retained L r₀) (wavelength L) v t y j) = m ∘ wrap := by
    funext y
    rw [coarseDrift_apply]
    rfl
  rw [jet_nil,he,step,one_mul,
    ← partialX_lift (g := m) (v := m ∘ wrap) (fun _ => rfl)
      ((smooth_wrap hm).differentiable (by simp)),wrap_rep,← majorant_wrap,wrap_rep] at hb
  unfold m u at hb
  rw [partialX_const_mul (smooth_coarse hL r₀ (v t) j)] at hb
  exact hb

private theorem coarseGradient_bound (hL : 0 < L) (h₀ : 0 < r₀)
    (v : Velocity) (t : ℝ) (x : Torus) :
    ‖spatialGradient L (coarseVelocity L r₀ (v t)) x‖ ≤
      3 * driftCost * majorant L r₀ v t x := by
  have hm := majorant_nonneg hL r₀ v t x
  have hc := driftCost_nonneg
  have hi (i : Axis) := norm_le_sqrt_three (z := physicalDiff L i (coarseVelocity L r₀ (v t)) x)
    (mul_nonneg hc hm) (fun j => coarseDiff_bound hL h₀ v t i j x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow (√3),
    Real.sq_sqrt (by norm_num)]
  norm_num
  ring

theorem continuous_jetMass (hf : SmoothSlice f) (r : ℝ) (k : ℕ) :
    Continuous (jetMass r k (fun j => partialsSlice j f)) :=
  continuous_finsetSum _ fun j _ => ((smooth_partialsSlice hf j).smul _).continuous.norm

theorem jetMass_box (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) (k : ℕ) :
    sliceNorm L d k 1 f = ENNReal.ofReal
      (∫ x, jetMass (d/L) k (fun j => partialsSlice j f) x ∂boxVolume L⁻¹) := by
  rw [sliceNorm,physicalNorm_one_jetMass hL hd
    (fun j _ => (smooth_partialsSlice hf j).integrable),
    integral_boxVolume (inv_pos.mpr hL),inv_pow,inv_inv]

theorem PotentialBounds.pair (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (h₀ : 0 < r₀) (hB : 0 < B) (hd : 0 < d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    (∫ x, majorant L r₀ v t x * jetMass (d/L) 1 (fun j => partialsSlice j f) x
      ∂boxVolume L⁻¹) ≤ balancedConstant z P Q * balancedCost B d (3/2) (sigma d) := by
  let Y := jetMass (d/L) 1 (fun j => partialsSlice j f)
  have hs := sigma_pos hd
  have hi : Integrable Y dx :=
    jetMass_integrable _ (fun j _ => (smooth_partialsSlice h.smooth j).integrable)
  have ht := (sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans h.top
  rw [Scale.τ_rpow hB] at ht
  have htop (x : Torus) : ‖Y x‖ ≤ P * B ^ (-(3/2 : ℝ)) * (d ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (show 0 ≤ Y x from jetMass_nonneg _ _ _ _)]
    exact jetMass_le_top hL hd.le h.smooth (by positivity) ht x
  have hone := (sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans h.one
  rw [jetMass_box hL hd.le h.smooth,integral_boxVolume (inv_pos.mpr hL),inv_pow,inv_inv,
    ENNReal.ofReal_le_ofReal_iff (by positivity),← mul_assoc Q,← mul_assoc Q] at hone
  have hmass : L^3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * √B * d^3 * sigma d := by
    simp_rw [Real.norm_of_nonneg ((show ∀ x, 0 ≤ Y x from fun _ => jetMass_nonneg _ _ _ _) _)]
    exact hone
  have hp := pairing_balanced (β := 3/2) hL h₀ hB hd hz hP hQ hs.le hv hΔ hi
    (Eventually.of_forall htop) hmass
  rw [integral_boxVolume (inv_pos.mpr hL),inv_pow,inv_inv]
  refine le_trans (le_of_eq ?_) hp
  congr 1
  exact integral_congr_ae <| Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (mul_nonneg (majorant_nonneg hL r₀ v t x)
      (jetMass_nonneg (d/L) 1 (fun j => partialsSlice j f) x))).symm

private theorem physicalCurl_pair (hL : 0 < L) (hu : SmoothSlice u) (hf : SmoothSlice f) :
    (∫ x, ⟪u x, physicalCurl L f x⟫ ∂boxVolume L⁻¹) =
      ∫ x, ⟪physicalCurl L u x, f x⟫ ∂boxVolume L⁻¹ := by
  have he : (∫ x, ⟪u x, physicalCurl L f x⟫ ∂boxVolume L⁻¹) =
      ∫ x, ⟪leray u x, physicalCurl L f x⟫ ∂boxVolume L⁻¹ := by
    rw [integral_boxVolume (inv_pos.mpr hL),integral_boxVolume (inv_pos.mpr hL),
      integral_inner_leray_eq hu (smooth_physicalCurl hf L) (physicalCurl_zero_mean hf L)
        (physicalCurl_divergence hf L)]
  rw [he,← physicalDiv_skewMatrix hf]
  have h : (∫ x, ⟪-spatialGradient L (leray u) x,tensorValue (skewMatrix f) x⟫
      ∂boxVolume L⁻¹) =
      (∫ x, ⟪leray u x, physicalDiv L (skewMatrix f) x⟫ ∂boxVolume L⁻¹) :=
    stressResidual_stress hL (smooth_skewMatrix hf) (projectTest u hu)
  rw [← h]
  simp only [skewMatrix_gradient,physicalCurl,curlX_leray hu]

private theorem majorant_jet_integrable (hL : 0 < L) (d r₀ : ℝ) (v : Velocity) (t : ℝ)
    (hf : SmoothSlice f) :
    Integrable (fun x => majorant L r₀ v t x * jetMass (d/L) 1 (fun j => partialsSlice j f) x)
      (boxVolume L⁻¹) :=
  ((majorant_smooth hL r₀ v t).continuous.mul (continuous_jetMass hf _ _)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

@[expose] def curlPrice (z P Q : ℝ) := 3 * driftCost * balancedConstant z P Q

theorem curlPrice_nonneg (hz : 0 ≤ z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ curlPrice z P Q :=
  mul_nonneg (mul_nonneg (by norm_num) driftCost_nonneg) (balancedConstant_nonneg hz hP hQ)

private theorem PotentialBounds.curl_pair (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (h₀ : 0 < r₀) (hB : 0 < B) (hd : 0 < d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    |∫ x, ⟪coarseVelocity L r₀ (v t) x,physicalCurl L f x⟫ ∂boxVolume L⁻¹| ≤
      √2 * curlPrice z P Q * balancedCost B d (3/2) (sigma d) := by
  let C := √2 * (3 * driftCost)
  have hc := driftCost_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  rw [physicalCurl_pair hL (smooth_coarse hL r₀ _) h.smooth,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((majorant_jet_integrable hL d r₀ v t h.smooth).const_mul C) ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    refine (curl_inner_le _ _ _ _).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (coarseGradient_bound hL h₀ v t x) (by positivity))
      (jetMass_one_le _ _ _) (norm_nonneg _) (by have := majorant_nonneg hL r₀ v t x; positivity)).trans_eq
        (by unfold C; ring)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.pair hL h₀ hB hd hz hP hQ hv hΔ) hC).trans_eq
    (by unfold C curlPrice; ring)

private theorem PotentialBounds.curl_stress (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (h₀ : 0 < r₀) (hB : 0 < B) (hd : 0 < d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hdiv : divergenceX (v t) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    let S := curlStress L (coarseVelocity L r₀ (v t)) f
    tensorMass (boxVolume L⁻¹) S + d * physicalL1 L (physicalDiv L S) ≤
      2 * curlPrice z P Q * balancedCost B d (3/2) (sigma d) := by
  let u := coarseVelocity L r₀ (v t)
  let S := curlStress L u f
  let C := 2 * (3 * driftCost)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (mul_nonneg (by norm_num) driftCost_nonneg)
  have hu := smooth_coarse hL r₀ (v t)
  have hS : SmoothTensor S := smooth_curlStress hu h.smooth L
  have hi : Integrable (tensorValue S) (boxVolume L⁻¹) :=
    (continuous_tensorValue hS).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (physicalDiv L S) (boxVolume L⁻¹) :=
    smooth_integrable_finite (hS.div.smul _)
  dsimp only
  rw [physicalL1_boxVolume hL,tensorMass,← integral_const_mul,← integral_add hi.norm
    (hj.norm.const_mul _)]
  refine (integral_mono (hi.norm.add (hj.norm.const_mul d))
    ((majorant_jet_integrable hL d r₀ v t h.smooth).const_mul C) (fun x => ?_)).trans ?_
  · change ‖tensorValue (curlStress L u f) x‖ + d * ‖physicalDiv L (curlStress L u f) x‖ ≤ _
    rw [div_curlStress hu h.smooth (divergenceX_coarse hL hv hdiv _)]
    exact (norm_curlStress_defect hd.le L u f x).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coarseGradient_bound hL h₀ v t x)
        zero_le_two) (jetMass_nonneg _ _ _ _)).trans_eq (by unfold C; ring))
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.pair hL h₀ hB hd hz hP hQ hv hΔ) hC).trans_eq
    (by unfold C curlPrice; ring)

end CriticalNS.Damped

end Shard_DampedCurlPair

section Shard_DampedPoint

/-!
# Extracting Physical Bounds from Weighted Derivative Norms

First-order partials are summed by column norms, which bound the Frobenius norm of the gradient.
The same coefficient simultaneously controls the function and its d-weighted gradient.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {L d B P Q C r₀ : ℝ} {f u : Slice} {k : ℕ}

@[expose] def directionalMass (L : ℝ) (f : Slice) := ∑ j, physicalL1 L (physicalDiff L j f)

theorem physicalL1_nonneg (hL : 0 < L) (f : Slice) : 0 ≤ physicalL1 L f := by
  rw [physicalL1_boxVolume hL]
  exact integral_nonneg fun _ => norm_nonneg _

theorem directionalMass_nonneg (hL : 0 < L) (f : Slice) : 0 ≤ directionalMass L f :=
  Finset.sum_nonneg fun _ _ => physicalL1_nonneg hL _

private theorem sliceNorm_zero_order (L d : ℝ) (q : ℝ≥0∞) (f : Slice) :
    sliceNorm L d 0 q f = eLpNorm f q (boxVolume L⁻¹) := by
  have he : words 0 = { [] } := by ext; simp
  rw [sliceNorm_eq,he]
  simp

private theorem physicalL1_of_norm (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) (hC : 0 ≤ C)
    (h : sliceNorm L d k 1 f ≤ ENNReal.ofReal C) : physicalL1 L f ≤ C := by
  have h₀ := (sliceNorm_mono L (le_refl d) (Nat.zero_le k) 1 f).trans h
  have he : words 0 = { [] } := by ext; simp
  rw [sliceNorm_one_eq hL (d := d) hd 0 hf,he] at h₀
  simpa [ENNReal.ofReal_le_ofReal_iff hC] using h₀

private theorem norm_of_top (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) (hC : 0 ≤ C)
    (h : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C) (x : Torus) : ‖f x‖ ≤ C := by
  have h₀ := jetMass_le_top hL hd hf hC
    ((sliceNorm_mono L (le_refl d) (Nat.zero_le k) ∞ f).trans h) x
  have he : words 0 = { [] } := by ext; simp
  simpa [jetMass,he] using h₀

theorem integral_jetMass_one (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) :
    (∫ x, jetMass (d/L) 1 (fun j => partialsSlice j f) x ∂boxVolume L⁻¹) =
      physicalL1 L f + d * directionalMass L f := by
  have hi (j : Axis) : Integrable (fun x => ‖physicalDiff L j f x‖) (boxVolume L⁻¹) :=
    (smooth_integrable_finite (smooth_physicalDiff hf L j)).norm
  simp only [jetMass_physical L hd,directionalMass,physicalL1_boxVolume hL]
  rw [integral_add (smooth_integrable_finite hf).norm
    ((integrable_finsetSum _ (fun j _ => hi j)).const_mul d),
    integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]

theorem integral_gradient_le (L : ℝ) (hL : 0 < L) (hf : SmoothSlice f) :
    (∫ x, ‖spatialGradient L f x‖ ∂boxVolume L⁻¹) ≤ directionalMass L f := by
  have hi (j : Axis) : Integrable (fun x => ‖physicalDiff L j f x‖) (boxVolume L⁻¹) :=
    (smooth_integrable_finite (smooth_physicalDiff hf L j)).norm
  simp only [directionalMass,physicalL1_boxVolume hL]
  rw [← integral_finsetSum _ fun j _ => hi j]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hi j)) (.of_forall (norm_gradient_le_sum L f))

theorem VelocityBounds.top_point (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (x : Torus) :
    ‖f x‖ + d * ‖spatialGradient L f x‖ ≤ P * Scale.τ B * (d^3)⁻¹ := by
  have hτ := Scale.τ_pos hB
  have hj := jetMass_le_top hL hd.le h.smooth (by positivity : 0 ≤ P * Scale.τ B * (d^3)⁻¹)
    ((sliceNorm_mono L le_rfl (by decide : 1 ≤ 2) ∞ f).trans h.top) x
  rw [jetMass_physical L hd.le] at hj
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (norm_gradient_le_sum L f x) hd.le)).trans hj

theorem VelocityBounds.one_mass (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    physicalL1 L f + d * directionalMass L f ≤ Q * (√B * d^2 * sigma d) := by
  have hs := sigma_pos hd
  have hj := (sliceNorm_mono L le_rfl (by decide : 1 ≤ 2) 1 f).trans h.one
  rwa [jetMass_box hL hd.le h.smooth,integral_jetMass_one hL hd.le h.smooth,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hj

theorem VelocityBounds.laplace_one (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    physicalL1 L (physicalLaplace L f) ≤ Q * √B * sigma d := by
  have hs := sigma_pos hd
  have h₁ := (sliceNorm_laplace h.smooth hd L 0 le_rfl).trans (mul_le_mul_right h.one _)
  rw [← ENNReal.ofReal_mul (by positivity),
    show (d^2)⁻¹ * (Q * (√B * d^2 * sigma d)) = Q * √B * sigma d by field_simp] at h₁
  exact physicalL1_of_norm hL hd.le (smooth_physicalLaplace h.smooth L) (by positivity) h₁

theorem VelocityBounds.value (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (x : Torus) :
    ‖f x‖ ≤ P * Scale.τ B * (d^3)⁻¹ :=
  (le_add_of_nonneg_right (mul_nonneg hd.le (norm_nonneg _))).trans (h.top_point hL hd hB hP x)

theorem VelocityBounds.gradient (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (x : Torus) :
    ‖spatialGradient L f x‖ ≤ P * Scale.τ B * (d^4)⁻¹ := by
  have h₁ := (le_add_of_nonneg_left (norm_nonneg (f x))).trans (h.top_point hL hd hB hP x)
  rw [← le_div_iff₀' hd] at h₁
  exact h₁.trans_eq (by field_simp)

theorem VelocityBounds.gradient_one (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    directionalMass L f ≤ Q * √B * (d * sigma d) := by
  have h₁ := (le_add_of_nonneg_left (physicalL1_nonneg hL _)).trans (h.one_mass hL hd hQ)
  rw [← le_div_iff₀' hd] at h₁
  exact h₁.trans_eq (by field_simp)

private theorem jetMass_two_ge (L : ℝ) (hd : 0 ≤ d) (f : Slice) (x : Torus) :
    ‖f x‖ + d * (∑ j, ‖physicalDiff L j f x‖) + d^2 * ‖physicalLaplace L f x‖ ≤
      jetMass (d/L) 2 (fun j => partialsSlice j f) x := by
  let J (l : List Axis) := ‖(d/L)^l.length • partialsSlice l f x‖
  have hdiag : (∑ i, J [i,i]) ≤ ∑ i, ∑ j, J [i,j] :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => show 0 ≤ J [i,j] from norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖f x‖ + d * (∑ j, ‖physicalDiff L j f x‖) = ∑ l ∈ words 1, J l :=
    (jetMass_physical _ hd _ _).symm
  have hw : ∑ l ∈ words 2, J l =
      (∑ l ∈ words 1, J l) + ∑ i, ∑ j, J [i,j] := by
    have h0 : words 0 = { [] } := by ext; simp
    have h1 (F : List Axis → ℝ) :
        (∑ l ∈ words 1, F l) = F [] + ∑ i : Axis, F [i] := by
      rw [words_succ_sum 0,h0]
      simp
    rw [words_succ_sum 1,h1 J,add_assoc,← Finset.sum_add_distrib]
    exact congrArg (J [] + ·) (Finset.sum_congr rfl fun i _ => h1 (fun l => J (i::l)))
  rw [hj,jetMass,hw]
  apply add_le_add le_rfl
  refine le_trans ?_ hdiag
  rw [physicalLaplace,laplacianSlice,Pi.smul_apply,Finset.sum_apply,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (L^2)⁻¹),← mul_assoc,← div_eq_mul_inv,
    ← div_pow]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg (d/L))).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold J
  rw [norm_smul,Real.norm_of_nonneg (by exact sq_nonneg (d/L))]
  rfl

private theorem VelocityBounds.all_mass (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    physicalL1 L f + d * directionalMass L f + d^2 * physicalL1 L (physicalLaplace L f) ≤
      Q * (√B * d^2 * sigma d) := by
  have hs := sigma_pos hd
  have hj := h.one
  rw [jetMass_box hL hd.le h.smooth, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hj
  have ic (k : ℕ) := (continuous_jetMass h.smooth (d/L) k).integrable_of_hasCompactSupport
    (μ := boxVolume L⁻¹) (.of_compactSpace _)
  have il : Integrable (physicalLaplace L f) (boxVolume L⁻¹) :=
    smooth_integrable_finite (smooth_physicalLaplace h.smooth L)
  rw [← integral_jetMass_one hL hd.le h.smooth,physicalL1_boxVolume hL,
    ← integral_const_mul (d^2),← integral_add (ic 1) (il.norm.const_mul _)]
  refine (integral_mono ((ic 1).add (il.norm.const_mul _)) (ic 2) (fun x => ?_)).trans hj
  rw [Pi.add_apply,jetMass_physical L hd.le]
  exact jetMass_two_ge L hd.le f x

theorem VelocityBounds.derivative_mass (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hQ : 0 ≤ Q) :
    directionalMass L f + physicalL1 L (physicalLaplace L f) ≤ Q * √B := by
  have he := h.all_mass hL hd hQ
  have h₁ := directionalMass_nonneg hL f
  have h₂ := physicalL1_nonneg hL (physicalLaplace L f)
  have hs := sigma_pos hd
  have hh : d^2 * sigma d * (directionalMass L f + physicalL1 L (physicalLaplace L f)) ≤
      d^2 * sigma d * (Q * √B) := by
    rw [mul_add]
    refine (add_le_add (le_add_of_nonneg_left (physicalL1_nonneg hL f) |>.trans' ?_)
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg d) (sigma_le_one d)) h₂)).trans
        (he.trans_eq (by ring))
    apply mul_le_mul_of_nonneg_right _ h₁
    rw [sq,mul_assoc]
    exact mul_le_of_le_one_right hd.le (mul_sigma_le_one hd)
  exact le_of_mul_le_mul_left hh (by positivity)

end CriticalNS.Damped

end Shard_DampedPoint

section Shard_DampedFineProd

/-!
# Product of Complementary Drift and Velocity Correction

Retain the zero- and first-order constants and distinct powers of B for the complementary drift,
estimated by the two raw physical masses without a band-count factor.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

variable {L d P Q B C : ℝ} {u f : Slice}

theorem inner_le_top (hL : 0 < L) (hu : SmoothSlice u)
    (hf : ∀ x, ‖f x‖ ≤ C) :
    |∫ x, ⟪u x,f x⟫ ∂boxVolume L⁻¹| ≤ physicalL1 L u * C := by
  rw [← Real.norm_eq_abs,physicalL1_boxVolume hL,← integral_mul_const]
  exact norm_integral_le_of_norm_le ((smooth_integrable_finite hu).norm.mul_const _)
    (Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)))

private theorem advectiveStress_mass (hL : 0 < L) (hu : SmoothSlice u)
    (hf : ∀ x, ‖f x‖ ≤ C) :
    tensorMass (boxVolume L⁻¹) (advectiveStress u f) ≤ 2 * (physicalL1 L u * C) := by
  rw [tensorMass,physicalL1_boxVolume hL,← integral_mul_const,← integral_const_mul 2]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (((smooth_integrable_finite hu).norm.mul_const C).const_mul 2) (.of_forall fun x => ?_)
  exact (norm_advectiveStress u f x).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)) zero_le_two)

private theorem advectiveStress_div (hL : 0 < L) (hd : 0 < d) (hu : SmoothSlice u)
    (hf : SmoothSlice f) (hu₀ : divergenceX u = 0) (hf₀ : divergenceX f = 0)
    (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ + d * ‖spatialGradient L f x‖ ≤ C) :
    d * physicalL1 L (physicalDiv L (advectiveStress u f)) ≤
      (physicalL1 L u + d * directionalMass L u) * C := by
  have hi : Integrable (physicalDiv L (advectiveStress u f)) (boxVolume L⁻¹) :=
    smooth_integrable_finite ((smooth_advectiveStress hu hf).div.smul _)
  have hj : Integrable (jetMass (d/L) 1 (fun j => partialsSlice j u)) (boxVolume L⁻¹) :=
    (continuous_jetMass hu _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_jetMass_one hL hd.le hu,physicalL1_boxVolume hL,
    ← integral_const_mul d,← integral_mul_const]
  refine integral_mono (hi.norm.const_mul d) (hj.mul_const C) (fun x => ?_)
  rw [physicalDiv_advectiveStress hu hf hu₀ hf₀,Pi.add_apply,jetMass_physical _ hd.le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (norm_advection L u f x) (norm_advection L f u x))) hd.le).trans ?_
  have hv := (le_add_of_nonneg_right (mul_nonneg hd.le (norm_nonneg _))).trans (hb x)
  have hg := (le_add_of_nonneg_left (norm_nonneg _)).trans (hb x)
  rw [mul_add,add_mul,mul_left_comm d,mul_comm (d * _),mul_left_comm d ‖f x‖]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
    (mul_le_mul hv (mul_le_mul_of_nonneg_left (norm_gradient_le_sum L u x) hd.le)
      (by positivity) hC)

@[expose] def fineValue := 4/3 * kernelMoment (greenProfile bandProfile) 0
@[expose] def fineSlope := ∑ i : Axis, 2 * kernelMoment (derivsProfile [i] (greenProfile bandProfile)) 0
@[expose] def fineRate (B : ℝ) :=
  fineValue * B ^ (1 - 2 * Scale.α) + fineSlope * B ^ (-Scale.α)

theorem fineValue_nonneg : 0 ≤ fineValue :=
  mul_nonneg (by norm_num) (kernelMoment_nonneg _ _)
theorem fineSlope_nonneg : 0 ≤ fineSlope :=
  Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (kernelMoment_nonneg _ _)
private theorem fineRate_nonneg (hB : 0 < B) : 0 ≤ fineRate B := by
  have h₀ := fineValue_nonneg
  have h₁ := fineSlope_nonneg
  unfold fineRate
  positivity

private theorem fineRate_le (hB : 1 ≤ B) :
    fineRate B ≤ fineConstant * B ^ (1 - 2 * Scale.α) := by
  change _ ≤ (fineValue + fineSlope) * _
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hB (by linarith [Scale.α_le_two_thirds])) fineSlope_nonneg)

private theorem fine_directionalMass (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hu : SmoothSlice u)
    (hz : (∫ x,u x ∂dx) = 0) (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    directionalMass L (fineVelocity L r u) ≤ fineSlope * √B * r := by
  rw [directionalMass,fineSlope,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [← physicalPartial_singleton]
    exact fine_gradient_L1 hL hr hu hz hΔ j

private theorem fineValue_scale (hB : 0 < B) (hd : 0 < d) (P : ℝ) :
    fineValue * √B * (coarseRadius B d) ^ 2 * (P * Scale.τ B * (d ^ 3)⁻¹) =
    fineValue * P * B ^ (1 - 2 * Scale.α) * d⁻¹ := by
  have h : B ^ (1 - 2 * Scale.α) = (B ^ (1 - Scale.α)) ^ 2 / B := by
    rw [← Real.rpow_mul_natCast hB.le, show 1 - 2 * Scale.α = (1 - Scale.α) * (2 : ℕ) - 1 by
      push_cast; ring, Real.rpow_sub hB, Real.rpow_one]
  rw [h, coarseRadius, Scale.τ]
  have hs := Real.sqrt_pos.mpr hB
  field_simp

private theorem fineSlope_scale (hB : 0 < B) (hd : 0 < d) (P : ℝ) :
    d * (fineSlope * √B * coarseRadius B d) * (P * Scale.τ B * (d ^ 3)⁻¹) =
    fineSlope * P * B ^ (-Scale.α) * d⁻¹ := by
  have h : B ^ (-Scale.α) = B ^ (1 - Scale.α) / B := by
    rw [show -Scale.α = (1 - Scale.α) - 1 by ring, Real.rpow_sub hB, Real.rpow_one]
  rw [h, coarseRadius, Scale.τ]
  have hs := Real.sqrt_pos.mpr hB
  field_simp

private theorem VelocityBounds.fine_prod (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 1 ≤ B) (hP : 0 ≤ P) (hu : SmoothSlice u)
    (hz : (∫ x,u x ∂dx) = 0) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    let g := fineVelocity L (coarseRadius B d) u
    let S := advectiveStress g f
    |∫ x, ⟪g x, f x⟫ ∂boxVolume L⁻¹| ≤ fineValue * P * B ^ (1 - 2 * Scale.α) * d⁻¹ ∧
    tensorMass (boxVolume L⁻¹) S ≤ 2 * (fineValue * P * B ^ (1 - 2 * Scale.α) * d⁻¹) ∧
    physicalL1 L (physicalDiv L S) ≤ P * fineRate B * (d^2)⁻¹ := by
  have hb := zero_lt_one.trans_le hB
  have hr := hd.trans_le (coarseRadius_ge hB hd)
  have hτ := Scale.τ_pos hb
  have hc : 0 ≤ P * Scale.τ B * (d^3)⁻¹ := by positivity
  have hf := smooth_fine hL (coarseRadius B d) hu
  have h₀ := fine_L1 hL hr hu hz hΔ
  have h₁ := fine_directionalMass hL hr hu hz hΔ
  have he := (mul_le_mul_of_nonneg_right h₀ hc).trans_eq (fineValue_scale hb hd P)
  have ht := h.value hL hd hb hP
  refine ⟨(inner_le_top hL hf ht).trans he,
    (advectiveStress_mass hL hf ht).trans (mul_le_mul_of_nonneg_left he zero_le_two),?_⟩
  have hV := advectiveStress_div hL hd hf h.smooth (divergenceX_fine hL hu hdiv _)
    h.solenoidal hc (h.top_point hL hd hb hP)
  apply le_of_mul_le_mul_left _ hd
  refine hV.trans ((mul_le_mul_of_nonneg_right
    (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hd.le)) hc).trans_eq ?_)
  rw [add_mul,fineSlope_scale hb hd,fineRate]
  change fineValue * _ * _ * _ + _ = _
  rw [fineValue_scale hb hd]
  field_simp

private theorem fine_value_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hP : 0 ≤ P) :
    fineValue * P * B ^ (1 - 2 * Scale.α) * d⁻¹ ≤ fineValue * P * B ^ (-Scale.stressDecay) := by
  have h := fineValue_nonneg
  refine (mul_le_mul_of_nonneg_left (inv_le_of_cutoff hB hd) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hB]
  rw [show (1 - 2 * Scale.α) + Scale.γ₂ = -Scale.stressDecay by unfold Scale.stressDecay; ring]

private theorem fine_div_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hP : 0 ≤ P) :
    P * fineRate B * (d ^ 2)⁻¹ ≤
      P * (fineValue * B ^ (-Scale.forceDecay) + fineSlope * B ^ (-Scale.fineSlopeDecay)) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hh := fineRate_nonneg hB
  rw [← inv_pow]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr hd').le (inv_le_of_cutoff hB hd) 2) (by positivity)).trans_eq ?_
  rw [fineRate, mul_assoc P, add_mul, ← Real.rpow_mul_natCast hB.le, mul_assoc fineValue,
    mul_assoc fineSlope, ← Real.rpow_add hB, ← Real.rpow_add hB,
    show (1 - 2 * Scale.α) + Scale.γ₂ * ↑(2 : ℕ) = -Scale.forceDecay by
      unfold Scale.forceDecay; push_cast; ring,
    show -Scale.α + Scale.γ₂ * ↑(2 : ℕ) = -Scale.fineSlopeDecay by
      unfold Scale.fineSlopeDecay; push_cast; ring]

end CriticalNS.Damped

end Shard_DampedFineProd

section Shard_LerayEndpoint

/-! Transfer the finite-band costs to the Leray projection itself. Both endpoints share the bandwise minimum;
the pointwise endpoint follows by uniform low-pass approximation of the smooth projection, without requiring boundedness of the endpoint projection. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Filter Set
open scoped Real FourierTransform Topology

variable {D r U W : ℝ} {v : Slice}

private theorem priorBand_point_limit (hD : 0 < D) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) (x : Torus) :
    Tendsto (fun n => (∑ i ∈ Finset.range (n+1), priorBand D i v) x) atTop (𝓝 (v x)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_spatialGradient D hv).continuousOn
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_univ _))
  have hl := gradient_lipschitz hD hv (fun y => hC y (mem_univ _))
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have he := (((ht.const_mul (2*π)).mul_const
    (∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖)).mul_const (D*C))
  rw [mul_zero,zero_mul,zero_mul] at he
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) he)
  have hr : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [band_prefix hD,vector_lowPass_of_mean_zero hr hv.integrable hz]
  exact norm_low_sub_le hr hv.integrable (mul_nonneg hD.le hp) hl x

private theorem priorBand_mass_bound (hD : 0 < D) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) {c : ℕ → ℝ} (hc : Summable c)
    (hb : ∀ i, physicalL1 D (priorBand D i v) ≤ c i) : physicalL1 D v ≤ ∑' i, c i := by
  have ht := physicalPartial_limit hD hv hz []
  simp only [physicalPartial_nil] at ht
  have hh := ht.add_const (∑' i, c i)
  rw [zero_add] at hh
  apply ge_of_tendsto hh
  filter_upwards with n
  have hs := (smoothSlice_sum (Finset.range (n+1)) (fun i _ => smooth_oldBand hD i v)).integrable
  have he := Damped.physicalL1_sub_le hD hv.integrable (integrable_zero Torus Vec dx) hs
  rw [sub_zero,sub_zero] at he
  refine he.trans (add_le_add le_rfl ?_)
  exact (Damped.physicalL1_sum_le hD (fun i _ => (smooth_oldBand hD i v).integrable)).trans
    ((Finset.sum_le_sum fun i _ => hb i).trans
      (hc.sum_le_tsum _ fun i _ => (physicalL1_nonneg hD _).trans (hb i)))

private theorem priorBand_point_bound (hD : 0 < D) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) {c : ℕ → ℝ} (hc : Summable c)
    (x : Torus) (hb : ∀ i, ‖priorBand D i v x‖ ≤ c i) : ‖v x‖ ≤ ∑' i, c i := by
  apply le_of_tendsto (priorBand_point_limit hD hv hz x).norm
  filter_upwards with n
  rw [Finset.sum_apply]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hb i).trans
    (hc.sum_le_tsum _ fun i _ => (norm_nonneg _).trans (hb i)))

theorem leray_mass (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (leray v) ≤
      lerayPrice D (physicalL1 D v) (physicalL1 D (physicalCurl D v)) := by
  refine priorBand_mass_bound hD (smooth_leray hv) (integral_leray hv)
    (summable_lerayEntry hD (physicalL1_nonneg hD _) (physicalL1_nonneg hD _)) (fun i => ?_)
  unfold lerayEntry
  split
  · next h => simp [priorBand_zero_low hD _ h,physicalL1]
  exact priorBand_leray_mass hD hv i

private theorem leray_mass_of_bounds (hD : 0 < D) (hv : SmoothSlice v)
    (hu : physicalL1 D v ≤ U) (hw : physicalL1 D (physicalCurl D v) ≤ W) :
    physicalL1 D (leray v) ≤ lerayPrice D U W :=
  (leray_mass hD hv).trans (lerayPrice_mono hD (physicalL1_nonneg hD _)
    (physicalL1_nonneg hD _) hu hw)

theorem leray_point (hD : 0 < D) (hv : SmoothSlice v)
    (hu : ∀ x, ‖v x‖ ≤ U) (hw : ∀ x, ‖physicalCurl D v x‖ ≤ W) (x : Torus) :
    ‖leray v x‖ ≤ lerayPrice D U W := by
  refine priorBand_point_bound hD (smooth_leray hv) (integral_leray hv)
    (summable_lerayEntry hD ((norm_nonneg _).trans (hu 0))
      ((norm_nonneg _).trans (hw 0))) x (fun i => ?_)
  unfold lerayEntry
  split
  · next h => simp [priorBand_zero_low hD _ h]
  exact priorBand_leray_point hD hv hu hw i x

private theorem leray_mass_log (hr : 0 < r) (hrD : r ≤ D) (hv : SmoothSlice v)
    (hu : physicalL1 D v ≤ U) (hw : physicalL1 D (physicalCurl D v) ≤ W) :
    physicalL1 D (leray v) ≤ lerayLog D r U W := by
  have hd := hr.trans_le hrD
  exact (leray_mass_of_bounds hd hv hu hw).trans (lerayPrice_le_log hr hrD
    ((physicalL1_nonneg hd _).trans hu) ((physicalL1_nonneg hd _).trans hw))

theorem leray_point_log (hr : 0 < r) (hrD : r ≤ D) (hv : SmoothSlice v)
    (hu : ∀ x, ‖v x‖ ≤ U) (hw : ∀ x, ‖physicalCurl D v x‖ ≤ W) (x : Torus) :
    ‖leray v x‖ ≤ lerayLog D r U W :=
  (leray_point (hr.trans_le hrD) hv hu hw x).trans (lerayPrice_le_log hr hrD
    ((norm_nonneg _).trans (hu 0)) ((norm_nonneg _).trans (hw 0)))

private theorem physicalPartial_leray (D : ℝ) (hv : SmoothSlice v) (l : List Axis) :
    physicalPartial D l (leray v) = leray (physicalPartial D l v) := by
  rw [physicalPartial,physicalPartial,partialsSlice_leray hv,leray_smul (smooth_partialsSlice hv _)]

private theorem leray_partial_mass (hD : 0 < D) (hv : SmoothSlice v) (l : List Axis)
    (hu : physicalL1 D (physicalPartial D l v) ≤ U)
    (hw : physicalL1 D (physicalPartial D l (physicalCurl D v)) ≤ W) :
    physicalL1 D (physicalPartial D l (leray v)) ≤ lerayPrice D U W := by
  rw [physicalPartial_leray D hv]
  rw [physicalPartial_curl hv] at hw
  exact leray_mass_of_bounds hD ((smooth_partialsSlice hv l).smul _) hu hw

private theorem leray_partial_point (hD : 0 < D) (hv : SmoothSlice v) (l : List Axis)
    (hu : ∀ x, ‖physicalPartial D l v x‖ ≤ U)
    (hw : ∀ x, ‖physicalPartial D l (physicalCurl D v) x‖ ≤ W) (x : Torus) :
    ‖physicalPartial D l (leray v) x‖ ≤ lerayPrice D U W := by
  rw [physicalPartial_leray D hv]
  rw [physicalPartial_curl hv] at hw
  exact leray_point hD ((smooth_partialsSlice hv l).smul _) hu hw x
end CriticalNS.Fourier

end Shard_LerayEndpoint

section Shard_DampedStressPrice

/-!
# Pre- and Post-Projection Stress Costs

Mass and the mass of the physical divergence are estimated separately: the first controls the stress norm and the second the force norm.
The skew-symmetric term loses √2 only in the first, and the two powers of the complementary drift are kept distinct.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {L B d z P Q K A C : ℝ} {f e u : Slice} {R S : TensorField}

structure StressPrice (L : ℝ) (R : TensorField) (A C : ℝ) : Prop where
  smooth : SmoothTensor R
  mass : tensorMass (boxVolume L⁻¹) R ≤ A
  div : physicalL1 L (physicalDiv L R) ≤ C

theorem StressPrice.add {A' C' : ℝ} (hL : 0 < L) (h : StressPrice L R A C)
    (g : StressPrice L S A' C') : StressPrice L (R+S) (A+A') (C+C') := by
  refine ⟨smoothTensor_add h.smooth g.smooth,?_,?_⟩
  · refine le_trans ?_ (add_le_add h.mass g.mass)
    exact integral_norm_add_le (continuous_tensorValue h.smooth) (continuous_tensorValue g.smooth) _
  refine le_trans ?_ (add_le_add h.div g.div)
  simp only [physicalDiv_add h.smooth g.smooth,physicalL1_boxVolume hL,Pi.add_apply]
  exact integral_norm_add_le (h.smooth.div.smul _).continuous (g.smooth.div.smul _).continuous _

theorem StressPrice.sum {ι : Type} [Fintype ι] {V : ι → TensorField}
    (hL : 0 < L) (h : ∀ i, StressPrice L (V i) A C) :
    StressPrice L (∑ i, V i) (Fintype.card ι * A) (Fintype.card ι * C) := by
  have hs (i) := (h i).smooth
  refine ⟨smoothTensor_sum hs,(tensorMass_sum_le L hs).trans
    ((Finset.sum_le_sum fun i _ => (h i).mass).trans_eq (by simp)),?_⟩
  rw [physicalDiv_sum hs]
  exact (Fourier.physicalL1_sum_le hL (fun i => ((hs i).div.smul L⁻¹).integrable)).trans
    ((Finset.sum_le_sum fun i _ => (h i).div).trans_eq (by simp))

theorem StressPrice.project (hL : 0 < L) (h : StressPrice L R A C) :
    stressNorm L (stressResidual L h.smooth) ≤ ENNReal.ofReal A ∧
    forceNorm (stressResidual L h.smooth) ≤ ENNReal.ofReal C := by
  refine ⟨(stressResidual_stressNorm hL h.smooth).trans (ENNReal.ofReal_le_ofReal h.mass),
    (stressResidual_forceNorm L h.smooth).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have he := h.div
  rwa [physicalL1_boxVolume hL] at he

private theorem skewMatrix_price (hL : 0 < L) (hd : 0 < d) (he : SmoothSlice e)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hm : sliceNorm L d 1 1 e ≤ ENNReal.ofReal A)
    (hdv : ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 e ≤ ENNReal.ofReal C) :
    StressPrice L (skewMatrix e) (√2 * A) C := by
  refine ⟨smooth_skewMatrix he,?_,?_⟩
  · simp only [tensorMass,skewMatrix_norm,integral_const_mul]
    rw [← physicalL1_boxVolume hL]
    exact mul_le_mul_of_nonneg_left (physicalL1_of_norm hL hd.le he hA hm) (Real.sqrt_nonneg _)
  rw [physicalDiv_skewMatrix he]
  exact physicalL1_of_norm hL hd.le (smooth_physicalCurl he L) hC
    ((sliceNorm_curl he hd L 0 le_rfl).trans hdv)

private theorem curlStress_price (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) {r : ℝ} (hr : 0 < r)
    (hu : SmoothSlice u) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    StressPrice L (curlStress L (coarseVelocity L r u) f)
      (2 * curlPrice z P Q * B ^ (-Scale.commutatorDecay))
      (2 * curlPrice z P Q * B ^ (-Scale.commutatorForceDecay)) := by
  have h₀ := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hc := curlPrice_nonneg hz.le hP hQ
  have he := h.curl_stress (v := fun _ => u) (t := 0) hL hr hB h₀ hz hP hQ hu hdiv hΔ
  obtain ⟨ha, hb⟩ := balanced_public hB hd
  refine ⟨smooth_curlStress (smooth_coarse hL r u) h.smooth _, ?_, ?_⟩
  · exact ((le_add_of_nonneg_right (mul_nonneg h₀.le (physicalL1_nonneg hL _))).trans he).trans
      (mul_le_mul_of_nonneg_left ha (by positivity))
  have hg := (le_add_of_nonneg_left (tensorMass_nonneg _ _)).trans he
  have hv := mul_le_mul_of_nonneg_left hg (inv_pos.mpr h₀).le
  rw [inv_mul_cancel_left₀ h₀.ne', mul_left_comm] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hb (by positivity))

@[expose] def fineMassPrice (B P : ℝ) := fineValue * P * B ^ (-Scale.stressDecay)

@[expose] def fineDivPrice (B P : ℝ) :=
  P * (fineValue * B ^ (-Scale.forceDecay) + fineSlope * B ^ (-Scale.fineSlopeDecay))

private theorem VelocityBounds.fine_price (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hB : 1 ≤ B) (hd : B ^ (-Scale.γ₂) ≤ d) (hP : 0 ≤ P)
    (hu : SmoothSlice u) (hm : (∫ x, u x ∂dx) = 0) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    let g := fineVelocity L (coarseRadius B d) u
    |∫ x, ⟪g x, f x⟫ ∂boxVolume L⁻¹| ≤ fineMassPrice B P ∧
    StressPrice L (advectiveStress g f) (2 * fineMassPrice B P) (fineDivPrice B P) := by
  have hb := zero_lt_one.trans_le hB
  have h₀ := (Real.rpow_pos_of_pos hb _).trans_le hd
  obtain ⟨ha, hc, hf⟩ := h.fine_prod hL h₀ hB hP hu hm hdiv hΔ
  have he := fine_value_public hb hd hP
  exact ⟨ha.trans he, smooth_advectiveStress (smooth_fine hL _ hu) h.smooth,
    hc.trans (mul_le_mul_of_nonneg_left he zero_le_two), hf.trans (fine_div_public hb hd hP)⟩


@[expose] def bandStressPrice (B z P Q K : ℝ) :=
  (√2 * K + 2 * curlPrice z P Q) * B ^ (-Scale.commutatorDecay) + 2 * fineMassPrice B P

@[expose] def bandForcePrice (B z P Q K : ℝ) :=
  (K + 2 * curlPrice z P Q) * B ^ (-Scale.commutatorForceDecay) + fineDivPrice B P

@[expose] def bandPairPrice (B z P Q : ℝ) :=
  √2 * curlPrice z P Q * B ^ (-Scale.commutatorDecay) + fineMassPrice B P

theorem PotentialBounds.stress (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (hB : 1 ≤ B) (hd : B ^ (-Scale.γ₂) ≤ d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hu : SmoothSlice u) (hm : (∫ x, u x ∂dx) = 0) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B)
    (he : SmoothSlice e)
    (he₀ : sliceNorm L d 1 1 e ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorDecay)))
    (he₁ : ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 e ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorForceDecay))) :
    StressPrice L (correctionStress L (coarseRadius B d) u f e)
      (bandStressPrice B z P Q K) (bandForcePrice B z P Q K) := by
  have hb := zero_lt_one.trans_le hB
  have h₀ := (Real.rpow_pos_of_pos hb _).trans_le hd
  have h₁ := skewMatrix_price hL h₀ he (by positivity) (by positivity) he₀ he₁
  have h₂ := curlStress_price h hL hb hd hz hP hQ (h₀.trans_le (coarseRadius_ge hB h₀))
    hu hdiv hΔ
  have h₃ := ((h.curl h₀).fine_price hL hB hd hP hu hm hdiv hΔ).2
  rw [bandStressPrice,bandForcePrice,add_mul,add_mul, mul_assoc (√2) K]
  exact StressPrice.add hL (StressPrice.add hL h₁ h₂) h₃

theorem PotentialBounds.energy_pair (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (hB : 1 ≤ B) (hd : B ^ (-Scale.γ₂) ≤ d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : SmoothSlice u) (hm : (∫ x, u x ∂dx) = 0) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    |∫ x, ⟪u x,physicalCurl L f x⟫ ∂boxVolume L⁻¹| ≤ bandPairPrice B z P Q := by
  let r := coarseRadius B d
  let c := coarseVelocity L r u
  let g := fineVelocity L r u
  have hb := zero_lt_one.trans_le hB
  have h₀ := (Real.rpow_pos_of_pos hb _).trans_le hd
  have h₁ := h.curl_pair (v := fun _ => u) (t := 0) hL
    (h₀.trans_le (coarseRadius_ge hB h₀)) hb h₀ hz hP hQ hu hΔ
  have h₂ := ((h.curl h₀).fine_price hL hB hd hP hu hm hdiv hΔ).1
  have h₃ := curlPrice_nonneg hz.le hP hQ
  have hi : Integrable (physicalCurl L f) (boxVolume L⁻¹) :=
    smooth_integrable_finite (smooth_physicalCurl h.smooth L)
  have he : u = c + g := (add_sub_cancel _ _).symm
  rw [he]
  simp only [Pi.add_apply,inner_add_left]
  rw [integral_add (integrable_inner_continuous (smooth_coarse hL r u).continuous hi)
    (integrable_inner_continuous (smooth_fine hL r hu).continuous hi)]
  exact (abs_add_le _ _).trans (add_le_add (h₁.trans
    (mul_le_mul_of_nonneg_left (balanced_public hb hd).1 (by positivity))) h₂)

end CriticalNS.Damped

end Shard_DampedStressPrice

section Shard_LerayGradient

/-! Endpoint gradient bounds and logarithm-free second-order estimates for the Leray projection.
Passing from the physical curl to the Frobenius gradient costs √2, and to the sum of directional derivatives costs 1. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Chart
open scoped Real RealInnerProductSpace

variable {D r U W : ℝ} {v : Slice}

private theorem norm_physicalCurl_gradient (D : ℝ) (v : Slice) (x : Torus) :
    ‖physicalCurl D v x‖ ≤ √2 * ‖spatialGradient D v x‖ := by
  rcases (norm_nonneg (physicalCurl D v x)).eq_or_lt with he | hp
  · rw [← he]
    positivity
  have h := curl_inner_le D v (physicalCurl D v) x
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at h
  exact (mul_le_mul_iff_left₀ hp).mp h

private theorem mass_physicalCurl_gradient (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalCurl D v) ≤ √2 * ∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹ := by
  rw [physicalL1_boxVolume hD,← integral_const_mul]
  exact integral_mono (smooth_integrable_finite (smooth_physicalCurl hv D)).norm
    (((continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) (norm_physicalCurl_gradient D v)

private theorem mass_physicalCurl_directional (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalCurl D v) ≤ directionalMass D v := by
  have hi (j : Axis) : Integrable (fun x => ‖physicalDiff D j v x‖) (boxVolume D⁻¹) :=
    (smooth_integrable_finite (smooth_physicalDiff hv D j)).norm
  simp only [directionalMass,physicalL1_boxVolume hD]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  exact integral_mono (smooth_integrable_finite (smooth_physicalCurl hv D)).norm
    (integrable_finsetSum _ (fun j _ => hi j)) (norm_physicalCurl_le D v)

private theorem Pcost_mass (hr : 0 < r) (hrD : r ≤ D) (hv : SmoothSlice v) :
    physicalL1 D (leray v) ≤ lerayLog D r (physicalL1 D v)
      (√2 * ∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) :=
  leray_mass_log hr hrD hv le_rfl (mass_physicalCurl_gradient (hr.trans_le hrD) hv)

private theorem Pcost_point (hr : 0 < r) (hrD : r ≤ D) (hv : SmoothSlice v)
    (hu : ∀ x, ‖v x‖ ≤ U) (hw : ∀ x, ‖spatialGradient D v x‖ ≤ W) (x : Torus) :
    ‖leray v x‖ ≤ lerayLog D r U (√2 * W) :=
  leray_point_log hr hrD hv hu (fun y =>
    (norm_physicalCurl_gradient D v y).trans
      (mul_le_mul_of_nonneg_left (hw y) (Real.sqrt_nonneg _))) x

private theorem laplace_leray_eq_curl (D : ℝ) (hv : SmoothSlice v) :
    physicalLaplace D (leray v) = -physicalCurl D (physicalCurl D v) := by
  rw [physicalLaplace,← neg_curlX_curlX hv,physicalCurl,physicalCurl,
    curlX_smul (smooth_curlX hv),smul_smul,smul_neg,← inv_pow,sq]

private theorem laplace_leray_point (D : ℝ) (hv : SmoothSlice v) (x : Torus) :
    ‖physicalLaplace D (leray v) x‖ ≤ √2 * ‖spatialGradient D (physicalCurl D v) x‖ := by
  rw [laplace_leray_eq_curl D hv,Pi.neg_apply,norm_neg]
  exact norm_physicalCurl_gradient _ _ _

private theorem laplace_leray_mass (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalLaplace D (leray v)) ≤
      √2 * ∫ x, ‖spatialGradient D (physicalCurl D v) x‖ ∂boxVolume D⁻¹ := by
  rw [laplace_leray_eq_curl D hv]
  simpa only [physicalL1,Pi.neg_apply,norm_neg] using
    mass_physicalCurl_gradient hD (smooth_physicalCurl hv D)

private theorem laplace_leray_directional (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalLaplace D (leray v)) ≤ directionalMass D (physicalCurl D v) := by
  rw [laplace_leray_eq_curl D hv]
  simpa only [physicalL1,Pi.neg_apply,norm_neg] using
    mass_physicalCurl_directional hD (smooth_physicalCurl hv D)

private theorem laplace_leray_partial (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalLaplace D (leray v)) ≤
      ∑ i : Axis, ∑ j : Axis, physicalL1 D (physicalPartial D [i,j] v) := by
  refine (laplace_leray_directional hD hv).trans (Finset.sum_le_sum fun i _ => ?_)
  have he : physicalDiff D i (physicalCurl D v) = physicalCurl D (physicalDiff D i v) := by
    simpa only [physicalPartial_singleton] using physicalPartial_curl hv D [i]
  rw [he]
  refine (mass_physicalCurl_directional hD (smooth_physicalDiff hv D i)).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ => by
    rw [← physicalPartial_singleton,physicalPartial_diff hv]
end CriticalNS.Fourier

end Shard_LerayGradient

section Shard_RawEquation

/-! Raw residuals in §5. The time slope is computed prior to projection; pressure cancellation is used only against divergence-free mean-zero test fields, retaining the physical length and viscosity. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped RealInnerProductSpace

variable {u w X Y : Slice} {D ν : ℝ} {F : Residual}

@[expose] def momentum (D ν : ℝ) (u X : Slice) :=
  X - ν • physicalLaplace D u + physicalDiv D (outerTensor u u)

@[expose] def compactMomentum (D ν : ℝ) (w Y : Slice) :=
  Y - ν • physicalLaplace D w + lamb D (leray w) (leray w)

theorem momentum_smooth (hu : SmoothSlice u) (hX : SmoothSlice X) (D ν : ℝ) :
    SmoothSlice (momentum D ν u X) :=
  (hX.sub ((smooth_physicalLaplace hu D).smul _)).add ((smooth_outerTensor hu hu).div.smul _)

private theorem compactMomentum_smooth (hw : SmoothSlice w) (hY : SmoothSlice Y) (D ν : ℝ) :
    SmoothSlice (compactMomentum D ν w Y) :=
  (hY.sub ((smooth_physicalLaplace hw D).smul _)).add
    (lamb_smooth (smooth_leray hw) (smooth_leray hw) D)

theorem boxPair_leray (hD : 0 < D) (φ : SpatialTest) (hu : SmoothSlice u) :
    boxPair D φ (leray u) = boxPair D φ u := by
  rw [boxPair,boxPair,integral_boxVolume (inv_pos.mpr hD),integral_boxVolume (inv_pos.mpr hD)]
  have he (x y : Vec) : ⟪x,y⟫ = ⟪y,x⟫ := real_inner_comm _ _
  simp_rw [he (φ.val _)]
  rw [integral_inner_leray_eq hu (test_smooth φ) (test_mean_zero φ) (test_divergence_zero φ)]

theorem boxPair_smul (D : ℝ) (φ : SpatialTest) (u : Slice) (c : ℝ) :
    boxPair D φ (c • u) = c * boxPair D φ u := by
  simp only [boxPair, Pi.smul_apply, real_inner_smul_right, integral_const_mul]

private theorem boxPair_gradient (hD : 0 < D) (φ : SpatialTest) {p : Torus → ℝ} (hp : SmoothScalar p) :
    boxPair D φ (gradientX p) = 0 := by
  rw [← boxPair_leray hD φ (smooth_gradientX hp),leray_gradientX hp]
  simp [boxPair]

theorem boxPair_square (hD : 0 < D) (φ : SpatialTest) (hu : SmoothSlice u)
    (hd : divergenceX u = 0) :
    boxPair D φ (physicalDiv D (outerTensor u u)) = boxPair D φ (lamb D u u) := by
  rw [physicalDiv_outer hu hu hd,advection_lamb hu,boxPair_add D φ (lamb_smooth hu hu _)
    ((smooth_gradientX (scalarProduct_smooth hu hu)).smul _),
    boxPair_smul,boxPair_gradient hD φ (scalarProduct_smooth hu hu),mul_zero,add_zero]

private theorem boxPair_laplace (hD : 0 < D) (φ : SpatialTest) (hw : SmoothSlice w) :
    boxPair D φ (physicalLaplace D (leray w)) = boxPair D φ (physicalLaplace D w) := by
  rw [physicalLaplace,physicalLaplace,← leray_laplacianSlice hw,boxPair_smul,
    boxPair_smul,boxPair_leray hD φ (smooth_laplacianSlice hw)]

private theorem raw_equation (hD : 0 < D) (hw : SmoothSlice w) (hY : SmoothSlice Y)
    (ν : ℝ) (φ : SpatialTest) :
    boxPair D φ (momentum D ν (leray w) (leray Y)) = boxPair D φ (compactMomentum D ν w Y) := by
  have hu := smooth_leray hw
  have hX := smooth_leray hY
  have hv := smooth_physicalLaplace hu D
  have hz := smooth_physicalLaplace hw D
  have hs : SmoothSlice (physicalDiv D (outerTensor (leray w) (leray w))) :=
    (smooth_outerTensor hu hu).div.smul _
  rw [momentum,compactMomentum,
    boxPair_add D φ (hX.sub (hv.smul _)) hs,
    boxPair_square hD φ hu (divergenceX_leray hw),
    boxPair_add D φ (hY.sub (hz.smul _)) (lamb_smooth hu hu _),
    boxPair_sub D φ hX (hv.smul _),boxPair_sub D φ hY (hz.smul _),
    boxPair_leray hD φ hY,boxPair_smul,boxPair_smul,boxPair_laplace hD φ hw]

@[expose] def StepEquation (D ν : ℝ) (u X : Slice) (F : Residual) : Prop :=
  ∀ φ : SpatialTest, F φ = boxPair D φ (momentum D ν u X)

theorem StepEquation.raw (h : StepEquation D ν (leray w) (leray Y) F) (hD : 0 < D)
    (hw : SmoothSlice w) (hY : SmoothSlice Y) (φ : SpatialTest) :
    F φ = boxPair D φ (compactMomentum D ν w Y) :=
  (h φ).trans (raw_equation hD hw hY ν φ)


private theorem laplace_off {r : ℝ} (hs : ∀ x, r < flatDist x 0 → w x = 0)
    (D : ℝ) (x : Torus) (hx : r < flatDist x 0) : physicalLaplace D w x = 0 := by
  have h : laplacianSlice w x = 0 := by
    rw [laplacianSlice,Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => partialSlice_outside (partialSlice_outside hs j) j x hx
  rw [physicalLaplace,Pi.smul_apply,h,smul_zero]

private theorem compactMomentum_off {r : ℝ} (hw : SmoothSlice w)
    (hs : ∀ x, r < flatDist x 0 → w x = 0) (ht : ∀ x, r < flatDist x 0 → Y x = 0)
    (D ν : ℝ) (x : Torus) (hx : r < flatDist x 0) : compactMomentum D ν w Y x = 0 := by
  have hz (u : Vec) : crossVec 0 u = 0 := by
    ext i
    simp [Bogovskii.cross_coord]
  rw [compactMomentum,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,ht x hx,laplace_off hs D x hx,
    lamb,curlX_leray hw,curlX_outside hs x hx,hz,smul_zero,smul_zero,sub_zero,zero_add]

theorem StepEquation.localAt (h : StepEquation D ν (leray w) (leray Y) F)
    (hD : 0 < D) (hw : SmoothSlice w) (hY : SmoothSlice Y) {r : ℝ}
    (hs : ∀ x, r < flatDist x 0 → w x = 0)
    (ht : ∀ x, r < flatDist x 0 → Y x = 0) : LocalResidualAt r F := by
  intro φ ψ he
  rw [h.raw hD hw hY φ,h.raw hD hw hY ψ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : flatDist x 0 ≤ r
  · rw [he x hx]
  rw [compactMomentum_off hw hs ht _ _ x (lt_of_not_ge hx),inner_zero_right,inner_zero_right]

theorem StepEquation.zero (h : StepEquation D ν (leray w) (leray Y) F) (hD : 0 < D)
    (hw : SmoothSlice w) (hY : SmoothSlice Y) (hs : w = 0) (ht : Y = 0) : F = 0 := by
  ext φ
  have he : LocalResidualAt (-1) F :=
    h.localAt hD hw hY (fun x _ => congrFun hs x) (fun x _ => congrFun ht x)
  exact (he φ 0 (fun x hx => False.elim (by linarith [flatDist_nonneg x 0]))).trans (map_zero F)


end CriticalNS.Scheme

end Shard_RawEquation

section Shard_LerayJets

/-! Single-term projected estimates from two-level input bounds along each ordered direction,
retaining the minimum on each band before choosing the splitting scale at the end. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory Damped Chart
open scoped Real

variable {D U V : ℝ} {v : Slice}

theorem norm_spatialGradient_le_columns (D : ℝ) (v : Slice) (x : Torus)
    (h : ∀ i, ‖physicalDiff D i v x‖ ≤ V) :
    ‖spatialGradient D v x‖ ≤ √3 * V := by
  have hv := (norm_nonneg _).trans (h 0)
  rw [← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2))).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hv,Nat.cast_ofNat]

private theorem norm_physicalCurl_le_columns (D : ℝ) (v : Slice) (x : Torus)
    (h : ∀ i, ‖physicalDiff D i v x‖ ≤ V) :
    ‖physicalCurl D v x‖ ≤ √6 * V := by
  refine (norm_physicalCurl_gradient D v x).trans
    ((mul_le_mul_of_nonneg_left (norm_spatialGradient_le_columns D v x h)
      (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← mul_assoc,← Real.sqrt_mul (by positivity)]
  norm_num

theorem directionalMass_le_columns (D : ℝ) (v : Slice) (h : ∀ i, physicalL1 D (physicalDiff D i v) ≤ V) :
    directionalMass D v ≤ 3 * V := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem leray_jet_point (hD : 0 < D) (hv : SmoothSlice v) (l : List Axis)
    (hu : ∀ x, ‖physicalPartial D l v x‖ ≤ U)
    (hw : ∀ i x, ‖physicalPartial D (i::l) v x‖ ≤ V) (x : Torus) :
    ‖physicalPartial D l (leray v) x‖ ≤ lerayPrice D U (√6 * V) := by
  rw [physicalPartial_leray D hv]
  have hs : SmoothSlice (physicalPartial D l v) := (smooth_partialsSlice hv l).smul _
  apply leray_point hD hs hu
  exact fun y => norm_physicalCurl_le_columns D _ y fun i => by
    rw [physicalDiff_partial hv]
    exact hw i y

theorem leray_jet_mass (hD : 0 < D) (hv : SmoothSlice v) (l : List Axis)
    (hu : physicalL1 D (physicalPartial D l v) ≤ U)
    (hw : ∀ i, physicalL1 D (physicalPartial D (i::l) v) ≤ V) :
    physicalL1 D (physicalPartial D l (leray v)) ≤ lerayPrice D U (3 * V) := by
  rw [physicalPartial_leray D hv]
  have hs : SmoothSlice (physicalPartial D l v) := (smooth_partialsSlice hv l).smul _
  apply leray_mass_of_bounds hD hs hu
  refine (mass_physicalCurl_directional hD hs).trans (directionalMass_le_columns D _ fun i => ?_)
  rw [physicalDiff_partial hv]
  exact hw i

theorem laplace_leray_jet_mass (hD : 0 < D) (hv : SmoothSlice v)
    (hw : ∀ i j, physicalL1 D (physicalPartial D [i,j] v) ≤ V) :
    physicalL1 D (physicalLaplace D (leray v)) ≤ 9 * V := by
  refine (laplace_leray_partial hD hv).trans
    ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hw i j).trans_eq ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring

@[expose] def lerayJetLog (D h c : ℝ) :=
  (1 + Real.log (D/h)/Real.log 2) * lerayBandCost + 2 * c * curlBandCost

theorem lerayJetLog_nonneg {h c : ℝ} (hh : 0 < h) (hhD : h ≤ D) (hc : 0 ≤ c) :
    0 ≤ lerayJetLog D h c := by
  have hA := lerayBandCost_nonneg
  have hB := curlBandCost_nonneg
  have hL := Real.log_nonneg ((one_le_div hh).mpr hhD)
  unfold lerayJetLog
  positivity

theorem lerayPrice_le_jetLog {h c : ℝ} (hh : 0 < h) (hhD : h ≤ D) (hc : 0 ≤ c)
    (hU : 0 ≤ U) (k : ℕ) :
    lerayPrice D (U / h^k) (c * (U / h^(k+1))) ≤ lerayJetLog D h c * U / h^k := by
  refine (lerayPrice_le_log hh hhD (by positivity) (by positivity)).trans_eq ?_
  rw [lerayLog,lerayJetLog,pow_succ]
  field_simp

end CriticalNS.Fourier

end Shard_LerayJets
