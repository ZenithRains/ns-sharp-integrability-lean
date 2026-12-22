module

public import CriticalNS.Correction.DampedVelocity
public import CriticalNS.Correction.DampedMargins
import Mathlib.Tactic.Abel

/-!
# 速度方程的时间原函数与保留带求和

先令旋度作用于每一点的有序偏导原函数，随后对有限波段求和。
时间导数代表只在零测集上可变，速度在整个窗口取连续版本。
-/

@[expose] public section
noncomputable section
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

theorem smooth_correctedSlope (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ)
    (hZ : ∀ j : ↥I, forceNorm (Z j t) ≠ ∞) :
    SmoothSlice (correctedSlope hd hL ν r₀ v a b s ω Y Z t) :=
  (smooth_prefixSlope hL h₀ hv ht hs hY ω ν).sub
    (smoothSlice_sum _ fun j _ => smooth_bandPotential hd hL (hZ j))

theorem band_velocity_equation (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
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

theorem timePrimitive_sum_partials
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

def totalVelocity (L : ℝ) (F : ι → Velocity) (t : ℝ) : Slice :=
  ∑ j, physicalCurl L (F j t)

def totalStress (L : ℝ) (r : ι → ℝ) (v : Velocity) (F E : ι → Velocity) (t : ℝ) : TensorField :=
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

theorem smooth_totalStress {E : ι → Velocity} (hL : 0 < L) (r : ι → ℝ)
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

/-- 单带的时间等式及其空间正则性。P、H、E 分别为势、时间导数代表及势误差。
G 已是速度方程右端待抵消的投影源。 -/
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
