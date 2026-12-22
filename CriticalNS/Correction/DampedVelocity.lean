module

public import CriticalNS.Correction.DampedStress
import Mathlib.Tactic.Abel

/-!
# 从势方程提升到速度方程

先保留压力投影之前的恒等式。粗漂移、细漂移和二次项分别成张量，
其中势误差直接写成反对称矩阵。全部物理散度只带一个 L⁻¹。
-/

@[expose] public section
noncomputable section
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

theorem divergenceX_coarse (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0) (r₀ : ℝ) :
    divergenceX (coarseVelocity L r₀ v) = 0 := by
  rw [coarseVelocity, ← Finset.sum_coe_sort (retained L r₀),
    divergenceX_sum (fun i : ↥(retained L r₀) => smooth_oldBand hL i v)]
  exact Finset.sum_eq_zero fun i _ => divergence_multiplier_zero
    (finite_bandSymbol (div_pos (wavelength_pos hL i) hL)) hv hz

theorem divergenceX_fine (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0) (r₀ : ℝ) :
    divergenceX (fineVelocity L r₀ v) = 0 := by
  rw [fineVelocity,divergenceX_sub hv (smooth_coarse hL _ _),
    divergenceX_coarse hL hv hz,hz]
  funext x
  simp

def skewMatrix (f : Slice) : TensorField := fun i j =>
  (if j = i+1 then (fun x => f x (i+2)) else 0) -
  (if j = i+2 then (fun x => f x (i+1)) else 0)

theorem smooth_skewMatrix (hf : SmoothSlice f) : SmoothTensor (skewMatrix f) := by
  intro i j
  have he (p : Prop) [Decidable p] (k : Axis) :
      SmoothScalar (if p then (fun x => f x k) else 0) := by
    split
    · exact hf _
    · exact contDiff_const
  exact ContDiff.sub (he _ _) (he _ _)

theorem physicalDiv_skewMatrix (hf : SmoothSlice f) (L : ℝ) :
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

def advectiveStress (u f : Slice) : TensorField := outerTensor u f + outerTensor f u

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

def correctionStress (L r₀ : ℝ) (v f E : Slice) : TensorField :=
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

theorem velocity_equation_sum {ι : Type} [Fintype ι] {Z X J : ι → Slice} {R : ι → TensorField}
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
