module

public import CriticalNS.Iteration.DampedRotate
import Mathlib.Tactic.Abel

/-!
# 旋转平均与物理输运项

旧速度已经等变时，平均与截断后的物理输运算子交换。
证明只需要保向的带符号坐标置换以及各频带符号的旋转不变性。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter Rotations
open scoped ENNReal NNReal RealInnerProductSpace

variable {L r B : ℝ} {u v f : Slice}

def pushSlice (g : Gamma) : Slice →ₗ[ℝ] Slice where
  toFun := push g
  map_add' _ _ := by funext x; simp [push]
  map_smul' _ _ := by funext x; simp [push]

def averageSlice : Slice →ₗ[ℝ] Slice where
  toFun := Rotations.average
  map_add' f h := by
    funext x
    simp only [Rotations.average,orbit,Pi.smul_apply,Pi.add_apply,push,map_add,
      Finset.sum_add_distrib,smul_add]
  map_smul' z f := by
    funext x
    simp only [Rotations.average,orbit,Pi.smul_apply,push,map_smul,RingHom.id_apply,
      ← Finset.smul_sum,smul_comm (24:ℝ)⁻¹ z]

theorem push_sum {ι : Type} (g : Gamma) (V : ι → Slice) (I : Finset ι) :
    push g (∑ j ∈ I, V j) = ∑ j ∈ I, push g (V j) :=
  map_sum (pushSlice g) _ _

theorem push_smul (g : Gamma) (a : ℝ) (u : Slice) :
    push g (a • u) = a • push g u := map_smul (pushSlice g) a u

theorem push_add (g : Gamma) (u f : Slice) :
    push g (u + f) = push g u + push g f := map_add (pushSlice g) u f

theorem push_sub (g : Gamma) (u f : Slice) :
    push g (u - f) = push g u - push g f := map_sub (pushSlice g) u f

theorem coarseVelocity_push (hL : 0 < L) (g : Gamma) (r : ℝ) (v : Slice) :
    coarseVelocity L r (push g v) = push g (coarseVelocity L r v) := by
  rw [coarseVelocity,coarseVelocity,push_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (finite_bandSymbol (div_pos (wavelength_pos hL i) hL)).vector_push g (bandSymbol_act _ g) _

theorem equivariant_coarse (hL : 0 < L) (hv : Equivariant v) (r : ℝ) :
    Equivariant (coarseVelocity L r v) := by
  rw [equivariant_iff_push]
  intro g
  rw [← coarseVelocity_push hL,(equivariant_iff_push _).mp hv]

theorem physicalCurl_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) :
    physicalCurl L (push g f) = push g (physicalCurl L f) := by
  rw [physicalCurl,curlX_push hf,physicalCurl,push_smul]

theorem physicalCurl_average (hf : SmoothSlice f) (L : ℝ) :
    physicalCurl L (Rotations.average f) = Rotations.average (physicalCurl L f) := by
  rw [Rotations.average,physicalCurl_smul (smooth_orbit hf),physicalCurl,
    orbit_eq_sum,curlX_sum (fun g => smooth_push hf g),Finset.smul_sum,
    Rotations.average,orbit_eq_sum]
  simp only [curlX_push hf,physicalCurl,push_smul]

theorem laplacianSlice_push (hf : SmoothSlice f) (g : Gamma) :
    laplacianSlice (push g f) = push g (laplacianSlice f) := by
  rw [laplacianSlice,laplacianSlice,push_sum]
  rw [← Equiv.sum_comp g.perm (fun j => push g (partialSlice j (partialSlice j f)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh : axisSign g [j,j] = 1 := by
    rcases Int.units_eq_one_or (g.ε j) with h|h <;> simp [axisSign,h]
  simpa only [hh,one_smul,List.map_cons,List.map_nil,partialsSlice_cons,partialsSlice_nil] using
    partialsSlice_push hf g [j,j]

theorem physicalLaplace_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) :
    physicalLaplace L (push g f) = push g (physicalLaplace L f) := by
  rw [physicalLaplace,laplacianSlice_push hf,physicalLaplace,push_smul]

theorem physicalLaplace_average (hf : SmoothSlice f) (L : ℝ) :
    physicalLaplace L (Rotations.average f) = Rotations.average (physicalLaplace L f) := by
  have hs (a : ℝ) : physicalLaplace L (a • orbit f) = a • physicalLaplace L (orbit f) := by
    rw [physicalLaplace,laplacianSlice_smul (smooth_orbit hf),physicalLaplace,smul_comm]
  rw [Rotations.average,hs,orbit_eq_sum,physicalLaplace_sum (fun g => smooth_push hf g),
    Rotations.average,orbit_eq_sum]
  simp only [physicalLaplace_push hf]

theorem physicalAdvection_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) (u : Slice) :
    physicalAdvection L (push g u) (push g f) = push g (physicalAdvection L u f) := by
  funext x
  change _ = rotate g (physicalAdvection L u f (act g⁻¹ x))
  rw [physicalAdvection_apply,physicalAdvection_apply,map_sum]
  rw [← Equiv.sum_comp g.perm (fun j =>
    rotate g (u (act g⁻¹ x) j • physicalDiff L j f (act g⁻¹ x)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [physicalDiff,Pi.smul_apply]
  rw [partialSlice_push hf,push,rotate_apply]
  rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [h,map_smul]

theorem physicalAdvection_sum {ι : Type} [Fintype ι] {V : ι → Slice}
    (hV : ∀ j, SmoothSlice (V j)) (L : ℝ) (u : Slice) :
    physicalAdvection L u (∑ j, V j) = ∑ j, physicalAdvection L u (V j) := by
  simp only [physicalAdvection,physicalDiff,partialSlice_sum hV,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem physicalAdvection_smul (hf : SmoothSlice f) (L : ℝ) (u : Slice) (a : ℝ) :
    physicalAdvection L u (a • f) = a • physicalAdvection L u f := by
  simp only [physicalAdvection,physicalDiff,partialSlice_smul hf,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_comm L⁻¹,smul_comm]

theorem physicalAdvection_average (hf : SmoothSlice f) (hu : Equivariant u) (L : ℝ) :
    physicalAdvection L u (Rotations.average f) =
      Rotations.average (physicalAdvection L u f) := by
  rw [Rotations.average,physicalAdvection_smul (smooth_orbit hf),orbit_eq_sum,
    physicalAdvection_sum (fun g => smooth_push hf g),Rotations.average,orbit_eq_sum]
  exact congrArg ((24:ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ => by
    rw [← physicalAdvection_push hf,(equivariant_iff_push _).mp hu])

theorem transportPart_average (hf : SmoothSlice f) (hu : Equivariant u) (L ν : ℝ) :
    transportPart L ν u (Rotations.average f) =
      Rotations.average (transportPart L ν u f) := by
  rw [transportPart,physicalAdvection_average hf hu,physicalLaplace_average hf,transportPart]
  exact (congrArg (_ - ·) (map_smul averageSlice ν _).symm).trans (map_sub averageSlice _ _).symm

theorem equivariant_physicalAdvection (hf : SmoothSlice f) (hu : Equivariant u)
    (he : Equivariant f) (L : ℝ) : Equivariant (physicalAdvection L u f) := by
  rw [equivariant_iff_push]
  intro g
  rw [← physicalAdvection_push hf,(equivariant_iff_push _).mp hu,(equivariant_iff_push _).mp he]

theorem equivariant_physicalCurl (hf : SmoothSlice f) (he : Equivariant f) (L : ℝ) :
    Equivariant (physicalCurl L f) := by
  rw [equivariant_iff_push]
  intro g
  rw [← physicalCurl_push hf,(equivariant_iff_push _).mp he]

theorem equivariant_advective_div (hu : SmoothSlice u) (hf : SmoothSlice f)
    (hu₀ : divergenceX u = 0) (hf₀ : divergenceX f = 0)
    (he : Equivariant u) (hg : Equivariant f) (L : ℝ) :
    Equivariant (physicalDiv L (advectiveStress u f)) := by
  rw [physicalDiv_advectiveStress hu hf hu₀ hf₀,equivariant_iff_push]
  intro g
  rw [push_add,(equivariant_iff_push _).mp (equivariant_physicalAdvection hf he hg L),
    (equivariant_iff_push _).mp (equivariant_physicalAdvection hu hg he L)]

variable {E H : Slice}

/-- 将原始速度方程直接化回一个旋度。这里不要求 E 与 H 是实际演化给出的量。 -/
theorem correction_balance (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hH : SmoothSlice H) (hE : SmoothSlice E) (r ν : ℝ) :
    let z := physicalCurl L f
    physicalCurl L H - ν • physicalLaplace L z + physicalDiv L (advectiveStress v z) =
      physicalDiv L (correctionStress L r v f E) -
        physicalCurl L (E - (H + transportPart L ν (coarseVelocity L r v) f)) :=
  velocity_equation hL hv hz hf hH hE
    (hE.sub (hH.add (smooth_transportPart (smooth_coarse hL r v) hf L ν)))
    (sub_sub_cancel _ _).symm

theorem corrected_div (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hE : SmoothSlice E) (r : ℝ) :
    physicalDiv L (correctionStress L r v f E) =
      physicalDiv L (advectiveStress v (physicalCurl L f)) +
        physicalCurl L (E - physicalAdvection L (coarseVelocity L r v) f) := by
  have h := correction_balance hL hv hz hf (H := 0) (fun _ => contDiff_const) hE r 0
  have he : physicalCurl L 0 = 0 := by
    simpa using physicalCurl_smul hf L 0
  simp only [he,transportPart,zero_smul,sub_zero,zero_add] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem equivariant_correction_div (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hE : SmoothSlice E) (hve : Equivariant v)
    (hfe : Equivariant f) (hEe : Equivariant E) (r : ℝ) :
    Equivariant (physicalDiv L (correctionStress L r v f E)) := by
  have hc := equivariant_advective_div hv (smooth_physicalCurl hf L) hz
    (physicalCurl_divergence hf L) hve (equivariant_physicalCurl hf hfe L) L
  have ha := equivariant_physicalAdvection hf (equivariant_coarse hL hve r) hfe L
  have hm : Equivariant (E - physicalAdvection L (coarseVelocity L r v) f) := by
    rw [equivariant_iff_push]
    intro g
    rw [push_sub,(equivariant_iff_push _).mp hEe,(equivariant_iff_push _).mp ha]
  have hq := equivariant_physicalCurl
    (hE.sub (smooth_physicalAdvection (smooth_coarse hL r v) hf L)) hm L
  rw [corrected_div hL hv hz hf hE,equivariant_iff_push]
  intro g
  rw [push_add,(equivariant_iff_push _).mp hc,(equivariant_iff_push _).mp hq]

end CriticalNS.Damped
