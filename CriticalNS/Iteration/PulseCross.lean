module

public import CriticalNS.Iteration.PulsePairs
public import CriticalNS.Iteration.PulseStress
public import CriticalNS.Correction.DampedVelocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
第 4 节交叉项。标量分量的乘积界对两种次序共用。
每个张量分量只需其散度中对应的一项偏导，能量只需三个对角分量。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real RealInnerProductSpace

variable {l r s b d A B P Q S L J T : ℝ} {K K' : Hill.Kernel}
  {ξ η : Vec} {x y : Torus} {u v : Slice}

def EntryProducts (l : ℝ) (u v : Slice) (T : ℝ) : Prop :=
  ∀ i k j, mass (boxVolume l) (outerTensor u v i k) +
    mass (boxVolume l) (spatialD l j (outerTensor u v i k)) ≤ T

theorem EntryProducts.symm (h : EntryProducts l u v T) :
    EntryProducts l v u T := by
  intro i k j
  rw [show outerTensor v u i k = outerTensor u v k i by funext x; exact mul_comm _ _]
  exact h k i j

theorem EntryProducts.outer (h : EntryProducts l u v T) (hl : 0 < l)
    (hu : SmoothSlice u) (hv : SmoothSlice v) :
    tensorMass (boxVolume l) (outerTensor u v) +
      physicalL1 l⁻¹ (physicalDiv l⁻¹ (outerTensor u v)) ≤ 9*T := by
  have he (i j : Axis) : mass (boxVolume l) (outerTensor u v i j) +
      1 * mass (boxVolume l) (spatialD l j (outerTensor u v i j)) ≤ T := by
    rw [one_mul]
    exact h i j j
  simpa only [one_mul] using stress_entries hl zero_le_one (smooth_outerTensor hu hv) he

theorem EntryProducts.advective (h : EntryProducts l u v T) (hl : 0 < l)
    (hu : SmoothSlice u) (hv : SmoothSlice v) :
    tensorMass (boxVolume l) (advectiveStress u v) +
      physicalL1 l⁻¹ (physicalDiv l⁻¹ (advectiveStress u v)) ≤ 18*T := by
  have he (i j : Axis) : mass (boxVolume l) (advectiveStress u v i j) +
      1 * mass (boxVolume l) (spatialD l j (advectiveStress u v i j)) ≤ T + T := by
    let f := outerTensor u v i j
    let g := outerTensor v u i j
    have hf := smooth_outerTensor hu hv i j
    have hg := smooth_outerTensor hv hu i j
    have hd : spatialD l j (f+g) = spatialD l j f + spatialD l j g := by
      have hfg : partialX j (f+g) = fun x => partialX j f x + partialX j g x :=
        partialX_add hf hg j
      funext x
      simp only [spatialD, hfg, Pi.add_apply, mul_add]
    rw [one_mul]
    change mass (boxVolume l) (f+g) + mass (boxVolume l) (spatialD l j (f+g)) ≤ _
    rw [hd]
    refine (add_le_add (mass_add_le hf.continuous hg.continuous _)
      (mass_add_le (spatialD_continuous hf l j) (spatialD_continuous hg l j) _)).trans ?_
    rw [add_add_add_comm]
    exact add_le_add (h i j j) (h.symm i j j)
  have hb := stress_entries hl zero_le_one (smooth_advectiveStress hu hv) he
  rw [one_mul] at hb
  exact hb.trans_eq (by ring)

theorem EntryProducts.energy (h : EntryProducts l u v T)
    (hu : SmoothSlice u) (hv : SmoothSlice v) :
    |∫ x, ⟪u x, v x⟫ ∂boxVolume l| ≤ 3*T := by
  have hi (i : Axis) : Integrable (fun x => u x i * v x i) (boxVolume l) :=
    (smooth_outerTensor hu hv i i).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [Hill.inner_sum, integral_finsetSum _ (fun i _ => hi i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : Axis) : |∫ x, u x i * v x i ∂boxVolume l| ≤ T :=
    abs_integral_le_integral_abs.trans ((le_add_of_nonneg_right
      (integral_nonneg fun _ => abs_nonneg _)).trans (h i i i))
  refine (Finset.sum_le_sum fun i _ => hb i).trans_eq ?_
  simp [Axis]

theorem new_products (hl : 0 < l) (hb : 0 < b) (hd : 0 < d) (hsep : l*d ≤ flatDist x y)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hB₃ : |B| * s^3 ≤ P * τ b) (hB₂ : |B| * s^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (hc : profileLog (l*s) ≤ L) :
    EntryProducts l (A • profile l r K ξ x) (B • profile l s K' η y) (newPairScale b d P Q L) :=
  new_pair hl hb hd hsep hr hr' hK hξ hs hs' hK' hη hA₃ hA₂ hB₃ hB₂ hL ha hc

theorem prior_products (hl : 0 < l) (hb : 0 < b) (hsep : l * separation b ≤ flatDist x y)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hs₀ : s ≤ b^(-(9/20:ℝ))) (hB : |B| * s ≤ S * √b)
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (hJ : 0 ≤ J) (hc : profileLog (l*s) ≤ J) :
    EntryProducts l (B • profile l s K' η y) (A • profile l r K ξ x) (priorPairScale b S J P Q L) :=
  fun k i j => prior_pair hl hb hsep hr hr' hK hξ hs hs' hK' hη
    hA₃ hA₂ hs₀ hB hL ha hJ hc i k j

theorem correction_products (hl : 0 < l) (hb : 1 ≤ b)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (x : Torus)
    (hu : SmoothSlice u) (hu₀ : ∀ t, ‖u t‖ ≤ 1)
    (hu₁ : ∀ t, ‖spatialGradient l⁻¹ u t‖ ≤ 1) :
    EntryProducts l (A • profile l r K ξ x) u
      ((2 * (entryMassCost*L*P) + entrySlopeCost*Q) * b^(-(1/2:ℝ))) := by
  intro i k j
  refine correction_pair hl hb hr hr' hK hξ hA₃ hA₂ hL ha x i j (hu k)
    (fun t => (coord_le _ _).trans (hu₀ t)) ?_
  intro t
  have he := (coord_le (spatialGradient l⁻¹ u t j) k).trans
    ((PiLp.norm_apply_le (spatialGradient l⁻¹ u t) j).trans (hu₁ t))
  rw [spatialGradient_apply, inv_inv] at he
  exact he

variable {ι : Type*} {I : Finset ι}

theorem mass_sum_le {f : ι → Torus → ℝ} (hf : ∀ j ∈ I, Continuous (f j)) (l : ℝ) :
    mass (boxVolume l) (fun x => ∑ j ∈ I, f j x) ≤ ∑ j ∈ I, mass (boxVolume l) (f j) := by
  have hi := fun j hj => integrable_abs (boxVolume l) (hf j hj)
  simp only [mass, ← integral_finsetSum _ hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_finsetSum _ hi) (ae_of_all _ fun x => Finset.abs_sum_le_sum_abs _ _)

theorem EntryProducts.sum_left {w : ι → Slice} {p : ι → ℝ}
    (hw : ∀ j ∈ I, SmoothSlice (w j)) (hv : SmoothSlice v)
    (h : ∀ j ∈ I, EntryProducts l (w j) v (p j)) :
    EntryProducts l (∑ j ∈ I, w j) v (∑ j ∈ I, p j) := by
  intro i k j
  let f (n : ι) := outerTensor (w n) v i k
  have hf (n : ι) (hn : n ∈ I) : SmoothScalar (f n) := smooth_outerTensor (hw n hn) hv i k
  have he : outerTensor (∑ n ∈ I, w n) v i k = fun x => ∑ n ∈ I, f n x := by
    funext x
    have hc : (∑ n ∈ I, w n x) i = ∑ n ∈ I, w n x i :=
      map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun n => w n x) I
    simp only [f, outerTensor, Finset.sum_apply, hc, Finset.sum_mul]
  have hd : spatialD l j (fun x => ∑ n ∈ I, f n x) =
      fun x => ∑ n ∈ I, spatialD l j (f n) x := by
    funext x
    simp only [spatialD, partialX_sum I hf, Finset.mul_sum]
  rw [he, hd]
  refine (add_le_add (mass_sum_le (fun n hn => (hf n hn).continuous) l)
    (mass_sum_le (fun n hn => spatialD_continuous (hf n hn) l j) l)).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun n hn => h n hn i k j)

theorem EntryProducts.sum_right {w : ι → Slice} {p : ι → ℝ}
    (hu : SmoothSlice u) (hw : ∀ j ∈ I, SmoothSlice (w j))
    (h : ∀ j ∈ I, EntryProducts l u (w j) (p j)) :
    EntryProducts l u (∑ j ∈ I, w j) (∑ j ∈ I, p j) :=
  (EntryProducts.sum_left hw hu (fun j hj => (h j hj).symm)).symm

end CriticalNS.Pulse
